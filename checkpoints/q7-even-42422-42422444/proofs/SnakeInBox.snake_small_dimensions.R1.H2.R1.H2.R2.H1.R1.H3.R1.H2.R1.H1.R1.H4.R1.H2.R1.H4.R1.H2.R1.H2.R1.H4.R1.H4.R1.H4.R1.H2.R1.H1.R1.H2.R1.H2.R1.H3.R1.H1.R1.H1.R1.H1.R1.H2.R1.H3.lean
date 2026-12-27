import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s26471 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 774708755769425936) (lf 2113542) (lf 2113542)) (node (lf 100066833784994) (lf 6863008536317934354460) (lf 100066833784994) (lf 100066833784994)) (node (lf 59928820162629) (lf 675614714251886600) (lf 59928820162629) (lf 59928820162629)) (lf 1675407239156768820)) (node (node (lf 112711552868493) (lf 810740302842593320) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 7600842279266732589100) (lf 16174686353) (lf 16174686353)) (node (lf 119861130461330) (lf 134149948997646) (lf 119861130461330) (lf 119861130461330)) (lf 2089087)) (node (node (lf 47830836387863) (lf 1116994973108994106) (lf 47830836387863) (lf 47830836387863)) (node (lf 137451705688218) (lf 725162012505718792) (lf 137451705688218) (lf 137451705688218)) (node (lf 104576584825608357357895706) (lf 137449289236506) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375389)) (node (node (lf 85837127663781805736280084) (lf 6862963493724590800912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105521) (lf 11006148641) (lf 2105521) (lf 2105521)) (lf 16712081577) (lf 3408207))) (node (node (node (lf 2617319431) (lf 774708756306296856) (lf 2617319431) (lf 2617319431)) (node (lf 12416524425) (lf 9298113862040845713436) (lf 12416524425) (lf 12416524425)) (node (lf 1062963875027697804) (lf 129751499767816) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17047683286)) (node (node (lf 9961593105863934074886) (lf 900814494413422636) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1098981675520925860) (lf 8855274919476792344620) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761367) (lf 11140382740) (lf 1761367) (lf 1761367)) (lf 2105597)) (node (node (lf 963857191877664914) (lf 954876381639639118) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12685058205) (lf 9395511308) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1062939679261081636) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 52228882882575) (lf 9150503874056812068880) (lf 52228882882575) (lf 52228882882575)) (node (lf 112163609419908) (lf 1157562554328760358) (lf 112163609419908) (lf 112163609419908)) (lf 62129722466349) (lf 3473761))) (node (node (node (lf 9740205152083657170950) (lf 756694358065217564) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062946280693858444) (lf 8043564129339985739806) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893197967) (lf 84671790792716) (lf 13893197967) (lf 13893197967)) (lf 69827377979451)) (node (node (lf 26939175837705) (lf 963865988708352046) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655861) (lf 9371783754641110941742) (lf 3825655861) (lf 3825655861)) (node (lf 14967038151) (lf 7231817313704694988822) (lf 14967038151) (lf 14967038151)) (lf 3383707)) (node (node (lf 7969822190145161576584) (lf 1117024659922944112) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 909815644944941070) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 15838576690) (lf 17114587355) (lf 17114587355)) (lf 3424565)) (node (node (lf 8191210140627843072142) (lf 9372062965723380514840) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 48933166964805) (lf 16375881844) (lf 48933166964805) (lf 48933166964805)) (lf 16175161551) (lf 3277173))) (node (node (node (lf 10403045515) (lf 756694358199435294) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 8043681222930297585694) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 1098955282677383180) (lf 7583965201) (lf 7583965201)) (lf 68727732084845)) (node (node (lf 7674638256168252833928) (lf 1144013272338382900) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416524441) (lf 9298077857433082495048) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 1062931982679687190) (lf 16711885015) (lf 16711885015)) (lf 3277077)) (node (node (lf 120407194820755) (lf 7526974222785304559632) (lf 120407194820755) (lf 120407194820755)) (node (lf 401441) (lf 88520752775190) (lf 401441) (lf 401441)) (node (lf 663585) (lf 137454792163436) (lf 663585) (lf 663585)) (lf 3342661)) (node (node (lf 160532187643941) (lf 6862945485923151052828) (lf 160532187643941) (lf 160532187643941)) (node (lf 1663051) (lf 6124949611188743929864) (lf 1663051) (lf 1663051)) (lf 1657395039200706608) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 837759150552727568) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 8043618171436002656284) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114897932) (lf 7231817306008113594376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104933028021)) (node (node (lf 7527046280383705464964) (lf 918826693899681832) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 168229171806259) (lf 7527082324569524437036) (lf 168229171806259) (lf 168229171806259)) (node (lf 1744981) (lf 10066509844) (lf 1744981) (lf 1744981)) (lf 1720445434923302974)) (node (node (lf 10256632915856673923078) (lf 963880282359513160) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8389107771) (lf 17248092168) (lf 8389107771) (lf 8389107771)) (node (lf 16846119115) (lf 8707755000186771390490) (lf 16846119115) (lf 16846119115)) (lf 3490077)) (node (node (lf 87971467575436) (lf 7895981161854204739600) (lf 87971467575436) (lf 87971467575436)) (node (lf 46734412161093) (lf 909817295487451172) (lf 46734412161093) (lf 46734412161093)) (lf 16644964520) (lf 3539285))) (node (node (node (lf 4764852231) (lf 837759151089598488) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723173) (lf 9298140883638609985564) (lf 59927477723173) (lf 59927477723173)) (node (lf 43435743043599) (lf 1062924286098292744) (lf 43435743043599) (lf 43435743043599)) (lf 2039929)) (node (node (lf 113810124972175) (lf 963864889196724268) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675520925860) (lf 8043681230626878980140) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384967) (lf 13556596756) (lf 14564384967) (lf 14564384967)) (lf 3195139)) (node (node (lf 1253401) (lf 1117005968225271886) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 882782501436162060) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 11140481062) (lf 6376087639) (lf 6376087639)) (lf 3457321)) (node (node (lf 86441664369572614550765582) (lf 6862891440528599253016) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 47834058006599) (lf 13153894433) (lf 47834058006599) (lf 47834058006599)) (lf 139104127639757) (lf 3178861))) (node (node (node (lf 92919001391241) (lf 819744752848519196) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 8043600158137004769310) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 9002749775282748817420) (lf 14966972559) (lf 14966972559)) (lf 140204713140459)) (node (node (lf 82209907356971112272592904) (lf 1144009973803499566) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825639465) (lf 8043618185729653817398) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 738672805616582678) (lf 5973401685) (lf 5973401685)) (lf 3244301)) (node (node (lf 50029859676187) (lf 1144050655733727352) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 84671052595220) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 111063828348996) (lf 14967038111) (lf 14967038111)) (lf 3375425)) (node (node (lf 270361) (lf 6641539521041959993372) (lf 270361) (lf 270361)) (node (lf 12101460473106039078920) (lf 141303082745906) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16174932143) (lf 3375481))) (node (node (node (lf 24740957921293) (lf 819744752982736926) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288670225) (lf 8043708244528061857822) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 9529622542) (lf 14027448465) (lf 14027448465)) (lf 114852675792889672658288700)) (node (node (lf 29139004497941) (lf 954863187500105782) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232307) (lf 9372062994310682837068) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368537) (lf 7231862351899992031258) (lf 14564368537) (lf 14564368537)) (lf 3211543)) (node (node (lf 8043618172539944263826) (lf 8043483056850111528976) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564857) (lf 1125988427595989014) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 1098987168514752562) (lf 2105567) (lf 2105567)) (lf 3457353)) (node (node (lf 810742502202319010) (lf 7527046286976412385308) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 181425459003467) (lf 78074452492296) (lf 181425459003467) (lf 181425459003467)) (lf 1974509) (lf 3539325)))) (node (node (node (node (lf 9463472261) (lf 954852740864573456) (lf 9463472261) (lf 9463472261)) (node (lf 11342766245) (lf 9371783744745506291740) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 7453223270889304653832) (lf 112713566560397) (lf 112713566560397)) (lf 138555110105268)) (node (node (lf 1171471) (lf 1080956280485314600) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 8043591158634331406380) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 882790193923571732) (lf 64327135043605) (lf 64327135043605)) (lf 2089183)) (node (node (lf 87421443301523) (lf 1135017068199903304) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094009373) (lf 1157554855733985288) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967331803290) (lf 11006263332) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3440927)) (node (node (lf 1302559) (lf 9371720687753653223440) (lf 1302559) (lf 1302559)) (node (lf 178126521434181) (lf 11140382753) (lf 178126521434181) (lf 178126521434181)) (lf 16846266603) (lf 3539287))) (node (node (node (lf 1122313) (lf 954852741401444376) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 6420241643651337650206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448523) (lf 9002920909869565952008) (lf 14027448523) (lf 14027448523)) (lf 13872528070710125068344)) (node (node (lf 783713206245908618) (lf 1144008874291871788) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 30239992635415) (lf 9371864818334892130348) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 107756703334420) (lf 119311441649815) (lf 119311441649815)) (lf 3318163)) (node (node (lf 48932092846101) (lf 1080980469741125716) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523341883) (lf 1062938032141598732) (lf 8523341883) (lf 8523341883)) (node (lf 6376054863) (lf 129753513033766) (lf 6376054863) (lf 6376054863)) (lf 3391789)) (node (node (lf 105014032031887) (lf 8043492068447412797464) (lf 105014032031887) (lf 105014032031887)) (node (lf 5839118407) (lf 13288874054) (lf 5839118407) (lf 5839118407)) (lf 132507057627309) (lf 3375473))) (node (node (node (lf 756688309946753156) (lf 927831143905607708) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702671) (lf 7822257243650597011486) (lf 11879702671) (lf 11879702671)) (node (lf 5436465225) (lf 9395650572) (lf 5436465225) (lf 5436465225)) (lf 139105067032763)) (node (node (lf 79724190736521) (lf 918833290969448500) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 8043708259921224646714) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 8707610882799672016918) (lf 5973385289) (lf 5973385289)) (lf 3408145)) (node (node (lf 1270064576834273307) (lf 5829873768000938803216) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325151) (lf 2105364) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 111063962566726) (lf 778333) (lf 778333)) (lf 3506497)) (node (node (lf 1319065) (lf 7600770212876601507868) (lf 1319065) (lf 1319065)) (node (lf 14564270279) (lf 909835987185123398) (lf 14564270279) (lf 14564270279)) (lf 17114456239) (lf 3473785))) (node (node (node (lf 1207006483456327693) (lf 927831144039825438) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879702697) (lf 9150566932148176764958) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 84671925010446) (lf 16174948553) (lf 16174948553)) (lf 139105067245757)) (node (node (lf 1243022086335823893) (lf 1144014371850010678) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 67623924949019) (lf 88520216551438) (lf 67623924949019) (lf 67623924949019)) (node (lf 9150562459341049888920) (lf 7231871359099246788634) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3424537)) (node (node (lf 1286173) (lf 6862900443329807499280) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 17248239642) (lf 1548473) (lf 1548473)) (node (lf 1777825) (lf 9224263857341322543172) (lf 1777825) (lf 1777825)) (lf 3260747)) (node (node (lf 1368103) (lf 9371720694350722990108) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 738665108095533064) (lf 981897982156300426) (lf 981897982156300426)) (lf 1974449) (lf 3441023)))) (node (node (node (node (lf 13221601413) (lf 1116982327450206224) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 8043699236229295472668) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323533) (lf 9127215112) (lf 130306155323533) (lf 130306155323533)) (lf 17114800343)) (node (node (lf 43432789794823) (lf 783720904101576748) (lf 43432789794823) (lf 43432789794823)) (node (lf 93091568025198314593337380) (lf 9371756731943835041836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449557) (lf 882795691481792532) (lf 16443449557) (lf 16443449557)) (lf 1056893)) (node (node (lf 118209782161559) (lf 1080976071694614604) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 725157614727577612) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 129753378816036) (lf 6241869853) (lf 6241869853)) (lf 3178789)) (node (node (lf 34636696870927) (lf 8043618164838932889616) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111478853765) (lf 1157532867514368038) (lf 117111478853765) (lf 117111478853765)) (lf 16846250187) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 1116982327987077144) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884133) (lf 7600833264370896437278) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893198023) (lf 9395404812) (lf 13893198023) (lf 13893198023)) (lf 2039993)) (node (node (lf 927837191354310794) (lf 900815593925050414) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12819292327) (lf 9372026947921477763116) (lf 12819292327) (lf 12819292327)) (node (lf 14967038103) (lf 1098987168514752532) (lf 14967038103) (lf 14967038103)) (lf 3449251)) (node (node (lf 119307280507017) (lf 1135024764781297750) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228243487) (lf 747686058359308302) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 891803990382493734) (lf 6375989279) (lf 6375989279)) (lf 3277107)) (node (node (lf 7010483411371519295630) (lf 9297933715856727310360) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13826064583) (lf 17248632906) (lf 13826064583) (lf 13826064583)) (lf 1080994218401956012) (lf 3482023))) (node (node (node (lf 900812294652559497) (lf 1080953531236483100) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 855780697969049742) (lf 9150422816960100646942) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965261) (lf 129751768203276) (lf 7583965261) (lf 7583965261)) (lf 9372081034554964132026)) (node (node (lf 114908697043081) (lf 981883685752750132) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639129) (lf 9150566947541339553850) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 111060741341206) (lf 5973286937) (lf 5973286937)) (lf 3522833)) (node (node (lf 120407194837147) (lf 6641530507245635469328) (lf 120407194837147) (lf 120407194837147)) (node (lf 516129) (lf 10066599958) (lf 516129) (lf 516129)) (node (lf 778273) (lf 129755928952906) (lf 778273) (lf 778273)) (lf 3195205)) (node (node (lf 1351717) (lf 8855148809891132719132) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 1126029660020228204) (lf 13490495625) (lf 13490495625)) (lf 139654084542638) (lf 3219847))) (node (node (node (lf 112711552835723) (lf 1080953531370700830) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686289) (lf 8855211866882985787432) (lf 11879686289) (lf 11879686289)) (node (lf 14698602709) (lf 107761669537806) (lf 14698602709) (lf 14698602709)) (lf 9445872513900345131196)) (node (node (lf 10182981059645553180693) (lf 954865386523361338) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 104466222637210) (lf 725156514947497992) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626341195803) (lf 108861986488346) (lf 67626341195803) (lf 67626341195803)) (lf 3244315)) (node (node (lf 33537051025421) (lf 7527028265980833103888) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515697) (lf 909815645750247450) (lf 1515697) (lf 1515697)) (lf 1925283) (lf 3457357)) (node (node (lf 10846928735012546469894) (lf 7600842270470639566876) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1679437) (lf 1098953083653881864) (lf 1679437) (lf 1679437)) (lf 68727597867093) (lf 734170311808974864))))) (node (node (node (node (node (lf 1138821) (lf 783715955024183312) (lf 1138821) (lf 1138821)) (node (lf 100067236438178) (lf 8043600157037493141532) (lf 100067236438178) (lf 100067236438178)) (node (lf 59928551661581) (lf 7305586267904576503816) (lf 59928551661581) (lf 59928551661581)) (lf 1675405039931916340)) (node (node (lf 112711552835717) (lf 819747502097350696) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439284441139) (lf 6715425585324827770924) (lf 32439284441139) (lf 32439284441139)) (node (lf 14363033746) (lf 137448483930126) (lf 14363033746) (lf 14363033746)) (lf 1720445434923532350)) (node (node (lf 47832447000599) (lf 1135009371618508858) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 747686057956655112) (lf 1548349) (lf 1548349)) (node (lf 14967070923) (lf 882790193923768346) (lf 14967070923) (lf 14967070923)) (lf 3391773)) (node (node (lf 85837127663781805736280076) (lf 7379472327789397770256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 11007172644) (lf 2105505) (lf 2105505)) (lf 16174882985) (lf 3457359))) (node (node (node (lf 4764803079) (lf 783715955561054232) (lf 4764803079) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 8043744272225569259548) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1062962225558880396) (lf 134149546344456) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17047683254)) (node (node (lf 9961593105864873598982) (lf 918828892922937388) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134153036562613) (lf 9297996777246626889772) (lf 134153036562613) (lf 134153036562613)) (node (lf 1540282755513507910) (lf 409620) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 2105593)) (node (node (lf 963870386017198226) (lf 963883580894396494) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091061) (lf 10805673996) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 9002902910864219226148) (lf 6241755165) (lf 6241755165)) (lf 3326245)) (node (node (lf 86441664234464075638292494) (lf 9371864802941729341456) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 116561655931012) (lf 409633) (lf 116561655931012) (lf 116561655931012)) (lf 68726792233005) (lf 3490145))) (node (node (node (lf 84122371432581) (lf 774708756574732316) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877965025420) (lf 6862999530218191224862) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972615) (lf 90169349013516) (lf 14966972615) (lf 14966972615)) (lf 68727731871803)) (node (node (lf 44531361882121) (lf 981880387217866798) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655849) (lf 7600959373956556062766) (lf 3825655849) (lf 3825655849)) (node (lf 14967038103) (lf 7305604289999667413014) (lf 14967038103) (lf 14967038103)) (lf 3178761)) (node (node (lf 972878685320454280) (lf 1135039058432458864) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325087) (lf 1062938032275816462) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 16375513138) (lf 14967070879) (lf 14967070879)) (lf 3359031)) (node (node (lf 1318945) (lf 6198817663272125448220) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 17248977012) (lf 40136939708425) (lf 40136939708425)) (lf 16175161519) (lf 3309941))) (node (node (node (lf 13624270987) (lf 774708756708950046) (lf 13624270987) (lf 13624270987)) (node (lf 3288703017) (lf 7600977379558972555294) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 8707754992490189996044) (lf 14027448525) (lf 14027448525)) (lf 68727732019293)) (node (node (lf 10403111059) (lf 837769597188259894) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 9298113888429124780108) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 1098960780235522070) (lf 14564384921) (lf 14564384921)) (lf 3293461)) (node (node (lf 120409073901723) (lf 7600761199080276983824) (lf 120409073901723) (lf 120409073901723)) (node (lf 1056817) (lf 1062938032812687382) (lf 1056817) (lf 1056817)) (node (lf 106390194915959185433296928) (lf 891820483057057842) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3211591)) (node (node (lf 160532187676709) (lf 8043537106642709839900) (lf 160532187676709) (lf 160532187676709)) (node (lf 50033081294923) (lf 76974940848136) (lf 50033081294923) (lf 50033081294923)) (lf 13577380161132188794928) (lf 3441021)))) (node (node (node (node (lf 1335435) (lf 900809545336029200) (lf 1335435) (lf 1335435)) (node (lf 10920724719606218145800) (lf 8855274910680699322396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 130306155323595) (lf 90169080578056) (lf 130306155323595) (lf 130306155323595)) (lf 136905641074869)) (node (node (lf 7527046286980976582794) (lf 927833893154439208) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 7600869300864496861228) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 82466727706644) (lf 48933972254741) (lf 48933972254741)) (lf 2089211)) (node (node (lf 10256777031044749778950) (lf 981894680869027912) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094074925) (lf 88519813251080) (lf 4094074925) (lf 4094074925)) (node (lf 14698504347) (lf 9002920919765170602010) (lf 14698504347) (lf 14698504347)) (lf 3522845)) (node (node (lf 103364831715482) (lf 8043555114444149587984) (lf 103364831715482) (lf 103364831715482)) (node (lf 1459212463857270853) (lf 1157554857613033508) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16107765928) (lf 3359063))) (node (node (node (lf 2617434119) (lf 900809545872900120) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 9371927859933582409756) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104534031) (lf 1098953083654127624) (lf 52232104534031) (lf 52232104534031)) (lf 1693423836756607064)) (node (node (lf 113811198713999) (lf 1080958479508570156) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499191) (lf 8855337969871575646252) (lf 1499191) (lf 1499191)) (node (lf 1777879) (lf 15838576660) (lf 1777879) (lf 1777879)) (lf 3227907)) (node (node (lf 13745439023113) (lf 1135020366734786638) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341815) (lf 1157532865769537548) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 107763280150566) (lf 6376087631) (lf 6376087631)) (lf 3506473)) (node (node (lf 87421577519247) (lf 7526974227183351070744) (lf 87421577519247) (lf 87421577519247)) (node (lf 5302198343) (lf 13154656324) (lf 5302198343) (lf 5302198343)) (lf 130307900154029) (lf 3244397))) (node (node (node (lf 110511187435657) (lf 837759151358033948) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142112670088899641358) (lf 7379535385880762466334) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8191291231262545068174) (lf 91268860657676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204713140443)) (node (node (lf 82209907429036952849072140) (lf 819754099167117364) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 8043681238323460374586) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 91269531746326) (lf 5973401673) (lf 5973401673)) (lf 3326221)) (node (node (lf 50031738724379) (lf 5756068777307456864272) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 91270269943828) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 129755526299716) (lf 17114587343) (lf 17114587343)) (lf 3408193)) (node (node (lf 270353) (lf 6862900449926877265948) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 1157533969039278148) (lf 13490512069) (lf 13490512069)) (lf 17114685647) (lf 3408249))) (node (node (node (lf 42333143965709) (lf 837759151492251678) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703081) (lf 8043735266125826129950) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 5682272792713718054926) (lf 14027432137) (lf 14027432137)) (lf 114852675792889672121417788)) (node (node (lf 46731190542357) (lf 963870386754863158) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232283) (lf 9372081008709192351820) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885001) (lf 7453223280784909303834) (lf 16711885001) (lf 16711885001)) (lf 3227927)) (node (node (lf 8043618172539944263818) (lf 9150287701274697891856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564849) (lf 747686059164614682) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 1062960569982206002) (lf 1826977) (lf 1826977)) (lf 3539273)) (node (node (lf 774711505958748292) (lf 7600833263271384809500) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 181425459019851) (lf 7305550239107557474312) (lf 181425459019851) (lf 181425459019851)) (lf 16175177937) (lf 3359103)))) (node (node (node (node (lf 11074084997) (lf 963859940119330832) (lf 11074084997) (lf 11074084997)) (node (lf 11879653543) (lf 8043681221830785957916) (lf 11879653543) (lf 11879653543)) (node (lf 130305886871693) (lf 9002749773083725561864) (lf 130305886871693) (lf 130305886871693)) (lf 136355885252788)) (node (node (lf 25840603766799) (lf 1116985077504344104) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 8855247897879028072492) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544200349672429617172) (lf 891797393312530452) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2089151)) (node (node (lf 100615582834835) (lf 1144024267454660680) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107757) (lf 1098966828892192776) (lf 8389107757) (lf 8389107757)) (node (lf 6241869909) (lf 107763145932836) (lf 6241869909) (lf 6241869909)) (lf 3473695)) (node (node (lf 17044242358287) (lf 7379481334988652527632) (lf 17044242358287) (lf 17044242358287)) (node (lf 178126521466949) (lf 11141390374) (lf 178126521466949) (lf 178126521466949)) (lf 15906726091) (lf 3359067))) (node (node (node (lf 13745036271623) (lf 963859940656201752) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318390243469) (lf 6641602572536254922782) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 78074720927756) (lf 114912858300559) (lf 114912858300559)) (lf 2040053)) (node (node (lf 927828394321764490) (lf 810743601377476654) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11437260579666835947542) (lf 8043708252224643252268) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14564384919) (lf 108856349179924) (lf 14564384919) (lf 14564384919)) (lf 3326211)) (node (node (lf 84628054252200188107210772) (lf 1117009266760155220) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309039) (lf 1157554856002420748) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 134151559610406) (lf 8523604055) (lf 8523604055)) (lf 3457325)) (node (node (lf 122606218076303) (lf 6641602569237720039448) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834057990151) (lf 17248600134) (lf 47834057990151) (lf 47834057990151)) (lf 139104127393965) (lf 3408241))) (node (node (node (lf 900803498022609028) (lf 954852741669879836) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 105015105872015) (lf 7896044219945569435678) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965263) (lf 107761535320076) (lf 7583965263) (lf 7583965263)) (lf 140204578791643)) (node (node (lf 114908697059469) (lf 927840490224205876) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639513) (lf 8043735281518988918842) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 10066739222) (lf 8120901717) (lf 8120901717)) (lf 3440913)) (node (node (lf 1270064576834289691) (lf 6198808649475800924176) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9371806279240076607646) (lf 108862456250388) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 778329) (lf 129755660517446) (lf 778329) (lf 778329)) (lf 3522881)) (node (node (lf 1319057) (lf 7822131141761518780444) (lf 1319057) (lf 1319057)) (node (lf 13490512009) (lf 1157562556476244038) (lf 13490512009) (lf 13490512009)) (lf 139654084772046) (lf 3506553))) (node (node (node (lf 1207006484530069517) (lf 954852741804097566) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879702673) (lf 9298140884738121613342) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 90169483231246) (lf 14027399313) (lf 14027399313)) (lf 139105067180221)) (node (node (lf 1243039678521868309) (lf 900822190994817082) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 94905178124558541550665754) (lf 1319041) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 8707610884998695272474) (lf 1794139) (lf 1794139)) (lf 3473689)) (node (node (lf 15944730714125) (lf 7379409277394614468624) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 882790198017556506) (lf 1548465) (lf 1548465)) (lf 2105553) (lf 3293515)) (node (node (lf 30239724216359) (lf 6715398554930970476572) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576194228362) (lf 747672307484491784) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16174948529) (lf 3473791)))) (node (node (node (node (lf 13221798021) (lf 734172511369134104) (lf 13221798021) (lf 13221798021)) (node (lf 12416524453) (lf 9298077833243826683932) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 107761266884616) (lf 130305886822541) (lf 130305886822541)) (lf 17114800311)) (node (node (lf 43433863667727) (lf 810742501865848876) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593222676) (lf 7379535393577343860780) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443416773) (lf 891802890870751252) (lf 16443416773) (lf 16443416773)) (lf 1056889)) (node (node (lf 100615985488019) (lf 1117004868713644108) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107357) (lf 76974471151628) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 134151425392676) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 52228882915343) (lf 7600959357463881646096) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747289221) (lf 891803996489564198) (lf 117111747289221) (lf 117111747289221)) (lf 1941613) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 1134996726496591896) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 8043555122140730982430) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 882782497342128140) (lf 113813078204559) (lf 113813078204559)) (lf 16712114393)) (node (node (lf 1187857) (lf 918829992434565166) (lf 1187857) (lf 1187857)) (node (lf 12282290327) (lf 9372080991117006307372) (lf 12282290327) (lf 12282290327)) (node (lf 1761479) (lf 1126008766681628692) (lf 1761479) (lf 1761479)) (lf 3482023)) (node (node (lf 828750302635278472) (lf 1144031964036055126) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8523341871) (lf 9529729038) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 13153894450) (lf 8523603999) (lf 8523603999)) (lf 3309875)) (node (node (lf 8191075032088930599054) (lf 7896026202248525037592) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14362935495) (lf 15839010924) (lf 14362935495) (lf 14362935495)) (lf 1135037413930401964) (lf 3506545))) (node (node (node (lf 9597722763) (lf 1116982328255512604) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 9297996769550045495326) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 134149814779916) (lf 5436448785) (lf 5436448785)) (lf 1135045110511911098)) (node (node (lf 7674566190327676371080) (lf 1080962877555081268) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416622761) (lf 9298140900131284402234) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 129752439291926) (lf 8120901657) (lf 8120901657)) (lf 3178773)) (node (node (lf 102814874558611) (lf 6715317483540607893520) (lf 102814874558611) (lf 102814874558611)) (node (lf 1056831) (lf 10805755926) (lf 1056831) (lf 1056831)) (node (lf 761945) (lf 134153975529546) (lf 761945) (lf 761945)) (lf 3227973)) (node (node (lf 29140078370853) (lf 9150296715071022415900) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399305) (lf 1157562559026380908) (lf 14027399305) (lf 14027399305)) (lf 139653681889454) (lf 3277179))) (node (node (node (lf 112709673787525) (lf 1144003926154002462) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686381) (lf 8043618178033072422952) (lf 16174686381) (lf 16174686381)) (node (lf 14430150803) (lf 108861181181966) (lf 14430150803) (lf 14430150803)) (lf 1153060609606975676)) (node (node (lf 1237015) (lf 963872585778118714) (lf 1237015) (lf 1237015)) (node (lf 137451705696443) (lf 630578723279699976) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072629275) (lf 111061009776666) (lf 67626072629275) (lf 67626072629275)) (lf 3277083)) (node (node (lf 51129237069837) (lf 6420241635954756255760) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 1157536165243994138) (lf 1515681) (lf 1515681)) (lf 1917090) (lf 3490125)) (node (node (lf 100617059377319) (lf 8043564128240474112028) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710789) (lf 6051207670890045292552) (lf 59928551710789) (lf 59928551710789)) (lf 68727597867061) (lf 734172510832263184))))) (node (node (node (node (node (lf 1204357) (lf 810737552788455440) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 7600896313666168111132) (lf 1384489) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 6125012661583527231496) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1675407238955171892)) (node (node (lf 6346382602072256233604) (lf 837761900606865448) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 168228903354419) (lf 6862999537914772619308) (lf 168228903354419) (lf 168228903354419)) (node (lf 14631469202) (lf 738672804676943892) (lf 14631469202) (lf 14631469202)) (lf 14093889002893577273406)) (node (node (lf 30238650327047) (lf 1144016570873266234) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094124085) (lf 9127075848) (lf 4094124085) (lf 4094124085)) (node (lf 16846151899) (lf 891797393312727066) (lf 16846151899) (lf 16846151899)) (lf 3440925)) (node (node (lf 85837127663781805736230924) (lf 7527046280379342618640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9445588753034933305504) (lf 17248321572) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16711753897) (lf 3391829))) (node (node (node (lf 1543626759) (lf 810737553325326360) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 8855419025868775440412) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 137448081276936) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16644751542)) (node (node (lf 96216999387275) (lf 927836092177694764) (lf 96216999387275) (lf 96216999387275)) (node (lf 134152768102564) (lf 9371783753541599313964) (lf 134152768102564) (lf 134152768102564)) (node (lf 1540282755513507862) (lf 13153894420) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 2105585)) (node (node (lf 963870386419859607) (lf 981897979403911246) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12684992669) (lf 17248124940) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 9002920925262728740900) (lf 8389369885) (lf 8389369885)) (lf 3309863)) (node (node (lf 86441664369572614550798358) (lf 5829873772398985314328) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 116561924366468) (lf 1318962) (lf 116561924366468) (lf 116561924366468)) (lf 1639378441600868428) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 783715955829489692) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763625100) (lf 8043591150937750011934) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122609439662223) (lf 7305649320498383061004) (lf 122609439662223) (lf 122609439662223)) (lf 69827243499579)) (node (node (lf 44533509398537) (lf 1080959579020197934) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655833) (lf 8043618184630142189620) (lf 3825655833) (lf 3825655833)) (node (lf 14430036119) (lf 7453178242589612261398) (lf 14430036119) (lf 14430036119)) (lf 3211529)) (node (node (lf 1269787) (lf 1144046257687216240) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 1125988427059118094) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 16778215474) (lf 14967038159) (lf 14967038159)) (lf 3391803)) (node (node (lf 270367) (lf 6346391615862070296604) (lf 270367) (lf 270367)) (node (lf 99135164195684672269221896) (lf 16778535034) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 17114734799) (lf 3342709))) (node (node (node (lf 13624369291) (lf 783715955963707422) (lf 13624369291) (lf 13624369291)) (node (lf 3288702993) (lf 8043699237328807100446) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 9003074034455920082956) (lf 14027448521) (lf 14027448521)) (lf 68727732019261)) (node (node (lf 1237139) (lf 900819991971561526) (lf 1237139) (lf 1237139)) (node (lf 9150418326558640242840) (lf 9371927886321861476428) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368585) (lf 8707754997987748134934) (lf 14564368585) (lf 14564368585)) (lf 3326229)) (node (node (lf 6862900449933387776138) (lf 7822122127965194256400) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96718788214909369626001440) (lf 1157554856673509398) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 1062957271447273522) (lf 1827033) (lf 1827033)) (lf 3342663)) (node (node (lf 99517413531813) (lf 6641602571436743295004) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486237360290627659) (lf 630578717978099720) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1657395039200477232) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 918823943845543952) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218129416) (lf 9150422815860589019164) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114912724082829) (lf 738665109035188232) (lf 114912724082829) (lf 114912724082829)) (lf 139104664330421)) (node (node (lf 7527046286980775231620) (lf 963862690173468712) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33538661834773) (lf 7822230229749414133804) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995510293) (lf 909809593067159572) (lf 51132995510293) (lf 51132995510293)) (lf 17114816735)) (node (node (lf 10256777044238889312262) (lf 1080973872671359048) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094074909) (lf 891801246032773128) (lf 4094074909) (lf 4094074909)) (node (lf 16846119067) (lf 91270471270436) (lf 16846119067) (lf 16846119067)) (lf 3359007)) (node (node (lf 846764701413228684) (lf 8855211853688846254096) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1459212463857270853) (lf 1125990077601628196) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16644636840) (lf 3424599))) (node (node (node (lf 4764917767) (lf 918823944382414872) (lf 4764917767) (lf 4764917767)) (node (lf 59927477723149) (lf 6862945487022662680606) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322848423588720623630) (lf 8707754990291166740488) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 13872528070710125068344)) (node (node (lf 96217938911371) (lf 1116987276527599660) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772796967) (lf 7600977387255553949740) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384919) (lf 16375513108) (lf 14564384919) (lf 14564384919)) (lf 3260675)) (node (node (lf 31337759301653) (lf 1144027565989544014) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228341807) (lf 891801246301208588) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 108862791794726) (lf 8523604059) (lf 8523604059)) (lf 3522857)) (node (node (lf 105014032031895) (lf 8043483061248158040088) (lf 105014032031895) (lf 105014032031895)) (node (lf 5839069255) (lf 17248583748) (lf 5839069255) (lf 5839069255)) (lf 139104396091597) (lf 3342701))) (node (node (node (lf 110512261177481) (lf 900809546141335580) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524477583) (lf 7527109338470707314718) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 7231871351402665394188) (lf 1712209) (lf 1712209)) (lf 140204713140411)) (node (node (lf 82209907429036952849072136) (lf 837768497676632116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 8043699252721969889338) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 747680004871340054) (lf 8120901719) (lf 8120901719)) (lf 3211535)) (node (node (lf 50031738740763) (lf 6346364587667236257808) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 270356) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 134153572876356) (lf 14966972575) (lf 14966972575)) (lf 3440961)) (node (node (lf 1319071) (lf 7379409283991684235292) (lf 1319071) (lf 1319071)) (node (lf 14027399367) (lf 909834887673495620) (lf 14027399367) (lf 14027399367)) (lf 17114685615) (lf 3424633))) (node (node (node (lf 42334217707533) (lf 900809546275553310) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703057) (lf 8043744273325080887326) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 6124994650483552600078) (lf 16174948557) (lf 16174948557)) (lf 114852675792886373586534460)) (node (node (lf 46732801155093) (lf 981884785264377910) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624193450035) (lf 9372081028500401651824) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564270233) (lf 91269800181786) (lf 14564270233) (lf 14564270233)) (lf 3277079)) (node (node (lf 8043618171440365453450) (lf 9371648630159615164432) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564833) (lf 10805788698) (lf 1564833) (lf 1564833)) (node (lf 1777873) (lf 1099008059235991602) (lf 1777873) (lf 1777873)) (lf 3162443)) (node (node (lf 810740302977712260) (lf 7822194192156302082076) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 120410416455883) (lf 9002650693891923230728) (lf 120410416455883) (lf 120410416455883)) (lf 16175177905) (lf 3383707)))) (node (node (node (node (lf 13221568645) (lf 981874338628845584) (lf 13221568645) (lf 13221568645)) (node (lf 12416524455) (lf 7600977378459460927516) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323589) (lf 91268592222216) (lf 130306155323589) (lf 130306155323589)) (lf 138554908508340)) (node (node (lf 43432789811215) (lf 1134999476013858856) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412501) (lf 9150395803058917769260) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 747687700647411732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105473)) (node (node (lf 100615985504407) (lf 954875282128011340) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107741) (lf 1125988426656464904) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 108862657576996) (lf 6241869901) (lf 6241869901)) (lf 3490079)) (node (node (lf 34636696870935) (lf 7527055287578597376016) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747322053) (lf 11141128230) (lf 117111747322053) (lf 117111747322053)) (lf 2056427) (lf 3391835))) (node (node (node (lf 22541666230281) (lf 981874339165716504) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577765) (lf 6862963501421172195358) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 738667307118788620) (lf 14027448519) (lf 14027448519)) (lf 16712114393)) (node (node (lf 927837190414786698) (lf 819750800632234030) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639143) (lf 8855419034664868462636) (lf 12416639143) (lf 12416639143)) (node (lf 14967038151) (lf 129749620244500) (lf 14967038151) (lf 14967038151)) (lf 3350935)) (node (node (lf 84628054252200188107210760) (lf 1135023665269669972) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309023) (lf 1157562552583929868) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 137450094542886) (lf 6376054815) (lf 6376054815)) (lf 3457327)) (node (node (lf 105014031999119) (lf 7527046284777389129752) (lf 105014031999119) (lf 105014031999119)) (node (lf 12027664488512367419398) (lf 13556596769) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 1135039063399416012) (lf 3441009))) (node (node (node (lf 900812294115631236) (lf 963859940924637212) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11745419407) (lf 8043618172535514284062) (lf 11745419407) (lf 11745419407)) (node (lf 5436465169) (lf 108861046964236) (lf 5436465169) (lf 5436465169)) (lf 1144052860663447770)) (node (node (lf 114908697059465) (lf 954862087988478004) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639157) (lf 8043744288718243676218) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 107762206408726) (lf 5973385241) (lf 5973385241)) (lf 3457297)) (node (node (lf 87421711769747) (lf 6346382602065745772560) (lf 87421711769747) (lf 87421711769747)) (node (lf 516153) (lf 111061479538708) (lf 516153) (lf 516153)) (node (lf 778321) (lf 134153707094086) (lf 778321) (lf 778321)) (lf 3547567)) (node (node (lf 1351843) (lf 7895918118056491204636) (lf 1351843) (lf 1351843)) (node (lf 14027399365) (lf 1098989370558283850) (lf 14027399365) (lf 14027399365)) (lf 139654084772014) (lf 3539321))) (node (node (node (lf 9887797121271134814221) (lf 963859941058854942) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 16174686383) (lf 9371927861033094037534) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 91268994875406) (lf 16174948497) (lf 16174948497)) (lf 139104664527037)) (node (node (lf 1243039680132481045) (lf 918836589504331834) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 138001394393243) (lf 141303082745889) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398212635) (lf 10335174682) (lf 51133398212635) (lf 51133398212635)) (lf 3490073)) (node (node (lf 33537051025429) (lf 7526983229984559317008) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548449) (lf 891801247240732698) (lf 1548449) (lf 1548449)) (lf 1712289) (lf 3342667)) (node (node (lf 3691323431) (lf 6862972507520915324956) (lf 3691323431) (lf 3691323431)) (node (lf 1053962173263995018) (lf 9126969352) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 16175177937) (lf 3506559)))) (node (node (node (node (lf 1006706695) (lf 734173610880778264) (lf 1006706695) (lf 1006706695)) (node (lf 11342749833) (lf 9371864809538799108124) (lf 11342749833) (lf 11342749833)) (node (lf 1062963875027697860) (lf 108860778528776) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16711868599)) (node (node (lf 9961448981879765196806) (lf 819749701120606252) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702591025317) (lf 7527109346167288709164) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 909817289648668692) (lf 134704738771141) (lf 134704738771141)) (lf 1056881)) (node (node (lf 118209782210711) (lf 1135019267223158860) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091067) (lf 725164211797442572) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 137449960325156) (lf 8389369941) (lf 8389369941)) (lf 3227941)) (node (node (lf 52231030431771) (lf 7600977371862391160848) (lf 52231030431771) (lf 52231030431771)) (node (lf 116561924391109) (lf 909818394999078950) (lf 116561924391109) (lf 116561924391109)) (lf 68727060930637) (lf 3408225))) (node (node (node (lf 9740061028098951421958) (lf 1144003925751349272) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 846773498580074636) (lf 6862972508620426952734) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 1098955282677137420) (lf 14966972619) (lf 14966972619)) (lf 2056315)) (node (node (lf 9346855575561) (lf 927837191689322542) (lf 9346855575561) (lf 9346855575561)) (node (lf 855785096552431766) (lf 8043618181331607306286) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14430036119) (lf 1099008059235991572) (lf 14430036119) (lf 14430036119)) (lf 3514795)) (node (node (lf 972865490711134344) (lf 1080983768276009050) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8523341855) (lf 10805690382) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 13288128562) (lf 14967070935) (lf 14967070935)) (lf 3326259)) (node (node (lf 8191210140627843104918) (lf 8043618169236979400728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14362984647) (lf 17248911468) (lf 14362984647) (lf 14362984647)) (lf 1135039063399170220) (lf 3539313))) (node (node (node (lf 10403029131) (lf 1134996726765027356) (lf 10403029131) (lf 10403029131)) (node (lf 3288719401) (lf 9371783745845017919518) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 137448349712396) (lf 7583965257) (lf 7583965257)) (lf 1144052309766652090)) (node (node (lf 7674638256168252850316) (lf 1116991674574110772) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 9371927876426256826426) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 137449020801046) (lf 14564384981) (lf 14564384981)) (lf 3195157)) (node (node (lf 102814874558603) (lf 6862891436130552741904) (lf 102814874558603) (lf 102814874558603)) (node (lf 466993) (lf 10067386390) (lf 466993) (lf 466993)) (node (lf 761937) (lf 137452510462026) (lf 761937) (lf 761937)) (lf 3260741)) (node (node (lf 1315079681447624741) (lf 9297870667660967264284) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14564270217) (lf 630578715964833800) (lf 14564270217) (lf 14564270217)) (lf 1974385) (lf 3342715))) (node (node (node (lf 95118293082253) (lf 774711505823563816) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879653521) (lf 6641611587432091074604) (lf 11879653521) (lf 11879653521)) (node (lf 14698586259) (lf 111060204470286) (lf 14698586259) (lf 14698586259)) (lf 1153060609606910140)) (node (node (lf 17044108140551) (lf 981886984287633466) (lf 17044108140551) (lf 17044108140551)) (node (lf 1126004373065261210) (lf 725157614459142152) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12765570287955624935450) (lf 129752707727386) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3293467)) (node (node (lf 85835946946058649289785356) (lf 6641602564839673528336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105529) (lf 1157554856941944858) (lf 2105529) (lf 2105529)) (lf 581671) (lf 3539277)) (node (node (lf 819750800968704162) (lf 6862999529118679597084) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 42336231399437) (lf 6124994647185017716744) (lf 42336231399437) (lf 42336231399437)) (lf 66528305913909) (lf 734173610343907344))))) (node (node (node (node (node (lf 1335429) (lf 819744752043212816) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 7896044218846057807900) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 84671522357256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104933028053)) (node (node (lf 7526974222789667537028) (lf 900812295390167080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 168229171789875) (lf 7379508371979579588652) (lf 168229171789875) (lf 168229171789875)) (node (lf 14631485586) (lf 747680004065902612) (lf 14631485586) (lf 14631485586)) (lf 14093889002893577273406)) (node (node (lf 47832447049751) (lf 954873083104755784) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 10805641224) (lf 4094124061) (lf 4094124061)) (node (lf 14967070875) (lf 7305793443383040573466) (lf 14967070875) (lf 14967070875)) (lf 3473693)) (node (node (lf 103914386186381) (lf 7600833256674315042832) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 1157533966891794468) (lf 1613893) (lf 1613893)) (lf 16644964552) (lf 3424597))) (node (node (node (lf 2617368583) (lf 819744752580083736) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 9150566931048665137180) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 882780298319118344) (lf 1695823) (lf 1695823)) (lf 17047404726)) (node (node (lf 96217938927759) (lf 954857689941966892) (lf 96217938927759) (lf 96217938927759)) (node (lf 134153036538020) (lf 7527172396562072010796) (lf 134153036538020) (lf 134153036538020)) (node (lf 12617996333166656798742) (lf 13288128532) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3162371)) (node (node (lf 963870386419851410) (lf 1080977171206242382) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091053) (lf 882794047046451212) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 9003074047650059616292) (lf 1826911) (lf 1826911)) (lf 3424553)) (node (node (lf 86441664369572614550798350) (lf 6346382606463792283672) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 2105394) (lf 1630279) (lf 1630279)) (lf 1639378441399271468) (lf 3539297))) (node (node (node (lf 92919001325701) (lf 810737553593761820) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709976289488437388) (lf 6863008537417445982238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893165199) (lf 8707601870102859120652) (lf 13893165199) (lf 13893165199)) (lf 1702428837122097210)) (node (node (lf 82208726765350394861289480) (lf 1135002774548742190) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639543) (lf 9371864822732938641460) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 90170020102166) (lf 1777753) (lf 1777753)) (lf 3178765)) (node (node (lf 32437673631771) (lf 1135043456478969976) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 88520752545812) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 108864805060676) (lf 17114587351) (lf 17114587351)) (lf 3350935)) (node (node (lf 270365) (lf 6420178592157042720796) (lf 270365) (lf 270365)) (node (lf 12101460473106039095304) (lf 17249026170) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 17114734767) (lf 3252619))) (node (node (node (lf 1155085) (lf 810737553727979550) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 9371864810638310735902) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 738668406630416398) (lf 16174948559) (lf 16174948559)) (lf 68727329366077)) (node (node (lf 1269907) (lf 927841589735833654) (lf 1269907) (lf 1269907)) (node (lf 1531963) (lf 9372026965513663807564) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 90170288537626) (lf 16711885013) (lf 16711885013)) (lf 3162391)) (node (node (lf 8043492070650799079562) (lf 7895909104260166680592) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564861) (lf 1098966829831716886) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 1062958370958917682) (lf 1827025) (lf 1827025)) (lf 3424585)) (node (node (lf 99517145063557) (lf 7379472334386467536924) (lf 99517145063557) (lf 99517145063557)) (node (lf 181424653697099) (lf 8707493781512778776584) (lf 181424653697099) (lf 181424653697099)) (lf 13577380161132188794928) (lf 3506557)))) (node (node (node (node (lf 89070240874628) (lf 927831143100301328) (lf 89070240874628) (lf 89070240874628)) (node (lf 92919941079177) (lf 9297996768450533867548) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871749) (lf 7305649318299359805448) (lf 130305886871749) (lf 130305886871749)) (lf 138555110105300)) (node (node (lf 7527046286980976582788) (lf 981877088682983464) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64325524299827) (lf 7896017206044386557996) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045589) (lf 10334978068) (lf 64327672045589) (lf 64327672045589)) (lf 17114816703)) (node (node (lf 10256777044239291965446) (lf 1117002669690388552) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107765) (lf 909815644542287880) (lf 8389107765) (lf 8389107765)) (node (lf 138003407790235) (lf 747687701452734500) (lf 138003407790235) (lf 138003407790235)) (lf 3408159)) (node (node (lf 103364831715468) (lf 9150359758868735950864) (lf 103364831715468) (lf 103364831715468)) (node (lf 178125984563269) (lf 1157562554194542628) (lf 178125984563269) (lf 178125984563269)) (lf 1941739) (lf 3473751))) (node (node (node (lf 4765048839) (lf 927831143637172248) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865974057410572) (lf 8043537107742221467678) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12322848423588720590862) (lf 9002902895471056437256) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1693423836756377656)) (node (node (lf 113811198828687) (lf 1135001675037114412) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638307680295) (lf 8043699245025388494892) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384967) (lf 16778215444) (lf 14564384967) (lf 14564384967)) (lf 3293443)) (node (node (lf 48929945346069) (lf 963886879429279828) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228341791) (lf 909815644810723340) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 111061815083046) (lf 6376087583) (lf 6376087583)) (lf 3375405)) (node (node (lf 122606218076311) (lf 6862900447727854010392) (lf 122606218076311) (lf 122606218076311)) (node (lf 4899528711) (lf 13288128545) (lf 4899528711) (lf 4899528711)) (lf 139104396091565) (lf 3285391))) (node (node (node (lf 110512261243017) (lf 918823944650850332) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702695) (lf 7600896314765679738910) (lf 11879702695) (lf 11879702695)) (node (lf 5436465229) (lf 8707610877302113878028) (lf 5436465229) (lf 5436465229)) (lf 139105067163867)) (node (node (lf 82209907429036952849055752) (lf 900818892459933748) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 9371864826031473524794) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 7453232285785140805654) (lf 5973401625) (lf 5973401625)) (lf 3244303)) (node (node (lf 1270064574955225115) (lf 7526956208386795044880) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 17114325167) (lf 1318932) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 137452107808836) (lf 17114587295) (lf 17114587295)) (lf 3473729)) (node (node (lf 1319069) (lf 7526983236581629083676) (lf 1319069) (lf 1319069)) (node (lf 114912455614601) (lf 1126007669787672644) (lf 114912455614601) (lf 114912455614601)) (lf 15772278959) (lf 3449251))) (node (node (node (lf 42334217805837) (lf 918823944785068062) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 8855419026968287068190) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 82472901722126) (lf 14027432081) (lf 14027432081)) (lf 139105067245805)) (node (node (lf 46732801187861) (lf 1116992774085738550) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624193450011) (lf 88520082333708) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711884953) (lf 747682203894595610) (lf 16711884953) (lf 16711884953)) (lf 3408153)) (node (node (lf 8043618172539877081226) (lf 6346391609265000529936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2105535) (lf 10335821850) (lf 2105535) (lf 2105535)) (node (lf 2105561) (lf 1126029657402867762) (lf 2105561) (lf 2105561)) (lf 3244363)) (node (node (lf 810742502000967812) (lf 8043555121041219354652) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129207314784459) (lf 675614712372822024) (lf 129207314784459) (lf 129207314784459)) (lf 1974481) (lf 3408255)))) (node (node (node (node (lf 11074117765) (lf 1080953530431176720) (lf 11074117765) (lf 11074117765)) (node (lf 11342766217) (lf 7822338307344378200092) (lf 11342766217) (lf 11342766217)) (node (lf 114912724033677) (lf 8707610875103090622472) (lf 114912724033677) (lf 114912724033677)) (lf 1135043461982617780)) (node (node (lf 43433863553039) (lf 1144006675268616232) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987297813) (lf 9297969755648862617644) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368581) (lf 11006148628) (lf 14564368581) (lf 14564368581)) (lf 1056895)) (node (node (lf 118208171548823) (lf 981896879892283468) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107381) (lf 1157562552315494408) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 111061680865316) (lf 8389369947) (lf 8389369947)) (lf 3522847)) (node (node (lf 52228882915351) (lf 7527091316375616405520) (lf 52228882915351) (lf 52228882915351)) (node (lf 112713432342661) (lf 17248337958) (lf 112713432342661) (lf 112713432342661)) (lf 1925323) (lf 3490139))) (node (node (node (lf 40133852274697) (lf 1080953530968047640) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460010125) (lf 7527046288075924013086) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448463) (lf 747674506507747340) (lf 14027448463) (lf 14027448463)) (lf 2040025)) (node (node (lf 927837191354318991) (lf 837765199141748782) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639127) (lf 9298140892434703007788) (lf 12416639127) (lf 12416639127)) (node (lf 1827031) (lf 1098986069003108372) (lf 1827031) (lf 1827031)) (lf 3416479)) (node (node (lf 84628054252200188107194376) (lf 1117010366271782998) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341879) (lf 738678859104550926) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 882796790993535014) (lf 8523604047) (lf 8523604047)) (lf 3162419)) (node (node (lf 122606218043535) (lf 7822194189957278826520) (lf 122606218043535) (lf 122606218043535)) (node (lf 117661570236615) (lf 13557309514) (lf 117661570236615) (lf 117661570236615)) (lf 1135039063399415980) (lf 3457393))) (node (node (node (lf 900812294652502148) (lf 981874339434151964) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819226767) (lf 8855274911780210950174) (lf 12819226767) (lf 12819226767)) (node (lf 5436448841) (lf 111060070252556) (lf 5436448841) (lf 5436448841)) (lf 1144052860663447738)) (node (node (lf 114910844559503) (lf 963869287243235380) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639145) (lf 8855419042361449857082) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 108861718052886) (lf 8120901705) (lf 8120901705)) (lf 3490065)) (node (node (lf 102815008792731) (lf 6420169578360718196752) (lf 102815008792731) (lf 102815008792731)) (node (lf 516145) (lf 141303082745876) (lf 516145) (lf 516145)) (node (lf 1056863) (lf 137452242026566) (lf 1056863) (lf 1056863)) (lf 3178821)) (node (node (lf 1368227) (lf 8043492070646436053020) (lf 1368227) (lf 1368227)) (node (lf 14564270277) (lf 1157559260491448428) (lf 14564270277) (lf 14564270277)) (lf 131957100495022) (lf 3187075))) (node (node (node (lf 112709673787531) (lf 981874339568369694) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686313) (lf 6641602578033813061672) (lf 11879686313) (lf 11879686313)) (node (lf 8855378520966094717072) (lf 9529868302) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1153060609606975724)) (node (node (lf 1243039680132513813) (lf 927843788759089210) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 138001528610971) (lf 137449759055994) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978075) (lf 107762474844186) (lf 67626206978075) (lf 67626206978075)) (lf 3522841)) (node (node (lf 51129237069845) (lf 8043492064049366286352) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105533) (lf 891797397272313882) (lf 2105533) (lf 2105533)) (lf 1153043564894748832) (lf 3391821)) (node (node (lf 3691372583) (lf 7527055294175667142684) (lf 3691372583) (lf 3691372583)) (node (lf 1053962173398212746) (lf 74770146295816) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2007157) (lf 3539327)))) (node (node (node (node (lf 1543577607) (lf 756694357796782104) (lf 1543577607) (lf 1543577607)) (node (lf 11879653513) (lf 8043708243428550230044) (lf 11879653513) (lf 11879653513)) (node (lf 936861435992506508) (lf 111059801817096) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114521783)) (node (node (lf 9961593097067841052678) (lf 837764099630121004) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 103366442524836) (lf 8043618180232095678508) (lf 103366442524836) (lf 103366442524836)) (node (lf 134154915848388) (lf 1062939679260966932) (lf 134154915848388) (lf 134154915848388)) (lf 2105599)) (node (node (lf 819742003801809042) (lf 1144026466477916236) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685058221) (lf 1157509776025010188) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 891802890870865956) (lf 6241820701) (lf 6241820701)) (lf 3260709)) (node (node (lf 34636696838159) (lf 7896125277042280857616) (lf 34636696838159) (lf 34636696838159)) (node (lf 954875284611965060) (lf 1125991177113255974) (lf 954875284611965060) (lf 954875284611965060)) (lf 68727060930605) (lf 3440993))) (node (node (node (lf 9740205143287027277830) (lf 734173611149213724) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1062952877965025444) (lf 7379481342685233922078) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122609439694991) (lf 6125012663782550487052) (lf 122609439694991) (lf 122609439694991)) (lf 69827377979483)) (node (node (lf 26939175854093) (lf 954858789453594670) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515577) (lf 9297996778346138517550) (lf 1515577) (lf 1515577)) (node (lf 1761431) (lf 84672461881366) (lf 1761431) (lf 1761431)) (lf 3547567)) (node (node (lf 972878685320454294) (lf 1144034163059310682) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325111) (lf 891801246435426318) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 13556596786) (lf 14967070927) (lf 14967070927)) (lf 3391797)) (node (node (lf 8191210140627843104910) (lf 9371864807339775852568) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 16375513121) (lf 1646665) (lf 1646665)) (lf 17114734827) (lf 3178869))) (node (node (node (lf 13624254603) (lf 1144003926019784732) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 7600959365160463040542) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 1062926485121548300) (lf 5436416017) (lf 5436416017)) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 1135006073083625524) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622837) (lf 8855355999663247949896) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 891795194289471510) (lf 14564384969) (lf 14564384969)) (lf 3227925)) (node (node (lf 120409073885339) (lf 7379400270195359711248) (lf 120409073885339) (lf 120409073885339)) (node (lf 1056825) (lf 17248206870) (lf 1056825) (lf 1056825)) (node (lf 1056857) (lf 134156257230956) (lf 1056857) (lf 1056857)) (lf 3293509)) (node (node (lf 160531650773029) (lf 9371657643955939688476) (lf 160531650773029) (lf 160531650773029)) (node (lf 7969930299079227113608) (lf 6051162634893771505672) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1657395039200706640) (lf 3391869))) (node (node (node (lf 112710479126669) (lf 783718705078321192) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686377) (lf 7527055302971760164908) (lf 16174686377) (lf 16174686377)) (node (lf 14631485652) (lf 129751902421006) (lf 14631485652) (lf 14631485652)) (lf 1153060609204256956)) (node (node (lf 30238650343447) (lf 1080966176089964602) (lf 30238650343447) (lf 30238650343447)) (node (lf 137451571470490) (lf 74775447896072) (lf 137451571470490) (lf 137451571470490)) (node (lf 12765696389844770185242) (lf 134150754304026) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3326235)) (node (node (lf 85837127537679366701088780) (lf 6715389541134645952528) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1450145) (lf 1157516374705487908) (lf 1450145) (lf 1450145)) (lf 16712081609) (lf 3359055)) (node (node (lf 95668787273890) (lf 8043591149838238384156) (lf 95668787273890) (lf 95668787273890)) (node (lf 59928551710733) (lf 82472499068936) (lf 59928551710733) (lf 59928551710733)) (lf 68727329169461) (lf 756694357259911184))))))
set_option maxRecDepth 524288 in
private def p26471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f1c1788ba686271afc38b404f8d4a1a8402785bd062626424f8c14b028e29d24c8c69f07020ddc599824312db27c44b6806f132127c6035806d13e12ae65bd83ff163d1bd60e386f49563134c0e382d301d61bd609b870303011af61bb836f05f518c637a86bd0fa618c2533c0611bf528760e4852501d21b52394c7b90e510e0e0e48382937f0d9409a874d0de31f3c37847df8e9a0d923e6c1c9026e033c3a5c6f10f9e1b4a3a1c7ed0e851d063e9873f8f4a1bd2398c58f0b6d1cbe031800e8e1b1a9434f82550ba91b662c785d28dab0c540c246c18d6e1e6a35dc6f10f9e1e7a35cc6bb0da91ade3f6870c8d2b163c2ea4383826e1c0c0c243138d4a1a8434f831307062bb20f6c1d503d90e0e2d08aba86271a9434f859d0b462ae214dc6a50d4615cc2b783df0b0d013e0278ded0d3e1a9457386a115d60a6c2cf8e0915610c3e0f3838e853737b45e4804f17161a7c14d8ac705222d5a14dc37d06ee0a7a14cc3d90741099e1c981e79be207820c5c6a50d46085c2c4415b8d7e1b62027c04f1be505561558284809f1a8c352858703ce019c0ec869f0d422bac3528ae702b600c402689a3039609b423080cf0da21adc398804f158e0794558859f062608c2027c69f02b6013c4df804d13461a8c57486a115d617ec0aa415b8d3e1a8c57486a115d60df41bb815b0bee17ec1518ac682b7079c00b806703b21a8c34f8ae90d422bac2b9856f07060e041be815b1346037c02d818b143a0234292831503ca2b1c166826701d22f5a133c1c70e81062e2b983810706037c04881e700ce07646f6869f0d422bac3528ae70d2a15bc1be837700fa2ac4133859f06262bd458882310e5e1ccc36086bb0e1a1f940a18b57031619b44df812b028a15445b281a30356299a0adc1e7002e0e0c1bb80bb02b60794047808900ba062a0adc69f0ade0e0c1be8ac717ae0556351869f15d20b343508aeb061e1a94573826d0396079c00b81d90d2a0e0c1bb84db053603a450e818b00ba055435b873f0fbe0a640ad83650e9a1ae43e6862c82b71a7c3508aeb0d2a056c533815702b22b3c57282ed0a2e19a20adc69f123e0cbc70641558d461a7c57482cd0d422bac18786a515ce09b40e5891f0d2a1d2c1b2815b001e2b3c0aa832f14cd0a6e351869f15d2136c16686a115d60c3c3528ae708c209b40e581e700ce076434a856907060dbc14d873f0d6e1b44377874b019604cc1b2809101f6067c0e08a669c0f15cc1c18381009a03820f3c69f0d461a941c18377031e28740f3858897af050c4df41e78d3e2f5c5638ded0d422bac3528ae70ae60e0c1c081e503ce087455880e11c0e268a708c6a50d4608442c44bd79bda1a8c34f8ae90d422bac14585fb1c2218445eb4e1186ee37b41c0869f0d4a2b9c3508aeb0b3e090c5584e0f871e37c40ef4e0d82b62b3a381c7030fc21bba3dbc6bb0f6d382e00882469c130e041bb823e9c0f05c4112859f00d2023c5994e0581ce003a701c7d10ed31ee43b44e0183b20aa26ffc387093d1cb635f872c9bfb1a9435185868c2f1a8c350837d06ee185c1d2801b053d37ee071800e9bf3017c0074df784da11842f34df58fc21f7a6f9c6a30d4a16221c5c38b0ec21ad40f14df18e421d7e3cc875e8def1afc37b46598b2a19626f7c06102dd37b635286a10b1e16d26f5c1ab02cd37a6095800100821a9c361c7d70d85379e25e83bc9bcb039c030800e9bc71a7c2a585769bc31464294815c82d711ac0b5415d9b9206120adc15d02b6003a6efc05d011137761908dd9839e062a6e1c5631b861252342c5631bb21a126edc5631b3a37666dd879a8fd71b043f58d9c9baf36f46cf4dcd839e0c6c19f83849aeb0d1c6e64b2b86f20da46ba416b872a0f7a0b4c16b001205a2593cb2716560e12561c3ed0895297e3a58364947f297c04b8095147d297e52f8093158536f66de83649bab07540eb82229ba7017404249c18d2e1a6c4e04dd1899a37226e7c6bf0f4d37360fd82bc9b971ae43e64dc98ac61c0c3f0879c9b8f36b40be4dc58fc21cc26e1c79d0f0b1f843c247a38d7a1e8c2b14dc18aca112a3bdc7a50ef536fe1b28d9d1b7b1d246ddc7ed0fd51ba63ec86e89b73088c101c1d704051be63e386f89b6f0bc469d4db58b2216ea5c6cb8d171e0e123a0c18505361c143e787409b6701e40074db183ca0c7c150413b83a204ea0dcc1cd037136be2c8857a9b5b1c241b286bd0ea12e5e5c98b9707092d465a78b51070905060e884ed028136ae0e881409b5307341a181b89b4f1f1c36746898d2e14cc3444da58b2a15ea6d1c68b0c4d10161f184049b431a2c2ca85d29b3f1a5c29b86889b3b1a5c3444d9b8fc21c0a6ccc69d0bca365e1b287b70f721d3a3c5c7ed0f151dfe3f6877e8f531f5c3d446ed8f5e1bb26c4c01108491ac602d8d908d5f000435886ae8d9b1f64366476f9b120faa355c6ab00011c8e3e3876e8d6b1ad43914d7b800235ec0f146db8fae1b6a6cac17302a1364e1e585869b2300640074d8f8e6e1c663eb87189b1b0a4c14346c78fae1b1a39cc7af0e71362e1f48d8980021dbc6c3c7c70d5536166c1838e8ee71e643b94d838eda1d5e3eb87569b031a8c34f84bb0c4135fe0f08d7d800235ee38c87d70d4d35e602d800e8ec71f643b14d7781a210826bac1d704b135ce22e826b0bc9) (q (ReplayFast.packedGroup 6 0x7fa74ec5910fc13a6e2c9805f08260fca34ac6a50d3e1a521aec1cb0f3a1e6c35c86f1019a0d7409b4e9980360e8274bc32504853a561a681be9d271434748c0e709093a3e1df858a9d1b09cc0704e8b804200ac6014df1849237c2365c6cb0ee93a266fa8a5e9d0f0fec1c983e9091213cc2424e8585560802741c21104013a062448e589cff025c0664e7d86860be273dc50d01ce121a73cc31705f139de0128d929ceb12441c9414f8d5a1bec0a74e73863e09bc1c24e718c1a196a626c3ff07f63132737c0010eae3962736c4e9027d39ae14581ec9b7b36f43434e698e460fa2733c5d7050202d210dc21b053b0a740f64e65802e35e2731c4911cb1398610e83d30b15397e10881fe9cbb0f647194e5b89e60fa43b68757072539661fd83929b271aac71e87231b25395e144808f8e721ab2045c08f0006022a72acd7d03bd394e00880569c9f393c0434e51886a0f341dc4e25884e38941dc4e4f864a08fa726c4f3090a122470fce1f0725392e01286b29c93126c1d24d939b260f9a71fce3f0909391e28285769c8b00943574e43893639062418e3f800a0e9271ece1f071d38ee00f86ac9c73093c109c21303fd32de1498cb69c6f0ef41dd8427077e36141f34e3585a61d4a719c015074538c60118bfc9c5f1c541b24e2d9b961fc2715c7830f3938a61e583ba9c4f00641d184dd0aed38961df8dfa9c470fec6fd8d8307cd388614982849c3f1d5c0004e1d8256007c08686ed0d59386e357873b05093866359877507cd385e3db85e485ef0bd417b4e158f3a1da41e34e13852a0a1217bc2f7070938363e58df50cd1382614286030f3e1cda702c73d050937ee1fd838e80e702f40394df18556080a6f0c25503fd371e1488d909b270efc21383b89b230a146bacd8f03c52cce02e8d9095d716543f04ae78632090a558c7a30fe927c632f85dd0b491fb600d81ee8fc307542bd47d987fe0f9a3ebc73d0ee91f3e2f187b70f3905760e3815c8f8f071c6e347c1838e37823dfc45f1b251aee0e486ba8f730b5c6ba47af89aa27c23d5c51f156119b60e3866c8f4b13546f846318d3618c23ccc1c915cd1e5e28d8aea8eab1a6459946d5838e1b52317c69b0c5d18ae34d862a8307071c0c14181838e06020bec1c702f905fe0e3817e830b071c0c246878d2e1a1a341c6970d05031e0e580c68193072c064462d8d3618b2067c1cb019d032e0e580ca8bc31a742f045df8d3a177a09bc1c9026d04ce0e48132826b072409a46698d3219a2335c6990cd5178e34e85e28e171d5438547478f4a1e5a38ac7a50e291ace3a386b28e7b1d1c39e46ff8e8e1bfa372c7470dc91b2e3a386ca8dfb1e6437e46e38f321b8a3c1c7b90f051de63dc87788e6b1ee439a47338f721cca3c6c7cf0f191e1e3e787868ecf1f3c3b347958fc21e523bbc7e10eed1d163f087448f271fb43c947a78f5e1f0237dc7af0df51b863d786e08f431f1c3d546c98f8e1b22362c7d90d891e7e3eb87be8ac71e9c2b1479d8f42158a3cdc79f0ac51d463ce85628e9f1e6c2b143658ea20d92353c74f06c9000635380008d671acc00041a3838a068a0d2c1c50349069e0e281a6819b072c06641a9838a06a22f3c45d0bcd2e2e2a48b8a958714fc5614b658d422d925e4c6a117912dee0e98b7a942300645084ac783a22b1a6fbc01b07450e660e5839895d314645744dcf8d3a37da0b5c4e502d536c616d8db081c3074c07040db83a6036a06fc1d301bd03760e980dc8313073c0c4418d839e06320e0c1cd038106f60e681bc9ae71a746b9414383a2050a09ec1d1027904fe0e8813e83ff075c0ff467f8d4219fa100c1d7040107f60eb81fc83d707540f541e983aa07a20f7c1d503dd06ee0e681ba837f07340df467d8d4219f233dc6a10cf519e635086788cef1a8433b4bd783a62f5a3a6c20b06ca1d34393c7cf0e4d1d4e1b285631b9e1d4a3a4c74906c937ce1b287550ea537be0d580b29b0f111c1de4bdb81c606ac6f74b7d81a202ca55cc06115710a6e0c5829a8d5b1ab400040a1817a0282354c6a90001077614981dc8f1f1e0c3dc878e8fb71ebc3ed4b358ad2039c2884ae189f60faa55cc1ab01712a8e31f8aa2955f0f8455c84fb15bd2a7654e8645155d2ae655c8b7c956f2a7c3208ab695bf2cd41ff8bda932b26544ce809b12e92a9e04a80971481266e5708aa70b3e2b7a367ca3f1335028e0c98025014600046c386ce9be3071c07582cf026d364e01b826500d21f322f3c69d04d6179a5ebc4750502037a5e4c3290cf92b0e2318ac2974f11ac2bb45e58d3a17925c5c1d1022e07025bdc47301b92d96306867a831f073c0c74b5784f2090a599c3150cd50a6600a8298963f159c2104b1189be1514232857695eb163c2ed4aed8afe160402a4aeb8712115c20446c18ac61b040d44ae9838e0c1c0a5818095cf133c080813295cb072c035852303092b760e3831100d20612567c293052e32ca35dc2d309b6158c35d8132958f138c09f4abb8d4a1a8c6c94a2b85a20832508c41100be021a4f8c0eb0a3e0e0a36bc7bb0c2f1e9436b439984da11840654397872e0e6430b44058a2a10124efc05d1c0918c60e482d309b618c4099466d8a4a0c54336818113231f9c384c7a50e111c5e38b8a2b142205344ef471793e229740a48adc8d7f0e5421245bd96e2) (ReplayFast.packedGroup 6 0xb3c1698a7b15b2160456b84610b0a179456587bb09b21e8a794c0cd1e4f1ae43534f25839a073c32286410d493c8e0e681cf0c7e1a7e34f8a5a9e43039400282170402015c2c682d916112e161bf8375039e074c5c24f1f85ba13a40a14f1d823a15240de4f1b899614c42b14e5381ba394c06f449d893a0c02207c40f07e93c6601786b29e2f0aec7394f15877611941de4f13863e0a7a788c32704de08f2787c5910cb93c361fa846307ed3c2e2c8866f0cb50e7e00a839e9e132e2c271811706d204fa783c241114537ae00280031bd53c16073850b090d0fc620883f09e07125c1d14f0189760ef277fc59707ed35e60088d789dfb074c0e783750aea0dfc20e808b1dfa08fa0efc22b03bd3bf60e981cf002e021a262c1cd03a213140904efb85ce0a1a77cc1d3039a10ec0594ef78afa2ce277ac3bf00a53bce3308491052e1812778c2071c1d35d66ba82869ddf0a441434eed8c661842775c72307c93ba65d883c3160d3b9e102858c9dcb1bc43ef4ee38a760cf40d34ee1862a19a276fc44101653b761ba836d05f53b6e19683649db303ac07481e69daf188c2df85869dab13141dd4ed38d8a1aa275cc4691d713b4616d82d504013b3e00b823b03dd09161e983b8848309041b982449d9b015c02884df08e60c02765c26d08c217923a5c2d309b604d43a580cc9d930b4c3164ec78a9e07026d4cda9068606fc25c8543090d08de27284dd077508d611c823505fd08ce119823705fd2d961918b649d8b018c21d83f29d8716642bd4ec18b2e11041f94ebf88e6037a75ec20f0026397c0f68abb009f08041a382d5009d3aee1a8854f037d3ae613980ab01b93ade1dc83bd1c0f14f47034eb58a923a52753cea70cd13ace0f782db03d51bfe37f87749d57004c1078e549ce709541014e5583d60c7c0f64e4787860e3a020c12b0081389e29f8545090d384610b81fe9c0f137c51a4ded8636057c6ec4de9869204746e6c549038136062a6854f0bb52f4e13b831905fd2f1e248839096d7074c0e88bc696972dac0b98b4a978f004c107805097870fe41c94bbd85f605925dcc5b717670c8c33d4ba78a9206ea5d0c463171f13745c6c54506012dc6345862096bf0fec1f34b518ba602ac2ea4b3581ca12fc2414b2586560b0452f4b179b8a08ba588c115027d279e19385b30cf9260e27782e30285257e4af806b00de260a4afc9e700da257a584c4ef027d2b7e0a18299093d2b361918ac18af6165433e4abf8bd22abc55bc34f0ba52abe2f485d6954b17a42dc4215842a0ad4100404f809e39ca551c04f1c4d2a760278e4685ef013c17b4a35809e2e9a2bbc04f16210e160278dcc8603013c2bb42ff809e0e12153c2ff06ce0c02152c2a706e20a9250cc6b503bd26e604080548d4b3abc539469f8292283a027c04f0d4a1a7c2cb85d50af6075c755470d957e2b0431f8abc8d7b1d7c3e141e783ce0e42351c53b067a1a12350c33d0d0d042671d86ed02111a5650c8a65028e2b322dec0e70a1a059a2b9c9c51476052c51a456f8af219540b186568ad30344029439783060e061cc837d8d721c1a1bbc12d0ea50dbe16984db0c5e0bf62f287b70fa1013e6c0804e8537007c6f4418b8022277a027cbb30ae615a41c0837d06ee0dbc759844b009e16543868b96809f013c2de8b250d461a942c482050ae615a4759844b084e2ee434a8ba103ae384414d8b8f0d622b7c6f681de809f16f459286a50d46161c2c485730ad23acc22586950d4215bc1c0837d06ee0dbc75a81d70316384414d82551c0e08fc358804f00c2003c05883970356050c5a88bc316be2ef45848661025626e2027c6950ae6108431e8bb90d4215a41bb836f05fa14440c6804f153a2abc55b45bd87020df41bb836f172e2c9435186a50b1208142b985691d66112c1c0837d06ee0dbc0c58e110e1a16542de8bd3162e2e340118e548b7b15cc2b48eb308961c342ca86bd166a0ddc1c086951c2208fc0068005164a1a8434f8de50b7a2a7c5518aa4964b15cc2b48eb308962c9475a818b0e1a09542ca8203178e0aec58486bd166a00340028bb90ade0e041be837706de2d7c6d58de516e216f45a884fb025626f275ac38106fa0ddc1b78b96964b15cc2b48eb308960e041be837706de2e5c34a81d71c220a6c3588b249d670e041be837706de2e5c35286a30b121a7c2ec81fb0c452ece2be8bb29d630ac41424def80c237ba703c5730ade013470386b107bd3abe56d814714513a8e25e84869bfb1ea43b64ded87ce1dcc3904bcb9b961e6a5d6c73905092e6603180b8948f294c5238103135d297631f8a5c970b08fc0424b25977a2e141158b249577004c55d4b87831e05925bfc1a50626158a55dc20f03d51a5634a83bf1bf91a5635286a107020ddc34a8abb0b1e16dc2da841b047a38445d9838106fa0ddc1b78ea28e630a5c0f046958d4a1a8c35085730ade16242c382050d2a0a6c1ef821d0b1e37b42db83f9044a1cc47078b7f0afa2e1a398c29b179615f45cc46959bda0fe45d686a30d4a162434a8e11040a1a8475782250e613abe7078b849cd7081473546958d2a1a9434f838106de09642c784470ba53ab62c7857a9d571a9434f838106de096422085d29d53075c2bd411b823606f2753cdf50ea13a966e786d707313a8e2be8b969d431edc3f94e9f841e))) (q (q (ReplayFast.packedGroup 6 0x3140e1837513ae0e3416782c5059629ec5648ac50b02186c56b871708c214ec393867f0b0a3abc565852509b21a8a393c1d1137a073c50481cd14aa070c2fb860b0c122b4c757851f09aa3a9a2afc2b311fa073452a80c5039e1a5c34c8af70e2e13e4757438d856627ec4eb838d03a226f40e78a0903a626640e68a55018a070c1ba837f06ca297c3ef86170e7e1f546fa8727159627bc53d80350f4a2b4c2af867f1d5e15fc2928755041a2b5c0ec84610b3e033c54f8067048d27be15989fb13ae0e344f749fb839a29540e7833d066a1c5c30d8ac893af073c1598a09039a29541ba830d062a2b144eb8eae93df07444de81cf1412074c4cc81c306ca1f542c28aca8fab1cfc30b84d91351157e2fb86071d5e1494334438d83a62664134826d14f6160456b42b3818a074c0e681c3039e26b41598147060e25dc1c685530abe133c26c84db14da298453886d30c321c5c39487911be609a41368a2f0b0629ba3c8c1cd059e161451747298fee1a1a369c1cd039e0cac1988a490c361c5a1c6c1cd0566051c0e98977060e26b4062837b0386073c1ba838d145e00d413482cf0f221c5c4f78a6f0d3a1184331832b1492186c53887290f9a033c07486d3148a372c393862d145617dc7004729859e09a401a81cd039e0dd41bf806700d205cc2b98137048e1bcc0ec87291455198e1678269006a0d9433186170fa927be0e981cd12ee070c2e285c714d202dc5208455154e0cb45788f288f2326b416781d3039a051c4bb8269006a0c1c0e186970662198c6f9836502e61fdc30b80cf0aaa1a1a1c6c1cd0566051c0e98977135a03140e181cf06ea1e441c68355058a0b4c1658a4914e229142c08a6f08c2186c38b861d14da14cc34387f50f4626c44ebc6090cfd0e361598147039a073c1c6832d0662290438b85cd039a21dc2bd47898f6e3b2a1c6c2b3028e1e440e981cd12ee03140e181cf06ea0e3412f826d148229bc2e185830b92171c5308a690e2e197422f85370cfa1a1c4d88ab0871b0acc0a3879103a607344bb8307135a070c3ef83650de2185c4d48a61071a1614538438d8566051c0e6838d148a26b40e9897703861e4418387df0de20d9430b89a914c2160c53787091be61e243f4837513ae19fc2fb860d14d6147c4f1438d83860acc0a38791060e1f7c37889ad01d20e3409b49e381d604dc5728495006638f24ebc2b3060e051c06281cd039e26c453987550cd217ec2cf85f7148a36c42b949a9806e117c4b4c1370fab05cc0674791839a1a7434d8a6f0b0229c21c6c1cd0566051c43b8375071a1a645608a72871b0acc0e68147135a074c4bb80330d661d8401b8a6101d221dc18380c50386073c2ba8df306ca1e243848ae50d2a1e44535838d072a2f3c761841c8f2315d428f818500ce1094386c3870925198e01a82691dca04da159c1cf056628a40e783750cfa215c6d244f98c9215ea159c1cd039e275c19789ad06120acc51382d309b61a640e781d312d203140e681c30c5e1f243ea8dbb1be6097c13689fb144a171c34187168567197c4d682b30cb203145ec81cf03a625a40e684f9144a16742cf869513de198c58a8037006a284c2c289e28cc7074c2ba81d10cc616141ec8d8900a1198e0e9837506fe074402c8053043a382a27cc1cf03a625a40e885810afe278c27bc059006a2c52159c1cd039e275c4d680c503a2186c30c8a03024b049407f868b16d103160e681cf03a21c34159861b0c32049406284f705e226b427c81471446280c0838b6089f307340e88125149229b40818b6089ef07340e8812506ea18f433e8a5515b62b54564810716c619843198b66818b18f41ba867d039a070c0e884f709f2198c3e8869f0d3203140a489a9148e294c26786658f361e3425240c58d3207340e8812503a6070c0e789cb12ba280450380ff058a0cd426784a516c61e443c586650dee1d243a780c50269198e0e681cf14190ace38683750c7a19f40e681cf0566198c506c14d0296190c4ee466383a6073c4d78663135205244ae846108aa282c2e28a048cc7198c3e849f383a607344b8826d14ad26be0e681cf14b20524506469f839a073c34f49a983a607344b8846108aa295c2e28a4e8fa307340e781d1135205244d7466389f213dc0e18bca85d70e640b98132856718f438683750cfa07340e78f2305e20bac177866305661d0e513814714e10ace4d681d30386073c34d82d309b618bc3e487d10faa1d0c3db8df31e562f2c79681470a7214d40cb8969143e288c159825f0ba2187c4f94f2d83a607344bb8ecb04be29bc2e38a409e57074c0e68f2b028e25dc765845514de17145344f2b83a6073c4b48ecb08aa28942e28a1e8cc70dd431e867d039a073c4d88a290cc62eea4d8c1470a4a29ca4d6c1cd039e07444d8814713592f2e34d82d309b62f2c3174f2383a607340e181cf03a229544cc8adb141226f456c86990a4a0b4c26d862f0fa21f4c3db8ecb15ae1714568853908aa1e8a386c3750c7a19f40e981cd0386073c0e887170d2e3c947918a5513322b6c50489bd0a761494795826d04d2097c56b8a7b0e1a16042c185c915b22b2c56884db006e117c04a879d06ba1ae40b980c89e57073c50483750c7a19f456d8525062a073452a853b067a1a5c0e18dbf039a295429d81d1137a074c4cc86970386) (ReplayFast.packedGroup 6 0xcc42b8eac8d3f07340e78a25028e29ba28bc4f70a2e2b62334c4f7039a073c352466786621a1a324c6db0001157e0a389fe8a2f07340e7874289f317a42c344f7839a073c0b48b6c871b163c2f485d486fb12ec243430984da11846cb82a885d717a401942b388823bfa154c26d0bc508364c8818283f309b423087ce83cb136c71a4033839a073c0b4803316d906661be80ce82f300dc54d4177843a07aa0bac6330b0d04963198588818b0b2c3d740b7816e190c3208a74816f297452a403383a607340e780c502ea00cc0a6814b12a202dc4ec826d08c204940bb87170662066a0bbc125039e05d4019814d03a607340a58951016e2764230869d107e070c1ba81771d961eec3d1851713ba13e433e4177839e07340e889a5099e136c4ea861913b504960e781750066052c0a681cd107e0494184830513ba2b344e44125806605d40a6814b039a073c29687170a5627442e889c7065a07444d2852913aa18644ed82d303a6254405b89d908c209b40e18d98816f05d4019814b029a07340e780b70a5a14ac38b85c513a102de0ba8033029a052c09280b7039a073c41f817713ba0c2428b869903a625440e889a5018a070c3d1879b0fce1cac3b3866902f2273401b83c9070e06644ed858100b22c543458658833317dc0e681cf0ae217e424f89d282f317dc0e681cf107e05dc4ee81d312a207444d2837b06ea15fc2c189db138617ec01a8269145638044e44125839a07440e789a509b2136c4e6857f13b502de01981cd02ea05340a581cf107e05dc4ee83090d32074c4a881d1134a03140e1855508aa117c4e889cd0b8a17242bf8717138e276c198825f05a636f2019c175018a074c0e681c3039e0dd43e88033139625c443581f9016e26bc16981250aaa118422a8a57149e17142e48ac10e2e28f434f833b04be0c546de412582ea1f4405b89af09b60b4c0fc81cd039e00cc4e5851903a625c406281c302f21c5c29687a30ac61fd40ad86f7024a1a1c1ab89a9033a292c01a8583145905e60fc81750fa202dc4d784db039a073c01989cb0a32070c0cc85630dee056c3d187d305a621ac0e9897102f2293c10685c702ee28f4316869f04be025c2fc89a9019629440f28a4a841b073401981f902ea1f4405b89af09b6073c4e58519038606643d187bb14ae27cc2f2419d8dee056c4b44199806607340ba852b149e05e62e28125806627cc0e68a5702ea1f4405b89af09b60b4c0e789cb0a3221ac0e98971018a05dc765869f0f761ecc18a86171bea05e43aa85f70bf217ec2ce859f14a2290c526819d0ae502de0fc81cd006605d40e78125033202dc294852d14a6186438b41f9839a00cc43580c5039e1a5c34c8af70e2e13e452d4199839a00cc0ba87d109aa13645288a4b03ca15fc4f981cd14ae04940e989710b0a28b401a80cf0c2e06620f2c1cd03a625c40e789cb0aea019c03586bf149904960e681d312e2118422f8a570afe292a05bc175039a073c01989cb0a32074c4b887d103861e8c3a885630fce1cac6cd878502b61bdc05b8a570b0215fc5168a4b04d20b3c4d440b782ea07340e78033139614640e989710fa203141ba85750bba09b405b85f70cfe1a7c3aa859d0b3e29342b9812514a2067452182cb143a26a403386bf149506760e681d312e20dec1ba819d00ce033c01a82a903ca28b20cec3750aea0dfc123842503ca0e542c54125839a074c4b881cf13960dd41bf80eb0bfe1b545218067048e07640f28a2d006a0b3c10640b7839a074c4b881cf13960dd47708a5b0cfe181c3048a5114860b2c18689a913c500ce0e981cf02ea05244ae81251416118413681cd016e1c5c019852f018a066e3438e170fe504960e681cf016e1c5c34b803303a605d40a4895d109614bc3e880c503a205dc343869f0cb21fc43fa87f70a2e2f646e58125135e16042bf84f713c104960e981cf12ba070c16984db0c5a1e8c33384551be6281412f85c913e902de0e981cf02ea05244ae80c5039a049450585c70b8a27d405b80930d162d12092c1cf02ea05243e880c5039a07440cd89af0c3618640928a008337074c0e7814912ba1184136869d0a5e1f440e184db0336073c1ba8517141e19f432481cf109615ea0cdc7a303331eec2f2403383a6073c0ba814912ba1f4406281cd06ae0cf40cc819506720cd438b89f51402171c30d8a0b135e11843a58033006a1abc4f0872503f607e43458b9e82eb07340e782b314aa05d456b819b067a0ce438b85c71579066e0e782b31412073452a88fd02ea2b5c0bb8eaf062a14940e889bd071a2b6426d82d30abe074c4cc80c50386066c38b853b0d0e1fd43fb87a31be6115412f8ad10b922af20cdc1d31332073452a81c30b8e171455e8ad104be14e422a875282f714ec35041799c1a18b20bbc375158105d60e882b3137a0e3456c84db05a6157c0e78a0903a626640e68a5503860dd41bf826d08c20674757867d02f605dc186831102ea05e45628a9f0f9a00d453d81e5047d05ee47e81cd14aa073c19e84f90e2d05de0cd846104da1d4c1b2817702f6185c39f8399032604ca0cdc26d0335067613684db05a60c54393819b833a066c0cb83650c2e1cfc1754727862a1494230826d09b60b4c3a98563033206540ad839902e61aea1c6c55f056607444de81cf1412074c4cc81cd14aa)) (q (ReplayFast.packedGroup 6 0x38da097c2950922387c35686b308021b843d3876101ea180c1c8812d025e04ac592c62f1c060f1a507c01f141d106620c8300962304ac5888e3a962f124458ac12b01e92c4637080f494a31abc528443988720ef2584c445077928ae2718a2a95ef0fec73b4af194ba0a22577c36b047d2b7e1808adb8982110c1de4ad98df6054a56bc34704b110ee352843a95ab00246c382551ce6111c36980b895a70bc46ab47bf800a002421c87cf07e615d45c2842488773b1421d87be95a30d0c0de4acd852a280a565c0e519112b260728c86958b15f46654ac183222df255fc0e719d52af60e381c901e12abe1188aa78e8204d254dc0e5190929ee6f08c7e94eb372c1184a73852a0a1a538c54d037929be1158d7a94db35ec1158d5e94d70a5c6b64a698806387a532c6db0e6d1ef66c782868e5b0a4461e420b84161cb43de4a6185260a446564a5f9a6208ac6254a5d82a61bf439d4a5b855639ca52cc293005226fe35789be94af0a440f04a5585aa0a7a521c0231485294e1488caa94a30a444df4a4f80521aba526c2971af5292e01486b29493085c51e4307860e1eba523c4b316e1291609480f49403008c5004a43805a3002520c05300a20efc1028e0e947b0aec10047dd8e7a1f72517c3c3178d28b601686b29457034400285690cd319a402a4a29943a0142513c4911c3d28960168d7c944709cc17f4a1f840a378250ec13b027e13b402a4a138a7e1442507c3fb1b25283613d82810111282e18f823e9413073c0e98084940f1af47794a05805a1aba38ec1e30b4e1e8438e4a03811e0a1a500c3c31c7927f620683009393085c100455f93fa157c4e4814b1489157e0a6855e93fb27f45628149148527fe18d8dd893f70fdc7868b8c93eb159424f49f38ada127a4f7c34d0bb5278e2a181ba93c30b6409f49dd810e0c9404449db869a07024ecc27301bd275e25483d1077527560f089d3975a1c7a4e6ce050ec1272e3d38602938f1ad439e89bc93871a2c31149bf8e421cec4dec1e1040a3a14142474d86561d324d8c21700ad26be1e884b1077526b631486029353017c218840d07e52696256848293330f4c1dd497787f600ac6c949718eea0fa24b4c02b0d6525761498eb090af1e9c38f47e99cb20fec734875a8fcf023c6c647e5855618923f1c6370c411f7e27183b68fab17c412c47d188723c023e7c43907e61efe75b83f68f67089404641e58392079205bc1c9016d0c260e5830883f3072c0fc47a589d22b7a351c1c50d450bbe19582ee8f23114478d4785860a2c923aac4d90f7d1aee34d86ba8e9707547834569802215a2336c6990cd9101622784048463136c11847438a4a3b82207c593081d1cce1eb8f028e57039475143f180be0fc2394c58f155d1c9e16c8b108e2f163c55f46d58a4a1d52369c3491e391a960318ef88d3f0d44763469596d63af2335c2e3161119a6170813e8ccf0c9c33e46638bd2162232cc49b0906154e00283a28a2f0dac1bc82bc849f093c10144f78576080a22dc4d70c5d10ae1378258880f005c11d81ea86ab09842f242ef860a0b0435342eb84e20d1c0fd825885530de41b9829e84630b4c317422f8b5215ea0cec4db1d9100ce36a8032818f191433340b789b60b4c4df4033839e1a9427b80330b36074c0e68727135a051c4bb80b7055208c41aa82ef065a1b4c28b84db045e19a44d887550fc61f943f486f10d720bac09b819d026a05cc22a80a3018d0bae27b8727028e07340e98977135a02dc154823106aa00cc2cd82ef045e26c433487550fce1f5453087e50f6e00d451785831b9e1a7a117c4f70e4e26b40a380b7055208c4369851709b607340e783310e2e0cb452081d312ee0c1c019859b0386171c34f8461045e15cc2d98a6500d6148c17587bb0c2e1dec3d180cb080e10ac2e88a6885d7074c0e68dcf12ed08be2308069045e37143d985e28553074c0e684f70e4e051c4bb8033039e1a7434c869f14e616b42d78a65011601ac57740b783a6073427b8727028e25dc12f826d14821a7c2e381d3039a13dc393814712ee09b434f8033039e09942b985af0cd2196405b8bc48463073427b8727028e0c1c4d681c3039e0dd41188553099e135426d84d914da29ac28b8a610c321e4438b8df30e5218f479286070cf508c60e684f70e4e051c4d680330b36073c11882c505a60b2c5248517148a186c38b82a90cd226c479287550fce0bac299861d14d90bae0e981cd09ee1c9c0a3897703861e8c23082eb0d3d0aa601983750c123c3c33d423183a6073427b8727028e25dc18389ad0066166c0e181cf0d4e37cc52f83650e661de43db87e91b361f5422d8663055208c43a989b10a461a542d683090d3d08c627b8727028e07340e98977060e00cc2cd85510bc61a7c11886690cd602dc2e285c7154e29a2118c1d3039a13dc393814712ee0c1c4d680330b36073c2d785ad0ae62994034823115ba3b6420442a983861c9c1838a5f08b61a9c3db86b903a6073427b814712ee00cc2cd81cf019601a403585730d2a16c4154869e88b7074c0e684f70e4e051c4bb83070066166c0e7845b08c21a5434f85b10ae601a458b472791fa3ab40194725819e185c3dd85e28dab073427b80330daa1c940a4886b1d591c9636a8033039e212c75646d5806613dc0e681cf0296053441f8eac8d4b) (ReplayFast.packedGroup 6 0x15e431481e108ca11c41ea83f31a5634bc1fd8d310b7216d4112865f03c60e2e42b860083c318e418783f9000e075c0058579074234ac0f083f31a5e0fec1fe8d31189617d42dc858b08ee09e406c8dd483c3075c0ea8d0d000e0c3c1fc83a11a5618a46998d290526119c2c582050ec60784467871f0712272a187c1d71a660c3c31c85a51a5a0f341dc846308ce0e2a2d2c1d71a660c3c31c8d2903aa343414985790bde0e2c23584630ec6233c46983a911ae18642e944c3944a07821c5c1d71a5207546868d33052615e4468891905420c7c19185b9114624742cf8d30861f075c0ea8d0d1a520a4c2f785870b120efc1ea8205061e34aa114c3ab03ae2e4c2bc81d50c6608a42448abb0716130c180846508e20f6c2c485d705b609c411144c383ae08a42448abb051618cc1d583bf1a520f5c26f8d2b0c4a0e3c15589cc8717075c2bc86910c42188c2a284c305aa1692114c3ab07ca0e2c11445a58bb60d1c15e438b87aa0f641eb863303ae2e4c0ea8ca107162aec5b18323053e0c0416a83a78d22188a1c5c1d7182a2e4c1ca849d11a21a4478f8621105a130c0958cca84530f940eb863307560efc1d38b91172a34a40ea8d0d1a560e4c133838b0eb61d8410282630f421b9439e85890cc617742f78d310b4a08a432f860f09ca0f7c0188ca101ea0a1c14282c50e990f960eb8d2903aa0f9468643ab83ae34a40ea8d0d07560f961488ca08757075c1d586330b1a08140ba85ef07ca05545c98d2903aa34341338d2b093a1a4431182ab13a90eae1f2815503ae2e4c69481d51a1a001c6998293135a34ac1d08763119e0eac1d688d31742235a3b1c1d505491c6e0b2854302d905560eb8d2903aa343400383a31a561c6c0aa83e51a66241c14983ab075a2354490892f0ec626b61c982670eba08143d389ad0b191d8e2a281d7000e0e8c6958b9307f21d8c69883fb1a5e12ac21883008ec715e42f4858b1b6216e238dc1d71a5a12ec1dd43e599d612840eb81d51a1a001c24483a31a5634a4006857902aa34cc1498485097e12ac25b84f3199600b468585870b1618a430c82050ba60784213871b0e421c7c3b187730e721e9c1da82870c020e24173865f07ca195c6978af70a1633b2685c1d7172617bc180415583ae07546868b931a522d8c0ba8abb0c660c8c2f8828b0b1a081416d81e105fe1c7c349873902aa188a675c489193b0034241441188220e8256fc1d7001d02866d380a093af275c56f41f98d3a07e2184c69d06111a8e34b86a2992b075c0c549a98b2e26a23efc4ed0fbd32362c88ea8990f19bc32a4c8583aa2f1a56fce5115bd319e10e801303d930f60eb8da495ab18dc5b8475f850a364439d82250ebe2b52082c1050d651f7614386478fba191a600c1d70e5d10ee031843a97df19bc6da4bcf8afa34a25e1c57d1a192e360e381c901e52e1626e862484a70ae4129820296f3354c5b3c5931aa12d8e319860e8fb71ce43ed8287171a191a5afc21d080d2d162f4858a95ab2f0c2dd410d803e04ac0864acb87fa313a505c02b16c525de53282848f7f00ac5a245cf85e23582200c78b094d07d613c8a0a825f30042008d3f025e07642cd83870f7e2eb456a80e5025e07d44bb829115ee1cdc39e8719141e295c0f18d2f159608ac1038c570b9e307a57bc287050a0bc466e82b11a692b5609781f512ee0a444e38a0f028a2b545d68acb96ce357463e82f1004a280a507c7610eea2d7a0fac5c101ce33d4565812f12ee0a440738a0f0ec21ad439e8a57050a07d46764acb9596039c56a8cfb15ee31c2565c0e501ce32fa507c0e7001a12ec1de83bb1e2a15ec1df8391071e122424883fb08fe342c5bc853f170a14424e9c9d314ad25de006857b12ee32845f78acb141e2f3c5fa4977959625dc5f74c1181ce323a087c0250326043c35647e580560ac43f24c01870e166c09781d90f7d2b66012819315b21ab25f7c5971951043e376810e8f7f165c3df4bd98c4e172c1de424596d609125a3cd9d159306a455fc3130fed2aee3198612953718cc3104a2b89f60fa23f2c2f11cad199e31981ef0cce18422e7c99907a628aa097c5c1025d09167558e9f041e2aec10081ed04de0d1c76882fe825f04bc07280050b9e2a6c6468b4707f6013c56487e5048a2fba3f2c0211b25091600682450af5173e09780e70b36001400483870b9e1f94654800d07f6364c00f802b0af609145f945cf993a0fec6c980250056319c56a8c94825f04bc2e0c00d178d04be097800501ca003425d857b07760ef42e785cb0c42189c31c85850c6607fc15e8367054607b42008abe825f04bc2008d3e825f04bc2008b66848b09142e08e60825f003400284bb080215ec1dd83bd133204bc2e586210c7216143198bcb83da3954151412f89760e9c0068c111b4a007c5cf812e809f397c10881ed009e07aa082c153020a0a223f2c211179504be09786ad1a4a1ce431987e505112f3e1e98f208083007c0204bcb83da07ac72a820103fe3b441378243068e3bf41194b5f9c4a2d7a515ca2b0ad11f3e2cb87ce978f165c2bd4bad801a3692200c3fb08012e3632f8b8c973f0bc468e4b8d851618525c2ca9d093218d423f864f0c1d2df607280e719852da614a8d2296cf039466c408f811e384a5b1c2b11c352d8618b82a2968b0ac472b44018976)))) (q (q (ReplayFast.packedGroup 6 0x78407a84f3025212240f183b31a561f6c30681e7084e118c23385b51a6210c46978e5907f63bac3ad41e783c204a43ed860d0c16075c0ea8d0d03c615b42b38b931a5214140f386250e7a28d41558ca10b76371a0f3c1d710ae34b40f081290fb6183430581d51a1a0ecc695848907ca34a42bc85050c4a0aac3af8d3103ce08a23edc1d701ea04a41f287db10ae34b44478479125d223e0eb87db10ae34b41f288d3076634ac0f1856d0ace2e4c0058579146a11c423983f311a2236c4028d2f07f60ff42148ea490af39440f147db83c60784232846702e9141607a847902510ece0f081e3000e0f541d0846d02e9078e0eb8b9301ea04a40aa81e30a7e0ef469683e51a5214142838d35054e33b4178828711f623dc39d83b30d5d078e09481e103ae2e4c24c830082ab137429e83008253075c5c9812901ea327429e830103aa343400383e5001615e43ed81e3044a0554703847108e616e40448a5e8fb7075c07a8b930252327429e83010fb634b41e681548fb7075c64e8721140a12fc66547b385e21f6a301c60307451d7623685868e6f119424ec4670b0d0e4e48e874b0b3e2462094c1e103aa04a4307861306460a7c16a862503c204a430981d50c1e0c8c14f84df135904a631a81e081ef0ff41f440f583ae32840eb8d2903aa34342bc8291072634d407b86e30e7603d477d865c81eb03dc370871f03ae0e4c69a81d51a1a34a414887370b4a002c2bc80f507ea34bc0f08b93000e04a41738e711e16234469883e307f6234c0f18d2b0a9616841d0849d08e2236a094c0f70dc61cec0eb81d51a1a3bbc69440f783ae07546868d290522169424480f702521ef40f085a503ae07546868d29052205c407a875d0c1a078c2ddc1d703aa3434003800b0af2089404685bb14bd1d760eb83931a6a07546868d290522215c005857901ea0fd469781e1000e1844468866f1a620ffc3d9412982e21cdc00681d700160b9c0a581288727075c0ea8d0d1a520a442d284890eba1b8439c80f707260a1a3aec1d703aa34342d281e1093634ac694848910ae1c7c3ae8a57072208141df858c8e6f16940f081d70e6e126c695473783ae1cdc69a81e10b4a07546868d2919420a4446c860d01ea245c244800b0af20fd469783fb1a6216ec112831f1e26078c1b4872105f61b8c47e80f7072705c41c9473783c216940eb81d51a1a34a4650829111b2183407a8917001615e41fa8d2f1726001c7388655062e0a7c16e873705b6126c24c88350a8e3b344478d2b060230541fd803b1a62242c23885b490af18cc0f047a78b1a1e7e2c3827f1ba91cf630886250642295207ac00d01ea121a346c2bd0c4d0e4e0eb8d29001a002c17382f1025305b467640f587f21a340f081d71a520754686800d000e1214244849b194234ac148839304ce1d8410286e501ea04a402b8c150076233c35ac60b0b191a360eb8b9308d6137c25b83008b4b003424243ab8a8e19720f0c1d70b4a34ac0f083ab1a5207546868d3305262e4c0068007001615e4301839508f20fd42bb82a51a5e234c46c83e311a1180e1d28e07090916960eb8d330b4a075c0ea8d0d1a5234cc1d583bf05260e443b0875d0d6a1cf43d381e30c0a180c6c681e108f2197c0eb8d2903aa343469982930af20b9c32d8d350c860a9446c46038cbe08940f083ab03ae2e4c0068579090a381c48a85bb0b4634c20f0c1d703aa34343468d2b07560efc0f08d331a520a4c5c9800d193a122427283910eba1e9c3018629090e0c042a086208d1b003434684828ec70bc469a473785aa0b7c312468d875613940f081d717260c041ec868c8e331504243468d87560e540eb8d2903aa34346998293001a002c38c87370ec60aac3cf86271b1a153c346854105ce05bc57b8cec8f3f00340eb800b0af2049c091854d0a863c7c46983f711b223441f18d2e8e3312240eb81d51a1a34cc69482930af21c643cf81e30c0a089432f85bb1a62168c15288d08ec7075c69481d51c4234321d5c1e103ae07546868d331a520a4c5c9800d000e1d8c4678857182a0eac1dd8d2d125e0f0c4e58d2a87571d8c0f081d71a5207546868d3305262e4c00383ab1a5a0ee42a2874d1a5627342d288d4939b075c5c981e1075634b45c783b88757075c0ea8d0d10ae30546948d3305261d8c467800707860eac69548578ec6075c0f08d2903aa343469982931726001c005857910ae34ac1d089cd0e9a151c2a285490a7a0ee446983f71a5a34bc2148c750ba602cc2f48d76939b001c0eb88571a561d8c0f081d51a1a34cc6948293172600341dd8d2d125e272e24387330a7e0c0242bc76303c2075c0ea8d0d1a6634a41498b93001a001c4e588d5139a0eec46b8d2d125e121c29f830109d2209402b820513aa0aac0818857199527363b189cb03ae34a40ea8d0d1a660a4c46a84dd1bfd1ece0f187b31895272e0eb85a51a6526b616d82df0b190eae1d083f9075524be46788d30752235a42bc123024e13a42a683008e9b0e8c300c4dd06010c3e11588a083cf001c0eb800b0af20fe41d08d2b07e618020f0c00703ae002c2bc830f07f207840f385870742119c2fa8d2b07e634c4300c3fb1a5d079e0f081d71a6607546868d2905260efc23883d50b1234ac10281e70b4b124465041e1861e0fe40eb81d51a1a34cc69482930016) (q (ReplayFast.packedGroup 6 0xfe40e981d10a02001c20945098aea15c41ef837b06fe14046ea8b448a03107c2c9857a883f15d407e841f083a2eac03c8a631d59123651b89d289170a4c6bd437780de2532116c1d3039e07440cb89a700da252a07ecbab0b8203f428485990066257c1fa40fd83a6073c07e822d06ee25ec58e4377845a074c0e785ab01162cbc4e981d3039e022c2e08571039a16f474980610912127c58c8bef004a39bc598422d845a0ff45db422d81fa17041168b6d039a073c03085bc832b06544b74197839e07440cb89aa845b2d3c4e985c101fa2cf40128a270b562db41168bef178108b65db8bbb13a6009435987611cb21224749419783a607444da8069129d06560e981cd039e06544e7806912e906560e981cd039e01bc036895081fb03f450a85c10b5614045f785ab13a6000436386b30eea07340e181cf03a22bcc5db8b4f17760ff40b98a6913d2273c03889ab091612341f38265045a065c0ca845506ed14062d58a1501fa17642b8849f03a6073c5aa8bd50a0205cc24889ed12c917663598775028a0dd41b685d901ed091e27980f681fb274c0158b9301fa2e0c4e9801f160e000c0e981d1147d03f64e980250056170459c8b4101fa091c6468b42848f274c012801f15fa07440e9800300a208140158b3916d62cdc0168b3f1682283c50a40fd93a600940158b39003e2bf45b58b370b820dd41bf81d1133e2c641fe8c8d048e2d0c11589b501fa25ba507c22b1432283a51bc01f004a2bf250ac1d3039e25ec59149d189f6362a4e2c4fb15b126760318ec092df074c0e681cf146e2714035896e930f074c0e7899d155a01a450a419393a600ac0168b9a829f00940c9814e92e313cc3b740a181421aaa2e0c37506da0bec019856b039a073c2e0898702ca27444cd8b95164600cc27989d317562edc59e83fd1c9625c24c3c37506da0bec5d28993006613cc4e981d3039a2f145b682f115b2261c59e45c1801217045cb4a7f81ce27424fcc01113f2267a531c00b000e28224e8c1cd039e27424f6c06d13d927e603c8a0893ef198438e49d38d9e2d6a4e8c50b00ca059a4cfc1d3039e0044043499596ea2d4c0b98b2c93131ab437d8d9492cf259c4c4806f133d255e0e981cd039e255c4ca89d114fe01a44fb49d18126025c531499b80c22c3a4c3c0631dbd25ee2d5808a92bf0dd41b6806505f11cf614889d28d9f03940e681d1166a1b3c23c81208d9f0dd41b6803305f20bec25f8e7a87370e6c24245d989e634922c2c3fd144d131626281d51abd14065ea8b55144e2f32262c1d51b4a0dd45c4867d0aea16ac0e981cf0006264c6e984210af601840f581ef001215ac0e6837f06da074417d803304220964262844b0a0204842c2450186f60dd423c85010c3216042ec458586f60db415e828b0906189c31284890b7e18a431981770b0a3a64367895f0e7a27e40e981cd12ae02f44ca473d96062c2c580873d1625255e0e981cd130e266c4ab806f12de026c4bd495783a607340e78957013625424cdc1cd039e01b404a806b1389261e4b1806b13a1258e0e981cf130e01bc4b1495f86f60dd41bf836d15f22cb41e18b268d9f1b3c4af44c586f60db426284bb057a2f624afc1d3039e2c645a1895f1335357e6d28b96977b198c1214b97961e264a4fccef7167d27460e681cf13f2024c4e845ab8b562e5c5758992972f16ac1ba837f161e01741218b898b1e1f82587c1cd039e0dd41b680e70b7a2ef22d5c5ab06fe0dd411e823f03a6073c5878087001601746d78992961f001c1bf83751d5a08fa520c2230b15264e2b58511132528fe10b80508b5701e41bf8375047a08fc20d8baa8107020c6d9407986fe0dd403c823d048616ac3f0497382ce0be2367c1d3039a1b3a209cef51c7901e62098079070e08ec77e89730fc1264e76e803292e70dd41b683ef0b320bec01946cf947e1b3c4c9809b12e51b3e0e981cd0d9d104e0418a4107f20dd41bf823f082616ac2d88b0e94830e1c2ba83e1083a16ac7548a409707074c0e68255016129062ba838707c2107c041841d0b6216ac11d83f906da2e2421585d7084e2e0c1bd837f1482088c1f3876d0eae3a3c1c74b898aea0e1c1f0841f00f2074c0e680b307f215d41c383e1083a107c11d8083044a111c5c18a4106f60dd41bf836d160e2e5c7748ef0948308945204b0f844a2e245208ea9161d349617c80329483074c0e88a40961f2c3c5c4837b06fe088c5ce8e8f1de1093e1708ac68407093c101834d05fd342e5d1813e99d7139c2414ba389c613a42414ba184fa03825cac05d00be14425c7c36906ce0a7a3cac349024606ea2b0c5370d2e09b46df4559824606f2280c60f054510be3ca850086c30ea421743598ac20d841ac855903352e36750868695ef075c15e4a719052003a52ac2770479288e1a38a22939b09e411e49cb90d6003a4bbc31b05f12476237807f08410f9623a83e4922f1b6c5c6491586420a7a485c2771d2d223e75d85da90af2e8c4478857169a0a446338b8090af0aac42b8ba2911f2e8c155828b10af2d344bb8abc8fb70c840c7475f87aa162a3adc54106011cf61588e088c1b006c0f6460b87da14422ddc0b114e202d2282c30505921d221f2c28101b90ece1a3827505fd08a62f481e78b7216d4193867a83c3126c241412989ba27ea07ac57903ae) (ReplayFast.packedGroup 6 0x28e60e484db0f45180e2308602946f34546a9822b18a928d624483bf1c6528c627181cc9447040409a4a19896e121a18bc3170682070a36cc5e90db1125e24b81cc942b13ac23281cc939f27b40e649ab9356273c3fc49a19342209a508c7f50e2a3b8a507c5ef0b1528262bc85ef0bad27f62bc85ef0ba527ee2a385d293f311944f6c4670b1527ae23a85d293d315e42e949d78afe174a4e9c037110d273e01c882a936b23b446c828311f926c61788c24935f222c44383a9111926ae01a803b1015269e2a3865482fb0c340be43079102233c42388d500760c1a44ccb2b0bad21fe43f81db113123ae45283a91151040e08188eb01fe21d2081c101020621a242ac84d10aa0ea442840ed81da03a442949a38a8a151c2ed49a1903e07cc4114307904a0c1c466499f834a2afc34345fd8a6a14ec49d42cd8bfa0b34316499b83aa0a7a4cbc00d00160a9c1a085aa932b15e42ed49938faa174a4c3c00d130d264626e84ad1d2606f24c7c8eb075223924c6c57d01e9262e1388258930f139426f8482930b0eec1dc8545130310d40e6497f801a120c29e8484879b0f340e6497b801a12d41de853f090d25e607780ed103525d6234808692bf257c44d4935928e24d42fe88de92df0034003800b11fa05244e5475d88d61d724b6c4ed05c21e7a4b5c2771ba91e563ca81be92cf0c7417d49659a42349c14a8c9e92c70d4425f81bc929f07544a74961852a325a4adc00700160754120831912b51d2e2cd822b07fe1d2a4afc8a701de210a4adc08704f208fa4accd43052e328a4abcd3b1a9e0bc467b495583aa0c6411e49538b6209022d7c32703aa16bc4a7c27b047d25364a6829114d5253665a82931979252e22783e308591d0e4c88742922b35941fe8d6a90bb075448a47d1920624042fc88f88f9f214c1c4884e8f8301a403588a28eb715e42eb474d806204d20fac0070016075404381f501191bde6ac83fd1a951b3e0ea82a88d4b21742d1884e8c030d0c73c457385a218ba1afc0df06be02a40558a3086bf28e40538a8082f3098476d405d898e072402e80e901d62a445468a87152614a4273869d0f362a546e582d308b50176263856d06be00c402e8ab50c021a7406f80e100ce057429a8531147602a4559405d8062131c2b681c90a5201743e0856300ce1c2c0708ae902f2260202ec0310ada1a745508aab029600ec01b8a79131a2d245d0805d01ce05b21afc4c7039215cc29486a50ac61a741af8aa102961bd2352c70b0dee2ba409b82cb150915ce263856503922a7c5488aa9156a0b2c34e86f5026e05140a386f30dee15cc35c8791037e2acc04880a91316180e13680cc8c032aa401b898a8bb30dcc1bc82a28b83187c2ed45778aee0ef203cc121024e13a403c45bd835604822dbc00d0af516ae0b3831b05f516666f3872b097a26bc2bbc53f1e2a07322bac3291bb115c62b88c0d18260a545f845718ae230ac14b8bf68ae30a4c1488bf88ad715141d08463083114265098486882f126c01942f78742105c17b44c591ce003a019c0330905123623284711b4100ce0198602883f00cc511441980661d32209c0330c010ece01983b2825300cc09443e7806627ea1d2c0330eb505560198154840700cc101437f8066275a1bdc0330831013e019804e86ef00cc4fe437580661f3a119c033046508d6019823486db00cc76643018066381a17fc03317a50bde0198aa2856700cc54e422d80660bda0e9c033146907460198576839f00cc6f141cd80660c020e1c03305fd0686686819f8afa3452089c9c91362044c16c8e6c832f018c1594195803607ac74c85b10b15043e090807985b2050a019c03300f2073c0e9810f1422017400c85ab0109043e0198195021e15d4032842100163ab20cacb0f0065043e0e68b3d1646104c0e6803314fe274c2b581d30386073c2ba837f06da16ac2258195074a255c0d0819f012a09640cb80ff03a2043c116898512aa25fc22785230c3a187c4c7896d0d36136c5588d9e845b07440ca89d3032e03fc0e981c3039e08b44b08997062207ec30e861f12f226844d182cf04c61a6c6eb422d86f6074c0e181cf06ea01bc4ad81fb0c3a187c4a9896b12da0a7c16782630d36367c4ac87f7061637ca0e8c9d3032a065c08081d3039e259a0cbc1d303a2065c1bb822c874b073c4c3896300da01ac4f541cd933600ca0c9c42907cd00ce03c86cf06f6074c0e7836d083e0af40198a110b2e15ec0c981cd0fa226520e6c36d0d9e0dec15e819300f2073c0e98a11164615f45a5419393a607340e781d11092206c07f883e8067107c03c848d098a0e941fc841306ea0db417c803309e6064c35987750a1215f41f48b9c8a130fa45e844c586ea0db417c803313261b3c1bd841f057a11e46d1448d9326001c6d2439b800a0e6a20fc1d70af6165c0eb8da51325104e03c83d3897638a2087c1d50af6165c26240fd8bd216da03cc41f14fe043c03c841f01fa0dd41b682f907720fb4019410f883e03f403c86a517560fe41df83d3091a38f2051c0a31be2043a03cc41f01fa2eac03c83f913a615d4209842500be298c4fc8a09000a15c401685088ae300145d5841f01fa0fe44e98b0d003e142670f8489090a14061f7857a81e304ac71d86e101e1104e5d884130a1105de0098176882703f44e9802d1756))) (q (q (ReplayFast.packedGroup 6 0xc9c27689b309d62a54169869b09be2a3c19489e509a6131c2b281c7063a2a141818367012202dc03580c101862a240b5818115d205140a38a91146606f407d86bb0a6214cc5458a990c96182a0b5c7050e12366c37883650ea21e641968531146629f40578a8a816f13b44d9803514ee134c0c287070d720e642c18a92809b0ca4193832313ca071c18e8a8506060dcc1b3855b136605ac2b284c709d6137c2698a95151e1a6c169804d0062038406f8067030a1c1438486f10f3228cc0538a7d065a05e41b28a9304ba160c53b404d85a61a6c37a8383028a051c033813b1466038405381bd009a29f407d8a77065a097405b416b86460c9c2ad89b30652279418e830306e607340b58b7b01c20244018804d14ee0b3c25a818b136d12d654289e503721bd40c084cf0e022a3c35b855e8373051c0a58a330a862a420c5c32706460dcc0b580e1009a29dc5bd855b136606e40c5849e83730c8c16781cd0a4e0ca419389e5038e17dc33a860709362a54212869b09b62a2431687d30f46113c2248a8a83170e5414c416b839a0c8c193889b0ab626cc033816b006201340688a77059e062c193832306060ca44f287af151a0c7454283670276060c38087051b761adc37884b5146615240dc8a8f01f6133c09a44b58a4e0c9c18e8323150a0cbc0d281010ea62a3a0b5c323064e156c1b980df02d6073444d86b107be12d4387416b839a016c048806706460c9c4d9832913ca0c741818005011a05ac54689b709aa061438087050d6e1e1c2af870d0e1f2c241ef455f8a4e2a142a4853d1466157c35fc32f034d05ae51d8b0902d5156e1b884ed0ab5193e0c1818100d626dc4be855b8096050a23ec3e5064e0c8c096804315160c74542832f065227940a383030e1e1c546cd87f5030228d423e8a87039a134e27284ed136d11f618183e5064e0c741918a85065227940a3870f1b36060c0338313025a010c545869b038e0dcc26b856308be115c22e897d15122a4c06e85ad088210821f2c327064604b40218a8b063a2a14197832913ca051c44d83730ab6147c2918519151a2a24548853f02aa073454784e909ca26cc543810105a6069438886f1144600c401b897d01c201ec03b847d001d0b46327857a825b0c9c18e8323150a0cbc19489e5028e04b42918a8908de11b4231897d15262a2c04a81a70f121c4a096c44d064e0c741918a85065227940a3869b038e0dc432f812d0d6e1d3c26b84cd09b62a1c54789b308d62b1c1f28a88825b1134542832f028e1a6c0e381a7025a366c3a884d7099a2a1c54781d108e62a2c04a897c825b2a141978147034e0694012844d05a2122434d8303030202fc35789b30f86136c0968a390fa6181431642d1950a051c34d81c706062a3426987510ac6366c1898181017e26da021c327063a0c8c542832f065227940a3869b038e0c0c1b982d1151e1afc02187011b3636ec35b81a7012202544be80df00621d4c54684d30f561d444d9845100962a1a3a9c327063a0c8c542832f02aa104c360ca910a8e1d4c54c46bf86460c9c1688a8f0652279428f89e109ba2a32021c323064e0b44547831d150a0cbc19489e5028e1a6c0e383710606060435f8a8d136e134c56380bf01f6010c360897c8d7f0c8c19382d1151e1a6c1b8815508262a442a38a990d7e136c4d984b9158d1afe193831d06462a14322832f065227940a3830306e61fbc34342d1864e0c741918a85065e0ca44f281470d36071c1b8830306e6133454f870f0d6e0c4c6cd8aa303061e443a78067150e1154229844f12fa2a4c54480e105a216b435f4aa386e60dc419183270652279418e8a85028e0cbc54f87110f1a133428f8a8d13c213a427289b3150e0404550c3a9094d278619383230652279428c8a9113c2073254fc4cd0d36071c0d381a50122025407d810112fa26cc06f803100962a1c22883a9078e1da43ce851f1cda2a323f7c1c70fde1fd46cd87150f46060c0d3845500ce024455049e1864e0c741918a85065e0ca44f281470a7a15045478a991b3e1fd438a81a501f6041c0808a8313c226ca51ac5270a96257e29f8a9915221d4e322868687cb03ec193831d06462a1419781a50e1e366c189832913ca071c1818523030601ac4be847508e611a45498a8715161a743c884bf151d04ee0a3814b14662a442a181be80870c0c3878d9b0306019c18986b7064e0c8c0778489136e0ca44af837106e604ec09f81430096010c54384d10ea6158c34e8a9308ea0f945338a9f0b5a28d42124753864e0c8c226845708ba2a2454982d18b5a3974212413b8ada13bc27684e301c22a545438a8f00921a6c53b879105a22a2c3a48eb904ba29f205fca85065e051c1b8830306e606940d380fb012204fc09d866b158e15b426384ed152a2a3c5438107150602fc4be804901ba29dc03382d103061c146e5862e817f1a6c542832f028e0714181809308be29f43a88d9b030602fc3a982d10f7229da550c0dd12f92a7e4db80ef15121c3c35b8d9b0306019c070804b073e2a1c22b838909a22dcc3a749b7936e26cc0758a8c936f03bc07489b6953b024c12f80cc9503134c16646c1838a115404a86c094ff14a433246c18a721b02171c2e309de36aa53cc343038129ae08a8a638a9e06f251fcdeb14cd28ee0b5846b096a07321b0c53106c1) (ReplayFast.packedGroup 6 0x279402e8a9102961464021844d06060d9c54480b70a5214ac2978a8f151628cc234846512fa2a1c035826d03060e5c38380910d722e2c0678037136502de193832315120c74542832913ca0174548814b0a321a74021844d038e0c0c05b8a95025a28cc09d897d00d603340c18dd1151d04ee1918327063a2a1419489e50086113434e805d1522052c28c81c708e611a45438a8b09ae0f8c3a7879309f9033634e81c700d6060c1cb8d9b01221d4478484db136502de1938323016e2a6402e80430c0e18642b6849f090e0f5400283a0816f0c9c18e8323150a0ca44f2805d1522052c28c83310c8a14b40bc405d80860ca4193832313ca0c7454280b7152a017431e864b15320cc40668a890a4604ec23c8a8e819b1134237846312fa2a2c1368537033501761938323016e2a54021844d03ca11bc235846312fa2a1c545826d09ae017433b859b0bc61ec423c878b151e0ea429884a280bb0c9c191804303ca118c545846b08de02dc54a856d0ace0c7419483710cea08bc288849b08f2108c547816b1ba600442988143136601740668a98845f0c9c19181e5113614020f2c327064602dc19489e51512148c23c816b864e0c8c54a869d008615b4226889b063a2a141818a8f02762a64312857b0b9617345458a7d0a620cb4130812d03ca28cc39389b28277133434e8043089a0ca4193832313ca071c18e8355150902de2ee8323064e226c30380b70cee08bc2c785b8816f0c9c191889b05a1010e191832711360ca44f2831d150a010c2a8855d0a3e148c5468a89016e2a64198813b152a181c1af8a931b3a1fcc3db85df0b3605aa1afc5ad02d7369433b413b864e0c7419180b715320ca44f280430a322a4428f8a8d0aa20f945198543039a139427489b3019b0b4c5438a850662116c3f587c8816f0c9c191832913ca010c28c8a910a3e2a3444d83a509ce13a454a89b300ba05ac549405d864e0c8c2ae889b06de098453e85cd0af5010e02180b7039a017431b84f880bb0c8c1938043016e033409d805d039a131c5438a9308ba0ca44f281c7063a2a141898a990662161c31d84e10cee2a3c31e85330d090d5619881b98a66376a02ec05d016e073202ec327063a0c8c19481b9084e010c09d80b7019a0c0c1b9836706c60174277858680bb2a342638a8513ca2a440a58a87152611740e389b3136e01745748a8f0e0e366c27087b70ea22a5476583550a5e1eac4be803106bd0d8e193832300862a1c09d8a9308ba02dc19489e5063a0c0c1b9836708260d920dcc3270646010c543813b1526117405b80cd11360ca44f2831d150a0c0c1b9836715163ab41b18a910372104c0e68365951e13a402e89b286c7073418985d30b2a161c31d86768627192c0ba867683732a34268845d038e052c29587a30ac61eec3858d731d962ba40c18a7712fa26dc03380491741062e08b8ac682770c9c191813b15320c9c191889b02d716fc2bd413b816e0734340813b016e010c191816b1576104c310416b864e0c741918a8506621a0454a84f90cee18f4310868309c61fc453a89b2827702dc06340cd86460c9c34d8a95018f18dc0e640b786460c9c18e8a85065227940dc85650a4e010c54381c7016e25f40638a33065e03343fb813b0316158c228816a83170c8c193831d150a0ca44f281b90aca2a1c34b8a99039e15042a38a8b02d22a3c1d483b716ed04ee2938327063a0c8c54284cb151e14f436040cd86060dcc385831303061afc033809101b9031e29381c70a86153c2a6854915222a645458a8f0c8a1a5c1988451027502de1918327063a2a1419489e50372149c0218a87038e0dc422f80b7018e26cc26c80cd1466153c2a6854915322a2c547869707523852066c5650a4e0cbc06680951516073c2a28a99151e1a5c0808b7e819b069c38986b70d721d3c1b180cc818f0ca4193832313ca0c745428043150e0dc405b845f0a4e071c0c58a33017e031c389847d0d722a5430180cd152609a42c08a768317149c2a1854f0a922a4454c8a8f0c8a1a5c198813b89961a12063c45f0aca149c0e38095017e2a2c35b81cf0a8a2a64547869709961d3a05bc565009b00c401b81431365010e19483270646279418e8a8506e20c0c026897d016e07340dc80c70302060c033806b1512010c0188143136e0e544fa86750849010e1918327063a2a1419489e5009a25f405b81cd0372062c29380431532153c0e78a3315160cbc0d384550e261ae43018a9d1526171c53e404386460c9c18e8a8506522794026897d016e07340dc818b0a4e04ec2a1853f14662a2c77180430e262a5435c86030afe2a4a09dc323064e0c74542832913ca02dc0e681b90a4e2a4432284ff064e0c741918a85066204ea0c5c1cd0a4e0d9451985430a9e2a4454c833103150d960e68527065e025454581cf0a7e2a64548818b8c8a05e627f813b8e8e1fd434340c7950a073429387011b7604ec0638a33065e02540b5ca8b039e257a063c527018d04ee38086b71b762a144f281b90a4e1afc51980c78a86153c54880c3818e2a6205bc323064e01344be832913ca0c74542830306ce159426384eb09be13b42698a95151e26cc16980c3012202dc1c1813700ce01ac3798a890d72180c54985ad07ae1092061c0c103021c1437881330f3203ec0e08a328183051409d40b78646)) (q (ReplayFast.packedGroup 6 0x2d3424480f903aa01d400a8857038e072c0e2802f005200b45c88b3b16b2083c7558a6701ca07f46ec800f015a02944a840f9922e000204fc49b177e2d342448075002a07240e381cb052e03e436e86df0dc21b34364871f0e62081403b829907b22e441fc802f00aa027c0388b20813f01d400a81cb038a03442088b3b013e10a45da407580ea2c12079ca3f06be2f6a03ac0230392071c03a8489169a1924079410b8a0e286203ac075166a2d6203ac02300ea0efc0e481cb007d01d601181c9038a37dc1d1839d1702001400c83f9169a2c8403a810b0942120a03ac1c9038e072c37586e70d921b0c36d8075007a076c55e447d8036013a23dc12313061892212c44313010d562348354884707240e58023078600fe769803e883315f45c844058d521ba408543e58d861b9a1e4ce5504850f1e2ca8da10bb609d456b43c58a7a144210bc56d1b8101de10b8076876f09bc11f8e9b04790e7e2a18e94873312ec182c487090608de1de8f150a7e08dc0e642f3860a0a0c3c2874505e5082e025820a872f14fc23181cc872b151420c438389ce2e121c0c57d1aa5044e14889bc81870a145328b1480ef07fc1ec80151cba0a64089805508de2b7c052807701850d961b3837304b10d8e2418361895607321afc31b031d0d762018e4686ab02ac4ec432d84e2088c1b4825885a31e343f8425f82ce29e40b6422f81aa02ca105c2731d7d07961a88a62833704540e0419984fe0b5c0e1418b95ba01a40cc417984863a7411e416b8d1616542ea415d88a20d820adc0a90d3d00e62f38039041504ee29d809b168d04c629683370d0e38b431741118a4a0c540c140cd866a14e40d440c384e60372060c5b51e2216e205fc4df039902de18e81c28117117c26c8037059603a43e6405d9d961b5c301404d89a20e246e14043864e0c8c18e832906e20c0c54289e5038e010c226856d00ba2a3428f80cd009a25f423a847308d211bc5498a8715162a2434e8389011626dc09f8143026200c43ce87690791022e1938323008601344be8473150e0174546846f15120e2423a8a930d3a0c0c1b8831d150a0ca44f280cd0a3e11340e3808b0f361e1c249408b864e0c8c021804d12fa11a45458473150e11d4549832913ca0174546851f089a071c18e8a8506060d9c29b85310a722a645478a330c32187c54a8a83058e0cac22d8d990f9609846cd8a7d0302029c060404d80ba010c19183270652279418e8a8506e20c0c1b380bf009a155c0458a8708d611942388a8915162a4c0358ae50a6e14c4136870715322a3c35c86190732187c54a809115060b1c060832b0f8d022e1b3830306520c8c193831d150a010c02e80bf13ca2a3428f844d011603040c087070f6e02dc549826d0bc902de1818329064e0c8c4f2805d151a147c18e8043017e0d9c542808b0182060438387790e0a1e1c1b8804d019a119c2368a8b151214dc295806b07122a645488797092a192c2cd85f70ced022e1b3830306e20ca41918327063a2a14021805d017e01342ab8567089a27940e3809101162a2c29b85310a562a645478a910c96186430f8a9515060b1c19580b7152611b42e38a89133a29f4035851104be05143e340b784da3662045c46308ce2a24549806b07022b92026c9e5019a2a3428f856d0116050c4d9804d0d3a2bfc549803708e22a1a026c56d089a071c0ae856300d61c2c544818108d603045438091009a0d72045c9e5151a147c22681c70062022c549869d0f3a158c35c870b0c0602dc0c0408b81762a344f2847108da2a1c1cf8a8901160e240358c3a817f02ec1b3830306e22a144f280cd151a147c2b6844d038e26dc09f8143006202fc549847108ce11b4543839f15162a240458389026201ac59480c30ac502fe4db83710ada050c018813f01f60c0c54280cd151a147c22681c70d3a04440358a8908d6118c5438a8b02621d3c35b878b017e28cc08b8aa1151d04c62988539151e045c519411184da2a3428f844d019e1b446cd8183028e28cc08b811109050336546851f0ada134426a84c9150e26cc547846b08e611c4544897d152603343278147031628ca066c7890e0d0176021832706460dc402e8a9308e211b454380cd09ae136454a89b3025b181c3d240cd86520c9c19189e500860174549846d1512148c23a897d00d6119c5458471150e15b4226831d150a0dc41818367009a030c3be812d0ed60e1c1e2840507520332096c36706060c8c193831d150a0ca44f28043089a0174549847512fa11b4544806b0a460dc42b68471150e013406184671516071c4f98607152a1a6c2b187910a56033654784791521030e385815b0306032405bc09101810176021856d089a0ca4193832313ca071c1b8869d00ba2a4428c80b708de11ac231897d150e2a2c29580c3151e132c1d4879b0ece01341e340c3864e0c8c02e8a91008602dc2318a8b0a5611ac543846f12fa0ca44f285190d3a11340e380c3152a135c3d187bb1d95030e193831d06462a1419489e500ba2a440618ae9008602dc2318a8b0a5611bc4be85190d3a11340e383710606186454c847b097e0cc468585611bb604c44d940c3864e0c8c02e8a91008602dc2318a8b0a5611ac543832913ca146434e844d038e0c7454287011b3636ec3a884d7152a186406140b7864e0c741918a850652) (ReplayFast.packedGroup 6 0x1c2e0e5870a8e1b17142c3470b83921fe2383c5c701691bee194868885eb19c417a468d801615e41288e668a27144c53f44b581da12d4412412d8df604b40eb85790a86153c383865506860c7417c81af0d191c264d587ff13a6207a077c8251062206c077883a8b3f20dc410859f107516862d088888e0f15e42a1854f0cb903b64bc80ed10611bee31c8b708deb18e42c646eb89ca1632374c6e908ce1a2c4fe46e98d161b7c09646e78af20bfc13b8657064e070a342c1d506ce2bba037c68500de228a0abc57902b2055c32e46df83ae15e42ea85d3086e0d34232825904e2162a099c2d302651b76627857d18c5192e006800b0c95193647588a08c97192c326816c8daf210c44d80e91041168644885a110f901be342806f10851a1636b80690d091b5e3fd806d109d1b26403828310111a262bc81590d111a16037880c8b47168c34246c383ae07546278c47040e2f9a037c7c100de2002360c801006e208235dc1d703aa09f402482228d47019c75246a180da1684752468982ae196a342c8ab0b3a22ba341c2e1072d192623a86488ceb07544098801101e202c1d48a368cdb23d423588f28ca309bc13b89f91411193e2f785890b0e09c42328a088c9315e4234863b014e175a179c32b05e518ee0eb857908d209cc2eb462f8d721e0c3db80cb085a0ffc6e745fd855e3c9a2f3c94b0a2a38aa2f0c03100b9173621b800b0af202d423a85d681af10dc005825101ae02d22e5c5ef03ae07542c4858707b6088a117c1d7001607541388223045e09622bbc57710ca025c3fe457781360254401455d999e10a4636455588ea001c5764537800e11d423880548a0b002c0588469017113f623685d6897b1a6446e88d510ce233c2fc84bc89a715e423184670b6909ce1398258882b1574081881c878f25b42c643978b1a11c42c4412d8d1604b21acccc909a6322a197c32f05220a4c65c432f96d2326a159c415074104ee1dd84eb0aed04b609d82b30c4218e4313800d065e0d1c57b812109de0cc41cb8483001a048431c812c86630034243432f8276188415986390c4e00342bc832f06ce0dcc18e8af70cba048429f84ef0b960732197c2b30c4205ac31981db8bd219fa09dc621056618e431385790276197418e85db0766368209dc6270af204ec1a385da82770acc32881d50c420a8431c862703ae18f457b80fb065e0cc42fe813b078e002c0ea892d11c2217c44b83291b4216bc1d988c90172076c04d8c7282770cc415986210c4e18f409d885f065213f209dc5fd0c4e18e457b80fb067a1a843f987f50f6e1c540d4809105d604ec19481c30332096c13e86330cfe166c2f08817012a249a198c1d50c420acc15086390c4e0034003800b0c7a272c43a887b107e219c198853306521a1c0e18dbb06b2218427ec1991b410d6612d8697066214140e583590ffa0a0443c432f801a189c310863915ee048407d82b30ca218f419781d70016260c02585cc865f13f449d887b120a24b44898535065e051c1d484cb034a129c3c6871089fb14dc2f384fd11e6155443645e790ea23ec2aac1470c5d13f600680070016132c2aa89cb10e20cc41d484fd0d0d1556265862f0d42051c3f888f70f1a2a822a8c15f12ed14de2a885550a6614dc2f38908878f0cf435087f50e2a06a404883c68803132c1d4845108021d3a317c5fd067a267a2d1c5a10b46250a304c1d5129a2592301c46900a9179e4918871125a132c35142b38af2188431c86570caa189c19f800d15ee0484277850d05660be42f2c3730b9717bc2e545cd81660f1a2e5c1d702d6368412c853f0b5310dc0e6414b92de052c0a388768acb1a7434d89408ac70d3c1a086568abf196c2a086568abb06442508103020e209a09dc85f108a04ec428455b8a762b24341404d8a7601322abc53d03991256277866b024e150c0e642d185a21252099c23109b61d04099452996c627c40ba42b985720ad40e1449389260a541498c348a3b0a6472e83d902ee319c10e808100b2146e16e8e6c8a030a641ec8177043a26e21e5c05b01a216ea0cac21d07b2065204fc3cb013d01ce11583ff00e513fe1a68dcc89fb1fc43c684a681df17fc077866c89d313a427e851d0a3e286a27ec4e9142e149457144e98a3614842918a2085eb0bd432b44d5814e3ad2269c291052e338a150c323054113462d6841c897b071402641db90fe076c43188b1114a04ee19c813a896b03a407588d4894b097401a8e7e809b115c28d804c8947146c268879d0ef21e5a24ac3370d110b4616884a4892731243968c6083731a5c0dc44818b5219f2211c6510cf90a8616f8609054104463a181108833137c23584b70399101626f84e109f10fae23681cc876b15f407a857a873714fc2a180b88723001415d847a86bf18cc0ba858d04fe088a17bc591190d083e24d8484831709940c541fd87d604163b887750df61ce408241c788ca11cc059409f877615ac1dc4075813e01d47148bae815b006417b40a589360e741cd83a2813f027c58280a500ea2ebc42b84bd16b200ac0128b911ce62cea052c075175e12f40568b58813f01d45d784bd16b2128400f80a480eb01d45828857013d01d603a8423175103e61e18023076a0fac25084f30722122424040ad894202960e481c50809027e4e4841880eb01d472e809f1702))))) (q (q (q (ReplayFast.packedGroup 6 0x75c13941bf82c604b42a48579037e3aec1a1865c8317101433f41638d16058a0c0c0ed1945058e01c80a9014e26520abc00d0016070c11686fb02d900e63a08039138504466238c5f05263192064c0c91d4a1b44486893112321ddc3cb40eb900a3a9446d4039825a00e408b866a80d715bc09685490af207945688656807304b42a4857903aa00e4035832101d618e4270811105420734300865706a23aec06b81c281d71d0c003805300d602164d687a680d700e43a1812d0a9201ac194808502ae03ac30c86130cfe058c20281cc81d700e4042815700d60ca43a1812d0a92104c075867f0c32058e2fa858681d704b401c854900d6104c19487430c0e063c003800b01d61d7404440eb8b5e161a042c0390aea01ae01c87430d12001c029812d03ae15e40ea8dd913fe0dcc1b8806a80731d0c0038053025a152400581d50072021c04280eb04f616c4236823f039a0dc4270851e81d703ac065c2770b1500ee0ea860f054900e60ea8039054a00e43a1800700a6032c0ea803b0542163201dc12d0a9200ec01c86010e86001c02980cb0af2195c32d8ebb0b16058c23c860e82c713840e685c70b9903ae00381628117075c0ea808a807300e407580070e86058e02981d703aa161c045c639148100e6003803b0e8604b42a4800b0af200e426e81cd08ce11b41d08479093e022c30886711cfa19743838eba811704b42bc800b0a9213740e6846708f20034303865b0caa1c1c6d4403981160894096854901da00e43098c3909c20fac03740398072022c11287410e86062c162800701da328c075805303ae15e40ea816306ce0da41a183510446195c33f85ad00de124c183416381da022c112812d0a92058c0e6846d00de30e20b1c12d0a922642075c03b0e8604b42a4800b06d606fc075827f04ea02d42338133839a04c6270858c81d700ec096854906d606fc3a1858709c2035c0e6408b8e8603ac045827704f6162a075c0390e86001c02988a110861b0409880cb03aa0a945fa80eb0d6a229a098c6d717e9022e3a1800700a604b40eb857903aa09040bc895506e219cc035c2230cae18642c6403980761d0c00380530e161d04096854903ae075431e882710561fe440d806b104209042cd808b104a0b04186803902f225541b886731052088c41d832b103e1a6436a82691d1100e612d827704de09ec40f89a1007220da045c1d5063e1b3c11e406b90561fe422f881b000e014c385806900d6032c40f89ab0586022a065c1d703aa0b6c367822280d71fe440d806904ca20ac22f800700a61c2c41281311356207c0358dd506d20dc431c81bf1cfa20e404888290d36032c35c82ee80d70dcc73e88290506314201dc743000e014c3a0812d0a92075c0ea814500d618e427081cd022200ec41387f910362094160830d026608941328069026226ac40f8581044609c441b837310461a7419987c7061203b42cf8607056504ce01d874300d604440ea8821026609042b7866f02c500ee3a1806b022204b43a0803b026615bc31981638c72001c02981630b5e25ac2c54163800e014c0ea88a111361b042b841338c3204b2088c12d03aa0a8430c856e8077152427081cd089a18e400380530e1600ec46788cb108e201437482c500d2022e57d820c807718e40a2800700a600ec045884d00d2202a045c54909c20734112806f08c611b418582cb089a1c2c29084d9011600dc0348c1901ea214442c82af0c32158442f408b861605143fd8817101e03a434e8ca30d92058c40a85190a5637240c0403b86160b2c003805303ae07540888521026200ec01b87ff0ff6088c074825b011504c60ea8c1917be0a445ee411186160b2c0eb88e5109a202c074826501172c6c6518c37055e1f1a035c1450e86001c029874103ae18f43a7875300d61e7c13f837105b605e4188808b121e20ac472884d1016233c03480e9194604cc61b408b8e821d0c31e81450e9e1d4c035800700a61e7c16d827f06e205e418881111072206442d875111ba099404541118e821d0c00380530c7a05143a7875300d61e7c15f82db04fe0dc40bc83110a421c2c34d84d7062a17f43fc870f104a0994179882902c620d4098883d0c9604442fd883a8bfb00dc3fd880501d2328c07a8133856204ca290c827100e212446580e90ea90c5607a8c1909ae1a6c38583150ff2206c22f820c862b0ac45574311800e014c0eb81d5113a22b445086d7113620843608bf117e62fdc14982b10c6101ae00380530e1607544498883110e207c3ff88410d360b4c01b845f041a21f40358240841b075c188826500d2033c5f085fd17c901ae2cd85af0b6222544448521062a1b54035820c8ea71d0c773475183aa206442d806b00d2246c4a988ac8e9f1d0c2c3474789b614ac2f347458856175a25ac26104da200a076c0ed096a211a088c83b0222206a3a1c12d0a9212323a0c12d0a921d04246c4df091a07323a0c12d023a075c1a482bd05ae1cc630e858c8567001c4f982b30cfd1cb62bc81e513de06f2197c32f1ad22b3c68f472783aa0a944198839104a20ac41d882f0bf60ea41978d688dd300c401d80371102201413e8dd48c5718ac1698aa68ab30d44277861b0ab1147e4b5858c825b04b43748ad50399062e424889d11ca23a4403845f01d6147c01b818a8e1f206c41080690ff1) (q (ReplayFast.packedGroup 6 0xd240cd4245802a0912166c34914d5038e07185bc8583006420842b38a7e182a140c31d084509e627281d284e718cc30783231575096e071812083bb090413b8e4e807f04ac01f41db89c20732096c00904aa02e206cc53f01ce182a062c34d068e047a045c5c90b0d01360c5881d105620c44e0883d009a20b2040c2c505a623ba03fc57d1a8d00e609680390116138426e86130c1e19c426f81d5135a0a7a01cc07f0bde01fc01c8091025a15e40e680d91346075c0ed407f9b4201fc040812c807301fc0968039010307442a289ce8073022c01c812d03ae002c2bc8081018a11b40e685570a8e03640ee89a307ce0bdc1a0891d04ea05fc12c40c5810201fc0968579018a073410bc46b0b15020603f8039025a002c2bc808102fe085c062815b0b15085e0058039010202e412b817f0d1a04b431e84750b8e0734293853d01b20a0417c81c3028a18e413c4081825a075c2bc8081039a036406289a303b70d043ea4081811602045f7857900160fcc00385ef0ba6175c347820d011207546398c7d18fe1d2c61941798af2175c23a817882f708ac63f407f825a01fc2a281cd08ce07440ba808a80ff1a2c01c812d001615e431e85db0ba609c42c089fd039a149c29e80d905020774139834105f2070c048817f028a08841598ba100fe05ea0c5c1c503922072045c3070d16096c0458039025a15e40c582c1059a085c0ed80c484b70d9c12d418b825a062c34583070af219546f68656826304c449a85f911b90c1e345812d0072022c18381dd059a1384184812d0072022c18381dd059a1384311833f148e2bda185c3ed08390c2616b8622859b002c2bc81cd06120b34139c1d704e50c2621b89eb02fd09ce1a0898a83bb04b42bc8545050209cc0ee43078d160b04255812c858315e432e80d9039a0b041b385e485e71a6434d894681170754152808a84f30acc0bdc86f123e28440bd408b825a022c0e882790a8e085c14086d90cfd0ace17982b3034e1c4c38a87830fea1a1c496894b127d0bce43888770a2a252c1f1842f0f010ace0e2835b067a0cd44968949127e23c422785e705b2136c41e411183aa044213cc12d091a022a098c5ff1269022e0458373141e162c2f6867f042e0734098812c811704b404584e304f20a0415942ef800e015429b82e581aa18ea13cc12d0116138c2bc86f503861a3c17281cd0a8a09e2172c68f0af20b041a082cd8baa119c2ed42c1810215e432b867f0bd6174c23185b883bb00e4096800d001614f40ee427981b209ce1a085da8117022c1398279038604b414081310567283c0e64281842e0c7406c425b8652096a13cc63905c9022e13c800700ae022c2c442798d1e0d9c139812d0c4613842f78b45039a19fc10b42738e6204b2137c4af130907764b980d8830b14ec0d4416380aa0db42348a3082b7137c23981cc81b304b42bc853d07550206096857902c602040e884df08e607342a381dd042d034e43488e7013622d2040c15b02c6034c06c812d0af202042c384e1039a03162a289fa8103056c0b180d301a209bc09680d90b5e085c0e684e10b1a0884271807d09ba00ec0768613010213a4263803100ce00e42028685129e256c37383030b8a0314469886711a2237c29c84bc818b001c1d081d5018a061464c8cb719610316415884d018a241a0c2c7cf030a1c0438286b71b9609cc43988bf124223e404d8539028e1afa139c389050109be2e4826e81a7034c4b5827b06e218e427c894e81a7056c0b1827306aa09bc069812d0b1616342d784e1042e0732139c16304f200e4096800b0a0a02e42a2827303990a06166891a84f309e42bc8bd701be11a42eb427b92d618e42c3427389c209ca0b1c12d02c6137c270800709c6014c139c16b0b1909be0eb85790856158c34781dd8b5e174a0b5c4df09c225ac202858706e2253a0b1c225007204b40eb800b03aa058c32f85af064e05fc0b5826f085608fc38b866f03a226142c58587040a18a413980f50afa34f40ee8d5484e726340ea8d1483bb0a4c1c581dc82ff02cc22485a882c7056c003800b03aa085c0e6816308da283404383250bd608fa0b1c217039a056c01c81d7001615e40b1868502fe118c059874484b715e432a85510cad05fe00581d502b6085c0b18007010e0c9411f86510399058e2bc837b0b69056e01c81d7001615e40ea824102b616c42d9821702fe058c0e684d30166175c2b1842a82ff058c0bf422d895e073210bc12d0af214f44d3417f83aa09040ad85b30af209e423789550abe07320b1c1d50482056c2d881630259056e0ea82410bd20754120812d0af203040ad85450bad05e62bb8871101e024c45e415b825a056c0e6816389c2137c2c3415b83aa09042bc85b5064e19440bc415790d6202404988b680d71bbc39f8d9b0fa605fc423885b059a214a01cc1570a1a04b40358163007215e426a888e80d7058c01c812d0a9211a40e6806b095a2e9a035c007025a152401c816308d206fc0e88395039a055c00585790a1e056410b84b102b601ac27f85d50b5e13440464157825a152401c815708d2073426e85a4837f0734271822c82af058c12d803906a204b45c581bf0a92001c1398bd705020db4110815684e7096c0b1803906a208343ad425b8072058c2bc865d068608344ca422d81ba036c13e836c841b) (ReplayFast.packedGroup 6 0x183c191867d053e16b444c4181930e0ee401c857900160fdc281852b03020c7c2b6813b001a001c0eb81d5054a12ac241892f09ce0a0c0c485170c420d2c15e82d700ae394c38485708313263c4734181930e0ee401c82a711e623dc0c08537075212ac47d41818ada00340a7c49906c504ee01c82a7001a002c2bc83b10aea04ec124814f030206241f985d70bb611b42a08ebb039a0c3c5d1852b090612641ac41898302053c2ba83b10072003400581d50a7e0acc11f8483174612642958795054a157c46b882510ce04046694181876211040a7800d0aea00e409d82490302120c1d8857908760a9c00583f3016a0c3c13c846f11e623dc47d81cd0752126429b418180160e6a0a7c3b10aea053c1f6813b08f2092400685790bae11b41b1414f876226742ba853d001a04ec1d681cd1746002c2bc83f303a208dc23c80070b0e16342f8814f010a05ac06f8089031206020a7c3b10aea14f423c800d02760eb40e684ad133a002c2bc83f303a208dc27c8007174613cc02981bf03ea05c467a8cd3029e31da0fac1f503010eb6005857908620fca11bc00b09c208fc29e84e1039a09242bc83ed09f904ee2ba83b100720a9c005857903aa08dc09d853d075a0fcc2ab84e107ce0ddc2b045578aea04ec00583b10af20eb41f9857f0eba155a2bfc4ab02750eb601c82a7046e15d409d853d08f223e4006800700660ec40eb82b303a210c447a88f3039a0e242548d370afa358a09dc575076200341d6813b0a7e10c4290cceb039904ee29083ad0af2275c09d45618482227c6888d410456314209dc23700720a9c47b88fb0aea0eb409d88f3075234f2290c575075a04ec01c82a7046e23ec45b83b1001a002c2bc81d50a8217441f988f7090609e427388f3094a0ddc1d48a370867090444f43ad80720a9c11b88b70aea0ec4006800b0af218842a085d10b8e0fcc24182790b0d08de11b83ad0866188400583b10af20fcc290803913d215fc2b085ad0c6619da2b0c3bd00720a9c2b78039063e167c32085611271167e49d83a9122510ce1d682370aea0ec42908039001a14fc15984830b3e232432088c70b4a139c30381cd0cee119c21945a5875a08dc310459f8aea0ec429f800d0906117c21881cd09ce022a1d6c5750762148401c800d000e14f423c80330926167c15981d1075a10c40e684e10115167e2ba83b10072002c2bc83f306020ee42bbc3b5063d156e23685d2846f15d41d88521001a001c0058579046e11e401984930ab60fcc1b186190eb9156e01c8479056617440e883ad917622fc1c488b8846f15d401c8541076200340058579090608dc18f830f07e61744460845f075a22e222fc46508bd0c3e01c8575001a120c11b831f0ab60ec40ea83ed04f215dc2528377061e14641aa8241045623aa2bbc0390aea00342418237063e075424c82a50abe24ba187c03903aa12941bb851906aa090418745758762158e006800b0af204a21d8c039001a0ec44c683cd0a1234f4006848509ba10921e6c03914250ec62908039054e00341d88485131a34fc1e688f711fa13ec1f18d0511ea25ec13c83b8879b0034243848509ba00e418f897b079a0ee21d8c0390a22150429e897b0a4200e415383b1127623ec32089391536158a2b0c039054e240c48883a9063d0ec62908039054e2a6c2b1856f0762158448143b180720a9c290856f076235a433086d91acd15be47b892d0c8224aa2b1c0390db219da2b0c3b1063d157e4ac855b83aa34421acc1d5054a0034003800b119a272c47d8a7102020d622a8c57d063d14de0ea82a500720a9c18f832f119914ae0068ba3095a1e54090452180723512094c4850252121a28fc1d71d5914666a085cf19f910161498404883b08ec20e4513835e07321b1c3630a061212143c2f1050d10ce2c981e6882310cc208407981ca12e40db80788a1f11d405a423f8b2e0fcc1fa8431095d043e087812681c308fc4ee824080f7039403c404584fa11bc03d804501c114364f3867d06461fb227fccbb19260bc4659431f9a7a2b4c67c42438bb20c7c121447f893611fa26dc0a900a513563f68eb316c109de13b8ae68583074416044d1802e37e2260c22b052e1c721f2c10d07ca0102116c4c104590f9e2c9840b0aae0f9a264c0391b5d12f62c7841d0e5217a438b8235018112c659a84bf0912396c243443f8eea10fa257c5030399129620581cc892736dc67b417b986605ec639448d87f6169a238c4e10b0d117e27281cc874b120c243857b153618cc24c85bf074a0f6c2c3445580723692227c6ab0d661c8c21fc7611d0d06f62a48117037906e62718556816f0d0405b4049899606e2007c0450092209400741a58a720692217c061017107ee16b81fa88470ad4741441d8b1e2a92208c43f03991016178866109f61f72021c0430cf10fae21e81cc87bf00744df43ab83ba01521d0c01d14a10e5614887bd14ad0e3e7398de10556081439e438b87f639641c78489077e14a21bdc54d0f290db62f8858886b713941d2411b8692046a1aacc4118a20bc462e4343971a373a0fdc27103f6088a195c2bb024d0c5631981250b1a11c41ef43118992144a01fc01f007d0c3619e855a85a314cc16842298b1e08a2098c48902610c2632785ca860f115425242f98a9e258a0c2c33d03090bde24d8e3e8337))) (q (q (ReplayFast.packedGroup 6 0x40c20a8832828310e401b411f809201a400684bf0281040625981cc812f0b5c2c64037809201a400680970202159c74a8037023e048201bc03701e9047e006811f0c3a1cda01bc069012e040421a846508d2012409d8039054e0c3c01b82b10aa2238a0a3c471039905061bd8120812f025c080c069020207442a2826f0895040601c8069001a1422062c8fb0202272a04bc069009204ec2348465012e031413a81410c3600dc30c81f501e900de003805300720a9c006800b046e2ffc53888f3006e20220a0c73700d1031603484670af2175204bc06908ce15e475d85d48093012475d80690a9a06ec08b819b0c4d012604b8069009210c41f580f509c613b41dd809b8afa33e2024c039054e01a40628049012e31c40ab809508d2026a062c069079a025c09d803903aa03d46738149141608dc3958550809301a401c8049018a034e4c6831e818b110c21a809a8093075c03485c9007217441b283cd054e0034003800b0af207544e588fd120a23fc0e2852f067a034c0a083f90a2a1164062804910120d0c6e7863f0f76240c3bd867d0812019c060414180720a9c0a0806881a700e41538069001a002c00389cb01a6050647a8463012a026a069c039054e01a42e88905067a07142e488ff079a23f428a84590092034c40440498ba22414234820b013623cc2a2804911f5034e01c82a703ae0d9403485c911fe03141e688fd0a2a0fe42978097001a2e8c284842503a223cc0fc83c11a1205d411440c58072166c2ce867d1205026e0e6844b09c613b41dd409780d200e40068ba3012a073404b84310a21025e034800d174602540e6846300720a9c005857903aa3c3424280c50296026c04b80d316ca377416e8f1309a6212c42186a50a31034e4668867029a236204dc13b00720a9c0ea8b9f1a3a345c27d88fc812f04ec01c82a70522025c17888fd09f632a204bc039195d02560068e2680d304ec01c81d5012a01a40a0809b173e0bc404b82d110e2051c4288ddd11a60a44657409b8282034c04d80391a020754673813b054e00344bf814911a62d9428d856f09721c620a4c291191d050604a803902820c7c034813b029231c42148cfa829300e41788d5d0852320a0a0c97b01a701a404a809b027600e4069814105e23574641842915a61f7c72881cc8283034c01c80690a22026c0068ba3018a07340348095013600e46388cfb08520c7c1dc8de7079e05e4595814081a700e40348511012e249404a813b001a12142438d0100720034003800b0c8a190c496892b0c3e2d94262828311a5025e492809501360534062887080d315e400583f7013601a40dc818902f501a62bc800b07ee0fcc04a809b0072075c0ea856d081a11b4237840b08d609041aa83b9063e1d6c1b28b2b073e174c0c6834f045e0bbc6d584bf0cea2154034864c812b026c01c82a7001615e40ea88f702920fcc1fb8095116e034c0d2817b081a102c04b8432834b0524005857907ee02542a085da82f700345d181cc812f08941de800b0af20fcc0ea840d08de102c23580970ce9034e00581d50372138c1f3840d08de0904404889f012f025c0bd40958af2002c0a483f707e600e415388f70136075c0ea8365076e227c04a85d301a611b40dc4095801a002c01c82a7000e0e7c4e581d50a820d3c1068ba310120ddc252809502f5052601c81490a2208fc2a081a501a7034c31341a5829200e428885411329052613c809b0662138c0a48547039a06942718a0903990696595834f0c3208bc1cb414981360cc42718039054e23f447b800d0016001c13c89cb0a7224144ca833d165636743fa8715027e03ec0eb8365067a00e415381a50292078a13cc2d1013603160068279022e121a04dc579013609d406285da85a300e42a18510818b00340eb8579018a264a13ac00d1d7604840c0c61f023d03fe2ed80d383ae15e41b28b2b0766174a04dc18100720a9c0068007001615e413c80d314e2272c04d88fd0a2208fc2a088fb120a040426785db061e0b44471409b801a002c01c82a704f2001c4e588f701fe22dc04d8c8318e213ec63e40ff89e600340058039054e09e400389cb03ae0d9418788e301fe09d40068cc518d610a41be8cc284eb052c0f1cdd91095034e13c8181027600e400681e309e608dc069830f01ea0ac44738869029a33ec13a8c70861f075c18740d3846e0034279848704f204ec2bc80f505620d641788c710b82034a1acc4f304f200e40068d5d190634040a6887104eb0df4214831e846f04ec01c8cbf05e233720f1c2790302078c6378237047e249443b8095102a09d404d88c284eb15e413a8ab7041909d659581d706ca04ec01c82a703aa09d41d98259171e26d211fc039078908de0c08039001a075c2bc8487077a144418f8541132a0d9459585d3076608dc2be855c846f0034003800b12461314496882f099e0b420f1c279030204ec01c81d70af208dc28885670a8214f40f1823f03e90c3e28b8ad6846f09e400681d70af2121c41a887701fe23b428b861f046d09e600689e3174e121a11fc517046f2b5c2ed41898a82075c4ca8365165606242e941f582060ac420a89ba83130ecc31341818af2002c1fb83f30a0606040e98007039a11bc02981d508da075c2c5832d141106062bc800b07e600e400681d50302126424184e10c26) (ReplayFast.packedGroup 6 0x1542053c0a7015202ac01c806901ea0ee42a840ab83aa13ac1ee84df03f61892053c0690072029c31c83970b1a07341e880d2814f02a401b825704a201a401c8007001615e40ea81c3015e029c06681cd0bde283c23589dd0182090428c80ab0b41033605480cd0c6e1632066c4eb09be16242e38620815f02a401b8257001a075c00580b3018a073405782bd096618dc09084ed0b1903162398a0e815f18dc05485890b1a171c0ad8626815703d4034813b007202ac10385890b1613ac0e683db1362301a054c579015203142eb40ab80d204ec01c81d5173e339a054c0f500d200e406280a9077a1542054c03700d202bc11b80a90156040201dc32300750316034803701ea02e601c84470aa102be01b80ab00d200e4057898d088e0c7a057c0fb006e002c39680b8815700dc0348039001602ac05c844501a502ae2bc8d808153002c233850e80d300dc01c82a7001a002c03480ab0d2202bc2e681cd015223fc2e280b903ca12cc2ac8624815300e4153806901561a4401b80af0b9a07341c188f9098e238c45b8333012204ec0068007001615e42ee82610bae11041e688fd01ea0ac40f98885018a2024054827d139614bc0d4811f0e2218e416d8dcb12022a0446640c580720a9c03488e3027600dc05785790bba175c22080ab0d2217340e68383079a03d415888fd0d3a23e4349800b0176072c23085bb062212cc47d40af827600e4153806911c600dc12880ab0d2602bc312863903860c0c06685c711fe1a74062814b014e20240e58091020e221416186a7055e03d2083c5e11ba9033601c82a7006e0314053880901561a4403480af0c4a00342ac81cd0296174447b88fb0a62171c47f845301221e0c317815d0cd9031601c82a70156174447b80af11f614c434880690c4a238c01b8091001a001c00589cb066a041c0d487130f06057447984eb038e0732057c039054e02ac2e888f70b8e23fc229869d0d2201a4471803701220034003800b0c32240416380af139602cc0e28539066a056c479845b09ae1f243e9877f0d6e1e8c21681a707c213d428888fc815f0be4055c039054e01a44718037001a001c0058579120a189c311869702820cdc31c88b704a2095c0e183030156029c0de80af101229c447b85d31b3e1604442870b058a1fdc1348df2815700e41538905028222dc03486230c4e13844718337006e024409d800d000e002c4e5817f0a7602ac6ce88f70fea1c5407a82b1019901a601b809100720a9c006800703ae002c062835702a22404034861f0da624144e581410a7622dc6ce82570fe21fd438a818501f60af416c8a7514e1054601c82a70c3605444824069818a00e415386290c4201a42e885c5116e098447f40698c52188434980c5006e00e415381d70016055c03482bd01720b5c2e3888504d623fa0abc039054e23dc31486210d2223ec26680c5006e0244006800b01f605d44798157029604840e384ed0399055e2bc88b70bae09742c18884829700dc01c82a70b8e029c47f826d1011031601c82a7001a001c0058157120a187c30d88fb120203141668a7102f2079407d84cd0d2200dc0488039054e17340e6814b11ee05d44c388f282eb14c41d4815d0f1e129a0a5c1c903ca03ec34d803700720a9c22085c501520f3447f880911fa11840a5831111e6139447c40c580720a9c0ab89050c36240430f88fb099a00dc349800d0016031457b812102ea02e405885c50d7616220bac03700720a9c00585d10b8e23dc05988ff0d76114c44282fd0ae50316006800b00720a9c00389cb02ae241430d89010d36187c47d8037012204ec15f82d905aa29c406288cd02ea0ce445b81798ba2171c47b88ff08a60dba0bac535038a06a438886b70de21d24146879882af00dc048813b00720a9c006800703ae002c3408697028222dc12b81511202188436989cb038a14ec19e8d9d0fe21fd46dd8dcb0e2a061407d82bd057e0b6416a874914e22334147819c82a300dc01c82a7028222dc12b8091001a001c00586390c3a2bdc47d80fb0a6605440db89cb067a2d1a0a8c681006e00e4006800b0af2121c241851109ce10441f9855b095d0506340803700720a9c2bc8249067617342ed844108920f340e688fd0a5a36743f88dcb0c6e00e415380370892073400680070016240431084e3046229c208fc039054e238c45b8339006e024409d800d000e002c0ea81a90e221c4c378873504960ab40f988850d7636e43a68a7080d3075c0f283490c4218e415e4049853e184a01bc039054e05440a0806903a2151401b8431039a1384024808b116d012601c82a702a205040348545006e10c40e684e103a2001c0058049001a29c408f88f31202188c2e288ff04c2052a08fc04900720a9c003800b001a054453880690282074447984d9023e2e9c4e58545006e187c187861d120a22dc480833b0a760b4c2188d9d039a1fc426e8dcb11f218b454085f70fa22ecc4664151806e00e4005857906ea15da0a0c03700d210f401b804900d200e4153800d000e002c3ca818b0282158c24184f30566117c0ab88fb139623d406288f30a6a115c0248039054e001c005800d14e2133c08f80f519ae32fc5ae802f0d561be40a885230cc9055e01c814101a50316006800700160314538414d85ae16220a5c45d06dd052631b86248207)) (q (ReplayFast.packedGroup 6 0x22406f806903aa090406380af8112001c005846312e9025605784d3012902be04480df018e01a204ac089006e001c233846308d2377c0814089811201ac0498007012a151403484e1039a11a402984670c72075c0ea8373148102260358093000e02542a2806909c20734234805308c6119c005818f011202a613d858a812b01ac0498069001e00dc005857904b606bc0ac80951e1a031a04ac06900d6024c007803704b60034091861b035e038c1dd844b08ce1b7a035c06903a201ac50a409380d213bc007803700720034003800b0af202542a28117039a119c23184690126021c0b280af09a616e418e80a8815f002c0078095022e00dc006809302ce059403484ef0a8a0734231846912b60a040378007001615140e6846308d2021c233800f1daa03ba049c06909de02542a281cd08d2118c233800f022e00dc006800b0af202bc0b78093030e0c941948321009a11e42dc861518b21824036409380d213bc04a8545039a11a42318639000e002c0ea8093031e02241d58142812701a431c899b09de02542a281cd08c6119c2bc81d50b72024c065823c812701a427780950a8a0734233846301a6166c0078117015e11a42268119000e15ac31c8067028600c4049880b1022203440286c9071234ea049c1cb01261744064826d0e4903264988945121a21e448c86970a76128a049c0c9019e21e404988c4815f01a427780950a8a0734233800f022e00dc01c8579015d025603484ef02020734035c06b012a0c6c06f4101820200dc01c800700160754233846308d20154083811f179207746ef87db009a31640368eed0c11048644e889f11460a0c48a406d900a226c03688d0823f00340698482819f12d42f187bb0c2e1dec067880b10221e5c4064107800e0404234805508c6119c005857903aa021c08384d30b720c9c52a4107801e001c005846308d2021c23383bb006e00e400681d70af20754120806f01de19f418e816502da06ac18983650ba903be0ea824103ae03ba081c06f009a3162080c98300d103be02686dc81bf003c01b800d001606bc29f816681a7118c2338069007215e4269860703cd02560078037007200340d7806b024e0cfc17d40818262020446a408d85ae1e7a034c069001e12b404680950b0d029e2d5816e80d3025405380ab00d601a2053c095014e151403440cd86d60dcc17d40af8636057c17d8997068a1752054c95506d60bea053c6210612073a04ac1d108ca261c0e78620807700ec14f4081826224d42fd8932801f020400781d1017201ac50a862106962bdc2e2814c8103003c0e886270c4a152c50a400f812a003c3138081012a003c2bc87b90c4216042ea40818b1a19ac04040958102025405384ef0b19029e00780810a9602540538369000e07343018daa814f029c31282d915ed029e27782e305de073204ac081012a073c277870c812b0204170856d027d0206040800f0b0e02362e2862081030234040800f077600e400381d7001615e431c8581012a118c23480531baa25ac1b985b9011219f40268c170afa30b2046c00f01020eec01c800703ae002c2bc8031015e029c31c8581012a37544b5846308d20dcc28b85b9011219f402685cd011a33942be8cd0814f0204018800f0f3e0b5c3124081814e020400780a90b1a18e404a8af7068e1412054c0a703ae020401b81b10dea0af204ac00d012a1482053c00f0b1617143134081800e015c0408709001e0eec0eb80a70152040c601857d17f902a634f8626814f162c233800f017201ac0e685c50fc50236313869f02050206007803903ae11a406f836b06e6145c17d806b02920732035c037001a002c29f854d02dd003e2a2800f026627b4007c24f001d01362bc85b90b460e4a007c00f014e001c2a28037007200340eb800b03aa01340e6846708c611a4029832d04f6161c04486391b720dac1b981c105f62e1a026c4dd09c2131c2b6800f014e001c2a28037028a00e4006800b03aa02a43cf803100a6161c0df8067009a07041b3829f0c2619ec066825f01da034c04684e9129e01ac2cd808101dd033601b800d01170564242404d8072151427080a90f3e161c2e28007014e15b402981bf00ce087c045803109ba003c00681d5019a04041b3829f0c2619ec0268ded0909013626e84e1098e00dc0a2800d0016059c07680d309d201340358081810204da080c037001a001c00581c305fe0c6c0b3808d01a712a456140cd806e0034005816506a60332054c4e10ada029c003856b0a8a00dc006800b06d20de41b880ab038205bc0b2818f0442037c2c385e902d60c2c044400f814e001c2a28037007200340eb800b03aa37a428b861d01720b5c0b78165044600c42c38467039a08b40aa84c709c62b0c02984f91792183c42e80f50afa0cbc467800f11ba234422b82d31649029e01b800d000e075c00581d50152145c30e80b9014e034c16b822315ee136c2b48367170d034e39880a98a8a001c054816301a616042e2862281a7151421b81468153151405484e10b5102a605487a6819b061c0e1404d906204c402640a98c7202a205cc0ab067e2bda057c1d703aa09c40458639044502ae01c836906e20bea054c70d0c45029e2a284e300d312740e6403781ea01a401b80b9014e03d4034803915b61542053c0f500d200e405381cd1ca2) (ReplayFast.packedGroup 6 0x18e40e189dd097a090433b805d809a308201ac03101ae024400785790bae22443ff805d0ffe2244018857903aa1c2423588890d4200d4034859b0d460302034c00700160754070403b801a00c42b68dab05c61a0a006c0310bde00ec018800f006e00340eb85790ba6175c1a7806903560964138806b024618641cb40359042200401a887c80d700c430d839680d300ec01b800d0302096a025c00f006e00e4006800703ae002c2bc85d30bae0d941a782fb085605946ef818e809317bc018403b897e003401d81270092003c018800b0be611d405981d715ae00c40078a088093003401d812705b200c400785790ba6186c184403b806215b401d804906f2050a024c00f006e06b40d5803103ae0964504403b822e00dc0d681150356003c1de8031006e00e400381d70af218942aa86490bae0d9412c842b04e20bbc2358ddf0b72063c33e806a806300dc0068031009600ec0248069024e04e428940698092012c018866b0c490126024800f0af201a407f406b80de03ba034c03105b200ec01b800d03ae002c1a582bd027204540e6854102de059c0448384807700ec01884ef09da0f1a025c031001e00dc01c800d001615e427181cd0a9214f42a3816f132e176a024c031001e00dc01c800d0016012427181cd0a9214f4217899702dd01260188037001a012427681cd036601ac025810f027901260188049006e00340058085011618e427781cd0a4e01a40d9806b02de1aec2a0800f006e10bc03e809103ae189c1a3841f057a0c0c19080fb012e1a6405780bf011a21b448988f30c820c32045c0850062003c01b800d03ae002c312862105b20d2c15e8bdb03562ae46f7854102ca107c0e681870272024a042c085011602e4312408b810a02ac0078031006e2ae46f786210d76171c2c54085811202ac04880310092003c01b8145007213bc0e68527010a06cc2c0842f0682265c2e3831705f60c0c18c808b017203ec04b8699015e02fc04688cf10da244c44380a9114102fe0078037028a24b443888d3111602a445240af806e051443a893b11ae22a444680a9838a068c19e82c904c638ba04bc00f1256244449c808d899605d2045c031001a1252044c0390199021600780370072002c2bc81b3016610bc4cb854116a100ee0e68037001a042a018c031007600dc00684850a0e076c24140818a82189a01dc00d09ce00ec50c81cc807700dc2738507039900c6024803703ae022404b834900620af416b82d5007606cc0e680850dd60202042c611195a1bac01b800d011603b201dcde90d3e1882018c09705560224024800f006e002c2bc81ab023a0ef415b80310c1e00ec0408085195a03b40ac83f701ea32b4007808d015e0a4405488d317da30bc2148c30815f075468d40a9840e1cf2046c57d1ad102160188097006e02240d781cd023a0f7427840318112025c01b81af023a0adc0e684c7001e03ec02482f303aa139404682a510ba17dc042803110ae02bc3158833105e20ac41d80a9103502be179800f1252216c49b890f128e02a629885250801023604b8037011206bc0e684c7001e04741de81ab0692012400381d50c221c9c046820d05d6014c3848571015102360078097011204741de80490c221c9c01b81af039a131c0d580fb000e15e40ea85d7011a015c0578bd7059e26ac09a85710de6234c45988050d720c1a046c00f012e022408e83bd009218443938037035e073426381ab01f60d240a2800703aa02340cc827f0062014c06e8067030e02a419782cb10aa04d4074870302f902a6007892f11a6237446782d308a22c9204bc3a7039a12ac312407d83aa0c9403e89cc8113003c01b8039001a002c2bc809702ce05bc4cb831b01120bea04bc0970a7a0d8204bc03704b6025c0548624816f0a4450140a9806e00340eb800b0151025e64e803704b600340eb800b0c4a02e428b81650c42061c1a5835b012e070a057c1d5054a003c1de8881135e0cba054c0b902ca18840c7834b06e20af204ac53d017d024e007803701b63a342174089868a176a034c037001a002c38d403b83aa00ea024c0690092024c04481cd0072261c04a800d130e12ac5d1849909e102262a785410111025627c86768127024c03486228127024c0248069015202543108549082502a657b811d0c41025601c837105aa184c33d40938092024c0348037007200340058165065219ec04a81cd0c42104c309862305aa12cc57b409580920224034853d0c41024e01c8966811300dc01c800d0016059c0b7832905f50126034800f006e00e4006800b06ce0da41b5867d011201240e680950126188204ac037001a002c2a0834502dd024e29e816f016e2bd2024c03906ce19ec24c803906ce19ec1b4806903aa0122044c03906ce19f40078351069a2bd2034c63300d101ae0078037001606cc0594069806e00e4006800b0cf60ca418e816502da150c0e684e119d5003e01b8039001a075c007806900d6024c04480df012a02a40e684e1018e038c091867b0cee0d9430d838c815302a40358093000e022403481d5012a0a8431c803903ae15e4233846308d202bc2dc805300de19dc33e860706e603b4111870917b902a60358093000e022404a80df007216bc193867b018e073423480530151031e31a8068812b022406f8069012a032426980c68193)))) (q (q (ReplayFast.packedGroup 6 0x1dd422a809900e230941d08cae8133357406b8ca880e310a4570404189f6365201ec03d00810076279801d00021b1c35486cd017a028404e83e3032201c40b88168807b0dfc69e837f18f60dfc04f8455007a35440548099192a039c653829118aa271c085876101d60ff473a410b8216147c21f8d528217355400a8d4681330c7c01b84fb194e3bbc06b873b0dfa1dcc04c403d86fe00f465340738fb21b2c03940eb80ee351a065c50b1e0a0b041f840af8c8e3632054c37f00c711546ab404786fe34f2020c37f1a2900f614883df183900ee02382530076002407380e5008209546f085bb19a6328c6288205017600b41e586a9007a3062020c0af007603940238de100a6334c10280631a8100ee023803b1ce637840228cd30556081469f80a918a202340378c19194634ec1e183e500821284362805309061d647408d40815300ec0238cd3005a02bc6f0820500a602a46a040af808e3442031ca2503bd011e61e80af008e039c0728e731bc201141558205006e018c065810a80c732bc66e82910985011e6f082051ce60aac01d80af008e018c01680eb0a3e1cf4079cca5089e32aa075c0af1bc2081473982ab008a042a023c0af1bc2081473982ab007601bc0298063005a011c39e8c38808f1abc70d87210522077c655403b808e03cc01d8047011102be0228117015e039c01b8d1d019739cc15580ca807b1b1401e40af84aa38440578d1301d604360298d1881d73c5c075844f022d02be78b80eb1ce60aac6638c970d5a1bb4502873b1c26302c68d80af0219045e0228d1682231ccc0e6404582220112069c4811c91032e178828901a61cec0c88773019604b208acd3d0e7a329a055c0ab1aa9044612a8e73032e11042cb8b9902c2360408d410f9c720ae2055c2530156085413981c28213007c0958108821732a439e8d3e80c71cf4644401181a2004451440459802018c2208255008a267205ac2911629011605a804503fd03be07280ee81db0394076410789f6041a00ac015082d041e07b86ff1b290416139867c8143007405040f381ca024a056c4b701e602b204ac3d50129040e073850b0251003e10a800e81f31acc07ac7650eea1d8407c4047897e0aec51e804701e9040624c89a481ff12fc27b80ef073e0caa023c047024503d625f839081e70f5420940ef897e121a076c2bb097e11ea075c023005a2fea02fc59700be26a4094814f095d03a66268aca81c705cc07840e1820a03da06fc3fd1b0a03da06ec6af0e421cec4de82911951036e148828681af0a441788a0281a70bc427d8af0819f07b448581ee819b1984246409982a6026457040cb884e2b82064c3fd145500f600f803c818f13ec3b740c58cc201b2042c0e7010903062448a44807b04ac01e40bf889e354a05cc6b30eea0ff472680f6816715f46a840b18afa34f2057c4a103c102a66be81de80eb1acc057406b80422faa01bc45519ce02c4054806b197e0f4c67a8cf9005a34045b7807500ee00dc6038c8f14c233fc0298cfd0fce293458880f11afe0ba4176822b044e123c0c182091b5902c601d806a815f1dd407b40ab849a084a054ccf708aa01ac67d80a919ce33d46808c110522271c3b087ad0f8a014c67e838b1de633fa054c06b19f600ec0548cbf005a113c0298cfc81530e6467c403b897e00ea04dc489162101b672c86bd0c0901ae676806b0afa0f4c67c40378092126c034827316c60f5c1ea8481006e025471f406b80da33a4681806b0b3212ec660899905623024103873d192101b6029809b00da33f2003c00709a1029600380f2813f001c5e34083800e020a04bc0071cc9024e003872e8123001c761408d800e35e2045c00713bd02260038de4810b001c599407d800e299a037c0070d6101b625d812f060900d625f80e5006901ae2be8d0680d302941e2865880bb0fec0c94059842207fc09285c30091014e0038eac809b06d4058404b800e18cc2bd835f0b1a0b5c76b4049800e15ea01dc00701ca0aec24386270af6150432985108073319c72e851b043a0a641ec81950a3a2c7c24b846f00b100de23f86591c862a6c2a081d2806b001c1d2403185563a0a007c273053e2aea006c01b013d002e10382b113a9001e0058031001e11ac003846f00a600342b68668801f00d400780490af2175c2e9834f00160b940184035801e0124005803107b611da005c0310bde0034018844d001e00dc00381d7001615e40ea85d7006a0cb43dc8271007602446ea83710c7202ac16d875d0b0e11cc0e3870b0072019c6ef808703ba05642cd804b009a177c75287b50ff229d440c404d8aca00c4226800f106e249c4a087471279012e48c8ea5101900e6018858707aa11cc005800f0af21d741f9844d0072075411e80c10cfa0134776804b00da1bdc090882d1232203448d826506dd012e08880ea806b00c4062803b006a017400785790bae0034018856713b61c24235804a80bb075c00785790ba6175c1a7803508560d9401880370072001c2c5846b1bbe16e433e805c806b00c4007800b0af200d410b83f2806b00d4007800b0062035c01c85790bae174c1a7800703aa01a4384846b024a16243af86390386277425e82410cee0134361806f0dee0c8430488d080d300c42c5846b0062035c01c800f0af2175c2e9834f000e002c0ea81250b12) (q (ReplayFast.packedGroup 6 0x26424d839d012a0bda059c10f148634e204cc49b08fe390404c849b1c8211fc017863d03c20364073837f0a22150c05f80b31a5e11f405e40bf83c2039c017849b1c8211fc1fc84f3017e030c01b800d08fa33b2061ca2b0f661dc205fc1e101ce00bc24d8e4107f2039405a80bf006e11f467740bf805e078407280e7093639041fc80b508fe18f4288854301b20dfc5158775017e030c23e8d28818702f468740bf83b202f469c8a2d199902f60968022816b0dfc00680dd13a200da052c02d1c6100be017845506fe11f401d8d56805f00bc22a8d34805f115424d8e5d005d02661f78048805f126c5b1802f009209cc00280d281070b9c0b6816f02e206440788283021101f60448c7480f7003402c8c7480f3005c02740778d2a03b2032c50b00ca039c07c840f019601da022c045004501d678b802280d70394080406181b634d2026c0df075e01d2025c061014a06ac2838101039a03540bf402f841e078400681f1012a012a010cb35097e03bc03c807b03561442006c09f06fe01f41bf857d1aa21154026802f0afa02c4010800d02ee319c11d828b1aae31ec6a38d53004e0fec50580b516fa113a006c0b10042005c017806b0afa01340418ecf051600345058e1b0c66335c15584bf0c49020e035808301ca02fc6a3404d8042005c280857d004202f401780b1002e003403584171c92126c073850d063e18541458a02805f008400b800d0436013401080b10afa005c01780530107003460e8cd70562199c14580c3091203d202dc01701d201360bb82330476016c02880d1009900862be8d5115d615f4041800d0132008462a80b901ce0412041c07f010603f62be80531aa503a610c829c8107166c00d800d1c92126c1d1846b084101f62be8ca6801b027c006806d8afa0dfc6a8400d8afa003400ec37f194d0036006807d0afa00741bf8d3d1a8e35546a9845509220a5403686611aad00762be800d06fe34f46538d55003a021422a829500420c7c501407d9d9e101c11d82db05460c8c051859101f900be0728096803b14740bb829901ca020a006c05308aa03fc2be800d06fe00846a38d5118aa329c08280e701d1003602a800d0afa006c6ab8d53004230746aa8d3d1aa2315465383ff052a02d450586b31406386c67c807d0eea0b9c0fb801d07d10086017802080a3087400880508043008460e40eb851603aa088c5930fc1043e0178e8a821b17bc3af410b802608741e4817680ab065402a4051802608740bb8c671caa01445ab82dd1439041667c831f020e355a02ac013043a05dc1ec8e5516ae015207fc099002608740bb8c671caa090c15182df0cc50266009821d02ee18cc72a836d177901de00d80650a16026412187db00ee05b203ec07d18f503e600d841681e70ac470e405183d639545ab805081d315f41bf8d510afa0dfc05c8c5481bb00bc0158cde814708ec767858f0145033e27980ee809b095c026407d99f201f466b40bd8836107205aca2b0fae0a1a051c5e9177101ae013806a813307bc30680cf04ee05b2035c02f00d5006600c811081170e1c07440778036135201dc03b004501ce0ec802280e30394258403d86fe34545e18023807a008c688403d804631cc011809f00e200f468980291a2e1acc3ba805d021901c603b80190116008c22a809f00ee006401e8a4f14961dd468b807300e101de029809f007a008c0148d171a321aac39180a1188501c639d8d1d1a36339c4b08286804711540388077004600f404f8c790146039c64a8c7d013230cc01680b8814700dc0298c7d1906026463f8a2d07f61dd45154099949231ba038c053013200f401480770046027c3598775016a35ac2148e190ede24542798c5f192a00dc03885950b6e121c25080a301fe338205ac0290d661dd469d805d1a7d026601e8077013e026405a8029149e1acc390873b0eea26f4148805d195102d652787210e7626f41488ca4814310a43ec4099949e1c8439d8a53137901de03b802280e739241fc81928047008c63b805300e600f401480230132028421480e7017a02d407c8d64816b01cc011803d014202d405ec029184e30a41fd81930eda1d5c3d4838b1856289c5fb40b5813a34ea050c023013202f469f407380a601cc04c849b1d2603d2039c053007a008c0508c19013210a4039808518a101ce0398d408143014c011809908aa35146a18d3f1a821984032850b0196165c1fa8ca318a20fe4260402381e603740118099007a04140508be918f20f0c28f8c7f01da03d46fd8c6f09121d8463486e501690416011800f8936003a079c0dd013e31f206ec023013200f406e810501ce00a435787210e76147c08980f2820b10a4073802912e2083a07ac633020a183a06ec03d0052027c06e40a18b2a18cc34582f5021e188a011c0a1013200f4640845505262fa40118c8300a631fc5378c3301ea021463c40f5822e31a2050c03d14b200f40858099085200a435980e7184603d46a6802900a60214050410b807a29640854117940e28ba085cd5b017a0262081c065020503ae0b880f0817b01942cb8102814329845368c5a813b10a41e18e2280e335ac0388d6e8133026467a809918ee026404f803d1a7e292c3ba807108aa351204cc09918e2026401e8be900461ab439c845518d2036c6414099807a027c01b80290d66) (ReplayFast.packedGroup 6 0x29a4244804109e62624653403986fe006468a800f00ca355418f8acd194d00ae00980568033002c039837f0032351c0078d55052600ac1028a5b13a900ae01c800a80330dfc00c8d51005631540058073194e287c14883fd14ae099c39084890ee6091c02040399bc201ca015c37f001601cc02c800900a2351c60e8ca7052200ac58a86e10e3e287c52b402b86fe122424880aa8033002c0ec80448017027c00c805906fe34b46a8800d056200ac68a800b1c360a4414980b10102351a005c37f001a345402c806d1aaa2574149873b001630740288e4518f5006600c857d1a5e305401f809500ee014463a807d1a6a00e40bb8b5f00da34ac1128d311a6603346fe805c80fb00fc575809480ef00642be8c15007e02540098d2f00b200b462580771a6a1acc3ba80391a560ff4064819300fa33b203bc595076900fe02c857d007e00b403680531a66297c245403f8afa006460a805900a2115469a8d2f18ea10a4016876f018e13cc67680691d2201b425580ad093d00660368059016a00640068d33007e34ac00d8ca1052a026c019403f80b202d400c800d005a00fc6258aeb0146029a037c295162d006604a857d1a6600b414986b31c3635ec6bf82ab040a01bc0298d3114be01dc695810d0031016602c8cd9013215f4665809900f7321401d406b9a5e024469a4059818601ac34a806b00b2030c04c8bff00a6336c04e82111bc231ba035c0a501850166061800d199611f466a404b80d6003c1bf84bf0c660c5431282d704460dcc154867d0c21005602c800d001e34ac22a800d1a6a0054029807b009631d403f800d1a6101fe006807f010d012e036845500c2012c010407b802a0034059807b00c23284694800d19da022c27d82f1020e02fc62784890fd102ce006837f1a5a10a4014876f010e13ec679407f86fe00a4696406d80fe01b2058c37f1a5a335c62a802b007d01fe03f80a986fe008c7398de100760aac10281151a2901fe006807f00b2332a03fc07f001a0dfc02c8d2c80ff003403f800f005a01646958053010e34c203fc07f00b2005203fc37f1aa200ec05a406d80fe014c1bf80a700da0e041bf807712d23c6466b40a786fe34bc6968ccb1a62025e0168086812b0dfc0d0407f801e0dfc03f8d2a81030dfc0078cb880df01bc25b8080810708ac4fb4005800a020a025c0050095024e0028b86811b0014053405f800a017a043c005089d01de002843e80df001450c4069800a121a019c00500650186002809680b700140494057800a3002028c005011901060028484807f001405c4007800a001a017c369005d00de03b8022802b00346974011843a2d142c585f1021500260378005800a00241bf80b080130024002800d06fe067a004c0050afa039c1bf8cf90152002400280b30056035a004c00508aa02cc158802b01ce0dfc27f8e56800b0024002801100d200da004cca100ae00440048d0d006e027c00a80b3005a1abc39d86ab0df2305422a8d2f0ec634d40208a73138a312c699805b18e900560738c05013e34bc01f80e7002a33c4059802d16be33cc1fd8e6f1c7a289c3558489077e34cc3d08528807f039c00a8cf1016600b407d8005187e027c697858507fa1aac699872301d2064c63a805300a1005604f80b301f600e2004c05701660044004800f1a660a546868015077e026c2a94015801e02cc002829b040a07b472a801505450026008803701ce34ac0048d0d19da0f0c62580b3000a038c735829a801300dc68683c3016600b40028009007e0a6c71e820507f207b40758086807f02cc1e180bb007d015e0088037012a34a201bc37f000a34b40278d1480230dfc0ec806100760044031401d81363072008c1d900c200ec073837f0c7a0c7c06080230166002400883e1006e13ec02b80e103fa109c00e8291016e02f400f8c1d1582315200ec1d90076007202bc1d900760dfc02b8ca68023018406081d9009200ec1bf8b6703b200ec1bf8ca703b200ec073837f0c7a0c7c01180b301f60a4405b83951aea007c1028a370402307415a80108183076401d804680c334a40ec80e701a632841bf8d2d0166281439d8bad00c1015e05980c10522032c06882b10afa0a1439d86e300161cf4102805706fe3072068c05301a20dfc69681d9071e008a068c0e703b20344069c09f006d034600781d9007634cc698809f08aa34bc2028d3481970dfc0ec80cb1a8e00ec69540cb88aa02cc073837f0afa341c3f28d708183011c0ec803b179d015e00283d91cba030402b40b381ca02cc061c09900762b1205ac57d1a5d02ce002804f014b0034665409986fe335a04ac00500d3013c01d402f86ce0d24101401580920b6c16f82d50b1216fc311400f86fe00bc04f809507f20294007800d01f20394073847d1a5e34e466680b319dd003e052809f1a7e003c052809507f2027c04c802f0c7a126c1bf801500d200dc180848501ca02d46668d39016700b44e84015801e029404a83f909360dfc0738015041e13cc1f48723166a02cc35540a58936397404a80990936029420c8df6817f13ec06140a5805e02541fc809f0132128424d800f017e0dfc05280cb1b160342052c10f014a34b2068cd2f19b232a40798c1e819713cc24280e7006e13ec1788d2f0f7e336205fc49b1669029608780a4817b0a1c1788a5c812b))) (q (q (ReplayFast.packedGroup 5 0x34340028c4b0012003c69983ff08aa34d40418297194100260028008800f00140048005000e1154000801b00aa016c010400980060dfc00f8d2c800f000c6944005813e0024028800508aa0082002c001008e006469d4003800e000c03080a88007001400380030046005c10884231795001e0038de1003a084401d4007803a00940028001000e002a012c47d0045001e0298c51000e350200fc0531a6234ac0038c4a803b0dfc00280011a79004e285831e801700140008d3a800f004c279800b009a027c0038d3e801715f4279800b19da142c0268d2e8027004c0058cf501de0002009ce9101de122402c802d14d1002e2be80131a52002c575803a8033014c02c8d41012e34fa005c01300163512009c57d0016014c0008019002600746b08d350806280434a8c24803b00042be801915d6004a00cc0010afa002c02981d9007634c4201807100d5002e00584fb0099004e03a8d0c8017002c2be8013000a321469740138076004604f8d2e8017019c0298001001635046698403005a38f450083bf183215f469480110089002e0008d3e800f0004002cf17006d00060058005007601e4000400380be01b2000c0010016001423e803a8003002c00384c9000a00ec0008059005a281439d8423006208441448e1b05ce255c14581e903da08e411a8003005e024a003c00100b2001401686ab0e46001c005803b042211f46a580130142378463c4013800a000422a8059140a1cec6a4800b000a00ec34a8c1b1a9e01640278e5f1d06000c1a382ab194a0a2408484930322142c0464001800a001c005803b0026014c34a821100b2001401680010eae002c00c8c1f06ba356200cc6ab0e460ff40c9808714f5004e005807b0009001e0058005007611f4629869504222f8c0248de10b2e2e246198c57013a3162002c37f000a315400c8007002500661bf800b0026006423e8d4680330064005869500250066036805906fe355460e801f00021b6c0378ca68027001400c800b00b20dfc0118c4500a2303c64d801f1ce60114155806d011e348a002c4550032002c02c837f1a2a00ac01280050026003c6aa8ca7052a00cc122801c80270dfc6a88d4707fa01b46aa8a27194d00161bf8025005635446ab80191a2a002c02c80030026006c35786b3183a351c653873b0eea032407b8e8319f213cc1558005051100961bf802b1aa2355c00c8d1500160164012801f18f63074009808919f20c7c27d80e1048a351a015c01906fe345400580590072009400f8c7b0056307201cc37f0072351c01f850b07c20dfc0818e9116f21224534403f86fe00e46a380191a2a33e418f81111aa6) (ReplayFast.packedGroup 3 0xa44008800b1aa900460008b35091203bc279837f00c6003422a80070cc2031405780131aa10036029837f1aa615f4004400b806a012a004c003000a31d41bf8d2d0052027c69784291a520004067876e800f001401e8003000a003463a837f1a5a00a40298d31194232146978015085234cc0038d2b003600cc359876f0eea13cc0508069015a312a003c05d1b06398a002c37f000e00340cf80070afa014c002837f000e003451b806308aa0024120800b1a8e003c6aa8ca70cc20a5c02182a5152d002e1bf8d3d06fe001462a80090806000404f80711aa10026003837f01f9001e02980031a62000c0088003000e)) (q (ReplayFast.packedGroup 1 0x11c1bf80630012009c0068455000e076400080ef09e6000c6a3800f1aaa0cbc3308a6f015e3154042831e80070004001837f08aa001c0ec8053194e) (ReplayFast.packedGroup 0 0x1215f4002837f18f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26471 : (runProg 6 (evenMask 217) (s26471,get4 s26471 0) p26471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h67 h74 h85 h89 h105 h110 h114 h116 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u121 := (R u123 (R u113 (R u105 Z2933 105) 113) 123)
  have u59 := (R u123 Z2999 123)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s26471 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3990,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z986 u67 67) u115 115),Z5127,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1936,(R Z6768 u89 89),Z1936,Z1936⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z289,Z4262,Z289,Z289⟩,⟨(R u96 Z1247 96),Z5423,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u105 (R Z2131 u97 97) 105),(R (R Z7115 u21 21) u85 85),(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,Z3211⟩,⟨⟨Z519,Z4542,Z519,Z519⟩,⟨(R (R Z1518 u85 85) u89 89),Z5966,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2319,(R (R Z7433 u21 21) u85 85),Z2319,Z2319⟩,Z3451⟩,⟨⟨Z694,Z4802,Z694,Z694⟩,⟨(R u96 Z1656 96),(R (R Z6353 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u116 Z2672 116),Z3682⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4062,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1035 116),Z5176,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1974 u110 110),(R (R Z6824 u21 21) u85 85),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩,⟨⟨(R Z323 u5 5),Z4330,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R Z1355 u89 89),Z5460,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2189,(R (R (R Z7215 u21 21) u74 74) u85 85),Z2189,Z2189⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z560 u67 67),Z4622,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1557 96),(R (R Z6053 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),(R Z7517 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3495⟩,⟨⟨Z742,Z4873,Z742,Z742⟩,⟨(R (R Z1761 u97 97) u114 114),Z6448,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z2750,Z3761⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4126,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R Z1144 u85 85),Z5230,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u119 Z2019 119),(R (R Z6934 u21 21) u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3109⟩,⟨⟨Z365,Z4398,Z365,Z365⟩,⟨(R u32 Z1414 32),Z5541,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u123 Z2232 123),Z7297,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3341⟩,⟨⟨Z616,Z4710,Z616,Z616⟩,⟨(R u96 Z1600 96),Z6138,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3566⟩,⟨⟨Z775,Z5055,Z775,Z775⟩,⟨Z1820,(R (R Z6482 u21 21) u85 85),Z1820,Z1820⟩,(R u119 Z2816 119),Z3847⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4190,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1210 32),Z5272,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),(R Z6989 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3163⟩,⟨⟨Z405,Z4466,Z405,Z405⟩,⟨(R u96 Z1456 96),Z5759,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R Z7348 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3417⟩,⟨⟨Z657,Z4759,Z657,Z657⟩,⟨(R u32 Z1639 32),(R Z6250 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2469 48),(R (R Z7681 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3641⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5077,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1871,Z6718,Z1871,Z1871⟩,(R (R Z2862 u52 52) u55 55),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,Z5143,Z1003,Z1003⟩,⟨Z1950,Z6783,Z1950,Z1950⟩,Z2985⟩,⟨⟨Z296,Z4278,Z296,Z296⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5434,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2136,(R (R (R Z7176 u21 21) u74 74) u85 85),Z2136,Z2136⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨(R Z533 u9 9),Z4566,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1523 32),(R (R Z5984 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 Z2338 105),Z7456,(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3456⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4807,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1723,Z6370,Z1723,Z1723⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3715⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4078,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1113,Z5185,Z1113,Z1113⟩,⟨Z1990,(R Z6834 u89 89),Z1990,Z1990⟩,Z3052⟩,⟨⟨Z335,Z4346,Z335,Z335⟩,⟨(R Z1359 u74 74),Z5468,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u105 Z2217 105),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3319⟩,⟨⟨Z565,Z4638,Z565,Z565⟩,⟨(R u96 Z1561 96),Z6063,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3512⟩,⟨⟨Z749,Z4910,Z749,Z749⟩,⟨Z1770,(R (R Z6453 u21 21) u85 85),Z1770,Z1770⟩,Z2768,Z3810⟩⟩,⟨⟨⟨Z184,Z4142,Z184,Z184⟩,⟨Z1148,Z5253,Z1148,Z1148⟩,⟨(R u119 Z2023 119),Z6956,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3133⟩,⟨⟨Z375,Z4418,Z375,Z375⟩,⟨(R u32 Z1424 32),Z5658,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),(R Z7309 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3375⟩,⟨⟨Z622,Z4726,Z622,Z622⟩,⟨(R u96 Z1604 96),(R Z6175 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),(R (R Z7644 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5060,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1844 u52 52),(R Z6516 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u119 Z2823 119),Z3858⟩⟩,⟨⟨⟨Z261,Z4206,Z261,Z261⟩,⟨(R u32 Z1218 32),Z5287,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3181⟩,⟨⟨Z471,Z4486,Z471,Z471⟩,⟨Z1473,Z5815,Z1473,Z1473⟩,⟨(R u112 Z2281 112),Z7401,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3424⟩,⟨⟨Z667,Z4763,Z667,Z667⟩,⟨(R u96 Z1644 96),Z6290,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R Z7702 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3656⟩,⟨⟨(R Z931 u114 114),Z5093,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6736 u21 21) u85 85),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u119 (R u116 Z2867 116) 119),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4022,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1019 116),Z5147,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1957,Z6798,Z1957,Z1957⟩,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨Z300,Z4298,Z300,Z300⟩,⟨Z1315,Z5438,Z1315,Z1315⟩,⟨Z2156,(R Z7192 u74 74),Z2156,Z2156⟩,(R u123 (R u119 Z3254 119) 123)⟩,⟨⟨Z539,Z4582,Z539,Z539⟩,⟨(R u32 Z1533 32),Z6012,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2345 u110 110),(R (R (R Z7501 u21 21) u85 85) u89 89),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3463⟩,⟨⟨Z724,Z4812,Z724,Z724⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6401 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2712 113),Z3724⟩⟩,⟨⟨⟨Z141,Z4094,Z141,Z141⟩,⟨Z1121,Z5208,Z1121,Z1121⟩,⟨(R u119 Z2006 119),Z6860,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R Z3078 u52 52)⟩,⟨⟨(R Z347 u67 67),Z4366,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1374,Z5480,Z1374,Z1374⟩,⟨Z2224,(R (R Z7238 u74 74) u89 89),Z2224,Z2224⟩,Z3326⟩,⟨⟨Z581,Z4658,Z581,Z581⟩,⟨(R u32 Z1576 32),Z6082,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2406 48),(R (R Z7573 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3528⟩,⟨⟨Z764,Z4932,Z764,Z764⟩,⟨(R u51 Z1782 51),(R (R Z6458 u21 21) u85 85),(R u51 Z1782 51),(R u51 Z1782 51)⟩,Z2776,Z3826⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4158,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u119 Z1184 119),Z5261,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2035 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3141⟩,⟨⟨Z380,Z4434,Z380,Z380⟩,⟨(R u32 Z1431 32),Z5727,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),Z7327,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3393⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4751,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2456 48),(R (R Z7652 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5065,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1852 116),Z6570,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u119 Z2833 119),Z3862⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4222,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1232 96),Z5304,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3191⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4510,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1485,Z5883,Z1485,Z1485⟩,⟨Z2292,Z7413,Z2292,Z2292⟩,Z3434⟩,⟨⟨Z671,Z4773,Z671,Z671⟩,⟨(R u96 Z1648 96),(R (R Z6304 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2483 112),Z7740,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3666⟩,⟨⟨Z936,Z5101,Z936,Z936⟩,⟨(R Z1919 u97 97),(R Z6750 u74 74),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u119 (R u116 Z2873 116) 119),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,Z5160,Z1029,Z1029⟩,⟨Z1966,(R (R (R Z6818 u21 21) u85 85) u89 89),Z1966,Z1966⟩,(R u123 Z3031 123)⟩,⟨⟨Z318,Z4314,Z318,Z318⟩,⟨Z1329,Z5442,Z1329,Z1329⟩,⟨(R u105 Z2165 105),(R Z7205 u74 74),(R u105 Z2165 105),(R u105 Z2165 105)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z548,Z4606,Z548,Z548⟩,⟨(R u96 Z1547 96),Z6030,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),(R (R Z7507 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3488⟩,⟨⟨Z738,Z4854,Z738,Z738⟩,⟨Z1753,Z6412,Z1753,Z1753⟩,(R u113 Z2724 113),Z3756⟩⟩,⟨⟨⟨Z160,Z4110,Z160,Z160⟩,⟨Z1139,Z5214,Z1139,Z1139⟩,⟨(R u119 Z2015 119),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u123 (R u116 Z3087 116) 123)⟩,⟨⟨(R Z352 u67 67),Z4382,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u123 Z1404 123),Z5505,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u105 Z2228 105),(R Z7262 u74 74),(R u105 Z2228 105),(R u105 Z2228 105)⟩,Z3333⟩,⟨⟨Z600,Z4686,Z600,Z600⟩,⟨(R u32 Z1580 32),Z6118,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),(R Z7579 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3559⟩,⟨⟨Z771,Z4964,Z771,Z771⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6464 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R Z2783 u114 114),Z3830⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4174,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1195 u85 85),Z5265,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2044 48),(R (R Z6977 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3155⟩,⟨⟨Z392,Z4450,Z392,Z392⟩,⟨(R u96 Z1445 96),Z5744,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),(R (R Z7335 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3399⟩,⟨⟨Z648,Z4755,Z648,Z648⟩,⟨(R u32 Z1630 32),(R (R Z6245 u21 21) u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2460 48),(R (R Z7662 u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3633⟩,⟨⟨Z883,Z5069,Z883,Z883⟩,⟨(R u116 Z1860 116),Z6686,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u119 (R Z2838 u115 115) 119),Z3868⟩⟩,⟨⟨⟨Z283,Z4238,Z283,Z283⟩,⟨(R u96 Z1241 96),Z5323,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u105 Z2110 105),(R (R Z7108 u21 21) u85 85),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3206⟩,⟨⟨(R Z485 u2 2),Z4526,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5954,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2311,(R (R Z7425 u21 21) u85 85),Z2311,Z2311⟩,Z3445⟩,⟨⟨Z679,Z4790,Z679,Z679⟩,⟨(R u96 Z1652 96),Z6318,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2517 113),Z3675⟩,⟨⟨(R Z957 u17 17),Z5107,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1924,(R Z6761 u74 74),Z1924,Z1924⟩,Z2958,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3994,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z988 u67 67) u115 115),Z5133,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1943,Z6770,Z1943,Z1943⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z292,Z4266,Z292,Z292⟩,⟨Z1255,Z5431,Z1255,Z1255⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R Z7117 u21 21) u85 85),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨Z522,Z4546,Z522,Z522⟩,⟨Z1519,Z5978,Z1519,Z1519⟩,⟨(R u105 Z2332 105),(R Z7434 u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3452⟩,⟨⟨Z695,Z4803,Z695,Z695⟩,⟨(R u96 Z1657 96),(R (R Z6354 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u116 Z2673 116),Z3684⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4066,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1036,Z5178,Z1036,Z1036⟩,⟨(R Z1975 u110 110),(R (R Z6826 u21 21) u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩,⟨⟨(R Z326 u5 5),Z4334,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5462,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2210 u41 41) u59 59),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z562 u67 67),Z4626,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1558 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),Z7536,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3496⟩,⟨⟨Z746,Z4875,Z746,Z746⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R (R Z6449 u21 21) u85 85) u89 89),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z2754,Z3762⟩⟩,⟨⟨⟨Z178,Z4130,Z178,Z178⟩,⟨(R Z1145 u85 85),Z5236,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u119 Z2020 119),(R (R Z6947 u21 21) u85 85),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3115⟩,⟨⟨Z366,Z4402,Z366,Z366⟩,⟨(R u32 Z1418 32),Z5543,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u123 Z2234 123),Z7298,(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3351⟩,⟨⟨(R Z617 u74 74),Z4714,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1601 96),Z6150,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3572⟩,⟨⟨Z777,Z5057,Z777,Z777⟩,⟨Z1822,(R (R Z6484 u21 21) u85 85),Z1822,Z1822⟩,(R u119 Z2817 119),Z3848⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4194,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1212 32),Z5277,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),Z7004,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3166⟩,⟨⟨(R u65 Z443 65),Z4470,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1458 96),Z5800,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R Z7350 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3418⟩,⟨⟨Z660,Z4760,Z660,Z660⟩,⟨(R u32 Z1640 32),Z6274,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2471 48),(R Z7688 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3644⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5083,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1873,(R (R Z6719 u21 21) u85 85),Z1873,Z1873⟩,(R Z2864 u55 55),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4010,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1014 u52 52),Z5144,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1953,(R (R Z6794 u21 21) u85 85),Z1953,Z1953⟩,Z2988⟩,⟨⟨Z297,Z4282,Z297,Z297⟩,⟨Z1307,Z5435,Z1307,Z1307⟩,⟨Z2151,(R (R Z7177 u74 74) u89 89),Z2151,Z2151⟩,(R u123 (R u119 Z3248 119) 123)⟩,⟨⟨(R Z534 u9 9),Z4570,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1530 32),(R Z5986 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2339 105),Z7465,(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3458⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4808,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6384,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4082,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,Z5186,Z1114,Z1114⟩,⟨Z1992,(R Z6836 u89 89),Z1992,Z1992⟩,(R (R Z3073 u52 52) u59 59)⟩,⟨⟨Z336,Z4354,Z336,Z336⟩,⟨Z1360,Z5469,Z1360,Z1360⟩,⟨(R u123 (R u105 Z2218 105) 123),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,Z3321⟩,⟨⟨Z567,Z4642,Z567,Z567⟩,⟨(R u32 Z1573 32),Z6064,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2403 48),(R (R Z7568 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3514⟩,⟨⟨Z761,Z4912,Z761,Z761⟩,⟨(R u51 Z1771 51),(R (R Z6454 u21 21) u85 85),(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z2770,Z3813⟩⟩,⟨⟨⟨Z185,Z4146,Z185,Z185⟩,⟨(R Z1173 u55 55),Z5258,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2025,(R (R Z6959 u21 21) u85 85),Z2025,Z2025⟩,Z3134⟩,⟨⟨Z377,Z4422,Z377,Z377⟩,⟨(R u32 Z1425 32),Z5712,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R (R Z7320 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3380⟩,⟨⟨Z628,Z4733,Z628,Z628⟩,⟨(R u96 Z1605 96),(R Z6182 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),(R (R Z7647 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5062,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1847 116),Z6536,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u119 Z2827 119),Z3859⟩⟩,⟨⟨⟨Z262,Z4210,Z262,Z262⟩,⟨(R u32 Z1219 32),Z5293,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),Z7053,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3182⟩,⟨⟨Z472,Z4490,Z472,Z472⟩,⟨Z1476,Z5816,Z1476,Z1476⟩,⟨(R u112 Z2285 112),Z7403,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3425⟩,⟨⟨Z668,Z4765,Z668,Z668⟩,⟨(R u96 Z1645 96),Z6298,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),(R Z7707 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3660⟩,⟨⟨(R Z932 u114 114),Z5094,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6739,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u119 Z2869 119),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1022 116),Z5152,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1960,Z6803,Z1960,Z1960⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨Z308,Z4302,Z308,Z308⟩,⟨Z1316,Z5439,Z1316,Z1316⟩,⟨(R Z2158 u41 41),(R Z7193 u74 74),(R Z2158 u41 41),(R Z2158 u41 41)⟩,(R u123 (R u119 Z3255 119) 123)⟩,⟨⟨Z541,Z4586,Z541,Z541⟩,⟨(R u32 Z1534 32),Z6018,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2349 48),(R (R Z7502 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3464⟩,⟨⟨Z735,Z4816,Z735,Z735⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6402 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u113 Z2713 113),Z3733⟩⟩,⟨⟨⟨Z146,Z4098,Z146,Z146⟩,⟨Z1133,Z5209,Z1133,Z1133⟩,⟨Z2007,(R (R Z6889 u21 21) u85 85),Z2007,Z2007⟩,(R u123 (R u116 Z3080 116) 123)⟩,⟨⟨(R Z348 u67 67),Z4370,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1383 u59 59),Z5483,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u123 Z2225 123),(R (R Z7239 u74 74) u89 89),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3327⟩,⟨⟨Z588,Z4662,Z588,Z588⟩,⟨(R u32 Z1577 32),Z6084,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2407 48),(R (R Z7575 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3531⟩,⟨⟨Z765,Z4953,Z765,Z765⟩,⟨Z1783,(R (R Z6460 u21 21) u85 85),Z1783,Z1783⟩,Z2780,Z3827⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4162,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1191,Z5262,Z1191,Z1191⟩,⟨(R u48 Z2038 48),(R (R Z6972 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3145⟩,⟨⟨Z383,Z4438,Z383,Z383⟩,⟨(R u32 Z1432 32),Z5733,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3394⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4752,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1624,(R Z6198 u74 74),Z1624,Z1624⟩,⟨(R u48 Z2457 48),(R (R Z7655 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5066,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1854 116),Z6600,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u119 (R Z2834 u115 115) 119),Z3863⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4226,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z5305,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),(R (R Z7083 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3193⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4514,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1489,(R (R Z5907 u21 21) u85 85),Z1489,Z1489⟩,⟨Z2295,Z7418,Z2295,Z2295⟩,Z3436⟩,⟨⟨Z676,Z4774,Z676,Z676⟩,⟨(R u96 Z1649 96),Z6311,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2484 112),Z3668⟩,⟨⟨Z941,Z5103,Z941,Z941⟩,⟨(R Z1920 u97 97),(R Z6751 u74 74),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u119 Z2876 119),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4050,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1030 116),Z5163,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1969,(R (R Z6819 u21 21) u85 85),Z1969,Z1969⟩,(R u123 Z3032 123)⟩,⟨⟨Z320,Z4318,Z320,Z320⟩,⟨Z1333,Z5454,Z1333,Z1333⟩,⟨(R u105 Z2170 105),(R Z7206 u74 74),(R u105 Z2170 105),(R u105 Z2170 105)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z550,Z4610,Z550,Z550⟩,⟨(R u96 Z1548 96),(R Z6035 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3489⟩,⟨⟨Z739,Z4860,Z739,Z739⟩,⟨Z1756,Z6414,Z1756,Z1756⟩,Z2734,Z3758⟩⟩,⟨⟨⟨Z161,Z4114,Z161,Z161⟩,⟨Z1140,Z5217,Z1140,Z1140⟩,⟨Z2016,(R Z6907 u74 74),Z2016,Z2016⟩,(R u116 Z3092 116)⟩,⟨⟨Z353,Z4386,Z353,Z353⟩,⟨(R u123 Z1406 123),Z5508,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u123 (R u105 Z2229 105) 123),(R Z7264 u74 74),(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,Z3335⟩,⟨⟨(R Z612 u74 74),Z4690,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1581 32),(R (R Z6121 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3560⟩,⟨⟨Z772,Z4996,Z772,Z772⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6474 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R Z2785 u114 114),Z3831⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4178,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,Z5266,Z1201,Z1201⟩,⟨(R u48 Z2045 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3156 u121 121)⟩,⟨⟨Z401,Z4454,Z401,Z401⟩,⟨(R u96 Z1450 96),Z5745,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R (R Z7338 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3412⟩,⟨⟨Z650,Z4756,Z650,Z650⟩,⟨(R u32 Z1631 32),(R (R Z6246 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2461 48),(R (R Z7664 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3635⟩,⟨⟨Z894,Z5070,Z894,Z894⟩,⟨(R u116 Z1863 116),Z6688,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u119 (R Z2839 u115 115) 119),Z3870⟩⟩,⟨⟨⟨Z286,Z4250,Z286,Z286⟩,⟨(R u96 Z1242 96),Z5368,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u105 Z2113 105),(R (R Z7109 u21 21) u85 85),(R u105 Z2113 105),(R u105 Z2113 105)⟩,(R Z3207 u110 110)⟩,⟨⟨Z512,Z4530,Z512,Z512⟩,⟨(R (R Z1514 u85 85) u89 89),Z5955,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2315,(R (R Z7426 u21 21) u85 85),Z2315,Z2315⟩,Z3446⟩,⟨⟨Z680,Z4799,Z680,Z680⟩,⟨(R u96 Z1653 96),Z6320,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u121 121),Z3677⟩,⟨⟨Z967,Z5110,Z967,Z967⟩,⟨Z1930,Z6765,Z1930,Z1930⟩,Z2959,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z5140,Z989,Z989⟩,⟨Z1946,Z6780,Z1946,Z1946⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z294,Z4270,Z294,Z294⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5432,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R Z7174 u74 74),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,(R Z3234 u59 59)⟩,⟨⟨Z529,Z4550,Z529,Z529⟩,⟨(R u32 Z1520 32),(R (R Z5981 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2333 105),(R Z7435 u89 89),(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3454⟩,⟨⟨Z697,Z4804,Z697,Z697⟩,⟨(R u96 Z1658 96),(R (R Z6356 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u116 Z2674 116),Z3708⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4070,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,Z5183,Z1095,Z1095⟩,⟨(R Z1976 u110 110),(R (R Z6828 u21 21) u85 85),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩,⟨⟨Z329,Z4338,Z329,Z329⟩,⟨(R (R Z1357 u74 74) u89 89),Z5463,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R (R Z7228 u21 21) u74 74) u85 85),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z563 u67 67),Z4630,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1559 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),Z7543,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3505⟩,⟨⟨Z747,Z4904,Z747,Z747⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R (R Z6450 u21 21) u85 85) u89 89),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R (R Z2755 u50 50) u53 53),Z3763⟩⟩,⟨⟨⟨Z179,Z4134,Z179,Z179⟩,⟨(R Z1146 u85 85),Z5242,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2021,Z6950,Z2021,Z2021⟩,Z3121⟩,⟨⟨Z372,Z4406,Z372,Z372⟩,⟨(R u32 Z1419 32),Z5603,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u123 Z2235 123),Z7299,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3352⟩,⟨⟨Z618,Z4718,Z618,Z618⟩,⟨(R u96 Z1602 96),Z6166,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3591⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5058,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1840,(R (R Z6490 u21 21) u85 85),Z1840,Z1840⟩,(R u119 Z2821 119),Z3849⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4198,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1215 32),Z5280,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),Z7028,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3167⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4474,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1463,Z5810,Z1463,Z1463⟩,⟨(R u112 Z2279 112),Z7365,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3420⟩,⟨⟨Z665,Z4761,Z665,Z665⟩,⟨(R u32 Z1642 32),Z6276,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R Z7692 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3651⟩,⟨⟨Z920,Z5089,Z920,Z920⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6720 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R (R Z2865 u52 52) u55 55),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1015 u52 52),Z5145,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1954,(R Z6795 u89 89),Z1954,Z1954⟩,Z2991⟩,⟨⟨Z298,Z4290,Z298,Z298⟩,⟨Z1313,Z5436,Z1313,Z1313⟩,⟨Z2154,(R Z7180 u74 74),Z2154,Z2154⟩,(R u123 Z3249 123)⟩,⟨⟨(R Z536 u9 9),Z4574,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1531 32),Z5994,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2340 105),(R (R Z7489 u21 21) u85 85),(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3460⟩,⟨⟨(R Z721 u110 110),Z4809,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6398,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4086,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1115,Z5197,Z1115,Z1115⟩,⟨(R Z2001 u55 55),Z6851,(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R Z3075 u59 59)⟩,⟨⟨Z340,Z4358,Z340,Z340⟩,⟨Z1362,Z5473,Z1362,Z1362⟩,⟨(R u105 Z2219 105),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u105 Z2219 105),(R u105 Z2219 105)⟩,Z3323⟩,⟨⟨Z568,Z4646,Z568,Z568⟩,⟨(R u32 Z1574 32),Z6066,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2404 48),(R (R Z7569 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3515⟩,⟨⟨Z762,Z4916,Z762,Z762⟩,⟨(R u51 Z1773 51),(R (R Z6456 u21 21) u85 85),(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z2774,Z3817⟩⟩,⟨⟨⟨Z186,Z4150,Z186,Z186⟩,⟨Z1180,Z5259,Z1180,Z1180⟩,⟨Z2030,Z6961,Z2030,Z2030⟩,Z3135⟩,⟨⟨Z378,Z4426,Z378,Z378⟩,⟨(R u32 Z1426 32),Z5720,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z7321 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3384⟩,⟨⟨Z634,Z4736,Z634,Z634⟩,⟨(R u96 Z1606 96),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),(R (R Z7649 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5063,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1850 116),Z6538,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u119 Z2828 119),Z3860⟩⟩,⟨⟨⟨Z263,Z4214,Z263,Z263⟩,⟨(R u32 Z1221 32),Z5298,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),Z7055,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3184⟩,⟨⟨Z475,Z4494,Z475,Z475⟩,⟨Z1479,Z5871,Z1479,Z1479⟩,⟨(R u112 Z2286 112),(R (R Z7411 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3427⟩,⟨⟨Z669,Z4767,Z669,Z669⟩,⟨(R u96 Z1646 96),(R (R Z6302 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2481 112),(R Z7724 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3661⟩,⟨⟨(R Z933 u114 114),Z5095,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1899,Z6745,Z1899,Z1899⟩,(R u119 Z2870 119),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4030,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1024 116),Z5157,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1962,(R (R Z6806 u21 21) u85 85),Z1962,Z1962⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨Z309,Z4306,Z309,Z309⟩,⟨Z1317,Z5440,Z1317,Z1317⟩,⟨Z2162,(R Z7202 u74 74),Z2162,Z2162⟩,Z3264⟩,⟨⟨Z544,Z4594,Z544,Z544⟩,⟨(R u32 Z1535 32),Z6026,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2350 48),(R (R Z7503 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3465⟩,⟨⟨Z736,Z4817,Z736,Z736⟩,⟨Z1749,(R (R Z6403 u21 21) u85 85),Z1749,Z1749⟩,(R u119 (R u113 Z2718 113) 119),Z3735⟩⟩,⟨⟨⟨Z158,Z4102,Z158,Z158⟩,⟨Z1134,Z5211,Z1134,Z1134⟩,⟨(R u119 Z2009 119),(R Z6903 u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u123 Z3081 123)⟩,⟨⟨(R Z349 u67 67),Z4374,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u123 Z1395 123),Z5499,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u105 Z2226 105),(R (R Z7243 u74 74) u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3328⟩,⟨⟨Z590,Z4666,Z590,Z590⟩,⟨(R u32 Z1578 32),Z6100,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),(R (R Z7577 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3540⟩,⟨⟨Z767,Z4957,Z767,Z767⟩,⟨(R Z1787 u33 33),(R (R Z6461 u21 21) u85 85),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R Z2781 u114 114),Z3828⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4166,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u119 Z1193 119),Z5263,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2039 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3152 u121 121)⟩,⟨⟨Z386,Z4442,Z386,Z386⟩,⟨(R u96 Z1440 96),Z5738,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),(R (R Z7333 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3395⟩,⟨⟨Z645,Z4753,Z645,Z645⟩,⟨(R u32 Z1628 32),(R Z6202 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2458 48),(R (R Z7657 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5067,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u116 Z1856 116),Z6618,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u119 (R Z2835 u115 115) 119),Z3864⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4230,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R u96 Z1236 96),Z5306,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3202⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4518,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1502,Z5934,Z1502,Z1502⟩,⟨Z2304,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2304,Z2304⟩,Z3437⟩,⟨⟨Z677,Z4775,Z677,Z677⟩,⟨(R u96 Z1650 96),Z6314,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2485 112),Z3670⟩,⟨⟨(R u51 Z945 51),Z5104,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R Z1922 u97 97),(R (R (R Z6752 u21 21) u74 74) u85 85),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u116 Z2878 116),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4054,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1031 116),Z5164,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1971 u110 110),(R (R Z6820 u21 21) u85 85),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u123 Z3035 123)⟩,⟨⟨(R Z321 u5 5),Z4322,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1348,Z5455,Z1348,Z1348⟩,⟨Z2176,(R Z7207 u74 74),Z2176,Z2176⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z557,Z4614,Z557,Z557⟩,⟨(R u96 Z1549 96),Z6042,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3491⟩,⟨⟨Z740,Z4868,Z740,Z740⟩,⟨(R (R Z1759 u97 97) u114 114),Z6418,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2748,Z3759⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4118,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R Z1142 u85 85),Z5224,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u119 Z2017 119),(R Z6914 u74 74),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3105⟩,⟨⟨Z354,Z4390,Z354,Z354⟩,⟨(R Z1407 u89 89),Z5537,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u105 Z2230 105),(R Z7284 u74 74),(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z3337⟩,⟨⟨(R Z613 u74 74),Z4694,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1582 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3561⟩,⟨⟨Z773,Z5007,Z773,Z773⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6476 u21 21) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R Z2786 u114 114),Z3832⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4182,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1206 32),Z5267,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),(R (R Z6981 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3157 u121 121)⟩,⟨⟨Z403,Z4458,Z403,Z403⟩,⟨(R u96 Z1451 96),Z5746,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R (R Z7342 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3413⟩,⟨⟨Z652,Z4757,Z652,Z652⟩,⟨(R u32 Z1636 32),(R (R Z6247 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2462 48),(R (R Z7666 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3637⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5071,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u116 Z1864 116),(R Z6714 u74 74),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2840,Z3872⟩⟩,⟨⟨⟨Z287,Z4254,Z287,Z287⟩,⟨(R u96 Z1244 96),Z5418,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u105 Z2116 105),(R (R Z7110 u21 21) u85 85),(R u105 Z2116 105),(R u105 Z2116 105)⟩,(R Z3208 u110 110)⟩,⟨⟨Z517,Z4534,Z517,Z517⟩,⟨(R Z1516 u85 85),Z5958,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2317 u41 41),(R (R Z7429 u21 21) u85 85),(R Z2317 u41 41),(R Z2317 u41 41)⟩,Z3447⟩,⟨⟨Z692,Z4800,Z692,Z692⟩,⟨(R u96 Z1654 96),Z6332,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u51 (R u49 Z2591 49) 51),Z3679⟩,⟨⟨(R Z984 u115 115),Z5116,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1931,Z6766,Z1931,Z1931⟩,Z2962,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z5142,Z992,Z992⟩,⟨Z1948,(R (R Z6781 u21 21) u85 85),Z1948,Z1948⟩,Z2984⟩,⟨⟨Z295,Z4274,Z295,Z295⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5433,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z7175 u74 74),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,(R Z3235 u55 55)⟩,⟨⟨Z531,Z4562,Z531,Z531⟩,⟨(R u32 Z1522 32),(R (R Z5982 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2334 105),Z7444,(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3455⟩,⟨⟨Z705,Z4805,Z705,Z705⟩,⟨Z1712,Z6368,Z1712,Z1712⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4074,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,Z5184,Z1108,Z1108⟩,⟨Z1977,(R Z6829 u89 89),Z1977,Z1977⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩,⟨⟨Z334,Z4342,Z334,Z334⟩,⟨(R (R Z1358 u74 74) u89 89),Z5464,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2214 u59 59),(R (R (R Z7229 u21 21) u74 74) u85 85),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3317⟩,⟨⟨(R Z564 u67 67),Z4634,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1560 96),Z6062,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,Z7558,Z2401,Z2401⟩,Z3510⟩,⟨⟨Z748,Z4906,Z748,Z748⟩,⟨Z1765,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1765,Z1765⟩,(R (R Z2759 u50 50) u53 53),Z3764⟩⟩,⟨⟨⟨Z181,Z4138,Z181,Z181⟩,⟨Z1147,Z5247,Z1147,Z1147⟩,⟨(R u119 Z2022 119),Z6954,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z374,Z4414,Z374,Z374⟩,⟨(R u32 Z1420 32),Z5624,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,(R (R Z7308 u21 21) u85 85),Z2242,Z2242⟩,Z3372⟩,⟨⟨Z621,Z4722,Z621,Z621⟩,⟨(R u96 Z1603 96),(R Z6170 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),(R (R Z7643 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5059,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1843 u52 52),(R (R Z6492 u21 21) u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u119 Z2822 119),Z3854⟩⟩,⟨⟨⟨Z247,Z4202,Z247,Z247⟩,⟨(R u32 Z1216 32),Z5284,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),(R Z7039 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3176⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4482,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1466,Z5813,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R (R Z7399 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3422⟩,⟨⟨Z666,Z4762,Z666,Z666⟩,⟨(R u96 Z1643 96),Z6282,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R Z7700 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3654⟩,⟨⟨Z923,Z5092,Z923,Z923⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6726,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z2866 u52 52),Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z4018,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z1018,Z5146,Z1018,Z1018⟩,⟨Z1956,Z6797,Z1956,Z1956⟩,(R (R Z2993 u114 114) u121 121)⟩,⟨⟨Z299,Z4294,Z299,Z299⟩,⟨Z1314,Z5437,Z1314,Z1314⟩,⟨Z2155,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2155,Z2155⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z538 u9 9),Z4578,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1532 32),Z5998,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2341,(R Z7490 u89 89),Z2341,Z2341⟩,Z3462⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4810,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6400,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u119 (R u113 Z2708 113) 119),Z3721⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4090,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1119 u21 21),Z5203,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z2002 u55 55),Z6853,(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨Z346,Z4362,Z346,Z346⟩,⟨Z1371,Z5476,Z1371,Z1371⟩,⟨(R u123 Z2223 123),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3325⟩,⟨⟨Z569,Z4650,Z569,Z569⟩,⟨(R u32 Z1575 32),Z6070,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),(R (R Z7570 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3527⟩,⟨⟨Z763,Z4926,Z763,Z763⟩,⟨(R u51 Z1775 51),(R (R Z6457 u21 21) u85 85),(R u51 Z1775 51),(R u51 Z1775 51)⟩,Z2775,Z3823⟩⟩,⟨⟨⟨Z187,Z4154,Z187,Z187⟩,⟨(R u119 Z1181 119),Z5260,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2032 48),Z6966,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3139⟩,⟨⟨Z379,Z4430,Z379,Z379⟩,⟨(R u32 Z1430 32),Z5724,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z7324,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3385⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4742,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),(R (R Z7651 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5064,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1851,Z6566,Z1851,Z1851⟩,(R u119 Z2829 119),Z3861⟩⟩,⟨⟨⟨Z267,Z4218,Z267,Z267⟩,⟨(R u96 Z1229 96),Z5303,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3189⟩,⟨⟨Z478,Z4502,Z478,Z478⟩,⟨Z1482,Z5879,Z1482,Z1482⟩,⟨(R u112 Z2287 112),(R Z7412 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3433⟩,⟨⟨Z670,Z4769,Z670,Z670⟩,⟨(R u96 Z1647 96),(R (R Z6303 u21 21) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2482 112),(R Z7726 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3665⟩,⟨⟨(R Z934 u114 114),Z5097,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1905,(R Z6748 u74 74),Z1905,Z1905⟩,(R u119 (R u116 Z2872 116) 119),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1025 116),Z5158,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1963,Z6813,Z1963,Z1963⟩,(R Z2998 u114 114)⟩,⟨⟨Z310,Z4310,Z310,Z310⟩,⟨Z1327,Z5441,Z1327,Z1327⟩,⟨(R u105 Z2164 105),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u105 Z2164 105),(R u105 Z2164 105)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z545,Z4602,Z545,Z545⟩,⟨(R u96 Z1546 96),Z6028,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),(R (R Z7504 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3467⟩,⟨⟨Z737,Z4840,Z737,Z737⟩,⟨Z1751,(R (R Z6404 u21 21) u85 85),Z1751,Z1751⟩,(R u119 (R u113 Z2719 113) 119),Z3739⟩⟩,⟨⟨⟨Z159,Z4106,Z159,Z159⟩,⟨Z1138,Z5213,Z1138,Z1138⟩,⟨(R u119 Z2013 119),(R Z6904 u74 74),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u123 (R u116 Z3086 116) 123)⟩,⟨⟨(R Z351 u67 67),Z4378,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u123 Z1396 123),Z5501,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u123 (R u105 Z2227 105) 123),(R Z7254 u74 74),(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,Z3331⟩,⟨⟨Z591,Z4682,Z591,Z591⟩,⟨(R u32 Z1579 32),Z6114,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),(R Z7578 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3553⟩,⟨⟨Z768,Z4959,Z768,Z768⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6462 u21 21) u85 85),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z2782 u114 114),Z3829⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4170,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u119 Z1194 119),Z5264,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2041 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3153 u121 121)⟩,⟨⟨Z389,Z4446,Z389,Z389⟩,⟨(R u96 Z1444 96),Z5743,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),(R (R Z7334 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3397⟩,⟨⟨Z647,Z4754,Z647,Z647⟩,⟨(R u32 Z1629 32),(R Z6216 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2459 48),(R (R Z7659 u21 21) u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5068,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u116 Z1858 116),Z6680,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u119 (R Z2836 u115 115) 119),Z3866⟩⟩,⟨⟨⟨Z277,Z4234,Z277,Z277⟩,⟨(R u96 Z1238 96),Z5314,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2079,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2079,Z2079⟩,(R Z3205 u110 110)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4522,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1508,Z5951,Z1508,Z1508⟩,⟨Z2305,(R (R Z7424 u21 21) u85 85),Z2305,Z2305⟩,Z3439⟩,⟨⟨Z678,Z4779,Z678,Z678⟩,⟨(R u96 Z1651 96),Z6315,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 (R Z2487 u110 110) 112),Z3672⟩,⟨⟨(R u51 Z954 51),Z5106,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1923 u97 97),(R (R Z6753 u74 74) u89 89),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2946,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4058,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1034 116),Z5167,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1972 u110 110),(R (R Z6821 u21 21) u85 85),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u123 Z3044 123)⟩,⟨⟨(R Z322 u5 5),Z4326,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5459,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7210 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z559 u67 67),Z4618,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1556 96),Z6044,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R Z7513 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3493⟩,⟨⟨Z741,Z4870,Z741,Z741⟩,⟨(R Z1760 u97 97),Z6446,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2749,Z3760⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4122,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R Z1143 u85 85),Z5225,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2018,Z6933,Z2018,Z2018⟩,Z3108⟩,⟨⟨Z356,Z4394,Z356,Z356⟩,⟨Z1413,Z5540,Z1413,Z1413⟩,⟨(R u123 (R u105 Z2231 105) 123),(R (R Z7295 u21 21) u85 85),(R u123 (R u105 Z2231 105) 123),(R u123 (R u105 Z2231 105) 123)⟩,Z3339⟩,⟨⟨(R Z614 u74 74),Z4706,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1599 96),Z6134,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3564⟩,⟨⟨Z774,Z5028,Z774,Z774⟩,⟨Z1818,(R (R Z6481 u21 21) u85 85),Z1818,Z1818⟩,(R u119 Z2815 119),Z3842⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4186,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1209 32),Z5269,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),(R Z6987 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3158⟩,⟨⟨Z404,Z4462,Z404,Z404⟩,⟨(R u96 Z1452 96),Z5757,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R Z7344 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3415⟩,⟨⟨Z654,Z4758,Z654,Z654⟩,⟨(R u32 Z1638 32),(R (R Z6248 u21 21) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2466 48),(R (R Z7679 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3639⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5072,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1866,Z6717,Z1866,Z1866⟩,(R (R Z2861 u52 52) u55 55),Z3874⟩⟩,⟨⟨⟨Z288,Z4258,Z288,Z288⟩,⟨(R u96 Z1245 96),Z5422,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z7113 u21 21) u85 85),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,(R Z3210 u110 110)⟩,⟨⟨Z518,Z4538,Z518,Z518⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5963 u74 74),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2318 u41 41),(R (R Z7431 u21 21) u85 85),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3449⟩,⟨⟨Z693,Z4801,Z693,Z693⟩,⟨(R u96 Z1655 96),Z6352,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u116 Z2671 116),Z3680⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5122,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1934,(R (R Z6767 u21 21) u85 85),Z1934,Z1934⟩,Z2965,Z3986⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26471 ok26471)
