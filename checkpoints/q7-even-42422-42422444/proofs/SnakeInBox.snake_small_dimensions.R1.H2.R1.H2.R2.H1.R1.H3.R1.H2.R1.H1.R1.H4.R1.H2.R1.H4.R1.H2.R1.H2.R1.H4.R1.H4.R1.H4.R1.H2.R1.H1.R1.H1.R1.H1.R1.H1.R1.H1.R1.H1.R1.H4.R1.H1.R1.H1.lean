import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s40852 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3514795) (lf 945832894810177548) (lf 286731)) (node (lf 1368103) (lf 954855485616750627) (lf 1071972167417954386) (lf 1368103)) (node (lf 179226167279687) (lf 8043618172535514284062) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 1157533965415399438) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112711552835717) (lf 3391789) (lf 945838390622994452) (lf 112711552835717)) (node (lf 846773498580074636) (lf 1135023662652096547) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 43435743043599) (lf 7527172396562072010796) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792233005) (lf 1157562553523453978) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447000599) (lf 3195235) (lf 1044917583901966358) (lf 47832447000599)) (node (lf 11437512784544570728486) (lf 6862891440528599253016) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134705007206611) (lf 8043681238323460374586) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982748884) (lf 141302814277706) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 85837127663781805736230924) (lf 116561319460899) (lf 7748524314949199642662) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 7379481341585722294300) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 9372081014206750490710) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052860663316666) (lf 693629116653715464) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1188989886728896521) (lf 3457297) (lf 84671925010446) (lf 1188989886728896521)) (node (lf 57727112241161) (lf 954870335063883822) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 8043735266125826129950) (lf 114912455614601) (lf 114912455614601)) (node (lf 876579) (lf 141297579147284) (lf 876579) (lf 876579))) (node (node (lf 43433863667727) (lf 3506497) (lf 15972810772) (lf 43433863667727)) (node (lf 1071961176731410598) (lf 1144052856904466556) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1071971074416623758) (lf 9298239971626505338924) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192090831) (lf 11140382753) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13745439023113) (lf 3244399) (lf 90170288537626) (lf 13745439023113)) (node (lf 1515577) (lf 7379517368183718068248) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 9372026955618059157562) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775308983) (lf 1157555961688080488) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696838159) (lf 1134986279256350736) (lf 127556637229126) (lf 34636696838159)) (node (lf 8523341855) (lf 8043618171436002656284) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967331868826) (lf 137449759055994) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445872513900345000124) (lf 1044909887320571912) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1138699) (lf 3490073) (lf 130851414065166) (lf 1138699)) (node (lf 128104984289447) (lf 900827140340645946) (lf 128104984289447) (lf 128104984289447)) (node (lf 50032947060747) (lf 7527172394363048755240) (lf 50032947060747) (lf 50032947060747)) (node (lf 1621361844068098088) (lf 1157509776696098838) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 9346855575561) (lf 3539273) (lf 130849266565140) (lf 9346855575561)) (node (lf 11879702701) (lf 6420241635954756255760) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 8855364992568851546158) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946225) (lf 1318986) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 32437673631771) (lf 3211639) (lf 1098962979258974234) (lf 32437673631771)) (node (lf 12416524441) (lf 9298113859841822457880) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571222) (lf 9298276015816687157320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554793) (lf 1126035157578367094) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191210140627843072142) (lf 981868287690563608) (lf 134154512400466) (lf 8191210140627843072142)) (node (lf 499769) (lf 8043735265026314502172) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 88519813726216) (lf 16980353237) (lf 16980353237)) (node (lf 140204578889919) (lf 639588117866725388) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 42334217805837) (lf 3195173) (lf 8781596013080202592270) (lf 42334217805837)) (node (lf 1417261) (lf 1117004865827602467) (lf 1417261) (lf 1417261)) (node (lf 59929625469003) (lf 9372062974519473537064) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 1157560354231730198) (lf 1925227) (lf 1925227))) (node (node (lf 6493974569610265067656) (lf 3391829) (lf 7305658333195195957270) (lf 6493974569610265067656)) (node (lf 1482805) (lf 7896107262643771342864) (lf 1482805) (lf 1482805)) (node (lf 117661972979906) (lf 9298239976024551850036) (lf 117661972979906) (lf 117661972979906)) (node (lf 66528305913909) (lf 17248993398) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407194820747) (lf 3277179) (lf 1071946878650236964) (lf 120407194820747)) (node (lf 1126004373065261210) (lf 8043492070646436053020) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 9372026965513663807564) (lf 16711885015) (lf 16711885015)) (node (lf 69827243499579) (lf 639585921125171208) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1315079681179164706) (lf 756691601501478942) (lf 137455329034356) (lf 1315079681179164706)) (node (lf 1450145) (lf 6862972508620426952734) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 1157559254048997388) (lf 14967070879) (lf 14967070879)) (node (lf 2105593) (lf 91268860657676) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1597579) (lf 3211529) (lf 945833992576466958) (lf 1597579)) (node (lf 1324087979945549858) (lf 1116985074618007587) (lf 1108016358136594540) (lf 1324087979945549858)) (node (lf 113263121064130) (lf 9371783745845017919518) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105567) (lf 1157552657113350158) (lf 2105567) (lf 2105567))) (node (node (lf 7527046280383705464964) (lf 3457327) (lf 11006148628) (lf 7527046280383705464964)) (node (lf 11142328850567662002214) (lf 1117010363385823267) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 61028197523471) (lf 8855355984270085161004) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429788191944845393964) (lf 11006910500) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1252047979033067543) (lf 3342691) (lf 1107967979624677398) (lf 1252047979033067543)) (node (lf 16577405111) (lf 6862900447727854010392) (lf 16577405111) (lf 16577405111)) (node (lf 134154915848402) (lf 9371864826031473524794) (lf 134154915848402) (lf 134154915848402)) (node (lf 1135041811574325428) (lf 141303216980042) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 846764701413228684) (lf 756683904920084496) (lf 1044926379994988582) (lf 846764701413228684)) (node (lf 16980091053) (lf 6862999529118679597084) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 9372081016405773746266) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 9076536749378697986056) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 92919001325701) (lf 3195157) (lf 693632415188598798) (lf 92919001325701)) (node (lf 57728185999369) (lf 1144009971319816227) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 9298140884738121613342) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925315) (lf 2105364) (lf 1925315) (lf 1925315))) (node (node (lf 113809185431691) (lf 3195205) (lf 108856617779220) (lf 113809185431691)) (node (lf 1071961176664227982) (lf 6420169578360718196752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 7379508373079091216430) (lf 1712209) (lf 1712209)) (node (lf 132507191861423) (lf 91270270238758) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84628054252200188107210760) (lf 3408241) (lf 9224119719063502241818) (lf 84628054252200188107210760)) (node (lf 3825639449) (lf 7527172385566955733016) (lf 3825639449) (lf 3825639449)) (node (lf 119311441649815) (lf 9298077857433082495048) (lf 119311441649815) (lf 119311441649815)) (node (lf 136356019486902) (lf 1157562558757945448) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 86441664369572614550798358) (lf 756688302966595608) (lf 135253218738246) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 9371783744745506291740) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 725162012505718792) (lf 6241869853) (lf 6241869853)) (node (lf 69827243729007) (lf 1044909887589253128) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1812062219) (lf 3244315) (lf 8560181040999756775438) (lf 1812062219)) (node (lf 97318121808009) (lf 1116994970222805027) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829979607051) (lf 9371846801737359360040) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789388457) (lf 17248206870) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 82209907429036952849072140) (lf 3260747) (lf 1099009158747635732) (lf 82209907429036952849072140)) (node (lf 11879686313) (lf 8855211853688846254096) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 9372026949020989390894) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279994892218925104) (lf 14094180434) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50031738724379) (lf 3309943) (lf 108862657576996) (lf 50031738724379)) (node (lf 67624059232283) (lf 9372080980121890029592) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777753) (lf 9298086866831360507980) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 76974940848136) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270361) (lf 1143997876691820568) (lf 130857453863016) (lf 270361)) (node (lf 1564861) (lf 9150566931048665137180) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 1125988426656464904) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099734106334) (lf 747674506507747340) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9887797121271134789642) (lf 3326245) (lf 9003056021156922195982) (lf 9887797121271134789642)) (node (lf 59927477723149) (lf 963883575726948387) (lf 59927477723149) (lf 59927477723149)) (node (lf 7315496973) (lf 8855220876281263800364) (lf 7315496973) (lf 7315496973)) (node (lf 8255299691) (lf 10805788698) (lf 8255299691) (lf 8255299691))) (node (node (lf 7674638256168252833928) (lf 3359067) (lf 9076545764274534137878) (lf 7674638256168252833928)) (node (lf 93091568025198314593222676) (lf 7600977371862391160848) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385299) (lf 9371846809433940754486) (lf 5973385299) (lf 5973385299)) (node (lf 1675405039931916340) (lf 945864784204152902) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 981871590655615114) (lf 3416479) (lf 1107975676206350372) (lf 981871590655615114)) (node (lf 4094124061) (lf 9371657643955939688476) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 8855419053356566134862) (lf 14564368537) (lf 14564368537)) (node (lf 13946306040904549089338) (lf 9126969352) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 125905692598437) (lf 878304192522305566) (lf 8560235114981610897478) (lf 125905692598437)) (node (lf 1630403) (lf 8855220868584682405918) (lf 1630403) (lf 1630403)) (node (lf 17114587343) (lf 141296773791758) (lf 17114587343) (lf 17114587343)) (node (lf 3195139) (lf 9395847180) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 11074117765) (lf 3244301) (lf 1107963581577723918) (lf 11074117765)) (node (lf 11678318759) (lf 918828887084204067) (lf 11678318759) (lf 11678318759)) (node (lf 5436416071) (lf 8043699237328807100446) (lf 5436416071) (lf 5436416071)) (node (lf 2105565) (lf 1157555955648282638) (lf 2105565) (lf 2105565))) (node (node (lf 1171471) (lf 3359031) (lf 91264431472660) (lf 1171471)) (node (lf 97318524477583) (lf 1117024657037197347) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 8855364991469339918380) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574767) (lf 1044925284308811812) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782161559) (lf 3260777) (lf 9076843001849941131286) (lf 118209782161559)) (node (lf 16577454263) (lf 7379454317788934766616) (lf 16577454263) (lf 16577454263)) (node (lf 48934106488855) (lf 8855392020763685584954) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440148023) (lf 137449758998602) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 990895282853224588) (lf 900827137522073616) (lf 1107976775717699622) (lf 990895282853224588)) (node (lf 4228341807) (lf 7379517370382741323804) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 9372081032898448162936) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727329366109) (lf 9127411720) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 110511187435657) (lf 3162391) (lf 738668409180684302) (lf 110511187435657)) (node (lf 89464347826474012186542088) (lf 1116991671687872547) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1044949476249747592) (lf 9372080983420424912926) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443547813) (lf 141301337702420) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198697611) (lf 3342661) (lf 7248363540) (lf 113811198697611)) (node (lf 3288719377) (lf 7822122127965194256400) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 9297996778346138517550) (lf 5436448841) (lf 5436448841)) (node (lf 140203773255855) (lf 1157555957258895398) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 119309428007049) (lf 3506545) (lf 127553684439066) (lf 119309428007049)) (node (lf 8120639513) (lf 9298059816646293913624) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 9371873840927309676616) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440393833) (lf 141303753916524) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 105014032031895) (lf 819738698689306648) (lf 884810) (lf 105014032031895)) (node (lf 12819226783) (lf 7896125283639350624284) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 10805641224) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227999) (lf 1071931485487726600) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 10403029131) (lf 3440925) (lf 945833992576909326) (lf 10403029131)) (node (lf 128104447385737) (lf 1080973874818842696) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328519691929477130) (lf 8855364989270316662824) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 136905372803241) (lf 1044923634303172630) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97316511015053) (lf 3539277) (lf 84672461881366) (lf 97316511015053)) (node (lf 16174686377) (lf 8043564121643404345360) (lf 16174686377) (lf 16174686377)) (node (lf 8855378520966094717072) (lf 7527172400960118521908) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153054011731804368) (lf 884769) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10404368998033204142090) (lf 3449251) (lf 11006738468) (lf 10404368998033204142090)) (node (lf 11585104751533025091610) (lf 6641539521041959993372) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401625) (lf 9298113888429124780108) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812229816) (lf 639585915219591176) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319065) (lf 878304192388087836) (lf 15972810860) (lf 1319065)) (node (lf 2105535) (lf 9372026939125384740892) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 9395511308) (lf 8523604055) (lf 8523604055)) (node (lf 9445881518900173848766) (lf 1098955282677137420) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 112710479093899) (lf 3309863) (lf 1107963581578444814) (lf 112710479093899)) (node (lf 90673421238059478307602444) (lf 1117005965339246627) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13960323212) (lf 7822230229749414133804) (lf 13960323212) (lf 13960323212)) (node (lf 16779165931) (lf 141297579540506) (lf 16779165931) (lf 16779165931))) (node (node (lf 46732801187861) (lf 3375457) (lf 115458787917846) (lf 46732801187861)) (node (lf 16443220149) (lf 9371864802941729341456) (lf 16443220149) (lf 16443220149)) (node (lf 64327135158293) (lf 9371873831031705026614) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 141300532609094) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286173) (lf 3359103) (lf 115459861659686) (lf 1286173)) (node (lf 8389107765) (lf 6862963500321660567580) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 9372081009808703979598) (lf 1794139) (lf 1794139)) (node (lf 139105067163835) (lf 1098953083653881864) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 99517413499013) (lf 963857187447529502) (lf 1099005860212703306) (lf 99517413499013)) (node (lf 21743894600) (lf 6863008537417445982238) (lf 21743894600) (lf 21743894600)) (node (lf 778329) (lf 738678859104550926) (lf 778329) (lf 778329)) (node (lf 3260675) (lf 130851279847436) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 40133852274697) (lf 3293455) (lf 8559964868217642598414) (lf 40133852274697)) (node (lf 26940786663461) (lf 1116987273641295907) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 8043708244528061857822) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777825) (lf 1157560353694859278) (lf 1777825) (lf 1777825))) (node (node (lf 43433863553039) (lf 3375425) (lf 606228) (lf 43433863553039)) (node (lf 131404458746023) (lf 1144046259834699888) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 9298113870836938735660) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584177088541573166) (lf 1107975679092113444) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 117659959230615) (lf 3244397) (lf 9003083047152732979222) (lf 117659959230615)) (node (lf 105015642742935) (lf 7600842268271616311320) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 9150566947541339553850) (lf 52232641372183) (lf 52232641372183)) (node (lf 1684412239320891446) (lf 1157555960211685458) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52228882915351) (lf 963877532305375248) (lf 9224317884044176670758) (lf 52228882915351)) (node (lf 4228309023) (lf 7527109337371195686940) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967399051474) (lf 17247584289) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 114852675792889672121417788) (lf 130851011411976) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 900803498022609028) (lf 3326231) (lf 9530064910) (lf 900803498022609028)) (node (lf 101716168335525) (lf 963870381587218467) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 7379508369780556333096) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 130852689133588) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927837190414786698) (lf 3260743) (lf 1071984262045827092) (lf 927837190414786698)) (node (lf 7583703085) (lf 7379409277394614468624) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 7600977388355065577518) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788145326) (lf 13288128545) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7969822190145161576584) (lf 3277173) (lf 135250265948186) (lf 7969822190145161576584)) (node (lf 16711622839) (lf 9298077831044803428376) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068439) (lf 8855419050058031251528) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528306077753) (lf 1157562559160598638) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7010483411371519295630) (lf 954846689523687448) (lf 16778215498) (lf 7010483411371519295630)) (node (lf 516157) (lf 9371864809538799108124) (lf 516157) (lf 516157)) (node (lf 14832853197) (lf 88519813447688) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634616894) (lf 9076870015751124008968) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42334217674763) (lf 3473695) (lf 1107963581578166286) (lf 42334217674763)) (node (lf 8560081976655523119240) (lf 1144024269602144328) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162635) (lf 8855419032465845207080) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117024664621449384) (lf 1071945232067444758) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 114910844559503) (lf 3227987) (lf 738672807227195414) (lf 114910844559503)) (node (lf 12483739828) (lf 8043618164838932889616) (lf 12483739828) (lf 12483739828)) (node (lf 185823505580115) (lf 9298077846437966217268) (lf 185823505580115) (lf 185823505580115)) (node (lf 1153054011328954544) (lf 17248927854) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 120407194837147) (lf 3187075) (lf 137449960325156) (lf 120407194837147)) (node (lf 12819325083) (lf 7526983236581629083676) (lf 12819325083) (lf 12819325083)) (node (lf 5973286937) (lf 9298140910026889052236) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979499) (lf 7305550239107557474312) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1351717) (lf 963856087935901724) (lf 134156391448686) (lf 1351717)) (node (lf 2105533) (lf 8043537107742221467678) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 945844441829752844) (lf 8523603999) (lf 8523603999)) (node (lf 1056889) (lf 9002686724887965515788) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112710479126669) (lf 3457321) (lf 747680004065902612) (lf 112710479126669)) (node (lf 103365905588388) (lf 981901280086278228) (lf 103365905588388) (lf 103365905588388)) (node (lf 1695823) (lf 8855256905078282829868) (lf 1695823) (lf 1695823)) (node (lf 59930564993069) (lf 141297579819034) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1243039680132513813) (lf 3490145) (lf 134150485868566) (lf 1243039680132513813)) (node (lf 1098981675520925860) (lf 9298239956233342550032) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327672045589) (lf 9298239977124063477814) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 1126008769299300422) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 33537051025421) (lf 3473791) (lf 134151559610406) (lf 33537051025421)) (node (lf 12685107381) (lf 8855211860285916020764) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 9372081013107238862932) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578660539) (lf 84671522357256) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1026919682631073957) (lf 1116979577059827742) (lf 137447141638218) (lf 1026919682631073957)) (node (lf 47834058006599) (lf 7527109338470707314718) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056861) (lf 9529729038) (lf 1056861) (lf 1056861)) (node (lf 3350935) (lf 891789696999931916) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 17314365450) (lf 3547567) (lf 675618010907705358) (lf 17314365450)) (node (lf 30239724216359) (lf 954870334661230632) (lf 1098993765584830546) (lf 30239724216359)) (node (lf 179226167328839) (lf 8855274911780210950174) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827037) (lf 88520216100878) (lf 1827037) (lf 1827037))) (node (node (lf 112711552966797) (lf 3457325) (lf 1107967979624251412) (lf 112711552966797)) (node (lf 1433647) (lf 1135023667417153620) (lf 1433647) (lf 1433647)) (node (lf 61029271330891) (lf 7600977387255553949740) (lf 61029271330891) (lf 61029271330891)) (node (lf 13429788193594314408012) (lf 747687708901818404) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 47832447049751) (lf 3228003) (lf 82470620446742) (lf 47832447049751)) (node (lf 11437512784544570728470) (lf 7379400274593406222360) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1098999269854716114) (lf 8043699252721969889338) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982748852) (lf 10805411914) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 103914386186381) (lf 684626310546522128) (lf 8781541983078813581350) (lf 103914386186381)) (node (lf 12685058205) (lf 7527055294175667142684) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 9150666044325327929434) (lf 67626072629275) (lf 67626072629275)) (node (lf 1135045110511911098) (lf 90169080578056) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 1188989886728962057) (lf 3490065) (lf 7305604285601620901902) (lf 1188989886728962057)) (node (lf 57727649128485) (lf 963877534318641198) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906183) (lf 8043744273325080887326) (lf 128107668906183) (lf 128107668906183)) (node (lf 23757406242) (lf 141298384551956) (lf 23757406242) (lf 23757406242))) (node (node (lf 9961593097067841052682) (lf 3522881) (lf 16375513108) (lf 9961593097067841052682)) (node (lf 1071953480082833550) (lf 7379382255796850196496) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1071978771065200782) (lf 9372026947921477763116) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 132507192090799) (lf 11141390374) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759301653) (lf 3285391) (lf 91269800181786) (lf 31337759301653)) (node (lf 3825655849) (lf 9371765728147973521432) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415315) (lf 9372080998813587701818) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 1157559260223012968) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52228882882575) (lf 1143993478645309456) (lf 13288439878) (lf 52228882882575)) (node (lf 12819325111) (lf 8855274910680699322396) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 725157614459142152) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606779068) (lf 74774039052296) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1006739467) (lf 3522841) (lf 134149948997646) (lf 1006739467)) (node (lf 101716168335497) (lf 954870335869190202) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829040082955) (lf 7600959370658021179432) (lf 58829040082955) (lf 58829040082955)) (node (lf 1621357445551554600) (lf 738678859641421846) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 44533509398537) (lf 3162443) (lf 134148204101652) (lf 44533509398537)) (node (lf 11879702697) (lf 7379472327789397770256) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 9298086850338686091310) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991999184944) (lf 1056842) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 50029859676187) (lf 3228023) (lf 1044919783193903130) (lf 50029859676187)) (node (lf 16711622825) (lf 9371927857734559154200) (lf 16711622825) (lf 16711622825)) (node (lf 9076770979996205891734) (lf 9372062992111659581512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775554777) (lf 1157562559697469558) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1318945) (lf 1080947480969109528) (lf 135254024044626) (lf 1318945)) (node (lf 499761) (lf 9150539909450900865052) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 141296371859464) (lf 14832803997) (lf 14832803997)) (node (lf 140204578824415) (lf 7748272099076415275020) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9887652997286160605194) (lf 3227941) (lf 9002956941965119864846) (lf 9887652997286160605194)) (node (lf 59926672416805) (lf 1135019264605519907) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710733) (lf 9372080988917983051816) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 1125988427595989014) (lf 7449976939) (lf 7449976939))) (node (node (lf 7674566190327676371080) (lf 3359063) (lf 747680006481952790) (lf 7674566190327676371080)) (node (lf 64324987297813) (lf 8043681215233716191248) (lf 64324987297813) (lf 64324987297813)) (node (lf 119860996235458) (lf 9372026952319524274228) (lf 119860996235458) (lf 119860996235458)) (node (lf 68727329169461) (lf 16778535034) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073901723) (lf 3309947) (lf 1107975676206071844) (lf 120409073901723)) (node (lf 1548349) (lf 8855148809891132719132) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 9298276018015710412876) (lf 14564384921) (lf 14564384921)) (node (lf 13946306041455445885018) (lf 9076437670186895654920) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1315079681447600162) (lf 783713199668355102) (lf 137455463252086) (lf 1315079681447600162)) (node (lf 2105521) (lf 7379481342685233922078) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 1125988426924900364) (lf 14967038159) (lf 14967038159)) (node (lf 2105585) (lf 747674508923813900) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 13020250244) (lf 3293449) (lf 1044913185855012878) (lf 13020250244)) (node (lf 1324087980348203042) (lf 1134999473395925027) (lf 1126030756914511980) (lf 1324087980348203042)) (node (lf 117661167575234) (lf 7600959365160463040542) (lf 117661167575234) (lf 117661167575234)) (node (lf 1826977) (lf 88520216379406) (lf 1826977) (lf 1826977))) (node (node (lf 7527046286980976582794) (lf 3506479) (lf 90167201529876) (lf 7527046286980976582794)) (node (lf 11142328850567662002190) (lf 1135024762163740707) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100949364644900102929465414) (lf 9150503889449974857772) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 17248321572) (lf 1957999) (lf 1957999))) (node (node (lf 1252047979033116695) (lf 3178857) (lf 1125982378402594838) (lf 1252047979033116695)) (node (lf 101717107859607) (lf 7379409281792660979736) (lf 101717107859607) (lf 101717107859607)) (node (lf 134155184283858) (lf 8043708259921224646714) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023543) (lf 141303619682378) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084556) (lf 774698303698001936) (lf 91266713468966) (lf 990879889489084556)) (node (lf 16980091037) (lf 7527082315773431414812) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 9298276037806919712880) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084797) (lf 91268592222216) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 110511187370117) (lf 3277077) (lf 8781343811501069385742) (lf 110511187370117)) (node (lf 89462576903014139050622984) (lf 900818886352863267) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107668906121) (lf 9371927861033094037534) (lf 128107668906121) (lf 128107668906121)) (node (lf 15705342146) (lf 108862456250388) (lf 15705342146) (lf 15705342146))) (node (node (lf 113810124972175) (lf 3227973) (lf 1098987168514752532) (lf 113810124972175)) (node (lf 1450033) (lf 6862891436130552741904) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 7600878309163263246382) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485263) (lf 945847192018108454) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84628054252200188107194376) (lf 3441009) (lf 108861986488346) (lf 84628054252200188107194376)) (node (lf 8120639541) (lf 7822320290746845429784) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415255) (lf 9371864833728054919240) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050661371592886) (lf 130852689133676) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664369572614550798350) (lf 774702701744513048) (lf 137452242026566) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 7527172387765978988572) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 725164211529007112) (lf 6241820749) (lf 6241820749)) (node (lf 69827243728991) (lf 8781695088973470040072) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 5033287691) (lf 3277083) (lf 891790798793261070) (lf 5033287691)) (node (lf 128104984289445) (lf 954873077803057187) (lf 128104984289445) (lf 128104984289445)) (node (lf 12175328519692063703115) (lf 8855355982071061905448) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136904835899561) (lf 891801246972297238) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82209907429036952849072136) (lf 3293515) (lf 1108016358136594452) (lf 82209907429036952849072136)) (node (lf 11879686289) (lf 7379481334988652527632) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 9372080992216517935150) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 17248698450) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50029859659787) (lf 3375481) (lf 11006459940) (lf 50029859659787)) (node (lf 67624193450011) (lf 6198817663272125448220) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401685) (lf 8043735291414593568844) (lf 5973401685) (lf 5973401685)) (node (lf 136905641238713) (lf 7748263089678137262088) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270353) (lf 711654505380560924) (lf 134155988795496) (lf 270353)) (node (lf 1564857) (lf 9298140883638609985564) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 1157562552315494408) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099734106302) (lf 9395404812) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 95117487743115) (lf 3162407) (lf 9076842997451894620174) (lf 95117487743115)) (node (lf 11068316686594672459788) (lf 963883583041880142) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 100344827939109294114947084) (lf 9297942734051098345516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960523) (lf 17248239642) (lf 7449960523) (lf 7449960523))) (node (node (lf 29139004497941) (lf 3391835) (lf 9224119716864478986262) (lf 29139004497941)) (node (lf 12416622757) (lf 7822338300747308433424) (lf 12416622757) (lf 12416622757)) (node (lf 6241820755) (lf 8855355989767643299894) (lf 6241820755) (lf 6241820755)) (node (lf 1675407238955171892) (lf 1044943976006484038) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 981886983952629915) (lf 3473789) (lf 9224443983734231646244) (lf 981886983952629915)) (node (lf 8389107771) (lf 6862945485923151052828) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 9150666037728258162766) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140459) (lf 74771756908552) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 99517145063557) (lf 900827138461597726) (lf 1044950569250865226) (lf 99517145063557)) (node (lf 1728707) (lf 6862999530218191224862) (lf 1728707) (lf 1728707)) (node (lf 14966972575) (lf 725162012908371982) (lf 14966972575) (lf 14966972575)) (node (lf 3219847) (lf 115458116829196) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 90169349832837) (lf 3326221) (lf 82472901722126) (lf 90169349832837)) (node (lf 12215189671) (lf 954857684640038947) (lf 12215189671) (lf 12215189671)) (node (lf 5973286983) (lf 8855355976573503766558) (lf 5973286983) (lf 5973286983)) (node (lf 1810593) (lf 1098966829294845966) (lf 1810593) (lf 1810593))) (node (node (lf 17043571204107) (lf 3359035) (lf 945847186716147732) (lf 17043571204107)) (node (lf 131403519221927) (lf 1135039055815114787) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967695) (lf 9298086849239174463532) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 1157552658589745188) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782210711) (lf 3309929) (lf 9224416954439885979670) (lf 118209782210711)) (node (lf 12282290327) (lf 7379472332187444281368) (lf 12282290327) (lf 12282290327)) (node (lf 65426781003847) (lf 8043744288718243676218) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 141304022384714) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 918813493921341456) (lf 1125991174495617062) (lf 1302559)) (node (lf 4228341791) (lf 8043600157037493141532) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 88520216551438) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727329366077) (lf 115457848393736) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 110512261177481) (lf 3211543) (lf 91268994875406) (lf 110512261177481)) (node (lf 89464347826477860678582280) (lf 1144013269854748707) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044953874296258696) (lf 7527046293573482151976) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 134155989721252) (lf 141302814277652) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 113811198828687) (lf 3162439) (lf 135247849668628) (lf 113811198828687)) (node (lf 7583703087) (lf 8043483056850111528976) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 9371783754641110941742) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788374734) (lf 1157559255793827878) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 828750302635278472) (lf 3539313) (lf 10335649818) (lf 828750302635278472)) (node (lf 12416639157) (lf 9371846792941266337816) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 8855392028460266979400) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393817) (lf 137449758998636) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 105014032031887) (lf 837753097467224088) (lf 15972810826) (lf 105014032031887)) (node (lf 17114325167) (lf 8043699236229295472668) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 17248092168) (lf 6241755165) (lf 6241755165)) (node (lf 69826975227967) (lf 1107960283043561480) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 10403045515) (lf 3473693) (lf 1044913185855455246) (lf 10403045515)) (node (lf 128104984289417) (lf 1117002666804314147) (lf 128104984289417) (lf 128104984289417)) (node (lf 12175328519692063694858) (lf 9150512894450206359592) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132506789159081) (lf 1157552657650221078) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059469) (lf 3359055) (lf 693636813235109910) (lf 114908697059469)) (node (lf 16174686353) (lf 8855220860888101011472) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 8855337974269622157364) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804336) (lf 1319020) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10404369013426366930954) (lf 3473785) (lf 130852890460196) (lf 10404369013426366930954)) (node (lf 12685107355) (lf 6715326497336932417564) (lf 12685107355) (lf 12685107355)) (node (lf 8120901717) (lf 8855401037858544992332) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302006923448) (lf 5534662808028219293704) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319057) (lf 900805692213190684) (lf 16375513196) (lf 1319057)) (node (lf 1548473) (lf 9372080982320913285148) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 10805673996) (lf 6376054815) (lf 6376054815)) (node (lf 2105473) (lf 6124994649384040972300) (lf 2105473) (lf 2105473)))) (node (node (node (lf 86321394720901) (lf 3326247) (lf 1125977980356362254) (lf 86321394720901)) (node (lf 97318390243469) (lf 1144027563506122787) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960239378572) (lf 8855247897879028072492) (lf 120960239378572) (lf 120960239378572)) (node (lf 68727060930667) (lf 945844442769276954) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1243022086335823893) (lf 3408225) (lf 127553416003606) (lf 1243022086335823893)) (node (lf 16443154597) (lf 8043708236831480463376) (lf 16443154597) (lf 16443154597)) (node (lf 5973385237) (lf 9371900852629469298742) (lf 5973385237) (lf 5973385237)) (node (lf 136905641205973) (lf 1071965573770756166) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15944730714125) (lf 3383707) (lf 127554489745446) (lf 15944730714125)) (node (lf 4094009373) (lf 7379472334386467536924) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278171) (lf 9298239993616737894484) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067032763) (lf 1107960283042840584) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125906229502117) (lf 963877533244899358) (lf 1108013059601662026) (lf 125906229502117)) (node (lf 21743960136) (lf 8043600158137004769310) (lf 21743960136) (lf 21743960136)) (node (lf 778321) (lf 1157515273717448718) (lf 778321) (lf 778321)) (node (lf 3293443) (lf 134149814779916) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 40134926016521) (lf 3375377) (lf 675618016679084046) (lf 40134926016521)) (node (lf 31338833174565) (lf 1135001672419213347) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028745) (lf 8855364983772758523934) (lf 7047028745) (lf 7047028745)) (node (lf 2105553) (lf 1125988427059118094) (lf 2105553) (lf 2105553))) (node (node (lf 25840603750411) (lf 3408193) (lf 14093533204) (lf 25840603750411)) (node (lf 131403384938639) (lf 1135043453861691427) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491791) (lf 8855419034664868462636) (lf 131406606491791) (lf 131406606491791)) (node (lf 13503521126143666798638) (lf 1157560355171254308) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 963870386419859607) (lf 3309933) (lf 9076870023447705403414) (lf 963870386419859607)) (node (lf 135802505322647) (lf 7379508360984463310872) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907479) (lf 9298140900131284402234) (lf 65427317907479) (lf 65427317907479)) (node (lf 1684415537855774774) (lf 1157559258746617938) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 34636696870927) (lf 981891930814890000) (lf 1044926380263669798) (lf 34636696870927)) (node (lf 8523341879) (lf 7600896313666168111132) (lf 8523341879) (lf 8523341879)) (node (lf 999920078253867162) (lf 17247862817) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 114852675792886373586534460) (lf 134149546344456) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 900812294115631236) (lf 3408153) (lf 115458251046926) (lf 900812294115631236)) (node (lf 92919941079177) (lf 963877534855512118) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829174317131) (lf 9371765736944066543656) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129453998121) (lf 141303619682324) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927837191354318991) (lf 3293511) (lf 1099005860212703252) (lf 927837191354318991)) (node (lf 3288670225) (lf 7526983229984559317008) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 8855355985369596788782) (lf 7583965201) (lf 7583965201)) (node (lf 1144045712696787118) (lf 13288874054) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 972878685320454280) (lf 3309941) (lf 137449289236506) (lf 972878685320454280)) (node (lf 12416622761) (lf 9371864807339775852568) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 9150566955237920948296) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 1157560360539963508) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191075032088930599054) (lf 954870333587488792) (lf 127557442535506) (lf 8191075032088930599054)) (node (lf 516153) (lf 7896134290838605381660) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 945844441561317384) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186097745982) (lf 9224470989938833129480) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 24740957921293) (lf 3490079) (lf 1125977980356083726) (lf 24740957921293)) (node (lf 8560118005452542083208) (lf 963882483530252364) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6241755211) (lf 9150566937645734903848) (lf 6241755211) (lf 6241755211)) (node (lf 1080992018976014504) (lf 1098966829831716886) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 97316510998665) (lf 3277139) (lf 738672809508896790) (lf 97316510998665)) (node (lf 1491124) (lf 7527172381168909221904) (lf 1491124) (lf 1491124)) (node (lf 185823505596499) (lf 9371864822732938641460) (lf 185823505596499) (lf 185823505596499)) (node (lf 2007157) (lf 16375881844) (lf 2007157) (lf 2007157))) (node (node (lf 102814874558603) (lf 3195259) (lf 891802891139465252) (lf 102814874558603)) (node (lf 16845889723) (lf 7600770212876601507868) (lf 16845889723) (lf 16845889723)) (node (lf 8120901657) (lf 9371927886321861476428) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979483) (lf 639585918843469832) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29140078370853) (lf 981891931620196380) (lf 135255903092846) (lf 29140078370853)) (node (lf 1515697) (lf 6862963501421172195358) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 1157552656979132428) (lf 14967070935) (lf 14967070935)) (node (lf 1056881) (lf 84671790792716) (lf 1056881) (lf 1056881)))) (node (node (node (lf 112711552868493) (lf 3506473) (lf 10066509844) (lf 112711552868493)) (node (lf 96768634421388) (lf 1080980466318344227) (lf 96768634421388) (lf 96768634421388)) (node (lf 61028331806795) (lf 9371765739143089799212) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930637) (lf 1071945232335880218) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 3514795) (lf 135249997512726) (lf 1237015)) (node (lf 1499191) (lf 9372026932528314974224) (lf 1499191) (lf 1499191)) (node (lf 7852433429) (lf 9372026953419035902006) (lf 7852433429) (lf 7852433429)) (node (lf 139104664461493) (lf 115459526115402) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 51129237069837) (lf 3506559) (lf 135251071254566) (lf 51129237069837)) (node (lf 12685107373) (lf 9297933718055750565916) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 8855419057754612645974) (lf 67626341195803) (lf 67626341195803)) (node (lf 138004481663163) (lf 7305604282303086018568) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1026915284316102788) (lf 1134993975837745182) (lf 1108016358136594506) (lf 1026915284316102788)) (node (lf 1468220762757857351) (lf 7600896314765679738910) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729169) (lf 10805690382) (lf 729169) (lf 729169)) (node (lf 3416479) (lf 945832893065281548) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1138821) (lf 3383707) (lf 9529622542) (lf 1138821)) (node (lf 10846928735012546469922) (lf 963862685005709347) (lf 1071984262045859944) (lf 10846928735012546469922)) (node (lf 118211393167559) (lf 9150422816960100646942) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 945844441963970574) (lf 1827033) (lf 1827033))) (node (node (lf 6346382602072256233604) (lf 3522861) (lf 10334978068) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 1144030862041055267) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 7822338316140471222316) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788193594314407980) (lf 11006148641) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1252030385236410391) (lf 3260771) (lf 1071939182068842518) (lf 1252030385236410391)) (node (lf 12416639143) (lf 7526974227183351070744) (lf 12416639143) (lf 12416639143)) (node (lf 120960776315090) (lf 8855355991966666555450) (lf 120960776315090) (lf 120960776315090)) (node (lf 1135043461982617780) (lf 17247862858) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 121506572230797) (lf 702640709056036880) (lf 9076689888258703278118) (lf 121506572230797)) (node (lf 16980091061) (lf 7600842270470639566876) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961290) (lf 9298239996915272777818) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1144052309766652090) (lf 738665110645800968) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 92918464454789) (lf 3522833) (lf 693632412906897422) (lf 92918464454789)) (node (lf 57727112224777) (lf 1080959575597105187) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 8855419026968287068190) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925349) (lf 270356) (lf 1925349) (lf 1925349))) (node (node (lf 9961593105864873598986) (lf 3547567) (lf 16509747220) (lf 9961593105864873598986)) (node (lf 1071961176731410574) (lf 7895891089861657165840) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092566125265038) (lf 9298276000423524368428) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 11141128230) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 31337759301641) (lf 3309935) (lf 747682205505208346) (lf 31337759301641)) (node (lf 3825655833) (lf 7379535382582227583000) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 8855355999663247949896) (lf 119311441748119) (lf 119311441748119)) (node (lf 139654621749462) (lf 1157560359734657128) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 52231030431767) (lf 702645107102547992) (lf 130855172161606) (lf 52231030431767)) (node (lf 12819325103) (lf 9150422815860589019164) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 88519813005320) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609204125884) (lf 1098953083654324232) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1812045835) (lf 3162395) (lf 135249460641806) (lf 1812045835)) (node (lf 128105521160359) (lf 981891933633462330) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033081278475) (lf 7822320299542938452008) (lf 50033081278475) (lf 50033081278475)) (node (lf 1621361843598065704) (lf 1157515274254319638) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 82208726765350394861289480) (lf 3195211) (lf 135247849947156) (lf 82208726765350394861289480)) (node (lf 11879702673) (lf 7527046280379342618640) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 7896161322331974303790) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991998988336) (lf 2105418) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 32437539397643) (lf 3252619) (lf 91270471270436) (lf 32437539397643)) (node (lf 16711622809) (lf 9298239960631389061144) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061472918) (lf 9372081006510169096264) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456473) (lf 5239505895649074839560) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270367) (lf 1116976278524944408) (lf 137453047332946) (lf 270367)) (node (lf 466993) (lf 8043744272225569259548) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 1071945231127920648) (lf 14832738461) (lf 14832738461)) (node (lf 140204578824383) (lf 9076437672385918910476) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9887797112474236461066) (lf 3260709) (lf 9076743918260092289038) (lf 9887797112474236461066)) (node (lf 59927477723173) (lf 1144026463994478627) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315529805) (lf 7527055302971760164908) (lf 7315529805) (lf 7315529805)) (node (lf 8255283307) (lf 738678859909857306) (lf 8255283307) (lf 8255283307))) (node (node (lf 7674638256168252850316) (lf 3424599) (lf 7748380190965030502422) (lf 7674638256168252850316)) (node (lf 11363464596172608667668) (lf 9150485859658302554128) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 119861130453186) (lf 9372080995515052818484) (lf 119861130453186) (lf 119861130453186)) (node (lf 1675407239156768852) (lf 17249026170) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 120409073868939) (lf 3375485) (lf 1125990074983989284) (lf 120409073868939)) (node (lf 4094124085) (lf 9150296715071022415900) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 9372062994310682837068) (lf 14564368585) (lf 14564368585)) (node (lf 13946306041455445884986) (lf 693629111150739464) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 99517413531813) (lf 810734797835231262) (lf 108858899513414) (lf 99517413531813)) (node (lf 2105505) (lf 7600842271570151194654) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 1157562552583929868) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 9002758782482003574796) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 9463472261) (lf 3326217) (lf 78072573493262) (lf 9463472261)) (node (lf 100617059377319) (lf 1144006672784883747) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661570228418) (lf 8043681222930297585694) (lf 117661570228418) (lf 117661570228418)) (node (lf 1810649) (lf 141296774512654) (lf 1810649) (lf 1810649))) (node (node (lf 7527046286980775231620) (lf 3391797) (lf 11140382740) (lf 7527046286980775231620)) (node (lf 91277957943850287122137102) (lf 1144031961552699427) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929432590) (lf 9298077842039919706156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574827) (lf 90170758610980) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 100615985504407) (lf 3211625) (lf 1044917584170647574) (lf 100615985504407)) (node (lf 12819292327) (lf 7895918115857467949080) (lf 12819292327) (lf 12819292327)) (node (lf 134155184308437) (lf 7896161328929044070458) (lf 134155184308437) (lf 134155184308437)) (node (lf 69827109511255) (lf 135250735710282) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 990895282853224602) (lf 783705503086960656) (lf 1071947978161864742) (lf 990895282853224602)) (node (lf 1564735) (lf 8043591149838238384156) (lf 1564735) (lf 1564735)) (node (lf 121510733439131) (lf 9372063014101892137072) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019293) (lf 747672312182259720) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 110512261111941) (lf 3293461) (lf 9002704740385986658318) (lf 110512261111941)) (node (lf 89464347826477860678582308) (lf 918833285130780707) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1044953874766045382) (lf 9298239963929923944478) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16443580645) (lf 10805133332) (lf 16443580645) (lf 16443580645))) (node (node (lf 113811198713999) (lf 3260741) (lf 115454224449556) (lf 113811198713999)) (node (lf 3288719405) (lf 7379400270195359711248) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 9371765740242601426990) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485231) (lf 1157540564095877158) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101715094462601) (lf 3457393) (lf 10335371290) (lf 101715094462601)) (node (lf 3825541145) (lf 8043681219631762702360) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 8855365006862502707272) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654554370230) (lf 141303216980076) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 86441664369572614550765582) (lf 783709901133471768) (lf 14093533258) (lf 86441664369572614550765582)) (node (lf 12819292319) (lf 8043681221830785957916) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 738678858701897736) (lf 8389369941) (lf 8389369941)) (node (lf 69827243728959) (lf 9076842994153359736840) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 5033385995) (lf 3375389) (lf 9076689875064563744782) (lf 5033385995)) (node (lf 101716168319113) (lf 963880277192015907) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175256455500821782538) (lf 9298077839840896450600) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 128108474212521) (lf 88520752971798) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907429036952849055752) (lf 3342667) (lf 1126034055449444372) (lf 82209907429036952849055752)) (node (lf 16174686381) (lf 7527055287578597376016) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 9371765743541136310324) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074417) (lf 15570575464) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738740763) (lf 3408249) (lf 115459727441956) (lf 50031738740763)) (node (lf 1414164371881811994) (lf 6346391615862070296604) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 5973401673) (lf 8855392030659290234956) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812360920) (lf 8559919828922833928200) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319071) (lf 878288799225069596) (lf 135255500439656) (lf 1319071)) (node (lf 1564849) (lf 9371927859933582409756) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 141296639574028) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099733975230) (lf 76970780164108) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 112709673787531) (lf 3211559) (lf 1071934784022609934) (lf 112709673787531)) (node (lf 11068532865974057410596) (lf 981897981551394894) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14765654221) (lf 9371729710346070769708) (lf 14765654221) (lf 14765654221)) (node (lf 8255266891) (lf 1157533966220705818) (lf 8255266891) (lf 8255266891))) (node (node (lf 46731190542357) (lf 3490139) (lf 108861718052886) (lf 46731190542357)) (node (lf 16443187381) (lf 8855355968876922372112) (lf 16443187381) (lf 16443187381)) (node (lf 7852433491) (lf 9298077847537477845046) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028069) (lf 1157552660871446598) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 981886983818403978) (lf 3506557) (lf 108862791794726) (lf 981886983818403978)) (node (lf 4094074925) (lf 7379454319987958022172) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 9298239990318203011150) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140411) (lf 1044909887320129544) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 125906229469349) (lf 918821190502735902) (lf 1098993765584617546) (lf 125906229469349)) (node (lf 5704884297) (lf 7379508364282998194206) (lf 5704884297) (lf 5704884297)) (node (lf 17114587295) (lf 725164211931660302) (lf 17114587295) (lf 17114587295)) (node (lf 3227907) (lf 127552744914956) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1122313) (lf 3211535) (lf 675618014397382670) (lf 1122313)) (node (lf 12215238823) (lf 954870334929666092) (lf 12215238823) (lf 12215238823)) (node (lf 7047028807) (lf 9298077834343338311710) (lf 7047028807) (lf 7047028807)) (node (lf 1777873) (lf 1157559254183215118) (lf 1777873) (lf 1777873))) (node (node (lf 25840603766799) (lf 3473723) (lf 1098969576328445972) (lf 25840603766799)) (node (lf 131403519221903) (lf 1135039060579942512) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 9371873825534146887724) (lf 131406606491847) (lf 131406606491847)) (node (lf 61030076637231) (lf 141298250907684) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 100066162573463) (lf 3342697) (lf 1098960780235997206) (lf 100066162573463)) (node (lf 16577388711) (lf 7527046284777389129752) (lf 16577388711) (lf 16577388711)) (node (lf 47834326425623) (lf 8855401027962940342330) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684415537923154006) (lf 1157552661676752978) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 17044242358287) (lf 927820693310300176) (lf 9002956955159259398182) (lf 17044242358287)) (node (lf 8523341883) (lf 9371765730346996776988) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 10805583892) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658419772) (lf 127552476479496) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 110512261243017) (lf 3277079) (lf 747675608435441678) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 918834384642424867) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443769480) (lf 8855211866882985787432) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 10805411860) (lf 1908841) (lf 1908841))) (node (node (lf 783713206245908618) (lf 3211591) (lf 1044950569250865172) (lf 783713206245908618)) (node (lf 3288703017) (lf 6346391609265000529936) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 7600959373956556062766) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788374702) (lf 1157560355305472038) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 972865490711134344) (lf 3178869) (lf 130852219371546) (lf 972865490711134344)) (node (lf 12416639145) (lf 7822338305145354944536) (lf 12416639145) (lf 12416639145)) (node (lf 118211661586583) (lf 9150539933640156676168) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393785) (lf 141304022384748) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 122606218076303) (lf 900803493189935128) (lf 16375513162) (lf 122606218076303)) (node (lf 17114325151) (lf 8855355975473992138780) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 891801246032773128) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634747998) (lf 1125974681821478920) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 84671925944459) (lf 3490077) (lf 78072573935630) (lf 84671925944459)) (node (lf 6789194545579406164104) (lf 1135017065582231587) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 9150539916047970631720) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 88520753250326) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015049) (lf 3162451) (lf 90170020102166) (lf 97316511015049)) (node (lf 8855234388183685070992) (lf 7379508356586416799760) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1522266157846528083) (lf 7822338320538517733428) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153054011731607728) (lf 2105452) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10404369013426501148682) (lf 3506553) (lf 134151425392676) (lf 10404369013426501148682)) (node (lf 16845873339) (lf 6862900449926877265948) (lf 16845873339) (lf 16845873339)) (node (lf 5973385241) (lf 9298122895628379537484) (lf 5973385241) (lf 5973385241)) (node (lf 9445854496202495295672) (lf 5682236760618164142088) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 303139) (lf 918820090991108124) (lf 16509747308) (lf 303139)) (node (lf 1548465) (lf 6862945487022662680606) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 17248124940) (lf 8523604047) (lf 8523604047)) (node (lf 1056895) (lf 82472767504396) (lf 1056895) (lf 1056895)))) (node (node (node (lf 95117487743109) (lf 3375401) (lf 9003083042754686468110) (lf 95117487743109)) (node (lf 103915460010125) (lf 963886874261880867) (lf 103915460010125) (lf 103915460010125)) (node (lf 14765629580) (lf 9150395803058917769260) (lf 14765629580) (lf 14765629580)) (node (lf 68726792478797) (lf 1157540563290570778) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1243039678521868309) (lf 3440993) (lf 10067214358) (lf 1243039678521868309)) (node (lf 134702591025317) (lf 8855364976076177129488) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852499029) (lf 9371909859828724056118) (lf 7852499029) (lf 7852499029)) (node (lf 136905641205941) (lf 1157555959406379078) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 33537051025429) (lf 3408255) (lf 11140956198) (lf 33537051025429)) (node (lf 8389107757) (lf 7527046286976412385308) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 9372026969911710318676) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578791643) (lf 82472499068936) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 125906229436549) (lf 981891931754414110) (lf 1126027458379579466) (lf 125906229436549)) (node (lf 21743960140) (lf 9371765731446508404766) (lf 21743960140) (lf 21743960140)) (node (lf 761945) (lf 747686058359308302) (lf 761945) (lf 761945)) (node (lf 3318163) (lf 135249326424076) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 40134926082057) (lf 3408145) (lf 9002686725987477143566) (lf 40134926082057)) (node (lf 22542605918217) (lf 927837185984806947) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 9371873817837565493278) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 1157562552718147598) (lf 1712289) (lf 1712289))) (node (node (lf 43432789794827) (lf 3440961) (lf 15570108436) (lf 43432789794827)) (node (lf 131404458745999) (lf 1144050653250650147) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978771065200838) (lf 9298140892434703007788) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 13503584176538449985582) (lf 1125990077601628196) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117659959279767) (lf 3342701) (lf 9224443976037650251798) (lf 117659959279767)) (node (lf 135801968320663) (lf 7527082313574408159256) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 9371927876426256826426) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672215) (lf 1108000967859552338) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52228882915343) (lf 1080943082922598416) (lf 13288161350) (lf 52228882915343)) (node (lf 4228243487) (lf 7822257242551085383708) (lf 4228243487) (lf 4228243487)) (node (lf 1126021967399051418) (lf 141303619682337) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1153060609606975708) (lf 135249057988616) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 900812294652502148) (lf 3424537) (lf 127552879132686) (lf 900812294652502148)) (node (lf 128104447402149) (lf 1116992771199516707) (lf 128104447402149) (lf 128104447402149)) (node (lf 43435877294091) (lf 7379535391378320605224) (lf 43435877294091) (lf 43435877294091)) (node (lf 66527500509225) (lf 141303753916436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927837191354310794) (lf 3342663) (lf 1108013059601661972) (lf 927837191354310794)) (node (lf 7583703081) (lf 8043492064049366286352) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 9298077843139431333934) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 17248600134) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 3342709) (lf 8560181047596826542106) (lf 1269787)) (node (lf 12416622745) (lf 7896134288639582126104) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 9298239987019668127816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 1126034058066739316) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843104918) (lf 963853888912646168) (lf 14093746258) (lf 8191210140627843104918)) (node (lf 516145) (lf 8043708243428550230044) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 1044923633363648520) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711701987074490430) (lf 5534662810227242549260) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 42333143965709) (lf 3522847) (lf 8560235084195285319694) (lf 42333143965709)) (node (lf 8560118009301034123400) (lf 981896874993221667) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7315497035) (lf 9298239969427482083368) (lf 7315497035) (lf 7315497035)) (node (lf 1117020815994978472) (lf 1157559254720086038) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 114908697043081) (lf 3293523) (lf 9224110709665224228886) (lf 114908697043081)) (node (lf 1523892) (lf 7600959357463881646096) (lf 1523892) (lf 1523892)) (node (lf 120410953392339) (lf 8855392017465150701620) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 17248977012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120407060603019) (lf 3219847) (lf 9224263839749136498724) (lf 120407060603019)) (node (lf 138001528610971) (lf 7822131141761518780444) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 9150666036628746534988) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979451) (lf 7748272096877392019464) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10773132750418941878306) (lf 1116978477548199964) (lf 137454926381166) (lf 10773132750418941878306)) (node (lf 1515681) (lf 7527046288075924013086) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 141296640294924) (lf 14967070927) (lf 14967070927)) (node (lf 2105599) (lf 693631315676971020) (lf 2105599) (lf 2105599)))) (node (node (node (lf 95118293049477) (lf 3522857) (lf 891795194289242132) (lf 95118293049477)) (node (lf 103365905588364) (lf 1117009263874179107) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535523106831) (lf 7527109346167288709164) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930605) (lf 1157555956453589018) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 30238650343447) (lf 3539297) (lf 137449020801046) (lf 30238650343447)) (node (lf 65424633159703) (lf 9372080975723843518480) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 9372062982216054931510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 141301337702474) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663781805736280084) (lf 3539327) (lf 137450094542886) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 6715398554930970476572) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 9298239994716249522262) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052860663447770) (lf 693629114372014088) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1026919682362613892) (lf 1144001175226703902) (lf 1126034055449444426) (lf 1026919682362613892)) (node (lf 1468220762757857351) (lf 7822257243650597011486) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056857) (lf 17248141326) (lf 1056857) (lf 1056857)) (node (lf 3449251) (lf 1044912086343827468) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 1597573) (lf 3178761) (lf 891790796242714638) (lf 1597573)) (node (lf 1324083581899038754) (lf 1080956277062172707) (lf 1099009158747635820) (lf 1324083581899038754)) (node (lf 963883583378350274) (lf 9297996769550045495326) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827025) (lf 1044923633766301710) (lf 1827025) (lf 1827025))) (node (node (lf 7526974222789667537028) (lf 3359023) (lf 84667361607700) (lf 7526974222789667537028)) (node (lf 11142112670088899641358) (lf 981902379597906006) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 52232104501263) (lf 8043699245025388494892) (lf 52232104501263) (lf 52232104501263)) (node (lf 13429734148749316948012) (lf 11007172644) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1252047977422454807) (lf 3309923) (lf 1098960780235718678) (lf 1252047977422454807)) (node (lf 12416639127) (lf 8043483061248158040088) (lf 12416639127) (lf 12416639127)) (node (lf 1098999269854716114) (lf 9298077849736501100602) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1117027413064843444) (lf 130852689133642) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 121508719730843) (lf 711647908310794256) (lf 945847186716442662) (lf 121508719730843)) (node (lf 12684992669) (lf 8043564128240474112028) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 9372026973210245202010) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 738665112927502344) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110510650499205) (lf 3178773) (lf 8559982882616152113166) (lf 110510650499205)) (node (lf 57727649128457) (lf 1116988373152940067) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147913) (lf 9150566932148176764958) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876163) (lf 1318932) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387275) (lf 3178821) (lf 16778215444) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 5829873768000938803216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978770998018190) (lf 9372080991117006307372) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140203907735727) (lf 17248337958) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84628054252200188107210772) (lf 3375473) (lf 7748380193164053757978) (lf 84628054252200188107210772)) (node (lf 8120639543) (lf 8043618169236979400728) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 9150503904843137646664) (lf 135804250415303) (lf 135804250415303)) (node (lf 139654621749430) (lf 1126027460996972648) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 86441664234464075638292494) (lf 711652306357305368) (lf 134153707094086) (lf 86441664234464075638292494)) (node (lf 12819325087) (lf 9297996768450533867548) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 141296371138568) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 1107960283043282952) (lf 2089087) (lf 2089087)))) (node (node (node (lf 5033271307) (lf 3195163) (lf 137448483930126) (lf 5033271307)) (node (lf 128104447402121) (lf 1080966172666970147) (lf 128104447402121) (lf 128104447402121)) (node (lf 58829174300683) (lf 8043681228427855724584) (lf 58829174300683) (lf 58829174300683)) (node (lf 132506789388489) (lf 10805755926) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 82209907356971112272592904) (lf 3244363) (lf 137447141638164) (lf 82209907356971112272592904)) (node (lf 16174686383) (lf 7600833256674315042832) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 9298239972726016966702) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991730552880) (lf 14093533217) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50029725442059) (lf 3277175) (lf 747687703063347236) (lf 50029725442059)) (node (lf 1531963) (lf 9372026936926361485336) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 8855365009061525962828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 6124949611188743929864) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270365) (lf 1134990677302861848) (lf 15570141288) (lf 270365)) (node (lf 96718788214909369626001440) (lf 8855419025868775440412) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 1157559253780561928) (lf 16980353181) (lf 16980353181)) (node (lf 140204310388927) (lf 675616911396077580) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9887797121270329483274) (lf 3309861) (lf 1044913186124136462) (lf 9887797121270329483274)) (node (lf 59926403915789) (lf 1144026468625399884) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315628109) (lf 7600842279266732589100) (lf 7315628109) (lf 7315628109)) (node (lf 7315742795) (lf 1157516374034399258) (lf 7315742795) (lf 7315742795))) (node (node (lf 7674638256168252850312) (lf 3539287) (lf 9002758787979561713686) (lf 7674638256168252850312)) (node (lf 11363716799950966136868) (lf 9298059812248247402512) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1744981) (lf 8043618185729653817398) (lf 1744981) (lf 1744981)) (node (lf 1675407239156768820) (lf 141300532330566) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 837756402579759242) (lf 3391869) (lf 9076843009546522525732) (lf 837756402579759242)) (node (lf 4094124077) (lf 9297870667660967264284) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 9372081008709192351820) (lf 16711885013) (lf 16711885013)) (node (lf 13946297033705294348346) (lf 747672307484491784) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 95119098552453) (lf 819741997224189982) (lf 1107994367903744070) (lf 95119098552453)) (node (lf 9445588753034933305504) (lf 8043564129339985739806) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 88520215658510) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 108861046964236) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 11074084997) (lf 3178765) (lf 1098956382188765198) (lf 11074084997)) (node (lf 100067236446375) (lf 810742494416699427) (lf 100067236446375) (lf 100067236446375)) (node (lf 1646665) (lf 7600977379558972555294) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 1071945231530573838) (lf 1810641) (lf 1810641))) (node (node (lf 7527046286980976582788) (lf 3424565) (lf 891803990382395412) (lf 7527046286980976582788)) (node (lf 11142328850567594819598) (lf 1135026961187029027) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405666967751) (lf 9371864818334892130348) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 141298250629156) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118208171548823) (lf 3228009) (lf 8781695096670051434518) (lf 118208171548823)) (node (lf 12819292311) (lf 8043492068447412797464) (lf 12819292311) (lf 12819292311)) (node (lf 1761367) (lf 8043735281518988918842) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 141303753916490) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414157133615939724) (lf 900799095143424016) (lf 1098969576328740902) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 6863008536317934354460) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139035) (lf 9372081028500401651824) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732019261) (lf 108860778528776) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 92919001391241) (lf 3326229) (lf 90169483231246) (lf 92919001391241)) (node (lf 89464347790445215167578120) (lf 954862082686615587) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 972891882211819656) (lf 9372026940224896368670) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15638241445) (lf 17247584276) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124955787) (lf 3293509) (lf 127550328750100) (lf 113810124955787)) (node (lf 3288719401) (lf 7600761199080276983824) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 8043618181331607306286) (lf 5436465169) (lf 5436465169)) (node (lf 131407411798191) (lf 1044926383820439590) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 119307280507017) (lf 3482023) (lf 115459056353306) (lf 119307280507017)) (node (lf 8120639529) (lf 8855337958876459368472) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 9150512912042392404040) (lf 135804653068499) (lf 135804653068499)) (node (lf 2039929) (lf 141303619682412) (lf 2039929) (lf 2039929))) (node (node (lf 87421577519247) (lf 810731499300347928) (lf 15570108490) (lf 87421577519247)) (node (lf 17114325175) (lf 7822338307344378200092) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 9127075848) (lf 6241820701) (lf 6241820701)) (node (lf 69827243663423) (lf 9224416946743304585224) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 9597722763) (lf 3391773) (lf 9224263827654508593166) (lf 9597722763)) (node (lf 128105521160357) (lf 963880284506996808) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175328513094859710474) (lf 9371864816135868874792) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 136905372803273) (lf 945844442500841494) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 79724190736521) (lf 3391821) (lf 6125012669280108625942) (lf 79724190736521)) (node (lf 11879653521) (lf 7600842263873569800208) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 8043618184630142189620) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 17248878696) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738707979) (lf 3424633) (lf 127554355527716) (lf 50031738707979)) (node (lf 1414197357364871227) (lf 6420178592157042720796) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8120901719) (lf 9150539935839179931724) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812360888) (lf 9002641686692668473352) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319069) (lf 819740897712562204) (lf 137454523727976) (lf 1319069)) (node (lf 1564833) (lf 9298239962830412316700) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 1157509776025010188) (lf 6376087583) (lf 6376087583)) (node (lf 9445881521099197104318) (lf 1044912086343385100) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 95118293049483) (lf 3260711) (lf 1098956382189486094) (lf 95118293049483)) (node (lf 11068532865974057410572) (lf 1080977167783411747) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 120960239378572) (lf 7527082324569524437036) (lf 120960239378572) (lf 120960239378572)) (node (lf 16846282987) (lf 88521021407258) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 3318163) (lf 10066935830) (lf 46732801155093)) (node (lf 12685058213) (lf 9298077826646756917264) (lf 12685058213) (lf 12685058213)) (node (lf 5704933397) (lf 9371864823832450269238) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028053) (lf 108862456561734) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 981886983952621706) (lf 3539325) (lf 11140677670) (lf 981886983952621706)) (node (lf 4094074909) (lf 8043537106642709839900) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 9372026966613175435342) (lf 16711884953) (lf 16711884953)) (node (lf 139105067163867) (lf 74774038609928) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 125905424130181) (lf 927828389891694622) (lf 127550597431370) (lf 125905424130181)) (node (lf 178126521466952) (lf 8043591150937750011934) (lf 178126521466952) (lf 178126521466952)) (node (lf 778333) (lf 1157509776159227918) (lf 778333) (lf 778333)) (node (lf 3252619) (lf 9396125708) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 22541666230281) (lf 3244303) (lf 7748308128972945932302) (lf 22541666230281)) (node (lf 1384489) (lf 1080958476085461027) (lf 1384489) (lf 1384489)) (node (lf 4899528713) (lf 9371864810638310735902) (lf 4899528713) (lf 4899528713)) (node (lf 2105561) (lf 1107974028549603342) (lf 2105561) (lf 2105561))) (node (node (lf 43432789811215) (lf 3350935) (lf 13288128532) (lf 43432789811215)) (node (lf 105015105872015) (lf 1144046255204073507) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 9150539918246993887276) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826438094895) (lf 1157559255659610148) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117658348617879) (lf 3178861) (lf 1107967979624955926) (lf 117658348617879)) (node (lf 16577388695) (lf 8855211858086892765208) (lf 16577388695) (lf 16577388695)) (node (lf 65426781003799) (lf 8855419042361449857082) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684415537923153974) (lf 141301337915474) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 34636696870935) (lf 954842291477176336) (lf 9076743931454231822374) (lf 34636696870935)) (node (lf 4228309039) (lf 7379535384781250838556) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855771) (lf 1319041) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 9127690248) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 756688309946753156) (lf 3293463) (lf 108861181181966) (lf 756688309946753156)) (node (lf 97318121824421) (lf 954863182198259747) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044953874766045320) (lf 7600842277067709333544) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 66528037642313) (lf 17247862804) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927828394321764490) (lf 3227975) (lf 115455969345556) (lf 927828394321764490)) (node (lf 3288702993) (lf 6862900443329807499280) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 8855337970971087274030) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913600174) (lf 1125991177113255974) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 972878685320454294) (lf 3195253) (lf 134150754304026) (lf 972878685320454294)) (node (lf 12416639129) (lf 8855355973274968883224) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164759) (lf 9298113886230101524552) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440295481) (lf 1126030759531855982) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 105014031999119) (lf 918817891967852568) (lf 16509747274) (lf 105014031999119)) (node (lf 9371806279240076607646) (lf 9298077833243826683932) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853205) (lf 1157533965012746248) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186634747966) (lf 9003083039456151584776) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1155085) (lf 3359007) (lf 1071934784022331406) (lf 1155085)) (node (lf 8560118009301034123428) (lf 1144024264971190307) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436448843) (lf 9371900844932887904296) (lf 5436448843) (lf 5436448843)) (node (lf 1117024664621449416) (lf 141297311383574) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 114908697059465) (lf 3195219) (lf 7305649325995941199894) (lf 114908697059465)) (node (lf 12550856885) (lf 9371765723749927010320) (lf 12550856885) (lf 12550856885)) (node (lf 185823237144659) (lf 8855355988668131672116) (lf 185823237144659) (lf 185823237144659)) (node (lf 9445818464106941382832) (lf 15973228654) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 102815008792731) (lf 3539321) (lf 135250937036836) (lf 102815008792731)) (node (lf 138001394393243) (lf 7379409283991684235292) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901705) (lf 8855419052257054507084) (lf 8120901705) (lf 8120901705)) (node (lf 2056315) (lf 78074452492296) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 954848888546943004) (lf 16778215532) (lf 319523)) (node (lf 1548449) (lf 7379454321087469649950) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 1157533965281181708) (lf 6375989279) (lf 6375989279)) (node (lf 1056893) (lf 8559964867118130970636) (lf 1056893) (lf 1056893)))) (node (node (node (lf 95118293082253) (lf 3424553) (lf 9224443971639603740686) (lf 95118293082253)) (node (lf 846773498580074636) (lf 963886881576763476) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120960239378572) (lf 9297969755648862617644) (lf 120960239378572) (lf 120960239378572)) (node (lf 68726792478765) (lf 1157552657918656538) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1243039680132481045) (lf 3473761) (lf 130851950936086) (lf 1243039680132481045)) (node (lf 134702859460773) (lf 9298113855443775946768) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241820693) (lf 8855419040162426601526) (lf 6241820693) (lf 6241820693)) (node (lf 136905641074869) (lf 1107994370789785670) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 51129237069845) (lf 3441023) (lf 130853024677926) (lf 51129237069845)) (node (lf 8389107741) (lf 8043555121041219354652) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905947) (lf 9372062998708729348180) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578791611) (lf 675614715862499336) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 810742502202318980) (lf 1080950779503992862) (lf 130849266565194) (lf 810742502202318980)) (node (lf 1630279) (lf 7379535385880762466334) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 1157516373229092878) (lf 761937) (lf 761937)) (node (lf 3326211) (lf 137448349712396) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1188989885655154697) (lf 3440913) (lf 9076473702282449567758) (lf 1188989885655154697)) (node (lf 57727112241189) (lf 927848737299611694) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 7896161313535881281566) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445732885817342951584) (lf 141297310679060) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863536651) (lf 3473729) (lf 884756) (lf 43433863536651)) (node (lf 855780697969049742) (lf 1144052852273938467) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378695822) (lf 9150666019036560490540) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140203907735787) (lf 1157562554194542628) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253401) (lf 3211631) (lf 9224470997635414523926) (lf 1253401)) (node (lf 9076653869361651826838) (lf 7822230218754297856024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 9298239979323086733370) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672183) (lf 141302814310504) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52231030431771) (lf 1116971880478433296) (lf 115462009143366) (lf 52231030431771)) (node (lf 8523341871) (lf 7896044218846057807900) (lf 8523341871) (lf 8523341871)) (node (lf 1126020867820241050) (lf 141304022384673) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1153060609606975676) (lf 137448081276936) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 900812294652559497) (lf 3473689) (lf 9530343438) (lf 900812294652559497)) (node (lf 97318121824393) (lf 1144014369366392867) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829979623499) (lf 8043618178033072422952) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361844068098120) (lf 141304022384660) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1187857) (lf 3490121) (lf 1126027458379579412) (lf 1187857)) (node (lf 7583703057) (lf 7527028265980833103888) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 8043708253324154880046) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946281) (lf 606241) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 17044376608779) (lf 3162487) (lf 84669643702298) (lf 17044376608779)) (node (lf 16711622837) (lf 9150539907251877609496) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 9372026963314640552008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955257345633878072) (lf 1157562559563251828) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8191210140627843104910) (lf 963877532842246168) (lf 130855977467986) (lf 8191210140627843104910)) (node (lf 1056831) (lf 7896161312436369653788) (lf 1056831) (lf 1056831)) (node (lf 14832804045) (lf 1157552656710696968) (lf 14832804045) (lf 14832804045)) (node (lf 140204578889967) (lf 78074720927756) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 42334217707533) (lf 3178789) (lf 945833994321805326) (lf 42334217707533)) (node (lf 8560118009301034107016) (lf 1080976068271767587) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5167996941) (lf 9372026945722454507560) (lf 5167996941) (lf 5167996941)) (node (lf 1117024664621220008) (lf 1107974029086474262) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114910844559497) (lf 3342675) (lf 91269531746326) (lf 114910844559497)) (node (lf 1523894) (lf 7822320286348798918672) (lf 1523894) (lf 1523894)) (node (lf 981902380739748034) (lf 8855419039062914973748) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727597867061) (lf 16510099574) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120409073885339) (lf 3244411) (lf 1044925280483360804) (lf 120409073885339)) (node (lf 16845856923) (lf 7895918118056491204636) (lf 16845856923) (lf 16845856923)) (node (lf 14564384969) (lf 9298239989218691383372) (lf 14564384969) (lf 14564384969)) (node (lf 68727731871803) (lf 8559928836122088685576) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1315075283132653602) (lf 1144000075715076124) (lf 135256305746036) (lf 1315075283132653602)) (node (lf 2105529) (lf 8043555122140730982430) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 1157555955514064908) (lf 17114587355) (lf 17114587355)) (node (lf 2105597) (lf 90169349013516) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112710479093893) (lf 3375405) (lf 82468338319380) (lf 112710479093893)) (node (lf 103365704188044) (lf 1117009268907638868) (lf 103365704188044) (lf 103365704188044)) (node (lf 61028197556295) (lf 8043618180232095678508) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722466349) (lf 1157559254988521498) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47830836387863) (lf 3162467) (lf 891795194558070806) (lf 47830836387863)) (node (lf 11437260579666835849238) (lf 5829873772398985314328) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 134704738771155) (lf 9372080996614564446262) (lf 134704738771155) (lf 134704738771155)) (node (lf 134705544077493) (lf 127554154201162) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 85837127663781805736280076) (lf 107212584542232) (lf 891803990651093030) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 6862972507520915324956) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 9372026971011221946454) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144052860663447738) (lf 8559982879317617229832) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1026919682631049348) (lf 774711497837576227) (lf 9003056058540317540434) (lf 1026919682631049348)) (node (lf 179225630408775) (lf 7896044219945569435678) (lf 179225630408775) (lf 179225630408775)) (node (lf 729121) (lf 891801246435426318) (lf 729121) (lf 729121)) (node (lf 3482023) (lf 8560235083095773691916) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p40852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ec15f81cb0fc233f43e983e50e7e25344a787fb0ffa213c40f88f502fe0324300813d033a02449718bf4834b186c30b86c30c6a10dc3ee87e319f61f8467e86c30c7230ec31a87df19fe1f4c9889315006a00cc5918ad70392156c25d81a519de16c433d931300ae033440e881f1042208c3fd87fd0ffe2004467883d11ee24c423581290c021b142418cf1241e33d4395851b1e614c4e3ee87e319f61f7c67f867b1bba017498941a58fba1f8c67d87e119fa1b0c31c8c3b00662b5c01a8b23262a4c4430d8611034a11da989d2f9172906963ee87e319f612ec3f08cfd0ab607243ef8cff00ae033440e881f10421fec3fe87ff109e220441e889f11ee04a40d28b95010631ec33e837504dd069607d87df0fba33fc3e9860907ca0f442da83770c0205fc1e381a5027a06f45fa46c38fba1f8c67d87df19fe186c30886c30cf624ae2368cee8d871f743f08cfd0fc633ec3ef8cff0fa6370c78f842726221b0c49587fd129e4c549898cf30dba154c39f53138fba1f8467e8dc3262a3c7c2138ef1081e139c989854f263310041f99317a48622ca98ac32f066230ec01a8b22a627370c78f84270fba1f8c67d93110d8624ac3fe894f0fc233f43e986170c221cfc36d850c8d871f743f18cfb0fa6186c30886090d921b0c25984ad09761a2c6778cf115ae11dc06784a4a6230af415f8c3b00662b5a987c2bf0976033277ec5831df94c3615f84bb0d914c2e1bb85b50e7e1e6c4a6930992d2259a0eece930ff20772457c86710d323bc45747f990d21fe41fa53078cae3c8a981d3031e354c164018842a60713bc71d53018b6a0ddc0bf4e3d9c7a1cc471952ff8c6e3b3a740c75f1d014bf61f888a78c46229c97dc95911fd4be630883e507b2064297bc35f05bd4bd6025844ea4a718c492948db80a605ba3f8c00311b6248c3f852f3835e05a2978c61b0c2e003421b47e58006008c40387e4a50f21ac403c959100d21ce439928708014bbe29a840ca5db014c00552eb85c6078a974c6510ea94b9e16481e504a92dee973836b06ce2dea973cb7106ea2e9a206c3e908194b9625f92cb085d4b8e1e88609037d4b860ad800aa5bf014404452dd839e063296dc6010f7225c447852d3839e4b4a96cc3eb0a7d4b4e2de92d2a5af073c1be83a307cd4b56160827ca5a7177430f46d98fc6132c36c52d18c12182c1f352cf8fc61b62966c89b078d302e35f869a97c7302c04c809717c5302e605809519694af695e83c6a5970fa400552c98ce218aa963c05101094b1640188fca5871ff44a752c18c02213c4b488f291c325a447048f9900223e430052bf8c0a127a95ec89912e325cc4b8483392ba20ca95dc56b0ea54ae646c8849928a212295bc35b061a0b6295ac35b061a0b7a959c6550ea93a7674e8e9f07cd4ac60c082e910a2223e4a8888ea55f0e0416483e68267074409941b9839a06e2956cea31d4e0f9a927d24f10654aae333909e9c53389c71483e6827307442b68138a553074409c52a7839a0e9c0dc52a5918e2362951d21b11894a864a28816a53f1efc396489392e6224a94ec66f0c55101e1f484068f7b1f543de529b8fae16d41e3818111364a664b4884ea52f1f6c36383c7125a24bc44f529592d224a2949c94512bd4a46318862a91c725cc47148d392e6234a48bc959122d240648086228bf3223444787fb0ffa226c42883c70bf20602947c86f106b248c41a4c6b8fbe31ac65e528d801a11da91ec7e30fbe1f7491e866f0efa15c435984791cd64a3476286671da922ee47788baa51b075c762804d247d1fe63fc88b0a5171fe4439528990e6100c943c7f91179211e0ca8155014a211c40ac95d10294a1630d8609093e4a0e29a811ca503075c916527f83ae1f8c3f086570cb2103c10b83ff040e22ec4778870a4fb1fc4001527b8cde1f8c3ee86b2a4f3100c26d88b5916a493e4ae88d6918f2514463523d8fbe1f7491e924f0ef949de022927587ea1f9e45387e724e71f9400152718ff221a2937d24311a948e6001923903c5054e022817302a603e4936c845104f2564413526b808a05cc0a9420b83ae082a46ec8ef11b924164828622a4d3188c26c8905920a499e49188da90db188c436895d1201082e142820aa4cb087c104526381de38ea930c6170c22143292fc17301f149764828622a4b7256442f480f92b2203a92cc6670fdd495e90f88c68fdb25143f65255819e013c05c52538fc21f7c1798702a47f49242294c6b8fc61f7c91f8c6aa49f493c76c48cb91de232a927c57103ae493a928c45d08a1493e90a8e6b1d8a3b54026845d0fdd49362368c4a8fdf114446387ef24971fb40015249a44e231a923d22911894916461924392b2229a920c7e10fba14cc392523f8fc61f7c33f8681198d1fae3f5886c98d731ac33d8c68a47b3b1491e8e6a8feb188c48387f38fea1fcc001523d809a198491dc1d70c46241c3fa87f303ae000a91cc85f12b21f9291bc04d04ce118c91ac17300d148ce00686292463013c005522f880648b645a87eb8fd61fa63f48002a4572404914c95d1169487690e8ebca44f1fbc481c9030c45489631492238a6a1392910c67f0d02361290fc9451205487623f8ec4a4372574436521983ae3a9a90bcecf043e3a2a90ac6631da9484e0eb820aa4230c54393520f8c36185c906c4050859) (ReplayFast.packedGroup 6 0x30bc3ef8d8f15321f846c686170c22182436d86dd0dbe35d467185071ade0474272831305ae1674690923d0282399a6b7c7dd0fc60f949718c2f0c36182426e85351b0e127c0a18d6f1bde39c42408e6ca647185c1f283df001a04ea44dc61107ca0f6444d532187ca0f7c30b8136a5834b040bf531f92aa4c7647d8840a62b3af420a8ecea60f1f8c3ee829b0d694ac61bb8180a52b0cac39f4d9b8fc61f8410b86390cbe3c8a624c7e30fba312431b8d9a98931f8c3ee8c491a7d207631c881ca4c73bb4478522b907a254447a47ff8ffe2082776c97310ad3a560958cf3030125064ae89409caf08ec6b2453b8fc21f7429d4ce98c621c0a647c05125c514ee29d8724925724ac20d8c8e972b1f8c3ef87dd172a33a46c74db78fc61f7c3ee8d8f17ea2e526cdc63d18bd359631881fc982f318c31b8c169ac33cc4695c45d1e1d312631c8c4899eb1f7c3ee87e11b221f8c6c7861b0c2e10dc6a28637003236fa677c7e10fbe1f746c887111b0133a633f8ca699b71f7c3ee87e31b1e186c1f283e307b203a41408afd194e017c33f8ddc972b1f8c3ee8b94991f105c7764c4f8fc61f8432f87dd1b1a2d1c62f8d3f0c7a305e00e8dbe972b19ec3408ca294cb1f8c3f0861b0c2e10bc32b42718dbe498a0d3c1a70fba1f8c6b087df1ace09c433e8bf5191d09c60d38e9504e21f7453287e10fbe33d4797862d0e061c0417084e7172a085c5dcc3f5115e07825cac271034e33d4797862d24ad2bc63f187e1048e1962533c8031049259e36f80eb1c75207600b8dbe8f2b06547044271834e2fd40d387dd0fc235943ef8d670fc635841f183df191e19f478f86370c7234ac627825f002a00cc0168af1172a2ee497c87e30fba358457884bb0fbe359c647867d1b360dd415c81a70fa6015c0448cf5019a014440e8ce90ff6259c3ca41a78fba1f846b287df1ace1f8c6b08db70022069c627863904e2323c0fd867d0c5e3c7a1fdc3fb110348ac31142718fc21f746b287e31ac2069c62786391d9e1f8413881f30fc6069c32c42718fc21f746b287e31ac2069c62786391b6e00443ef8d6719b607f436f86310c5e3c8a0d3cdb700ae07643ee87e11aca1f7c6b387e31ac21f4c0d38d2b096e18dc1388c8f03ca07a466d86df260e20ee3f087df0e0509c615c867d06ea09c436492951101069e6db805703b21f743ef8d670fc635840d3801500662bc40e582bf0976033440e87fb110220ec66d81e5191e19f41ba827090771f740d38035167600cc57887e11aca1f7c6b386df1075069e6db80110fba299c3f08d650fbe359c30883e507b2069c36f8cdb03ca17bc446c18d10ff014400545ef8c360f941f1808f011a013c07341a79b6e004402b81d90fc21f746b287df1ace186c30b83e507c60f7c4468af101ce013c0d38bb9011a16d41bb81e519b60cac2f780eb19dd17be0e392b0834f186c1f183e501ce02446db805703b21f743ef8d670fc635843e986170c220f7c1ec8077191e0ae433e83751b36370c138887f110620143ff885712d604ec71b818d0f362cec090813d0bde395c0d381af182d22366db80110c220f941ec80bf111a07940478089113701440c6488d8fba185c1f283df19b633bc41dc7dd1b6e004430883e507b220ec0758bb9031a014444d42e78ff62234173489b8fba299c005483b8fc21f746b2855b06561f7c6b383710fc6358425d82bf039636dc02b81d90fa618241f283d105d222343fd881d1076226c0648127078e024407d81a10382305a6dbc3e307b209f43ee87e11aca1f8c6b08db70c6e34ac31c8c4f26362bc43ef8d670c220f941ec8c8f0cfa377402d9314a637186c1f283e3006603a298ac1911771495e3f087e30cb136de92b87dd0c5e1f843f1861107ca0f640c88bb91b6e1962989c9530e7d36de3ee8db719b6495c3ef8d670fc6358430d83e507c607940f58251191e03a45ca8af0a62318bc3f187e1047a19626dbc7e10fba35943ef8d670dbe36dc9298f2e9b6f1f743ef8d670fc635841f183d91b6d495e1ec83e30fba1f8c6b087df1ace3c7c6dbc67d04fa323a6adc8a707e923fe47f86229a13153c39f4cfd808e33ee3119257089d33d63f087dd1aca1f7c6b383df07b21b6c36f82f919b533ce4278969107533c63ff892c99df04ec59d4ce98eae1f743ef8d670c2218241ec83d106c21674684875f1ab533361ef83d905f130ee1f183d9187607c463dc00d050130ee1f183d900162fd40f2803b00d609f25fac3e307b209e25cac17104c219f402d808f1bb92c8e3f187e10cb200d432b4ad78fc61f847918e9704a2197a495cdb7082a36fa467c00d00151cae007800a8907076417c41a58c36184423b40838106498446740838fc61f840d2872b010507760f2827881071b6c46784e70fba1f8c67d87e119fa069467486370aae28fc3ef8cff0c36184478f867d0cf631ec677847700ae01ec0418ad7172a120c197832b187633340f281dc919f1f7467986110c361f740d28ce907da24aa395c62d0cad06963ee87e119fa1f8c67d87df19fe186c30b81a5002a146c677867b0e5633cc36e8f2f086e18b4380472b834a005430b861b085e1f743f18cfb0fbe33fc28d8cef0cf618441f283df1c6e04ec2828b230242395c361c5350231146e30d861108d9120e3ef87dd19fe0ddc2da87e319f6)) (q (ReplayFast.packedGroup 6 0x1f7c5e981c70db61f846c88aa100ea1f4c1ef83d1002a30ac198855b0f2a18dc31c8d4518c600b4019884f15fa015c15f84bb019a206c411882112e623ec497888712aa20fc39d81290e1603ec0058c8f186203fc07e8d8119fe483c18f820d1ae208046658097073a1a4c14647958fbe1f743f08d911856156c198801517a6071c36d8aa10fa61cfc4aa88fb108204a4427800d00161f7c3ee8c8f00a2013c61887951ced317e364846908ee359a615c0150fbe1f745e981c70db61f846c880750fa60f9430d861707be2d2409b8c5f085a00c401a884f15fa318c02b82bf097618e419780cd1856208c29a88fb1b0225546844c5f8fba1f7c3f08d91194601d2615c7df0fba185c308850518be35e260bc32f0662318c01a8b488bdf0694170883a834b1f7c3ee8631034a2fd465341a58fba1f7c318862d034a305c55083e50c220f6444681a50c6218b460b861b0c2211b413087df0fba1f846c880751ace17bc047867f1e3e18dc31c8d450066318a0d2c7df0fba0f9430883d9185606940c88ca71ace2e540308bd2982f1f7c3ee87e11b2201d41f183df25e24c8c0068d451692097c60b4ca3a5fe351262fce3309de3c52627c62d0c55302629a8116972b2e540d34b698fbe1f746778b691b012f36282870097530724198855b024e4c7c39f485591f621525b4c1011cc1020e0418bcd175205345b44083810630240a18d1c98570f8c1ec86310501213e92981a5109d21761f492229007200c42e4bd188be3772041c149028230aa03ac7e30fba18441f283d900ea020c0c88bd0972b2e546ee4c2f812e38325a3c6170c12102429f4afb8c2e18442824a9989ba1412427c3d907c609dc995408380ea186c3088477034e01d41f183d90106213c6ee408380ea1f8c3ee83e307b20184041484f84fa2e52400c61b0c220f8c1ec827d08e61b0e5ca81a6810709f465140758fbe1f743f18d8f0fc2363402b8801168e07242ad83310106338c3618cf30c220f941ec818d0fba1f8c03a8a9910fd20f60e485b501d64ac2361c7e30fba20045a386c3185e020c6718075153218441f283d90016013c028932901d638840ca8de8810701d43ee87e30d8630bc6fb87e11b1a20045a383310ab6015c3ef8d8f1532185c308860907ca0f6441e887915f6494c005804f00a2213c0c68bd10b6a0ddc3fe80ed1aea313c07d80ff01fa35fc041854109ba0b5c6c387811a42050c7404c4f8fba1f8c1ec861107ca01d454c8df715f6002c028818d17a21b6c3618c2f00ae4c94041831305ae39040a08d2095f701d43ee87e315322bec00587dd0fc61b0c617861107ca0f6402780511c2a063473f819517a237bc72e4afb8fba1f8c3ef8d8f0fc2363430b86110dba14346ba48919c7a38ea43cc7e10fba4842427c7e30fba186c1f283e307be005412f80e718be005c57d483d9bee0f7c1ec931105f21b6c6fb93110c6a01d43ee87e10fc636344008b470662156c3ef8d8f15321f4c30d861107ca0f640058051031a2f449858db708da069a402c92f10f11ff60e48e948ff70f1c094889d05ff254441e42718c360f941f180ad01cd01d63ee87e10fc636344008b47002209c436d83310ab61f4c1f1800d07be313c12f86350e7e253c3fe889d12962014448862d10761b0c6178df7040201d404180fd07320bfa138c7df0fba1f8c6c787e11b1a185c30883df07b209c2361cc8f0fba1f8c54c800b002220045a387df1b1e1f846c686170c220f7c1ec827125c6494c36d87dd0fc21f8c6c68801168e0cc42ad87df0fa6185c308860907ca0f8c1ef83d1001a313c12f86350c5a1cfc3808a65129a253c28287fb0ffa213c44e807505be332436181bc99931f743f18801168e072402b87df1b1e04f40ab930117a101d66fb87dd0fc21f8c6c68801168e0cc40e487df1b1e1f4c16b820d1a4233241b58391078e0ac41568afb00ea328a627c00d10021f8c3f08c4f25e218b432c52e3a4a6323c40087e30fba2a643f087df07c60f7c381862d00160034978825f189d33ce5e885b501d64ac467981269c3b22741e34c8f87ca013c6474df78fc61f7454c8e1d00161f8c3ee83e507c60f4402780511bee0a7c9718cc9185e025457d806d00d64cae0d38b951da94ca60c68bd09c3b1f743f18801168e1f7c6c787e11b1a185c30883e307be0f64008800d04aa313c97886590c5a09c628682f91aea09c46714df78fbe1f743f18d8f0c2218241ec83d1009e01446fb923d06c2167470e8d210ebe361a993c1c9025603346b7c83d12a2207a44dc62f0cad2006991932101f6015c3f187dd1532184430483e507c60f7c1ec83d10016013c028889b25c62f446178d6f264a020c0888d7f0ba620040a18d870b3a48f418992ac90031f7c3ee87e31b1e0ddc2da81c70fa60f641e8817f109a2154402880110ae25b40d4879707261d5c1b08d20a64b1f7c3ee87e31b1e0ddc2da81c70fa618443048399264a05fc4268855100a200442b896d03521e5c2e787570b3a361a992c3990fba1f843f18d8d064e1f7c6c783770b6a1f4c30886090286361c2ce8757247a1e5c17f89651cdb25cc4484def8fbe1f743f18d8f06ee16d41f292e3185e03ec3f08d8d0fa618443048e7f1c2a050c0cd8d870b3a1d5c91e87971d66259418988050106224419382fe9adf1f743f183e525c6) (q (ReplayFast.packedGroup 6 0x2bf43ee87df07ca0f7c30b813b169200ac30d8611085e14346a28d79003203b46d3406f8fbe1f74550807f186201bc038800a80ff1f7c3ee8aa107ca18241e881bf10fe01c603f807d15f6329a037c7dd0fbe186c1f183e500ee039c57e80750c1201bc038849f194e359c6b8867f185d068e3ef87dd15420f9430883d9111901de3ef87dd0fc2364403a861b0c2e01dc31a8637085a351203cc02b0fbe1f743f08d9110f2224203bc7df0fba1f846c881a3182e068c15e8b690bee1f743ef807715fa072c00a807911f6208c06685fb1266229443e892d125e254c3f08d910fa60a9c631803504a22d242ad88430e7d17ee02b80750fbe1f743e9861b0c22317a153c0570fbe1f7430d861107c60f6411a81d908ee0a046b3805f194d01e63ee87df00ee2bf40d18b690bee0af400a87e11b2201d43e9887b12621b1c34582a70402091c631832f046501de0d182bd002a00ac3ef87dd0fc236441f2861b07c60394019803100ae318c5a4832f0392156c03c87fd1af22bec653807717a603b42fd812b06de210467288fb199a21ec0ec823495f71f743ef8d67005601d433f8f2f09f238da3fec02b24c101e63ef87dd0fc236442ad80570056185c308807b00f2329c5e9837315f617ee07685af0ff917de00a802b0fbe1f743f08d9100ea0f9430d86170c220f8c2fd85f7097612cc57e8d6701ca00cc018807b00f2015c6318b49194e2f4c19783730ffa2ea60768afa96d3068c30d86170859253e71982f905c6339215ec0750fbe1f7415e82bf18c600cc57e41a38056068c7918e3309f300ac3ef87dd0c2e184427d8afa83471f743ef81a316921f846c88d450aae01d425b802b0fc61f4c1ef83d90cbe091c128802f05f22bf467282bf06560a9c34586c7125a24bc4219312854f186c30483e307a20a9a0d1c1a301f61f7c3ee87e11b2235142ab80150fc61f4c0e483310252210447d89550e7e13e432f8251108700ac3ef87dd0fc2364430b861107be0f6417c850d19ca1b846bc44f98fbe1f743f08d910fa60cc46a28557002a068c07d81c9025201d425b8843114a230420e88fd0c36182470484f90c02121c24f8d7089f31f7c3ee8d45002a1f846c8855701f6072419881290fa6210447d89550e7e00ac30b861109ea2bea0d1c7df0fba351400a802b07ca18241e881c118624c845a484f91e4638240d18e5289f31f743ef93211692351400a87e30fc2197c128894f0fbe1f7401586170c220f7c1ec82f919ca13e471d80ef15f5253e3ee87df26422d2430483d107ca07046188d45002a00ac56b8e45034637ca27cc7df0fba18241e883e5038230c41718e1f1bd2068e0d181c50fbe1f743f08d910aae01d431b84b700561f4c30b86110c120cc407f8d810a8a1c2c39e894f12aa254447d88f51082180409584f915f714346bc42a7894a0a9c3ef87dd1ae201d466586930fbe1f746b887e319961ae404c8e108f2b24c42f7c8fb104512b615f84bb019106960e081a3186100ae2f78635034a1b6c3ef87dd0fc236443f187d307ca18441ec84ad00561e545b4819117a62ea45a483310ab61cfc4a78951103e2bec98d865895f7071c00a80750fbe1f741f183d915fa00dc15f84bb04a22bea5d4c5ef095a06945914b698bde12b40d287df0fba2da45918b4896d3015c25680150bde18d436d87df0fba1f846c880750fa60724198855b0e7e253c4a8881f16d24c3c57e4b698fc212b42f78795034a1f8c0198658805712b400a85ef0c6a069436d87df0fba1f846c88aa100ea1f8c3e983e50c220f64006883b03222f4c0e3802b1a8a197c25b8557005200945a48afd06620afc39f894f12a2207c066805b1876329a015c7df0fba0f6430883e5001a06445e981c7001e00542f786350db61f846c880750fa60f8c015802716922bf4198855b057e12ec39f894f12a2207c57dc0cd00b60a0465344ad8bde18d40d286db0fbe1f743f08d910fa60f9430d86170c220f8c1ef813b16921e5425680fb175210bc4279257031a004412a83130e02046429a8504831b1f743ef8b4915420f9430b861107b221fc0c68bd301da35e428285350016323c08b44ad8f2a186c30b842f18561e543ef87dd0fc2364436d83e507be185c09d8b49066217bc31a87d30ab61cfc4a78951113a23d40e481a500ea0f8c4279257002220ec12a88790e022bec2568b6919fe0b5c1068d2319960acc1c883c706d20d9c5e9807d194d12b603a87df0fba1f4c20284dd1ae2362425685cb0c0216a42d28bd300fe359a615c7950fbe1f743f08d910db60f941ef861702762d2419885ef0c6a1f4c2ad873f129e254447a81c9034a2a8403a861107b230ac4278ca3080a35c425687010a0a13746c4800b0b960144300818d0b522f4a651cc2b109e1f743ef8617034a2a843f0861b0c22182420687010c56141400584e500a2013c2ce866f094530ae3ca86170c3610ba3cac7e10bde06943f186568bdf1f7c3ee87e11b222a8403a83e50c2e18441ef83d90bde06340c880510f2a04ec5a48c2b1a8a18dc6df801915fa01cc0054c2b8c2e1e5430d84368f2b0f6430883e50bde06440c680510fbe1f7455088ce8bdf1f743ef85ef19ca1f846c88aa100ea0f9430d861707c60f7c3ca813b086e2d246a28cf50c6e2bf46df884f01ce00740278c6304be07ac00547958fba) (ReplayFast.packedGroup 6 0x4d60e88134826f074409b47a58fbe1e923aac7e10ea91f463ee87d08ea71f843a947518fc21d423a7c7e10e9d1d363f0874c837707340dd41bf839a06fa3e7c7dd0f9d1f363ee87cc8f971f743e547c98fba1f223d1c7df0f451e863ef87a08f3f1f7c3cf479d8fbe1e72219c1d308650af60e882bc913b0f1c44e887792a221da451c3c70c024b14451489991320f1a679c3c7114a228a677c1af016d339624c840c99c7013c067808899b706bc46d4ccd83ae4992653c66d0cca46c257dc05315f524862898ca6894f188c90f892089430a148b642a9894e181c25042a385460f341544ccb850a12243f64af188ba4962532caf114c92bf63348afc99930a2c493888792e6221a660d22910c132d60eb806e994f15f493c495f8cd21ea44af4ca3801a21fa40cc8ef1031217e0ea885e991f147420147ed80921fb21f2c3e50c360f8c073800d01c9320e398871896d31f8c5b48c830c7a18e46964c838fc61f846b5863b1a5d319e381850c98c7100c62dc7191172251e491894683c707540f14961924625825b4c7e30fc22da262cc3d907a248f41b04c5398b2314c77a4c4798b618dc6234c619d4e0a1476c4c5f8f1200aa62cc48509123b9a629c4811e11217e0f1862325f6217a5dcc1d5177131466288efd1ce931462c0857d1ce131263f187df00ea36143ae8d169887198c92e4c3b88061a6c61788b698634a249094c17982e22da617c945124130ae90d88a8957719ec0d346c39e1e3c143d486c2917f1844304859d0fc61f7c7968f09117e2aec42b495f8ed2489c4af4c1da6464be260dc7e30fc234e46c1863d18b1305e4a289210d392fa642d88fb11152f4e189811c95d31f8c3f087df15d12d263f087dd00ea31245a4863b1a852ea60d7811c920b241426d4b9590da08225b4cc5118a618dc6214b498fc21f746248c6095fb1ea434e4afb835e02f248fc95d123d2426484862295eb1f8c3f087df0d0219fc574cd8b18ba18f469e4add8ec21d7c0154ad79e5a11fc7784ad38fbe069c683875b1a052b463478ad3012e2fa2566cc690d1e319a55dcddf08c63cb2550cc7d0ec2321a4a7cc7f0eba3272496cde508c63cd2460c6970d2601d245fce7d0b063ce244dcacd15d2028455d4891911a2af40508ad0911b025c04c8be690fb1f8c3ee8c1d18361a445f248738fbe1f743bf81650ef9215e6ac8d570cfa321a421c1a70fc61f7c6a388418d1e320c33e8d4880db323c3f187df1982306c6b6809515ea01b40358d470d023242412ccb51a621a4469648238e623b7240bcbe315b91fb60ca80a500061fb440b4821838e03b4196812a8df31be43154801870e06423fec5df0fa11b1e18782df074e0452219c4cf05a6039a218c4310c2a10ca1e1c1ab10ae25cc40d884d01920f0c0bf45fb8fb61b1a2fbc4cd01c9141e3ef833f0de21d420c8c1cf032113e6165827c84ef0f9c1758276883b0ddc3cc42bd82220cdc03842a78abe178c25f861e834b180493181ac80ff072c02e85b3030101e6198855b0c0248ac09340718ac604da01ac0d5049200ea015c0710fba1f7c0158035009e01e2015c00d002200aa038c6110c3611bc03840799542002a038c7df0fba0f8c1ec8d6704fa329c5ca806125f22f4a037c873041100d6038806f00fe00d4213802b80561f7c3ee83e50c2e18441ef83d905f204ec421850d19ca2d240d28e3a806b01fc038802b0fbe1f743f08d9100ea185c30883e307be0f6417c82a719ca18e4631825f04ae00d403c850d169206960778d7880ff01fc0d242a780563c8c74987df0fba0f7c1ec894e834b01d43ef87dd1a8a12dc3f08d910aae01bc1fb8637083a22fc47d895500e200ac3e983df07b20be4421929519c901fe3ef87dd1a8a0f9430d83e3002a039c03f8afc831b385470487311c3101de197823480e30764037802b0fbe1f743f08d9100ea1f8c1f2861b07c601c457e80e700ee351431b8ad711360a9a03bc02b0fbe1f743f08d9100ea109c01982a718c618e4791407180de00ac3ef87dd0fc2364403a83e50c2e18441ec8071001e01dc0c88bd3031a109c28682a71af23c8c71d8de101e218e402d8ce518c60794653418d8fbe1f74038800f00ee005403a84bb00de0fdc3f08d910fa6351431b8557083a22fc47d880112624c3203bc01500ea12ec15f81cb00de0fdc3ef87dd0fc2364402b80cd104a2084452892f11fa230441f80771a8a18dc2ab841c80ef0054037802b0fbe1f743f08d9100ea1f4c1f286170c2218241e884270a1a35e42a98077054e3854791863909ee318c30080351692063419881a502510a9e3ef87dd0fc2364401586170c2214346bc84f900ef38ec44884ed248238c2038c02b0fbe1f7455083e50c2e184430483df02762d24038801100ee369c71d801718c60a9c9888e230a1a35e42768e310016138c028923d0b390a9e01587df0fba1f846c883e307be224443c825c8347490428340778fbe1f741f283df0c2e04ec5a4802b0c22068c03b407f8fba1f7c1f283df0c2e04ec5a4802b0032371c27c8da680e31f743ef83e507be185c09d8b49005618441ec819100e201de5d48bd280df01bc3ee87df0c3601dc3f187e10c2e10bc03f8d45113624aa03fc61b0fbe1f74308847719b6359a038cdcd1b4e03046f4406f8fbe1f740378bd30c360f8c1f2807701ce)))) (q (q (ReplayFast.packedGroup 6 0x10546eb4c9591821f8c3ee8c910d223252411c8231dc14ede20a92faa76b4c5c1ff52fb87fe4bec45953b387c60f7c1ec83d125591ebe20a92fc8e7308846d946c9857e12ec1bb85b5038e25b449887990f361b1436487390f5e0f1a9d8c6b10fa14ebe19c8752878b072c47988f10ffe0bfc06583c502554eb600280e501c60b3c01e53ab8b6e16729d4c38704f909161228212a74f0b1c36a53a5982a05045db53a385460a941618212a74315942ae8406a73f1afc9808686a73b165c271539b8e6219029ccc0bd016e4e5e16280e8a72b1cbc38c4dbf850636fa9c9c4370c0e15029c8c47f089d4e3e2898402a71b17a424e4e519ca639441f34813902623329c5c1150ac604ea9c4c79726124b329c3c51709ad4c7e22e931ea70b139c2b884e2a7070bec10953818c5e0944213934303f6102416692b2a6ff0bf4104537d8a1e4dee27384e0a6f3165c2724e5d84c239729bbc3eb10fd4dd61f592eca6e706f405e537187020b041f3532f8f0a1dfc2dd932ea6df1bf43c1536d89da1baa9b5c7310dcd4da610b8206a12b13b484a536785de0d729b2c569026d4d8e16686d49eab105c7aa536185f608229afc7930b4e228a7bfc4171efd4d762898400a6b713042045359847a084295ed2bd0f754d5e20d8938a6ab231c228535385e60b6a9a8cdb7125d4d3e16681faa69b1f9c6ef534b85ea35929a4c01124614d1e27d8d2ca68b0bcc16e87710e114d0e3178251084e196a9a0c4d7267f103c99ec50f08154cee4658948a66f14d4977840b097e4cda99cc6490d6d4cde20584e508464c2a047d24b25d6231c691408b811e0014045533589c61384290930aa6671e0c3bf83af0ff94cc6106865ea65f0e143d2532d86721d42995c48f083e1022994c3f1115e077a992c41507e14c861419212a63f11442b884e32637139c1fa5313883e108c98584e509c614b4280861ea61f08841044d23881e348a986c5710a1e1392985c58b0b22187a980c91711fd4bfe0688084a5f7490c1f852f9881e1022975c7e707e14ba624092e79176100a971c2450616084a962c18302cd4aee0c1816ca567130436a52b191761002957c7a70e354a967408780a5370a4c94ac24104214a260b481cf030a187a932c4f109ad498e3a88658a4b31cbc32c406787e2019c92bc81311612206440922b88fe100a913c47f07f9488e17e921290b7216c1e3521f88f2064c05e5211a48e114a7bdc97312913c3e44084009dfb117467d4ef5914e24e2753c65b0cae0d0c74ac5610ea13a062b884da9cfb10542004e77819e00ea73ac4190801397610b81fa9caf106c7bd4e45847607da720c7310dd138f64b986229c6712042279247080538c620088b5916a135a711c1211c43042441a927c9c3f06bc05a435d86aa0b721abc35706b9386617a82391ac9132626480e686bb0d741f3494d929a4c243cb4e158526383611b82109c130eb40e04df78182019a6f9c481245d37be20b84009bd313046f44d239a4610226f4c2d1259d377e22e84ef07e9373611281de9b7f0bec10a4db78a1e11e42064da7842e08426c8c8dd10cd363e14d82109b1b103c1f84d8988f210226c3c4ef12b9360e18982149b0349141f84d7f86264bda6bcc8ab120e1a226bac9410e3135c633783e9252135ae1bd827c9acf13b426b4d4591f225ea6a1c7870d7a1a0a698c2f315a134be44487f69a5b11741fa494587d22512691c479089d2b461af82dc92e7237426b4969a54a11424aec4d724de0fd24acc3e910fd2546231844e928b004443f493988ba0fc249ac2e103c524be2bf84da9247120420149198e36136c3d385710f090f0e0e383c284ef0e0413b490d8d2e2b4203cc1c900f117e60e385f891f7071c94d48218aaa208220ec7d7083923be3f092e891db0cec95748a58fc24aca39fc7d90e7d1cf63ec873c82ff071c0bf417d838e05f20c0c1c703011ee63ea87b88f771f543dd47b58faa1ed23dbc7d50f6d03160e580c4818f072c063473b8fb21cea0efc1d503bd07860ea81e0819b072c06640c983960322364c7db0d9104ae0e4812a824f07240934129839204a23cbc7d70f2d1e6e3eb879a8f331f5c3cc46c58fb61b12442c8a51109225e47d88ec90b723ec42d4003912e000a41cc897107120be44b882e9027225c409480d912e203241bc8ef106d20b6477882c901723bc4054889925e2222441c92f110523964a888e491d725a447548e992e623a2485c9231271212e491884a9057248c4154907928a2462408c945102123f64ae890c9013257440448f792b224d247ac9591215188e48386228c0323f430048f391ee1802478c8f50c0122864798600913f23c430043c791420f1a3fbc89f078d000e3fb8002835307140d441ab838a06aa065c1cb019508260eb8208840b075c102420783ae081a0d6c1c50359200603e88008ffb1f743fe4d218fc24aea2fbc1d30bed01c60e880709a3b0dec96a4035801e00d2256c1cb095934260078e5699ff07549754cf586764b9a074c1d301d1038e0e980e281c3074c07040e783a6039a072c1d301c9062e0e7818a8313073c0c4418f839e063a0e0c1cd038106f60e681bc8daf1f8c36b46d58fc61b52369c7e30da51b463f186d089c30fac27044df87d6137a205c3e9081510261f4840889c70fac27144e587d6139209dc1d10275) (q (ReplayFast.packedGroup 6 0x63477285710fbe1f743c08ec515d249041af923d1cce15fc7564ae986be48f475a92530e624fea56ec6370aae18d41f183df04ae18f43f183d904f230d4207861b0c223b5457a924c8aaf155c9fb4ac987c60f6416b800b03fe1abe027827c8aaf2ba42078637152a0fa42058add081206a40c687e30fba186c30486af0422155c01c8ac9019e128c35a866f1dc92b261f1861b01ca02a4005455787b20f8c13c80750b9a155c3f187df0fa61844006802503222d145648ca118d22c5c5bc81cb09720ac42d3839f06620ddc45146af881e18dc31e8a9508162b741ec83e304f22ba403a81a90b9a155c0c687e30fbe1f4c30d86110d5e00342398b45194230d458b8c890b4e08340e484b111f231e44bd839b0e1e1ee2357cae9081e2a541f484090c36182401c80ad09461abc3154ae9881e2a541f4840915d2084c10a8029001602c43154b459daa3a2c1338dd495f31e047724ae9881e2a5415e840a831f18441ec804f00a6063a058c61b0c121abc05884a295bb24ac11d82bd04252a5631a93149257003c11d803c864f003c9fa41a99daa0c9c3d581a89007117478947ab88ba3b12193c6671d8906a67628637081e18d40d486231196112c23c8409262906a63f1861b0c2211b452f418d8fc61f843ef87d30c361844304875727fe01d476a8665031a1d743ad878d0f1e1e240d483270aae11b46ab8a5f1a0a1674311815f02c604f44658bb5182617643d588030e023c2a401c1c70fde112c02384ab25811eae3f1861b0c2211b452f88ff24864c6a193c7e30fc2186c308846d1ab906a676a818d0f124ffc3f187e10d0206a464f83e307b209e4929892a835306349ff80750eb61d5c308860907b20f440d4813d0b3a0d8462441a99daa18d49ff818d00ea06a43d58d2b0f121f843ef86170c2211746368f0b24822f320d4ced5031a2004401855709621e343e988a103524a64193480388ba3662400c45d1ce10c9e3ab840f27fe3b5403a818d0eb61e343c783270f1218d43f087df08ba31b4785870127e2102a193c7e3178e11a40bf41a99daa06343c685570fa612c444f8eed11f21e249ff80750eb61d5c3f186170c22182419388010b3231240ab8d2b184a1eb438681a91af603ec2a04801831a3b5434093ff00ea1d6c3f1861107d6200c0ad815f1936200400548039daa06349ff80750eb61d743ab87e3189234ac3868d1527e20fb4688432792aa25ec03a87570c221824385873b07760c9c19587bd0d16200c2cc83eb2591200e3f18c4919ee0b5c66f418d9daa19949ff80750eae103c3f187e10fbe1f743e986110c12362c5498a950aae06342cc8d8515ba173462888ff1a3e04f448b86830d0a12c42d288030e162be45e78157185a2ba43924af9838e0dcc03092c095d31f4c30d8609038a0e8447c889f12f63bb43de81ab03521a2c04880fb09462d1a401c7e30fbe18443ab86090b3236142d28c51027a01d42e687e11b161f4c30b8d2b0f5a1c3c3868cf91afa150407d811102262d1461681c90352200c300492b88ba3c2a0c6c7df0fc64ffc54a862b0c6a3b542078ae9280a1d5c30d861107b20f4433894091a3e0d840c6892b280e11cc6eb8d5e831b1f7c3f087e31b16103c30483e307be0f4457c825f24a6102c204853509321abc0e093d5031a502c6634af9827a1f8c3ef8075081e18241e880150816102429a84990d5e07049ea8cc7185a2be41cf85d90972025415893f8a8131f7c3f193ff152a18ac3ab86710c6a3b542078ae90fc2362ca028a930cca184430483d115ba23fc6c289170b3a1a0c342845504c25024205840927e214d424c86af0e0207049ea8c6b031a502e616809515f1502631a892b1baf501c63684631bad501e0069376a80b1f7c3f18a930cca1d5c3f087dd0e4a501468f8add11fe361448b93f10d060fb46b954058fc21f7439383e307be0f641e8836110f20b5c12b825d001e07fc9bb827ca807143c26d53ffa7fe3b5431b867d0f1219ec76e87e10c3618441f183d924a609e42368c8aa7ff3b1431b87e10fbe186c30893ff1daa19fc2368d62a80315f476553ff9daa1f843ef8a9b0cda1174980d3010d114ff629a8e48a7f73acc91e8f3ea7f306ac06588598ffe21629fbc41b1b654fd611d81fa9a6b0b8c0f04d33a6523a2a622c7e30fc234d462286391a654fce23c8c30a7e3184430484dd0b314fbe91e92ac922b4a2c48a52859c920c4c94253ed85f60b8416d53eb8efe1df41af859aa78f4f1c76c53e98fc21f7c92987011d16139c0ea93d8a7cf22d420147158e621c529f2d27103c525ce4b9868ca7c70fa431553e189da38f29efc285040d4f7602487f2a7b7117c6c353d9914e0fca9ebc1f105b94f561f4861b07c603941f2887e804f009c07453d3a61222829e8c05302ce01cc05a53cf9d8a3b9490c925d24ce3b2c79cc57d09b53c667848f391e3215f448253cd8d1e331a791c1d712053c5678a84ed1e454f2e76e93c989da3b2a6fbc0431bed4f1e77287a91dc14f1679487a91e491a363468622a78721849e0d21b04114efe47e8644a77b18241e880b90176014c08981bca7771fac1044c6198a63182700c48508fe38029dcc3e307be0f641e88ebd1bfa4ab4630cc6124fd3b9e40688bc959b1f8c3ee8acc992b08ec1084c6d9e0210547734acd992a2b346364dd79bb6) (ReplayFast.packedGroup 6 0x153e76e802b0c6607b430d861108da1afc22e847b8fc61f843ef8d5f1aba1b7c66b42238afe136203ac667242a3cb2015ced50056117476a8b17005619fc76c86bf08f648547478f0103aa18b4785890924e233fc717402b9db201d40158b170d223b5435f86c104462b5c23d87e10fbe1f743e9861b0c122da428d8d49197a31346b18a6309461014059832f0e4a355460a870d0a9e17440e283a11d361cf44a5895712e233cc3dc826519f12da63f187e10cbe3b6476a8c69162f186c3ef87e300ea3b54308846d0f56357a03ac22315ae3b5423d8ed90fc61f8430d861108da3b1458b86330cbe2da403a8c1b08ba35746a384051aa61c347704c1b8fc61f843ee8725080a11746a34b69881e186c308846d0fc21f741f183d90cf62da4392840504f2210a5b4c67d0cf6186c308846d034e48546488b691e7e315474f4b698c4a1f7c3ee877d0ae236042254b179db23b546368b690fba1f7c312877d0ae23b1430d861108da088c76a8ed9242a11743f18a5f162d2da603a862d1d8a186c308846d04462b5c76a847b1db248543f187e118364f145b48c91a42a1ea43ad8e9b1a56075458b4c1b80ea18b430d861108da1f8c30492410b32306c794845d0eb6355a60dc6110c1249042cc87dd0fc21c9403a861b08da48543f18c1b0eb62da64018d5d18962da431e83f098371f8c6b48405183531760268452962f492422542239db21f8c3ef861b0c2211b411181a7162e1a3c6af42238446315e22e8ed4962f3b6476a861b0c2211b455d847915ae4854204840f0c36184423687e3162d2da652f88a6962f297c97e4465a58623c2111ced908f22b5c76a847b0fc61f7c6cc8e8f16d200ac34785d518ba102420782231e0218b478584651ae613ec717446588f63a3c0ea8ed9242a2c5a111c7e30fbe186c308846d1abe119423387e11b160cbc90a8635044618cc62b84e70dfe0fcc67088ab03b6241c3424c578db61f7c3f087e31b1600ac3e98d730e0a154c17088f90c02255439d87b310be09946794b699daa3b6430d861108da2da455dc68f15752da623d8e8f03aa3b5476c92150fc61f845b48f0b0c66197c20792fd0d0231560ea890911fe49c492181e30dc60fca5b4ced908f63a3c30d861108da075423c8ed5242a1f8c3f0862d1e022da43408c4b1aba18f497e4b6988f63a3c56b8ed9242a07543f087df11fe217c92182e10e0a139c97c83f295af3b6490e847b07b20f8c13c861b0c12127476a87e30fbe184456b8c931ada19fc2368d4895af11ec1ec83e304f2186c304849d1daa3b643088b690d022b5a5b4c47b07b20f8c13c861b0c12127476a8ed90fc61844648867b15af11b442144a7894e2bf24b9c40f07e511ee318847b1e5e25cc27d8e3692e718c430b86110a1a3b64318847b0c5e3c7c56b8b6912e61f843ee8d7714fa3154346863b10d20fca4b9cf2f0fc21f7430b86110c721cc479887252482143c2818f1709da28044b98c5696d311ec3188f2f0c5e2b5c76c8f1f242a1f8c3f087dd0c2e18445b487311e621c94920850f0a063c5c2768a7b1c792da623d8f051db2485430d861108da18c4797862f1e3e349422f8ddd00222b5c3f187e10c122a4447f88f50c7e103c20d84091b8639dc2514ad79e3e3c1430d86170c1212742168ad716d111ee23d8ec49a4b1f8c3f08d7d1aba312c52f86dd0c7a361223dced919a2117435f80750c361844236862f0c6248543f187e10fba1f4c6be8d5d1896297c197863d1a4a375c6ce8e671a9a154c2d68e711e761cec3928955241e351c2ea847b11f139c619787a90f664e7c1ba82b52711399e2738d849baf1f8c52f87e11aba1b746c2c8ff24860fba6bec7e30fc21f7c6af8c4d0c72358a694c7e30fc21f7c1f183d91ac634a46ae4d7b95ba3202694c67d04f2322a68fc63b03bd331e36f8cc69a2b00ac3f187df279a330a688c62710fd341e03a867b005533e633188ff273e245c79286890c5a1e2479d4cf78d7e085c9cd4cdf9e5218b479f486d83ae21b410549058a2e2412668c62f1d9d331e92d81e29033206405243e58c220f8c1ec801107ca4b74650c2790115211e0248846993f2ffc5f88101161131e692183f498bf3b5476c93c718be01d4636c62d18d31afc7674c5f9dca4f1c62f8edc98a319fc33e8d06988349842704c358cce33ea616c61b0c220f8c1ec827d08e6375423188431db12f3e2428ed896f31e4c4514b4788c63752574c53b1daa186c308846d0c2e18d42168ae91d8a3b7422e8a958fc61f843ef83e307b234946948d2715ba1b7c31c8c81152a3342574cae91da92c5e27393d895d33b1429d86350fc61f843ef861b0c2e18441f183d915d211b4216845d1a4a349c640863904f231040f2870295d318d430d8617085a3b1429d8ae895eb23f44804ae98c361844236845d15bb1f8c3ef8d250cfa34a254ac1dd18811ce627383f287f71c341fd453b831a2a52101c7df0fba184430493ea831b063477285571db23b540d4840f0fc21f8c35f8a911b122b741018903120230bc47e8c0b0c820a0c10b82112766085c31a861707be485c39c8ee1001e00f429d813695bb199c3318f0884071f8c3f083e307be0f641e886bf1b122a444818901185e23f44a0840b181619042878283042e1c6410882032559155e1f4929c83532b742ab8a950352))) (q (ReplayFast.packedGroup 6 0x2a84532892d247a014c100802b15d2186c30483e307a2127415080b91d9e2b3601587e30fc20f8c1ef86590cae00cc12a4aa1925a0804015861b0c12127c93d88c51d7a31846fe4a959d8a38046298e1094cb00ac5748ecf14bb00ac3f187e10c36185c32c865704a210ba496c8c507c60f7c1ec83d1255a00ac53248c580562312037c1d70a3a0bf403748c595d23b3a45fc02b0aad21ce0298cee9007346c0a08bca805700ac762427187c60f7c00692f104be2d220d1c8031e6901d62a78d5c805701d40158011034500ae03a861b0c2211b462b8ed50c4a1f8c3ee802b0d6a1acc30b81a3001a4c8c1388db310e6231433e8b3715da006400b8add117e312a462c7dd0c4a1f8c01586b30d6a09c430d861108da1f7c30b8b3915de006400b8add189a22fe326843690e736cc1ec83e304f22b1458a8019002e34ca42bc3df07b20f8c1e88e291daa1f8c3ef86170c223b2c28284ef190a354433e8d4c834701d468881a2909f189c00541a398ae186c308860907b20f440d18e6b1dca16741b08583108f11b43ef81a71ab21d7456940758c4a1f7403a87df0efe0d7c0d1c7dd0fbe18943bf83470efa15c43f1802b0d6a0a0c35984790c2218241f183df07b20f4491e859b1cd64ab498381bf1bfa211c94240758c361844239860900ea167410181a31bba39e479a80470cda160c52e87ee8347080c308860900ea167430d84730cce213c772847b0c3618442398203034e01d43ee86250fc600ac35984790fbe160c3ad81a31b9d213e31287e30fba00ac35a83d925a91b0e0a18bdc88f71f8c3ef885680eb080c1ec83e300ea0a0430d861108e61f7431287e300561acc23c87e10fbe0f7c1e8847b0d863cd474e8de50cce011c133844f191a322c66388c28d870f641f18281168a186c30884730fbe1b0c646447b80ea18943f187dd00561acc23c847b19be19b44278e931bb6075467e484f87b20f8c140861b0c2211cc3ee86250fc600ac35984790fc218b47978e971bc2011c133844f1912322c461925b2486077c1f8840f1b3511ee03a861b0c2211cc427847b1dc9213e1ec83e305021f7c5a28c8c88f719b430d861108e6069c31287e30fba00ac35984790eb6112c461925b07b20f8c140861b0c2211cc3f187e11d162d146448c8b0c72077a03ac6311dba11ec03a861b0c2211cc1018d7d1dca1b0e3c48ed488f7080c317861b0c2211cc3ee86250fc600ac35984790fbe3c7c6ed8f290cce1e240d1c04714c633ea03ac62f1d9e07b40f482030c5e186c30884730c2e01d40d1823b086e11ec76a8a950c6e153a101c45d17a1068e0f7862725da0f8c31287e30fba00ac35a83d1053d01d610b86310c4a1f8c3ee802b0d6a0a0c35984791e5e3784333845d008e113c46288c32436490c9ab8dc70476081c759402b8d8600ac30b81a30c9a186c21b823b03de18241f183df07b20f4403a84a304064fbc421c62725d9080e3ee87e10346185c30d802b0c9a10b403a84050e4a317a03ac6c30056185c0d1864d0c3610dc11d83e307a20a84019842d03da103403a93bd05b501d601586c303de189c421800b00ea1894439407598be185c30d81a300561934361842d081a143c21b823b243218949208203109e3c2403a8f18909f068c01586170c9a186c3618437047610b420686252482080c2879215279d210e01586c3108607bc31380550015210e361802b0c2e068c326861b086e00cc0f781e90a3618441ec808b25be4b72361c3d907c609e40d1802b07be193412f8033005a146c3138ed90d864b7c5a292ed10851b0e76281a300560f7c1f1864d04be00b431387dd0fbe1894361877d001601042b88ed9242a3b54745845d03aa1fba361c3e3034600ac1ef864d04ae21e430883d90056068c32683df07c6097c31982790066146c20782170d864b7404546c38c2218242ce83d107b20d841f1827907be2d1442788bf0d862a8449693291d392a863d48d6115411b0e3618f1294ab0c4c08a41a383463b12421c61b0c120f8c1e884a3054a2b32360c00d19c5068e76c81a30c5e0f641f182791daa186c308846d0c5a117442184091dba117431783d907c609e430d861108da00ac10b87e10fbe29546468c8b0d823a2a52ac61b0c12128c308846d034e18bc1ec83e304f200ac3f087df0fba0f445a2804f14aa1a442a7867d18d60a8405980ad041a305404580890e4e33b460e870f022a2ce407e8e609087186c304849d243a210a52ac61b0c2211b4317862d07be0f6417c847a9183496c0f046c18dbe1b745dc41a39daa3b640d1863117ea117430d861108da31a401583e307be097c3f1861b0c120f446448b45001a338c25182a51086230465d41a38c663344015863303da186c308846d03d23b740d18f2d08ba11ec2a786371af5153e3f087df1ac619f464541a39dba00ac31981ed0c36184423681ef03d201d410b87e10a9e068c52a84150c6e1b047788ddd1b12011c22f8a6119f529563f087df0fba2b5c3988f310e4a143c52a86231176489c778924127c23c5a52aca2b0dbe295256bc64514a62bd2360c61b0c12105420d8ef11b86102467184a283471f8c3f081a315222bd432041a38d821f8c30b86110e621b7436f8f3119a6337420a81a28d831f8c3f087df0c2e18446708d8b1a7a1b8439884151ae63cc40d1c1a31de1) (q (ReplayFast.packedGroup 6 0x2596765857f1cd51f7613887dd117e3b92474cb4d17be05245ed48bf917e00b23eec7dd1db121f626e859a8fbb013c1f183d1054a186c30484a300a201f40ae887d1bfa0654735415d9d8a12146fe415b8c220f6429d8ad302b6057496e415b8fbe1f7430883d90f02056c96e407d81f609c43ef87dd0c120f440de807d02ae056457c417d819e00e203ec17d01f618241e881bd0382014c569861b0c2211b403e80fb1d8a3b5433382710fbe185c1ef88e9034604dc71f8b3901da04841fa8dcb1156003400789071bca3a7c133868891d3185c1ef80fb026e186c308846d00fa18241e881bd00561f8c3f087df07c60dd459c87ab0022003c0748aef11d233640f881eb191a19646be805b1bb523a601587df0c2e184417080eb107638ec28686e11aa11eae568858780561f843ef86170c220f7c1ec88e905f10dd63d58ed482fb01f476a8ec50fbe186c308846d08ba2eda03ec0fb0c120f440de81c100a605f41b8837506ee259c569807d0a3609c41f183d90b0e068c5ba8b8b03e209e22c3c02b0fc21f7c30b861111d105f607d860907a206f4550802b0fc21f7c30b861102fa146c4b3807d0b0e23a63808a8f0a09161e36d8a5d027a09c430b861103462ecc2e685a70f2e2594474858709a638fc28284ef175d2976138802d00561f843ef86110c1216649208f4303461c0438693f1176101f607d860907a207040de805315a6146c76a82710fc61f7c3ee861107b230740ab815903221e04006807d1c7e068c6e58121166e19f458a496781f618241e881bd0fbe1f7429d896702ae05643c049678a7603ec30483d1038206f40298ad30a36259c27386dd273a4c0a4b3cec512ce0f7c1ec8a5c92cf00449308203175d14ee1388ee482fb03ec30b83df026e16d407d860907a206f409e81c100a63b541388ec50fc6186c30883e307b22b5c239853b0dba1e5c4b6885502fa05fc07680f108c62cdc58e867d162a0a040f88ad28a772b5c30d861108e63b1401586170a7620ec101850d19aa259c59a4ae98dbe335229dcae901f618241e881bd0382014c56b8b170b6a04f4138802d07d200ac3f187e10c36185c308817f10aa002c4b681eb001e1e5c32c86db086e376c286853b18892c5e58b80fb0c120f440de81c100a62b4a58bcec51daa118c0238667005a00ac3f187e10c36185c0f5800f0cb210dc204847915db113c63c88c295d303ec30483d1037a2b5c30d861108e616d409e8aa11daa09c476283e307b20a04574879712ca25b4449885502fe118c57682e1162e0d7c5a28c7d072a0d4258bcec51daa118c1388e9f15eb099c3fcc7f903c52bb601587e10fbe1c0c1388ad11e7d2ba63f183df07b21b6c36f82f915d231cc3408cd695d319ec33e8c6e95af16d407d860907a206f409e827100ae05fc42a896d0f2e1b6c36e86df01f618241e881bd0382014c76a87e30c2e18441ef83d90a362b4c008850d05f2335433d8cdc95a74b2c0164acd8ffe214a550c61b0c223b5423681a6952b048c4514a8f8fbe1f742cb835f0f01297617c8ad08f2b07543fa41a79a0e069a23dc7e30fbe11ec6438c9d0cf6326a23dc2610fc61f7c910847a84e31f843f1802b04e2195c76a861b0c2211b42078ec50cda1f7c22e8a5d0f2929960ea88a694bb09c452e87e10fc600ac32c8ec51daa11743c48edd042e1f7c43f870105c2139c5dc8e8a94bb3b54138802b0fc61f8432b840f1d8a19b4988925314ca1e2452e8eb294cb186c308827108da3b1422e802b0fc61f8432b840f0cda1f7c5318ef494bb075c77a48c583ae2e5243fc02b107509c676a82711d9e00ac29d8ec50cda4fa476e48478442081a3caca6325f909c6016827124823b3c015853b1d8a19b43f087df07c60f643c48ee10e622a6c6a0890124ba23f4485864526d6085c170879503f207f4978827c8f2b1f843ef83e307b209e474581db194909c67678ed504e2297430887570c121664762866d0c363b2c2be887f18921e5433d88468f2b00b476287df151e117448188c724ba499c462844a84e300ac29d8a5d0c221d5c30485991d8a186c1f183df001a00443ca827108da097c2be875b125a35f252ec6110eae18242cc8a5d1daa186c30884731d8a080c1f183d904fa11ea52ed4011d8924b622e8f1690ff00b41f483d907a221fc1b048c588f2500c20647958fc61f841f183df25e200340088d3b1a72097c31c8c46805b00ac5748ecf0f2a29740164795925a080401587e30fba186c30483e307a2127c14f86b9118a2a549dc402d87b20f8c13c892d040200ac5748ec50fc61f8430d861107be024401688c50cb22b3412a801508da1b041018b4518ca2b140d38c8905661a4425d85fb0f2a032a016c92d00562ba41418aa1125a08041f183d1054200ac57487e30fc21f741ef84790d6618a45328ad718b2014c0058ecf0cb2195c016825494cb00ac5748ecf14ca24b4100802b0fc61f84308860907c60f7c32c865704aa00b49ba8c590b3a2b4a56bca6500562ba430886090b323b3c569c3d907c609e449682011d8a00ac3f187e10fbe1f4c30d861107be19645668255164611b43608203168a2b1458a8c87034e31f46458c8d1912072c25782bf0ab60cc42e585a7072a0dac4514a65925a00ac57487e30fba299493d866f0d6a0a0c23c8aa180563b3c93f8ebc94cb) (ReplayFast.packedGroup 6 0x2c546d88e2903a6187430981d114aa391c0908983134a017423789b6962b074c0e8800f16292c760908b178182260a52ac1cd03a2295258ac23b006d2c3657c83f49327016c4c94af9a4de1362577c40f007d2a960e981cd03a22cf4552809716192ba626086a9058e1b5a56ec4150c860ffc56bc8bb12252b4e26586d09593042c2018ac5907222f2561c7bf0e492aee35a86bb1bd20842550c50f023e0bec08c4a8f874e17840b181bc94bb19b42c1845292cf486c91484010e2208224acc04f019e0034360892d810e24561c392dc921f1c8499648418cfa2102476c5610ea522fe3378c4e914b0e041bd82dc8bff17d42fe85ff0eba0e549c4487f8a6e138243cc3431149215e19586df0e75210615c86c490471794411483b817602e42f38113075a014c0de4823875e1c8c3e6481d8ade0d1409d4801900201740308ac290032dcc02f8aac8fc70b4c07447e18442191448a82088fbf15bc09b47dd8c9a18aa3d5c7ab0c561f4e35186d48f57191c96746c3a59e1b5430fc7a30cde186e62787a48c2f00340c846118c5e07e2304c3850c5619bc3d145878b7216fc271454f811a021c16580e6805700ac9b8453b80564c4a28dc02b266d11ee015928887cf00ac99a43e580564c2a1abc02b06ad0a9e01582a684ef00ac13b43e380564b4a1efc02b11d90f6601592d687a300ac30f437580560f9a101c7e707e506a64018c28834f050c5d3418f80861fca0aeccb119661d6c65740b190d224ea03ec3f300eb22bc0f0406d8c863974343402d8476084a015c53b1d8a3b5422e802d00da146c0ae83d907c602c400882791daa069c01586110c120f4403a807d1076161c36192dd07ca06f404580ab25dd01f628d802d02ba01f40c740b1805a01b428d815d24823b54762860907c60f641e8827d040601d41ba80b103d621fc9308c41273a14d40de8a8e81630f8c30d806d06ea003c074861707be04ec76a851b005a05741ec827d1d8a080c03a807d00561f8c3f08659086e02c42058add0a6a06a47294375968a00b428d83e307b209f476282030fbe323476a87e31912284401585570cce3b6455d8cfd1ba9063e9fe8c4082bb01b4762802b0fc21f7c30b86110c1205740088505031e166c1ba847b0e02185c308850527963c6c73f857f1a9511ee30b86110a0a1f843ef83df07b21b6c9e482f91aa22ba46a743758c2218240c7859b00da05740088ed51d8a0f8c1ec8801125a15fc13c847a831f01b40ae80110f5505761f183d904fa259c42b40758fc61f8403a40af8cfa3542036c02d07d23b14005806d009e080c015802d07d2002c03680530c560f8c1ec804f04fa063c76a851b06ea05749779225015e1dec4208e6a82bb00b41f4800b00da014c1f183d9009e1f72036c8bf005a0fa4005851b06ea3b5430d860907c60f4425182a50a9e48f4036815d034e1a443478cb90cf634522a7c02d12b22972036c37507c60f44152923d00da05766c18eb080db01541e8860907c60a9430d84a31daa05740368dfc86eb392403ecec51daa117403e42718bb20e8496d418d8d7e18fc6058c2f121d01f630d861108da09c476a807d0fc61f846ae854f07c60f6413e8011031a3b543f187e11aba153c1f183d904fa3b1430b861107be0f440268e6b26ee3b2c2828e2909de353a0c6ced500fa1f8c3f08d5d0a7629840d3802d1d8a00ac3e983750cae349c0c688bf1e411f4e333868f1df90dd676a81a70fc61f846ae8a61081e3b1476a866707e222ac43488c70d1a113c23c927b1db109c630d861108da01f46948ed481631f8c58a8ac519122074619407d9daa3b1422e80b110f22a8403e86c3243200b49208ed51d8a00ac3f187e104e20fc4696840f0352195c78a42719d8a3b540d1c667114d02c6550807d01621b0c30d861108da3b1476a866704e200b401587e30fc21f7c3e983751b3e3d0c79f81a30e621cd43998f290cb2195c2138217081e372c1f888a910d22024311802114c627b452f82bf09761e4c3c885d90742228a1bac6c306ea00ac7628ed50cce1f8c3f08a8f1d16208c0ea8ecf0c46195c4348d8c951f00ac0168557000a186c1f183d10022003c0748a5d016a0a849888a8e8d87186c308846d1daa00b41f4802b0fc21f7c1f183d924a620ec315870115a6139c9208ad70b0e09e496e8e6b06ea21043bd82d708f61b0c564870f1dc12b263f187df15912b5e7628ed50cce09c40d18e9f14cb29941fa4ad380561f843ef86170c222f32564cced0cfa33aa058c0b115a52a3e4118ece92cb2ecc60881411a051f7613e861b0c2211cc76a8ec50c12166c4b2847a82b7165c0b440b1805a2a8403e815b0fba14ec05880530056155c52ec61b0c12128c6fe8ed51d8a2f3c61640b187c60f6413e861b0c2211cc76a8ec5016239ac5a388418fc61f7c4208a5d18a2341252ec7e30fbe4e9433e8c1302822ed2420cc7d16ea05045ee40b1917e015491e83e307b209f430d861108e63b5401683e9005618ac3bd847b14ba02c473583e307b209f430d861108e621044b386c290830f8c1ec827d0c3618442398ed51d8a1f8c3ef8ed910821a0433f84391ad921063f187df1082304c0a18bb494bb39ac1f183d904fa3b5430d861108e611ec01683e91d8a00ac1ef83d11baa4ab423182150d862b245a2496784063b12361c6c316e9))))) (q (q (q (ReplayFast.packedGroup 6 0x3c458d82d716420e640408373056e05fc42688531dda1ffc0d585f3019102060e881cd16da2c2c58d8dd300220b5c5908399039e2c0c101813f01260f3c58981e3010221845948809096a008c1e18217044a08742ec8b33042628a45c88eae8b670fcc45488b1101220bc01180f705760dbc0ed8b1301022ca42d984b502fe2b34064435183a207345b68b0b039e2c0c6e98203027e024c00883d707c20d4459283f3115222c4404882f004603dc0ed827916252c960e98005039a07445b68b0b039e2c0c6e98203027e024c6f680b5016e0f5c1e784e70b5e03c42778b1b1ce6138c16b8b2107322c940bf837716621dcc1b04b2583a2073458583cf109a214c77687ff035612b42ec8b2f16661aa43bc8c1486a307440e68b0b039e2c0c592839306d22cb427385af09de05fc739884d09c23bb444982df03560d442ec875710462cca596c3f3116220bc07b8b2b85c20b72101c1d1039a2c2c0e78b03002200145958167164a05041014b2b800a004400681d1039a2c2c0e78b03165605a459681430407080c7324bd785ae0452101cb23040630e2595c1d1039e2c0c5918b2b17ae080e078820297af074458d82d71c8e07445908b2324e6201c92d8bd7042e30e46d682131d06088417e8e9117223a6261ccb2324e6496c0e981cf25d6078c22a826101152f5e01181e11b592cae0e881cf1606073408b811515322cac07882d716352e461ee83d705b60be45c0c62d0e8219725b6c0051ba600440068b6d002e36c25b6cbd707ba07340e783e103a2353c5ab8b6d04aa2e04106811517222fb607e8e469703073c0e68b5703a602d45c080951b46048452a8dea97af0f740e981cd039e0f840e88dad0242005c721811517ae2d5c5b68255041a02d461e8b8097af07440e68dad0242390c08a801707ba074c1f080eb17ae30e45f68255041a02d46548c3d812a37c25ebc1d1039a04541ee81cf07c2295416b825502ce30f45eb81411cc93546921925b07e603bc0f04d4f81da03ac03e4a998c32184c54c4d4b883610546da4d4986aa1dfa537c4c314dd326e19d8c9a9a8f13ec489c41b0e620fcc489864490fb16dc2ed887c9a83160426d4d3d86a60dd269dc053035e336c0b38d398b7a0642699c427081109fe75482fd1c9909ee13d83d504fd019e22f80669a570f6c1e9833304fa07da694c489082a0ffa693c66b2721349600482cf058602e268ac2bf097617ea2a3c3310ab604a46b780ca8a87151c30285429a230fa430e86190859341e1f4860d0c1e10b2682c095073a06b2681c3e9097e127a67ec3e90c0e18142164cf988ae116c4784ced866a0b0c106825c99d70cc439d4ce38bda0702670cce305be4a9c1d381bf0a623382671c3ad16e606fc670c5e109c9337e2c084d899bb085410982db05be0e94161833b05e20dd266cc5650aba102a66bc6030c1e128a66ac27304ea0dd2669c4d719a349bc1f94cc7875e179439187d0922721a44894c4b881a1adc35c866f10451b5e625935b0dad32f636c935b259d32ee1638ae91896102265cc2c7042132ce28a84d6996313ec1f980f7193b20bc4584c9b8666084a18cc31904291b4626086d0992708ec007862f26b207f41938c9184260eac199802a90332064492498d93f226344f24c8d8f3e1e9430185bb0fa21e12635c43708152e567368874943b16ec3d149fb83d608424cec41725f526564ce8b95140d26260608983131e00744c4498d8dbe27ea4c3c98d13de31ac4c3498d943a26340508994943b02546358a1c991708f419c821294df0b1405680e4944b13b458646938d26322c512869714dd322e348868f143932263c48731153528a62ef87790f991a4e5398a970d2628a2643c3b3147932162f48c7d875e1f3263cc3a90f9931ce16392ce98df1afc3434c6d88be0fc2635c099012e278a634c37906e931869e9879695db15f426c4a2b8002188422f8aec93a728ac4da80eb13a5317e00b801913fe0fcc02d88b1105e03e262cc5c30321315e007824d03f53156007824d03f9314e20d83f0934315742a2498b9316268433e899c98a31024206855f086d313626684369897132c36b4c49801e08ec6204c4785360852622cc13004131060fd838103f9298e11e821288eb0de40ff447188ea183c2384a5f985a297c508867d14c530ce0078e44985b30b433f867b143530b650b868115253076393872d183715843aa4c158bd21f3a609c80d116128d6299872c93db27b451a80fd136d304620b83f0947b17a49d84713947a2a243898a9c97eb0d0408a4bdf8e6204844e24bdd8242008a5edc73115ae19125e8c65504bd2f3e2ee85e309c92f365628108977322741154bb7848e08425dac77910452ece39187fc976312142294b95802e270a5c5c33516912dce1d681130bce07025b4c3ad0bd60aa425181c1097e044c2054b4985920dec1ba4b4789f60fca5a2c23d0cb92ce626c882f11bd2c8e1ee81d3039a073c1eb83e1079e07440ea8b23167229547148e871c8e2c546d88121130626944d38b451cd2014c0288dfb0182374a5a2c173032a374c0278dfa967b06540b989ca9673075c7514b37880a127a59ac195134d2c8e1ee83d707c20f3c0e881d503ae4ab47148e87162a36c45918dd3002229540058e47024225fa591c1cf00ae0f840eb83cf07ba0f5c95681d51d0e) (q (ReplayFast.packedGroup 6 0x1b146018143174505763ab860b079e031c3e7868b0f9a1c2c30983d70f46074c0e681c30c3a0f840e8815d259e152c1a48c0115b2346c5938d191a2e1f5c1bb83310ab60afc25d830314ce4c14679819b032e0d2e2568173024d0d260e981cd03860d241a583c50282309c6148abd08ca30922a5c1d30386073c0e88ba117962f245598b07178e0d241a584658fae0cc42ad82bf097633cc181c95712661cec3c486c482bb1d5c30583cf018e1f3438587cf0c260f5c3d181cd039e18d40ae8349069611941818bc90282309a181c3c50e16074c0e181cf0fb20cc42ad873d1296254c4ab8e6d19e233cc2a581a90dea05042eb85d303322acc5de8bc506060ac4358872316f91bd634581d3039a2af468a82b1184a1a9c5f3454b8d16074c0e6854b02822af468a84af184a1a9460c454b8d16074c0e78ab31a2a12bc5e386a51779119630983d70eae1e8c0e681cf07f62f2c3c68ed287f705042da8c28878b07340e781d1161e050458341a98fb20cc42ad84650e79057634581d3039a070c0e781d118022b6468d8ba1164e34643eb85b50662156c39e895312aa33c468a8d170d4a342c2eb84af11f1031e30983d70eae1e8c0e981cd0386073c30e83e103a2020c3ea81a90dea300456c8d1b17422c9c2ec85b51b020fec15b82bf05760ac44a78d17187e05749b192cf0ca2194c3548d191a02342c2ad80190972025c47983c50ffe05cc06343fb839e2e8430983d70eae1e8c68d85b506ee073460085d90742074459381d315b21f540e1861d07c2152c1e38cf312fa255c3de870b1b12345c967863507f634643278d010972156445143fb839e2e8430983d70eae1e8c68d85b50eb2073460085d903a22c9c0e98ad90faa2c8c0e1870d0ab6344c47c873f097212bc3c48d0107f6342c2028eee9b13070c679893303a22c9c0e98ad90c320f7425d8d15114618d42ad87531a31152e0e68c010bb20e840e88b2703a62b643ea861907ba070c196832506620ca461f8ce71a32333c6c28d17097636243a98d550e161c8468787bd1a26152c6a24d898c6a19542fd8d011262156447c4d858c3a0f8432892ce9b03184c1eb87570f4607340e7808303521bd45d08d1b06ee30042ec83a103a62b643ea861d07c21a2c36a8d170d220afc25d815d03a22c9c0e98ad9039a30040e183e1079e0a8415280910ec2339c1068c3f002e0cb4477c0cb10b71ffc3fb476181fa0c9442d81ac835307340e787610eba06a237ac1cd039e1d6c0d3c1a7180d192e18a82db062a19bc3df8d810e4e4bdc94f833f11de36143be835b0bb6084c32586f50c560fac2cd82150c260a4c1ba48ef8f7e0c5439386f10426192e18a87bf0e4e4a7c2b087550cde36141ad8d81188e192c47782410c561acc1ba92d107d2187424f4d85862a0b7a6c0c3551a920e1416c4d7d86660c7a6bdc51324c935de65488bd07fd35ce66c83d09adf16f496e4d6d832a40ba3f8c7f109b135a61a982dc98d730f46354d63882a3c3a6b0c33d1abf15a409d4d5d8aa61b7439d4d598f9a22fc3e84d578226179c0de4d55867e1bdc3aa4d538092000a6a7c8df09b532a60eb8002981319ac0258c08987b102c25f840c8cef19dc3754c39811616e42364c1587aa0f340b183609813121491f4b91800a4bca5c5c5ed0f992db6179870896670b7419982de96630e8c0ff8b8b1ac92cbe026847f2456491c52e443b87e210ec1ff4b2d89de1362594c53308192c9633188fe96430d6c18882de963700349184b13920630bc605415b8c26182c0ad84d30b36166402081cf039a2c2e1af816695cf074c0e783d70c3a184c1f0846d01162b9c13c4b03854202d2573c1d3039e00440434ae587ae0f8413c4ae38f7e1aca570c2f31ac92b7e01f8039001e095a56ac663273d2b3605d8dfa955b144c28a8e5e95471b5432f4a99881e085c32e4a358c3a184c23b486183a6073405b48538c32074c30e81d1085a00fa428c78909f60b8c375415b82b605fe760804b1bf5056e42981d3039a073c1f083cf008212d404380b5016e0a0c23c817f09320a8437f813d0c1607340e783cf000201047648ec11dae21440ad8ee30f9e129c430417f896a003402b86190c3a10bc0bf808090a718640e981cd0c3a01042b88455016e1bfc25a805710a612647648ebb26ee00342178db1082e0202430c8611dbd214e0e98041039a02dc305861d093a02d41e783e105421bfc0e7800110a63bec783815b02ce1f3c788834712be3c34430c3151469214e0e98041039a04f405b8479039e00047648ed710a2056c22581671dc6230c1a3924307ea257c2738edf0a661382428c1cd039e19b43358f3702b639ea426c1cd03a2302237fcec1009a39a22d9c7410e0512d66e983c3808e3b021a8c789260105fe75d84171b61020630c81d3039a073c30981d1000a374c008800d01022ab45518ab91c4e03b40758adf15aa143437b86fd0dfe1b6c5728ae70662156c1bb85b506a22a640b48ae3028605fc6d58e6510a2353c96182250e7d0d460e981cd1572074455181cf155a0f741eb83e1079e045c57080ff1c8636a46a78217044a1974728420385fe387209fc3dd07ae0f841e78e2881030204713409386ee1e5a040cdd300223a1c6e9800d1b6207440e68b6d1616073c5818dd3040604fc049800506a205a40b385b30b5e) (ReplayFast.packedGroup 6 0x184c1f087a30f4a1dac081857a830318741f086a70da90516063814105d2074c0e68abd0186070c0e783d70c3a184c1f0814505620afc5f38c250fa61b542d8868b0d521a9c6068c1901061e1425c85d50f461eec1fd8d44828b031c0a082e903a6073455e8369078a030c30c81c319e638741e3896f05fe17bc2d68c0d03022fbc0a28c2710f21b6c37883fb0ba71e5c6144145818e05040e6818117de0f140e98abd03860ba41b48e1d05fe0f1c2f785ad181a16c4612885519e625bc0a28b2307ae184c2e987a50dfa01fc61041818386031c0a082e906d2387417f83c501d60604095407f81da01fc97545d3818e0da40a080c3039a073c1eb83e107f630a420e87970dbe19f45f781dd11d116c630e83e10ca64b3a2d6c019097215d6095850382e60332174c1cd0fb61f646128d85184d06060e680c7028227d41eb861d0c260f840c087db0fae30943618c288303031c0e6814116460f140e98abd028a000c458801901d60da40e181cf078e215403f896507de187430985af03020a2e02b8476818f0f141ee81d3039a070c0e783d70c260f845b08ab30726031c5e587a50db60a2c37886ef171a2f041b2832901de15546ca820316de36145e382bf1c3a0bfc447812b05d2005400c81d917a22eb2101c0170576080c095428b8c260f5c0e780c717961e8c3d286db039a2d841c981d315660f1430e83e117920cc42ad8503259e2f1c15f84bb0aea1dac145836706ca2ddc5c685ad16de005c31c873f12a60bcc3ff828100ae03322d6c3d707c20772145c1cf03a62acc25d82bf0ab60cc43ec86db039a2d8430581c3079e33cc44c83c712ae221c2f7873f19d618dc31c870b175a2dbc3e885b10516025404b8b87147a2ef2145c68b039a073c5b089db03861d841458b930b5a2e1a2d8c1cf03a62acc0e68b610c3218742eb85d3033a2ef45e280cb080a005421a45ad87ba0f84106857ba522095a2bac1cf07c218740638bcb078a2f24198855b0a064b3c5e3861307ae1e8c3c2866f0a3f3b5c76686bf1da5140e0e78bc90fb2184c1eb87a30f4a1b6c0e68b610726074c55989db038618741f08635117e18b439f86d512ae2f1c15f8cf306ce0d945bb8b8d03ba1962081c76b189d031e0e681cf16c20e4c0e98ab3078a18743c3836b018e2f24198855b0a061e0428f863502060adc15882bf16ee2e1c5e386a726c5040e3c387810ab60cc43eb860b03860f3c67989570e7a1c2c08187d08a3f0cc43eb81cf03a62acc0e1861d07c24b3c5e382bf19e625bc0e7861d01860734309851f0f3216c423689648a3f073c1f0861d259e2f1c0e6867b12ca1874309846c8a071f5c0e781d3156607345b080c30c16070c30e83e1079e3ccc28187cd0106176428f8635259e2f1c15f86bf2579147e0e681cf16c217643eb81d31566070c28f8bc7057e12ec67988a312ae1e4439f451f839a073c5b085d90fae074c55981c30c3a0f8436a868b0f7625dc4bd897d258633cc39f82b10f222e1c47c86a9095e2ef2281c7d7039e074c55980c3039a070c30e870b0a0618d439e894b12ae25c467982b705620afc5bb8b87178e4d8c353868b0f6e020a281c70b01863ccc3eb81cf03a62acc30c81cd0386187430983e1259e3c9c5e386bf057e33cc4be89570f6e1cec6ae80830db62f04281830385be1c8c27240c786d61f5c3c381cd039e2d841c981d315660f14061861907ba070c30e83e1018e1e040418f3306064b3c3a987551e4e2f1c38586db0d7e0afc3db897512fa4c246798797065216b45c686f717810c0e0618f33039e074c55981cd06062f1c33d867d12ca2ddc1df8dc90032005c5d6865516dd0efe0e9861d0c2607441df8655251a00da1dfc1d307ae0f840e8803f0072094463d4303839e074c55981d11b0a193c5b7815d807e005c6e440c78f0e182c1e780c70fa21f34081c66f0f05031e0e681cf16c20f140e8871f0e3a2e4c08d8bec8187182c0e681cf079e07443ab80c70f9a057438f871d0236030c18183c5077e05045e28b930206391a1dfc1cd03a2046c5f98c230202391a181c1cd03a2046c30983d70eae1e8c0e981c3039e18741f08c0115b2346c5d08b271a26339c3eb85b506ee040c2a885d3064a0e6472a87891cb61d049678d17057e12ec45140c38eae182c1e787cd0e161f3c30983d70f4607340e181d10aea16042bd83030692069c3eb80c302860efc64f8bff0aa223c4472851e81871f5c0e681d10236074c0e181cf16aa2aac5c78b9f01fa0c941cc85510a3e395447388e30f1e4c1444c889f018604a2181c1cd039e1bd20aec0c70c260f5c3ab87a3039a073c0ae83030deb05340a4875f16cd0c0e3ab860b079e1f3438587cf03a6073c2a583030dea0efc0a18aab097612bc5d186a517351bd61a4855b0662184c1eb87570f46069c3eb857b0aea074c0e181cf0c3a0f840d488f90c6a2554967873b0f16228c232814315560afc5d1446583a6073455b82bf18050c0e30983d70eae1e8c0d383490c160f3c3e7868b0f9a1c2c23283028a9707340e78c0502862e920d3c1cd039e069a232c1d3039e0efc0a1839d15562dfc25d86a717450efe0e981cd156e12ec2578c030d4a2fea1a4c1cd039e0744580814316110c0e1de83bb077e15ec2ba81cd0386073c30e83e10ab606a447c863512aa24c4967873b0f12))) (q (ReplayFast.packedGroup 6 0x74c0e78aab03860cc42ad873f11f21e4c2578cf317360ac43548b7e8197031c0e981cf00f2050c55589d10b9e030c30c83dd039a070c30e83e101962e8c36a92cf03021a9434f810316fe2e6c05d8175034e0ac404a84af1c16386c3eb87bf117e385c3a88e130a961ccc39a8b788197031c0e78079028627441a480c30c32182c1ee81cd079e074406581790296152c37a83fb171e046c07e8e630f7e0eea0a5c68b03a6073c0a18aab16fe025425d82bf0fb6052c2e783491646070c2ad817b11f2227c44589311dda0a342fd8d050c7203f49dd417b839e0f5c30985a7174e066c3d1417980f2050c0e780c70c160f3c0bc40cb818e01e40a1860b039e0f3c06581798fa21f3c38581790a9605ec2d38ba703371dac0ba417b80f20d242ad833103a6073c0a18aab09760afc3ed80c70b9e070c1eb861307c206a445188f90c7225545b5873b0db61e940d38b7b06e207745c441798c160f3c3e881d3039e050c55584bb057e1f6c4e885cf06920f740e681c307ae184c1f081d10dea0fec5c7811b173e03f41928e550aa2396435f8e510e821e9472d935f034d032e0e981cf02862aac25d87db13a2173c1a481c30d161ab43588b9b012e05d4065854b0dea0fec5c78b9f01fa15440d240cb8ab6032a0bac1cf13a20f5c30985a70b462e9c5ce81458df21e92065c1d3039e2aac25d82bf0fb618640e1861d11f2227c300893111a6299c2fd848d019618d431b83f7002a10d45cb40c783a6073c03c8143155627440a5834901862c8c0e683bd0742066c0cb839d0732020c5bf8b8f03021bd45d1854b0976151c00b87f316d621c42bd820d040a1a9c75b86ad0f7e1c8a03cc1cd039e031c60080791a2e05141d0839d010606046574145839e031c5d081cd1802291430e83e100f2345c36a92cf0206200c1bb85b50d16074459381451a32156c198823503a62b6406181c302ea020c2ec87bb12f625f447c8cf3095e0ac468586a9195d05d630e83e10daa074c56c81cd1802070c0c086a5195e342c15885d7095e228a093c94d0e7d040e1eb86130c3d01e60e880c7164e051468c855b066208d40e78ba103a62b640e68c0103860f5c30983e1057e12ec03c88030f461e94081812706de0dcc0ba8179199e31fc993801703ba30fa081ca4503a22c9c0e98ad9039a30040e783a10336065c1ce83990106151c6578ce70206005400b8ced187d049e0ce84bb057e228c1e3817702f617bc98e84ad032a049a0cec2bf033901e615f855b06620ddc03c819d833e06740cc83c70bde4c741a5407986ee16d425d82bf0ab60cc445186010336065c53384ad02e601e20a2c235018e29140e88b27039e2e840e98ad9039a3004061861907ba070c1eb86130a0605141968325065230fc6738ccf1b0a1bd468b80830976176414087a50ea221e4401870b1a0216d42ac82708503074459381cf1742073460081c30db61bdc3788d0f100616bc2aa8c60846b031c52281cd1802030c0e783d70c3a184c1f087db0faa1f5c6d08d170106200c101c76b0c364b3a0a2c0c70a0e140c0a281d1164e073c5d081d315b2073460080c30c320f740e183d70c260f841e392cd1c3a17bc98e8369261221dc68083c5187e005c4108d0f04061e943aa88030c6a193c2da841d046a345c0ec84bb0cfa033463f805705010f1606385070a0605140e98ad9018636141e284bb1a2d141e52281cd1802073c1d0839901061bd46734503839e031c5d081cd18020f5c309836f06ee333c3ac8802878b074459381cf1742074c56c81cd180218640e183c7259a4c7498483691a0221e41018d0f0b5e155407688a30332049a1b4d31d0bde15642d642038db61bbc40185b50f2d05160e98ad905760afc61f8d851a2d031e06181d3039a070c0e783c5018e05041b489f5157a05142f885fd0bea15542a885590ab630846118c0d184e080c1fd80830a06141c67982bb057e2f642d88c248a0f18640e6832d06522f645f786f710f1140e30c83dd039a25f44b787b90e161d4436d86ef0ba50fee30c860b07ba0f3c38e83bb8ea60ba66ac8750840707344fa81cf071e0e545f986f5010505160e680c70282074c55e89f506d20f1406183dd0386073c1eb814517b2005c15d832d05d2020c1dd8c250fb612ec101838f17e61bd4613863907f64c9c06680eb103e2fbc96188770e7e01dc36d848287f70cb415d8017039a073c1eb83e100ae016c0b988e902560a0441f81d9100a01da101c32d0576005c1e382030bde140a1ddc1d3039a2af40e1861d07c21b543528181183202ec5f384af111a0e446c988ee85d30f1419681d3039a050455e82bb002e0da40e1861d07c21f541ca820319e60f1c0b9897d0bde03342f984bb0f76309434586d4828b0734063814103a62af44fa83c50186070c0e783d70c260ba40a283bb064a0cc41948bf3184e2fbc6c28c2509761bd404185070e161c8461185d10f7225ec47c83fb0eb31bc43d24507839a073c0a089f50dea020c0e98abd09760da430c83dd0386141c3a9932d07f630a43c086350db63d043cb896b12da33c447c87b11a291bd630c860b07ba0f3c38f87531ab24cb20a2c0c7028207344fa80c3039e05141c8838f072a2f9c5f98083041a15ec35386ad0dea1c8e30583cf0f061f3237ac7bf1dc51a9e1f083cf054115ee10683dd07ae) (q (ReplayFast.packedGroup 6 0x4a0475b407780f201fc0a4814d039a073c30e83e10daa01dc2e685cb01061a945ad407780f201fc0a68149018e024c0e681cf139a18741f086d5259e040c5b3836b0b4e1f5c0e98aa703a22bfc061861907ba070c47c896d10f61e5c36d807716ae00640658b651b0a1d4401f8dc90f7e1e02065c6db039a073c30c86130dba14345ae40778db607340e789cd0c3a0f8436a92cf02062d9c31a81d3154e074457f83dd07ae032c2d88b6516961b7c00b82bb00ee120c5a840c7839a07440e78aff0ab2156c5ab80cb16c9024e03f81cd00f205340a481cf139a18741f086d5259e040c5b3836b0fae1a2c0e98aa703a22bfc06181c30be612bc25c8b5b16ae046c35480cb01062d3c5b2839505620cc495e407f80f2030c0e981cd0386073c1eb861d0c260f841a480c713d22d5455b817500fe152c19880930be612ec2578c0317f61b5408d86a90d861a2c0418be1034e0e7c15883772579024e03c834900fe152c2ad833102ea07340e780c716aa16a40e98ab70186070c30e83e10126020c2e688f90c0225ec5339305024e1b5434587bb077a16b40bc8bf7002e16c45ea412780f20d2403f854b0ab6070c0e681cf018e2d542d481750126020c2e688f9126225b44bd814703a62adc0618b2307ae184c60187f30286049c345815d0f761ed43d183b90e621e5c0d341438d1a3452093c1cd03a6031c55b80790692073c5aa807f0a96156c0ba85a90386024c04185cd180623e40a380c316460f5c30981270f461e1433087f4824f07340e78083034e1e0436486bf1e6d024e03c834900fe152c2ad833102ea07340e780c716aa051c2d480c31646182c0e183d70c3a184c1f083cf024e23e44aa896d01261b543e88c030e161cec36d87a5034e107433987f4812705d403c834900fe152c2ad81cd039e031c5aa85a90386049c3008a6703a62adc0ce8bfb012606045f082b10132050c0644093839a031c0ce8bfb0d1605d403c834900fe152c2ad81cf16aa16a40e181270c024c14533889f11a623e44988331028e074c55b8b230c321874601846501261b142d6817917ee005421a83f70916199c3fa419d82ea01e41a4807f0a96156c0e681cf018e2d542d481c3024e18049828a670662074c55b86190c3a046c23280930b5a2fdc0bc819b802a10da0bcd30514ce15d2093c07900fe152c0e681cf018e27a406183d70c260f842e485790aee172c5ff8bfb0236300c09381790d56066c0bd87a31e663c9c0d3867d0c7223a43158bd503d209e20bdc7bf02f5066e0e6840517ee18dc77f417b8c32182c1eb86130a7a1e0c0a284e282f3182c1e7814b8fa2182c30e849d0a663bea093c0c7039a01e42e58bfb023611942e48bff069201fc2a5855b0662074c55b81cf16aa182c30e83cf0c6a024c3e8870b0e7a25541b48bf7080a4e32049c635018e11940e68c0300f20d2403f854b0ab60cc40e78b550b52074c55b89e901861a2c0818d15034e24c449483770bde4c24093841d0db61b7c33d867d17d62fe404988e8823718741f086a50da901fe0ba81cd018e27a403c81cf0236052c03f85c90b9a2ffc1fd808282eb073406389e90186073c1eb861d0c260f843ed87d50fae368460180830406301a0a5c1cd018e073c5aa89e900f20d2430c83dd0aaa15442ac8bfd17fe2fdc1fd8083019611940a1814b0ea61d546aa87210dde2fac5f881a706e203ac194839b11f5052e0658465039a300c08d81d3156e0f841e786350caa2f5400b832d019a207c2f78877126208cc2fd82010d161a441508be0828707340e98ab7039e2d5430e861300ae017423b8bf8819718741f080ca823707340e98ab70c3a0f8425d84b918062fdc065c64f259d01fe03c81cd039e031c5aa85a903a62adc1a481c30c3a0f8447c88a10c0225b494c8a67260a01fc60192cf1b0a193c5ea8bf705760cb42d6407f80f207340e780c716aa051c2d481d3156e0d2406183d70c3a184c15f807f0db61e940d3841d0cf619f45fc88e901262fac145883c812707340e98ab707ba0f5c51a8057019a005c17c81e517a901fe0e681d3156e073c5aa8b2307ae184c0498c070f4a1bbc3788bfd17d60ca41b785ad00fd031e03c834903a607340e181cf07ae184c0a185cf1556032c04187d502362e8c25d80c70f4a1b6c0a5854b0dde1bc45ce8b890b46155407788a11c5a23842bf84fc8297073c03c814302362e8c2e781cd0196020c3ea861307ae031c3d286db06920cc42ad81750296147a0bac1d3039e2aac5d184bb0386187430986350e7e255447c85a508da2e62063c14b03a6073c03c81431556046c5d184bb057e073406580830faa031c2e783490186070c0d387810b4e3ccc79b867d0cf61afc5b88b991e4e05d42a583310ab6228c47c879312aa1cfa0bac1d3039e2aac1df8dc90032005c5cb865516d5052e0e981cf00f2050c555811b174612ec15f81cd0196020c3ea80c70b9e0d24061861907ba070c1eb86130d161eec4bc897b19e217ec31a815d0f46069c2d388f90ab6152c0a5875482bb19bc3c2414b8db625d4984897b0386073c2d3879711f20dc42aa8b890dee2e7208dc1cd039e032c04187d5018e074c03c8143155627442e78349018618741f081d10daa4b3c345863502061eec0d3878112ee25ec4be85a71e664b0c08d854b1b0a193c0ae8b6a8237) (ReplayFast.packedGroup 6 0x135c92781088c37199c4538dde8c130c4c16d45ff862a0b6a2fec1d50be517d621084088be701343fa45f1925a02222f7c34705b9174e20b83f28ba3144c71e45cf8c462424434926907ea110400145cd884614a420545cb90ce07822dac45d089516c624188df125d16be27085b71ae5120e026800288e7120c2399062890713b424145ad900e22cc20045a9823e008a2d3c52509c1168e20a85a1a76a0fca2cfc627119d161623c8d3284e31054138457b90d225ca2bcc72f158513f681784fd200a13ec82145758ae213922acc4270815142e1fa844109b11426285860d0a11155661583f28aa3199c22e8a648a07152c28183f5116222b4938890b0cee078a281c6790cea078c28186ea8a97075492e890914ca242c93886eb0d02078a2a3c7890d11147e4348d2c89fb075481c84fd207d141e21f84430fe1140e485886489fb199c22e8d5a897712ec336866520a912ee82d866720e512e622e8a24891b15f433692688917087c20a807c890713ec804447b920e22aa23bc8df19bd11ce27684ef201d11963318b12820707240814067808e019a21ac3a31a7910760258df287f70b1c3d543c58cce3bf21dfc05108f5069e2df81a6835307240d443bd8c622cc21ddc1d518850636331818c877318949a2439d83aa1fca1cdc04b1c650e6619a8d2a82fb00340be425b8c622db212cc25b07b609621c7c66f15c50dde16087d286e70ebc5d9436f809a29721b5c62f1689049e1d4812686d30eb46ab43658ace35521a8c3b517150d2e1da8ce286932c5464942ff8ac2243a15dc4cf0fc50ace1a287de85170ea4514428192ce1912138c4ed046b4d7428988b48467106c1f94203868204da0eec4c301c9069e282861508ed06962e087a2833f18c417b81f883370c4c0cd819d99360b6a0cdc31303030b6c16f817b86f20be20bcc489050a30c20bac5a10c06167a0aec4f124d1053e1498214829b1474200414b862e0b6a0a4c5bb0f410516160829e82870acc2fd41278ef2046e2ef87ce8207156c19887fa819b23dc37540cb83a6073460c8af3012a32fa063c53309c9030e1f5862a81271ea438d408384a207ea03fc62d0e82195a03cc66506a101de0e681cf02d639a430c83dd03a607340e181cf07ae184c0e880c300f201fc0a6814915fe2a9c03b8b630fb60afc25d809301961a2c063808302ba0e543d187bb16ce25d44bc89710b4e0dac9848cf1113e1e5c2fd855b0db618d43aa8b64818f032c3458093039e01e403f814d03a607340a48aa700ee2d8c25d87db139a070c1eb86130236031c68a893111f2169c2d18b6716ba1e8c3d2876b0df1031e03c807f029a052408d80cb0126073c0e981cd154e01dc5b184bb057e1f6c0e88aff029e030c30c83dd03860f5c30983e10c6a031c38587bf0f463ccc5b385a706d619f445088f111f223a498492c30f2e1b6c3aa8b65066218e442b83c716962d441c781e516a60c5412b40c78c6a073c0e689cd03a22bfc30c860b07ba0f5c30983cf0f9a1d4c3378b65066218dc5ab8103018e169c2d18b67028a2d72063c11b0d16073c0e981cd154e12ec15f87db139a074457f8b2303860f5c30988f111e60bfc3ff8cf102560334362924b1022049c5b387a5018e1be45a880ef16b9049e420867b00d1040e30c861d0335032e0e7807900fe05340e6814900ee2d8c06183d70c3a184c06587a516ce040c3c08f330cf611b45ac4103839e01e403f814d039a05240818b510c260f5c3d28b6706d6169c04981d3154e01dc5b184bb057e1f6c0e88aff0186070c30e83e10236228447993090ffe1e6433d867d16b223a4239827900ae079406680171695040e03f81cd00f205340a481cf0c260f5c3d28b6706d6169c04981d3154e01dc5b184bb057e1f6c4e681d115fe182c0e183cf0652040c3e8870b023623c445192c3071e215c5a986f516c9046e0e781cd139a074457f85510ab62d7c1fd8b64820701e403f814d039a07440e7814915fe0ca430983d70f4a2d9c1b585a70126074c553807716c612ec15f87db029e030c59181c301061e041ca8f331e6e3cf41e388a30ce619ec34786e3112e154471e8cfb0b09032e04981cf00f201fc0a681d3039a0524553807716c612ec15f87db139a074457f80c303861b6c0658b670b4e0dac3cb896d11f215542a8855b16ba2d7c5b286f707f62d4404183290bfd032e36d8093039e01e403f814d03a607340a48aa700ee2d8c25d87db03a22bfc0e180cb0de21bf45b28b5d0662156c2d188f125861cfc31a851e8197184c1eb8093039e01e403f814d03a607340a48aa700ee2d8c15f87db03a22bfc06181c30c3a0f841e78b5106ca0ca40658083072a0f1c67985ef12fa1eec3488b4f054a0244256805708e609f45ac805f11d1032e0e781cd16a2184c1eb87a303a62a9c25d89cd03a22bfc30581c3079e1f443b5870b0c561be43768b5d16ca168c0778e3503521afc71c409380f201fc0a681cf039a052430583cf0b9217342bc85770b962d7c0418b5b0296073c03c807f029205340e689cd07ae184c049836b06ca2d9c5a887a5018f1bec304409380fe01e40a68149039a073c2e680830b962d6c3588b4f07221aac34581d115fe27342e48b5f07f62d9419881d3154e01dc5b184bb057e053c06181c3252e18dc5ab840502f6208c77c821507fa)))) (q (q (ReplayFast.packedGroup 6 0x49aa68dc8a92436082a68cc60b0c32150463547eb8fd6082a68bc4ef213134560908108926724cc8e24d13809a01248284d0fa35a19b48e24d0b832a0552682d1b90cd246ca680cca723ad33fe67f866d0cd6482a67fd1f90cd247da679d141009640b2678c4ed17152196276886498d30e946344ced89da49a2675c57f2325339e434823299c7338c33686692209338e885866b223933463e8877c999f17943e74bc78cce22c44668bc6997f1d0463f8703195f17042824c9f80920654649927c972f01240ca8b9724f91dae3a087250ed61c0a3e9c2e10fa53276397870680db198c0364c93906a042a648d25d128e024a33bc677164930a658a8c28991b012c819406d8d7e01b263fc7410e0d31ee09082e101ed304e20d82210466304c5ee4c618e821c9262dc50f19c931268b88ec9184530fe28781089863107c36a4c299892325411d8327042607f416083ab19360dd2613cd330d424d0a612c4991a652f1e22e804d178d308e9ac823d03fa32440fd4c21993600aa60cc3a90fa13036025903a9817126414d8c4b188d301e17b81fe9557075c5554c058cde46ca601c667237130062bf804d0cce11744704bff89de1f9a5e8c1d5043e2f42081c7d902051a1e23482670d0d2ff60eb9274814b0a140524bfb88364baa39cc40f0e712fe617184fb12ad2fde21b840892af117c4ab4bf5978a44fa5f9c4fb04652fc627d925e97df19ac4844beb824203da3f2c1d50836048411287e497cf106c5ee4be1809a46d25e0cbc123612f6602691b096db199c5b64bd587a20f9428084de91e7106c4794bd18fd64f7a5e5c49709220f425e4c86911962f1e69183f08a1721a446e850a978b013489948e191c20fd25e0c66b23a12ef624a840c976719ac3114bad89de427a253c669094d2e9e0228fc0974b04844b2406984ce01a25d1c969234d2e86025934c80d30114234817300d20fd25cfc6fb0efd2e76234804324e92e6e1c4877e9733199c84c48198cc6206460546c38d861562522c1d5211100ce67284990536311c6c78033148a20ea019cce509320a6c6238d8f107600cc2044b97909605525c9cf7b19052e3e46e8948884b149c2124b8d87560a7a5c5c8df116221925c4c4ef10ed2e1e28b8e3c96ff108c293840a92d3199c4b44b7d809a15fc33392508ce701343394b7b89e213624b4c45d12d12de619c875496ef0e9c0de4b718902484449144458a2a188c45d88dd11e2136c22287f496df091c6c74b6d8cc646ca5b5c4810fd90a36443828c96cf10544534b65a2a218c48e94b63a38e18b48e94b61a45a229a5afd14f0c5a45524b4c04d0afe25a45aec4ed0445255e4ab925e96af13b427d909a96ab18bc31891ca96a705cc27d89d696a3316c0a64b4fa29a18c48e0467b89f619ea034d25700d12d2e13393e4968b17ac0de4b31881e00f2593c7bf0f092c4e2768cb2961f11a493b4b09808a000a583c26719fd2c0627784ed218527a627789e895ff0b349674af389e232ca40ac0450fe5028e40a80a295c721c49094ad98cc61fd255ec4fb05c6140a2a5c4fb05c6152a55bc21d15674f0c0f04aab80921fd23e9c7870fa5299e89d86652265297610f81e0948b0b3c4e84a3d862a00b251ac0cf010928a611d8d8e93d313b485d46018f124db2095c601020e042c982812a864b0b840f0412b864a04aa4edc62505364ce46c749d18422085419a825e8d0f188c48188ff10d2241c92d868707e1172e18e8212873b0e742e549cd9b2234d2321cdcd0c860fc24bec417168d25ee9388d348b6314542d84979882e13b445a49779f2225d620b84ef116925c620b83fe92df13ec901496d8242105c6584203840600ea4b3c6030c1e12724b2c2e309f603dc4abcc9d07e92556106894f913e00da4a6d3b72375252e33191bc92671994334920092630b141ba492d89de425a494c4ef122b0894487c121083608cc60980228d0f347c34348fb862a1ca2479c22517b923c628a840291df13b427790aa91d3051c07c48e789da13bc85147e78fce08ca472c3b10379238e646933291c34d5445548d389de233e20a88b587e64c5c45346438cfe190a453c5150801228e1828214913f04cc09b856d0075225e2ae8504911f180c306853e911b021404485c525b9222e2ee93aa9103013481046c39a66091c108821305fe1b0a43cc86710ef21a446e8865a6820fca431c5350815215e10f903c90ab02c437448418866039c20f865e89930214264808c907f0e0413c483d867e1d52410c66b1101207e20d822500f91a3620a868c90070de416f47ff8aba14323fdc21703c11fc6659841719a11f8e81c8667207d1f7e3c487668fa7078c344890710c51ef620a93d88f770c5c97b47b7917a10023dac3b30e4d1ec612382128f572454044475987461d62212c42508151e5e1be92dc8f23369c0f0478f8c1e335c628478d8a423364270478b844a244a3b0d0390ebf19ac820430b86162fd41094759874a085239dc6030c0a1432399c60f0c2a1432391d025205611fc81146f5866e04da2a5c6650a951bbe411835506e91b0e20286c3080a197c26086a90da91bb627084e50b6e1432364c5210846102a362c8b107e91b0e163865e8d4f183c303859c8d4b2f3c24f468d882e3d7a33dd25b248623dc0f083f30c7a1ba233bd243046519ce2bf84508c3f) (q (ReplayFast.packedGroup 6 0x69e722813b1c8a04dc18982df0c120de44878b23047e069c1ba4e458ac615a4270490f84260c4c9b282bd09c103be0ea81d722e2453407782eb05de243c11d800f12fe00b4591830d06260dd444f8b2b858a08424bfc00f04760bbc1758b23006e00b44988210921f07548a680ef21360bbc17982eb03ae45c45918f93121e43c4099812112fe08dc11e837516560c346b2cb4f18930ecc10a4b4f8e4e399c2b0883c92ff3e4c0ea914d01de426c48790f102420bac09982ef05e6075c8b88b2312fe0c3418a8375165618bc1088e0d189224c481d8011130603047f5497f83ae084c8b8490f83ae45c4189821303ae45c418981d5229a03bc17782eb164608dc1ba86c705be04ec1d38563023903be0ea914d03ae45c4487823904761824077490f83ae45c448783050425243e0ea914d03ae45c44878e8f001e03be878909b01de3e4c0998121135d243e0ea914d01de075c8b88d6503fa470431782db23760c548e1874f0e6228c20d3c3a5063103be07781d5229a075c8b8909b12fe08ec7c981a7121e43c2595d1bb2382470c3a787311389069e0ea914d03ae45c44bf823b1f2608f48dd82172136069c8e082e10296351c8e1497f834e03bc0eb91710a1228045958e8f12fd2cae0d391c101de07548a681d722e20d2451e91bb23861cc41098a7d060a1d3a4bfd0f1213607548a681d722e23e4c09089b9056604d453e856d06d6292c31e91ba834f03bc17081d5229a075c8b88d090c123e4c878909b024225fc00882db1fd60c1409989b9237a069c23489b6921f07548a681d722e2085c11e890e92ff07548a681d722e20b846848f930c1243c484d8b2301de35946118217121f243c8dd45c7964639121c5c5c707161e92077d09b09f6426c59580ef01e2139c17081d5229a075c8b891c1169e096c684860906fe2074759897f0b8e4b740c8801125c12d3e0ea8b4e9d67139c0ea82e1134a0acc4ee86e1169f2d3c38391c09d63157c9064eaf859e03a2041c62f01053ab62ae85c107a13a7e33792b29d3b01442ce4e9b87560e9416f41bb875a04640dd48eb823206f23b6c76d0f99162645088eb0b11390e16286b892630eac4984da787460c7a6bbc5c70321039626780e482a349b40a84d3985e6390a56ec4691da10b2e16582cf03ed23461658036910b13bc6d347e18706064233fc38318b116ae6e88b1b1bf111ae0c88d390b86138a1b6c50109c50ae60d781131cf21392137c73108361f8202cc21f03aa10549db8add0cfe0ffc2d088b3245216ac92d81e106da35dc02c826f08862402137c4b3057211ac468888504dd19fe9db867f15b901be110841900dd38361488e0c967313c459c925e9d330a6418c4e9785b60b7419a83d89d270fa43178c270c553a469878221250e2f9a747c31304253a2e1108d469d070b6c16e81fd03fe0c1c1878b4898f7388c93e82fb105631ec16d4e7f8b6e177c1e84e7b81be094c214803e9a1701246854e7982c6338273bc30d062606f2739c19513ce27e438789fc9ce3462c2348fe299d733ac8cc91270b06461a675cceb0b0215f48924ceb99d644a2508c4c10d524e9a4c9ca111326275250dc5b90b39283e5078a190dbe286a736c2eb1cd70c2416d4a3f85e618c40fc47138a6e0c5c08e470d8e261c343888a3e9ccf0c543964e6593fa27bc34789f69afb0b7c6be82dc9b87370c0854e638dc61b745184e619cc242548494e6189f613bc8ca4e5f860e0cf408a4e5d85a2084272dc1671cb30eb416f4b45816a2d1405c42e783aa0dc436f82e7259939562e192dc9ca70c4c1074bb983aa075c5dc4e5187aa4b72072c2d301c939260de80ba9c8b0b6c721c3bd05b93546403821d1aa2008a71fc3ab058e0dd271dc62f047a0bcc0fe81f900224d6471ccd1d05b90dde11e862f03f20ddc9ac4de58ad61d32613cc271bc938de8ba8ddf22dd38d609d81148f7b07543de4e3388be3f82717c04708be114270ec45d22e9386e19983390e05385e200916c9c2717741e84e1189a61422700ce0122f1068e0d189389c0313ec846407580ea0fc26fec41f26b6195a6f9c26703c51fae0eb80430fd537c69b1865a9bdb18bc3154de99f0634cc8a7454788d2151a6d0c417043a32d2665c0111b412ffe0eb8bfe96e3012c5b84bf583ae332a1fdc4cb07f52f665ec8bf49bcb003c9c04bbf8c5e2efa2d9c62d0b65364e3168d929103012c4404de1801a39da6eec667263d1dae316876a9bb715c40b74dd787d248c26eacc0b1b1e373e1688cbc9b9b4c3c61582329b970944213865c9b93132c9b14dc79b8e18b43614c238c5e308a6e3cd330ab2109c12385e30cba15842a04dc39066235c26d4db380d600ea6d6c251183f003c0fe4bbf800e308a0a0cd0d177e050460f47fb85c21fea6d5c8d3235d36a6397865c9b4f071c0e480f49b4307f40ff823919a9367e8ce80471fcd2be62be8af89b3b197416886d495f32be46964d9b8a26135a6ccd0770cd6416a6cac3ed07f211326c9c7410e011f7e33287de9b2346ac336919c9b1b14542be847f24f1362e23f89209b13459433491609b0b1ea43b14d81a4b60c9262ec57f18b935ce0238fda9abb0b3c0734d5b8bca1f2230fc4ef0242187a6abc57f11be23349a88c5c9aab075c86f4d3d8cd643da695c66d21f9348e33591be992319a46484d1fa572) (ReplayFast.packedGroup 6 0x40fc2fc84fb0aba1594205892b23463e5c20c84890b411a9e17280e107aa08dc51f81ef033a0d940d38b230dda143427185db07a217e452f898b098a24ac35386d315222a4c4ca86dd1f351b4e369867d143227fc36e863916a91b4e4e38a9b141618e400b8f948d4f284c53d867d150117e68e391d3213e13ec264ca7d140218e453d42e581c20f5411b8a3f03de161c10882c714be13240fa80e1046e28fc0ce8365034e18dc1088313062a0b1401b82e483df1e7c3d2858b03dd13260708237147e0f540ce8365034e0b742ff8609186607dc008821105ca11c41638a5f0f3e1e943b981ef8b82138a070c19d06ca069c5918737107e0b7416d8609074610d41ba936706fe0dec6748c3301c208340fb801103de0b942388a5f0d4e31ca194c5450dd90b967cb91c723aa43d48e98bdf213d07be27284e309ce157439d873308e215146398c5114be11e48d88a2b1fdd038610883290022001441f82db05ba2c8c0ce83a306ea0dec0708c3306ca0dfc67493670c121cdc21a83eb042e07bc31582e5151e177450d859d0c1e03a405a84a30d42297c7cb91c723aa474c6a3909e865320fc16d82dd164606741d1837506f60384619836506fe33a49b383d90e6e10d41f581f7001607fc10b862505ca0a2c2ee8a1b1576167466b86d3009e02a452f91b11fde117c4c942e589ca138c273855d0e661434967858714be3e5c8e391d51226474a070c83f05ba2c8c0ce82db07460dd41bd8c3306ca0dfc674936706c60f643048737086a069c07084e509c60da4411855d06520b940738607099a10242a24329817602f4027873301d1038667482dd151e0a2c07080bb017a013c35380e881c30b9407380e10c1e181c0088e9d09910b960ea8987202640f47ab9045208e410c3988a0f138a2a7451389dd133e28c419481210f5a0ab402d85f905c923260908cb0907f2c8c0ce82ef06ea0c344254737833a2c8c18a85ff0e4e0b7c17783a906e90d9632085ff06ca0bcc60d84e0806703bc0ce80330c820c542ff81251095083e1d2820e8c831d4c47684c78ace1382092c3150c6d00ce0ce8b2300660c542ff872705be0de41d486ee806703bc0ea914f033a069c591915700660b848a88125107e131c10b884b061a0dd41c1838505e229148aa8731138a28644ee8a9b0cfa03b43208e4112162442263c1d5107e45448a7819d1646212c108830d06ea0e1417891550e62286454d867d0d022a4453084c718e50a26189884a824b075407791510066453c15583cd03aa455c7448e85033a069c591863706260b5c86a812504220a4c01582c7058a454c75986bf148e2a5c5488a17140e26543d9873706ce2ee2092c2ab03aa3a2474281d705860b44164823f1f06049439b8a45024226ac4e189ad051226ca092c1d7138a29245138a9114320494144c3910d7e0d9c6978288916f0f5417c484b833a2c8c16f8c690429206659186ef86ea18de10982c30429133e54e8a570c6e18f454b82d114190cc611f81a185220842019c1d5033a2c8c16e82db0c120e8c86a84cf229200cc23c8409081a0684568835d22420da41ba83310d270a4c10882d118950cc60ea91531d662b4c3498e65052235b20d0c1d5099e45240198479081a102416d9157229e456441181a122a60cc43d48a9d0e622d9435f8ad3152d068616d81d5099e45240198479081a208c8ab914f03421aec359829319791b4639889f8834307548ac82dd0c4a45440d0836f86fe0f920d0c1d50e0632248aa403383aa133c8a4860921aa0b6c16e83a3068e455c8a7819d164600cc31281a122b20cc48a8914b06de44846b48435052608445a482d11896123c1f28a5f0b0e11b21f2c79f143a0db43d1433183aa456430490d505b60b741d19157034e454c75987a9153a28cc4e4873122aa1c1c381850106fe29141b0812101d63e0c4ef94070321068631281d5229e1dc4337870322a2454c8aa86bf0e6229c43688a9080670754267914905b60b741d1860922ae453c0ce8b2327c61e340d08ad106ba0dd419880330522454c759821105a21a4c5e584910b160f9c2e0877c86630754890878d21aa2c8c000902f037206544f789f90e6245545b2833122a6206435f82831cba27da198c48f092a0f941b683d083430754267914927c6182486a82db05ba0e8c1a39157033a2c8c8ac914b06de44846b4843505561bbc0d0829304220b4435b82e78d6a12543e641a183aa40bc8ac860921aa0b6c16e83a322ae3a2474281a722a63acc3d48a9d14662724539833116d2335c4fe81a10f460b9c54f46ef83aa133c8a482db05ba0e8c8ab914f00660a448a98eb304221ea41688a9d152e1cc435f8b6486df0754310836f0b06232442589611a161da481787a90066454a267c1d50c12435416d82fb22ae453c000851d099e100c6318eb5116622dc3989243118e2d946ee914a899f075423c84cf0c4a392475e82db05ba0e8c0ce8b230536363c35d86b705160b4437784e49c9307547244ec581d62912267c1d5099e392681784812295133e1f5847905b60b74304819d16463b1414d8d8f253a133c35c828b10461392267c3a305a210d49678607099e3922762c1d51d7b454c23f914a9d6b0b6c17d81d518c61cc48aa870709ce168a759c7d10ffa1794272419d860a06720d3c1a71ccf0c14487c33d05b5))) (q (ReplayFast.packedGroup 6 0x6e60eb81d5228a06a60078083049623420d3c9b1138a1c3c4e4419d87d60ea475985e5253a1f320a4c70b01f6075c0ea8033228a18bc16d83a3063e0f6c1e9833503fa07e4070c01104f900d60eb81d50066451431780ef22f600d417d82d71b5a3e2c070853322da067420088b9106a0524084419d83ae07548a2862f1b5a105c7c54177824226e2070c03303ae07548a2862f006a0b5c6d68f8b22f639b407d80e10e4a1d1495489bd0293048484640e181f603bc2728a8f13e200cc0eb81d5228a18bc1f5917b0c561dec8be8571006a0bec1a38635000218843d3871f024e1da454486ab12b6258c8ba916f14d220cc465845108b2175c0848461035100d60eb81d50066451431780ef07d618ac16d82f305de45e401a84e50ef605248be8a8b0f1245d201ac1d703aa00cc8a280ef05b60bbc31783eb22f618ac73680fb0c6a01c429780e1033a4ab401a87270cb21ddc36687ce806b00cc0eb80ef03aa45148bd8e6d05b60bbc31a80fb00e203840ce92ad0a6645b42978523211a0bcc8bc82e10e5e1c740bb81c1151e138c27386e9126e24ec914882d08022fac20780351f1505de01981d703aa45148bd8e6d05b60bbc95682ab211a18d40d38f8b024226a44e489a713620c8c11683a102ed069e01981d703aa451407782db05de4ab4591800f1cf6020c1e88cd50b0e45d47f0846913d906760eb803303aa42341c68359074e0e9489180f1032a269c4f389e313c2048409182af045e05de5ca830081e3075c019912303aa451407782db211a0bbc1f5903301e204847c58b1b1fc206240b989cf01fa272a078c1d503ae26a44d689b1055e0c8c1168287110e21d2070c1d7006607548a282db211a0bbc73686351646092c12881e506ea3e2c1c683a906b20e9c1d281210e4e448c4d589ad1392269c32a8651055a06544da89c3050e12dc3488887124e17ea019c0ef1646067401980e1048203c41ba830d10960b6a078c1d501c208f40bb914904820a2486a82471f0606740d387db22ae14740dc826b05ba0b6c1ec8a45024226f44d289af0aba03c44dc426b83aa0e141788a4522aa04844de89c70ac215744e286dd137106e60ea80e1047a05dc8a48241051243543ed91570a3a091c7c181a7148a04844de85450bb617944e089c90372075416e835d06fe45643ad89c682ef0384120823d033a2c8c135837502ee2912135c30d0eb20b7a0bbc1d501c208f4120828921aa091c7c181210d9206740d383630fb606e416e82db1ad226bc1ec837f06f6083489089a5138e26ac4d6817302ee0ab4135888312d609b436d862d0e061e6c328867d138509b60ea91550ea21b7c4e241b983aa1f6c8ab83631d123a140ce81a706f20e141c082f1109626cc4e389ab22aa1d4410689c5135a1cd415683910fee2264441889304da1e241a740e18c6a06740d38b2303aa0d9c0708e851d121cdc1ba8363051243543ed91570d321b2410881b9205e0a6c8a98eb30d4e291409089c90f5245641ae838105e21d4415a46a78c6a0fac0ea8f831bd2109c58d8a6f007d0ad60ea81d7135226ac4e289c9065e0ad43d9889d045906e634c82130d922c8c1b3819d0e6e0dd43ed81d501c20a2486a81a7012206e417082f1148a45543a886c310823e0c09089a91306006c65841b98122075486a8b2306ea0b746b483d9224206e40ca89a713ca3b144e5469981c207548a486a70d320842353c1d501c245245918367033a1cdc1ba87db051243546c7902f0d4e1eb23edc315100617fa144c2890c111eb60ea915722b240bc8a891490a3a452c0ea862107362dc423185710b063f7c890835300a24aea353c1d50c420d741aa866f0c960a241c2878322ae43542b8851d16e2452a34cc28316460d9c0ce873706ea03840ea862122a6084c17d8313062a43548ab8eb30a3a1a648ac835d070a3524312914b0d4e11fc35e8c3a8d3318843d48093151a25244a188bb185e100434c840f0d7a197c32d862d1d291cde31b80e103aa0844148902f0526454c16282c705820f541b3819d034e0bec189831521aa455c75987ad0c5a07bc8a88a5f185a161c3ed91490e6e12247c18aef25f51f6e31686c90ea2197c262846c8f5b07548ab8b230d4e196c32c91490ad6109c3a88f830a7645643d489c9141a005c4d147378a3a07548a884171bde22cc921893922951a9e28e865b0cb2103c3978b5086cf0c34107c20f05bd0386317819d164608441098c2307560c5400880e106ea0bbc16e8d1d03f1038631782c70582196c32c8a3f0ad64cb2019c0ef01c200ca172c5df09c90386070823705ca0b0410842e581c208dc59582e4865b1394271855d0bc61512172c0e1046e0b940fd8e15002207e41938a3f033a0d94706812505c20cb48e691df214a3e7420d8cb1024243ec1898636865b0b8415583cd034e1c2c7598211058e1a9c20793a306260b5c3cf8737138a28645488a09149217e454e81c9065a1f6c1b3839517711e7e87c8ff320863e6c58e90a28e6f1cc484e8f95119243ca353c6a70e6e1cc47ca903d13123fb239bca9114a628242fc863b1f291b4e5448a390e1e2a32172c0e1046e32e417246a79fe6410c4c48f9a8bf327144cf801714110b96070823704220b9407083d5046e28fc0f7819d06ca069c1498291058a1a9c30a846d14be471c8e9909f23a2) (q (ReplayFast.packedGroup 6 0x3c7c58121083626d4218856518d5000607782dd03ae00cc27084e70ae2006c0ea9145164600043108d3922f21bb439d85490ace15940898d6902be0594956916f0596238422a845f010e3f82089c0ef09c2075c0ea8033228a044c9b393aa822703bc16e84e109ce15c400d81d7006600d48b98ea11d4a000431092ad06c21d5c3bc877322de133c4c688e1074217643dc845708b63512078c1d7006600d48b980ef0a1e14cc8b68415263101ae0a880ee80cf117c470401b81de006c033830f02a1019e077801b1c8a05541c681d7006600d48b981d5228a0b6c16f82f3107a0d6c1d483a522f205448be80fb0e2604748bd810d0a6a14c43988a27153a17643d48067012206b45f4828e80cf075c81980950142267c53884c3093d006e019801b0d8e355200dc3c903ae0754019914501de0fac0b0811305be0d64846801b00ce3e2c58d800f1fc201ac078411382c20f240eb8033006a45cc0ea914501de0fac1d1831105ba45ec32082f3211a45e400d80670e623e2c58d89c5001e3f849ba806b80d60624089416182aa075c0ea8033228a05841d1831105ba0434179917882c303bc0aa83c903ae00cc1f582df06b2423400d80671f162c6c7f0818900d6272a0aac3a71cb1044e0eb8033006a45cc0ea9145164603f407f89cf13b20c4469c88ed22f645e439889dc80cf0f341e481d7006600d48b981d5228a03bc819806702260d6416e82df05e60eac18883ad22f245ec320810d0e62289c04a80a1133e0774538411383ae00cc7f0903301de448c67081891679019e01981d7206607548a2801b1f16003c0778b2300ce4ddc8918ce1032a45bc08983111a7204348bc4113832a075c0ea8033228a03bc31082db05be279c179835b020245e48be89f1021a160c2998b7122d904360eb8033006a45cc077917b0c821b42033c0ef26ee00cc0eb903301de448c6708b3480370f341e481d7006600d48b981d5228a03bc00a812104ba26a40338983003626d4086903301823f840088ae122ea07bc36c9179138e26543c486bf22fa45dc1ad87c505ba19bc997410d9352019c4c1801b136a075c019803522e6089c11483cd07920e3475081d5228a3a94077809101e2015c0088ae122ea07bc36c9179138e26543c9885b095903c61e4803301de075c7f0806b08d62692035c03303ae05c40b9912306b2014c72d406783ae00cc01a9173002a0f340ea914501de0fac035934901d20aec033406b8866039c033c9c3099a18ec4da403583ae0754019914501de00d416e82eb07d603c4086800b02260944041826102a200dc01e80bf00d6103c7f0806722dd05467228136822700cc0eb811322da03c46aa81d5228a00d416e82f322f24234170896d1f15044e01980f11aaa075c0ea914501de00d416e82f322f2423416f82fb05c218bc1f5862b184e3e2c09084fb19622fac2078829081620cc61f410d9aaa075c0ea914505e645e484682eb05c218bc007801103d63e2c0998121135232c400d840f13060aec32d40f18066075c0ea914501de00d416e82f322f24234086800f1f1603c42878535034e45b2086c10d03ae0754019914501de00d416e82eb05de0b7c18792ad04960c5c179862f03f60b340898e950cb1044e08b810f9c8a1bb2086c1d703aa00cc8a280ef006a0b7417582ef05be0c3c956824b211a0b8431783eb164600040c9810d022606a427284e11f1615c427380f1001607ec0b08cd522463f8492f817302a103c607784e109ce075c0ea8033228a00d416e82eb05de0b7c18792ad04960bcc8bc908d05c200440f88fe10dda17342b3856522da197c20b82d31962317c4c7403583ae0754019914501de00d46aa81550a1e14d48b6819d05b60bac17982ef22f2423407883a7021e4ab40d481a71f1503c60eb803303aa4514077819d05b64234175815501e20bcc74a917905c200d46aa853522da143c31781b904a2045427d811f01ee20a49148401081e19720dcc1d7006607548a280ef033a0b6c17580351aaa05542928e34834f37bc98b897c833b00cc0eb80351aaa03bc0aa853522da143c078917b03aa451431782fb05ae36b47c584171bde423445988b92486251c1f9897d0e32139c64e917882ab00cc01a8d5503ae07548a2862f01de054c16d8dad02aa045c7228307027505560eb803303aa451459180351aaa03bc31781531d0642340088fe11b5a3e2c16d84e109ce13942db8571068e00040c9810d057239e4891879702aa05cc42289a524860fcc00c8417130a45b4055840c82a703bc27084e709ca15c41a381d700660fac17082d7211a04742f08e7902c6448c0a98fe116360e9c6b088ea81e300cc01a8d5503ae07548a2862f01de0fac736814b0e2614dc31582ef074e13943bd8c15255900d61a381d703aa00cc8a2862f01de0fac31080350a1e1394270857109ce03c4315877b22fa067439287a70ed2258c8ba851f22dd067607887410e8a03bc01a81498a1e1bb2078c0ef006a143c27084e503ae0754019914522f60a2c0a482eb05e60b5c0ce870c806b075c0ea8033228a03bc01a870b02920bac17982d701e21394270828b0da606762b3875081e3075c01981d5228a052484682d705de0bcc175870b01f618bc31a80ef16463a54038819d034e04847c581b904a20dd41c68359074e0e948918e7301e1) (ReplayFast.packedGroup 6 0x48471d8f950a0a225c467856508163e3a071c11300022c8c28785170a2a46a47ce8ff5081a30f466c81211796038c58b904482470c5418983050226000426980ef0246143c28b8515239a477c8d484f102a604cc7ce81210a1226e20a9c40d01de00d40b0800109a608ec64a850915d21322091c123006a0bec000815309ae235c46a88332486042408f89731255054e08984ef0001048e077831505f6044c00081230c3e3e6a091c113000213c426b88d7106604240908f9d03723e52077c03502c20c4c1868305022600042698b23069208f4317836b0266196426581531996184415d850926c64d6496a829b07121e7c27880ef14f900d618a831305f6044c00084d303aa455c86a8517006a453c091915509e2135c46b8833021204847c186c30a86142453a412383aa0c548ab80010626435428b81130db6048c46b819c8247075401a914f062a455c000831321aa145c17d811309a6075c419894102121c64091855b02421cfc7c189531b8e091c40285430462281201ac31503aa455c000831321aa145c17d8113037200d45b284ef12ba077622e914a806b075417d831522ae000418990d50a2e06e48aa8113006a13bc089800103aa135c46b8833021204847c1800d1fbe257423491508373044c00084f1172500d601a81d50626435418a91570002145c27384d711aa490c26988cf07e645242078cd9035b102c20485e30a8100d618a81d522ae000418990d50a2e0584186830502262c8c38382f106ea13bc53a84d7057a23544dc924302420fcc01a8b311f05058618a831305f6044c00081d50e5e05848ab90d50a2e1c644a488dd033b13bc26b4161862a0c341828b23033a0bcc3188161047a08dc3a983750ace06a6384837f05b90586591830d033a18c41798ccb15c228fc0b093d6833b0c541828b230e9e1d445df823d0c5e18542b5865b02a60ddc3154153861a0c1459182ef02a5044e0008b2303ae2914846811305d60bcc177819d03520c34189831505fe0dd483d82b3214a1d4411b851712fe15ac5028a4d137a00747b441a98352075c84681ad148a044c1798d65047a083a0d6c19d148a044c17982eb03ae4234531874e833b075c846819d0eb2044c0ce82d7035329140eb908d1646044c17782eb0ddd06760ce909d05be291408982f321460bbc17581d7211a0004591830d06260c541ba907b214a08dc28b873115120af4108897f058a17e47b4419d948a044c17782eb03ae4234591823d0c5e196416f830d02a738fc1ba89fb269d044e0a981130002134c0d490a30a12239c0ce8a7c83530b6c0a990a50002075c846831320f6145c1868113148a2c8c318806b1996139c7e5895d034f11a484f419d82a6429400081d7211a044c52284d30db613b439885091302427411e862f06d619641fd821082a7075c2ff908c82274294397811303ae42345228153033a08f411b87530e9e159c16e825b05b60e8c1bf8e28833b291400881d7211a00041098e8f05f641ec28b87191292237426b88e705ba28fc0b0cd1d0421054e08981d7211a29142e3874f047a18bc0fe411383ae4234522810d860a03c611c821281df2a0436f8a2e806b075411f82411f0608cc8a740338c8a2b5c200401b8c6e08541d883748003075c019908d03ae0754019914500020bac16e801b22f20b6c19c8e6d22f600d48b9873101de2a6c8ba878922fa0d7c7318a7d066e271451880eb13ba170c3cb40ef8002075c0ea8033228a0bac16d8339066e39b48bd803522e6006c8bc8731138a28c41c589dd01d6423200dc1d7006607548a2800105d60b6c19a83d307b64d2c0708a3e8003075c019803522e607548a280ef000203c4273801b22f20bcc2e384ff05ba0b6c0a5800f275e3e2c674841b046622a4455922925260434272885d0a1e385a086c787068e075c31085710ee61d9c8be401b821a0b840eb803303aa451484680f109ce00d48b9800102a645ec720893b105a03dc08f886900360bbc95683f30466103c089415381de0c5c29b815305bd043636d80f10002075c019803522e607548a280ef05b6052c17d917b0c821cc408684e502c216dc007850d1f16159420d8a5282c300040a580ef05ba139414581d7006600d48b98161081e1054205916c82c300cc0eb81d5228a2c8c0008e8322ea189416e80f109ce006c01a917307e622a447e86450c7e085c35e86bf03ee45dc66a8d1d0d6904360eb8033006a45cc077850f0a6a320c8b68949082a4ac2078c00103ae00cc01a917303aa451407784e110fe143c29a864122da105420088b324860fcc0358e008003006c0eb81d5006645140778d5500020b6c16f82e105e60bbc8bc92ad211a054427d816109c6138451b89b9151e03c407e810c82c300cc0eb9179211a13ec01a917301de0584207856507e61bb445680f1121639048bd4161806635540eb803522e607548a2815f02273e2c0078160800300cc00d80ef063e000427284e309ce03c2000c1d70066006c18f908d03aa451407780010e42137407884fb22f201ae17986310e0d000607784e103ae00cc00d806b211a355401a917303aa451459181131a721bb42b2800105de4ab40af8f8b02c3092401e415f8242106c4da40018066355400d831f00d6075c84681130e160b7454780008227075c01980ef09c200d48b981d5228a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c345f980022fba2ebc00119d9171e00089048b7f000464f45b180022b622a4c001161d148e0008b9c8a3f00045d9450780021a1a222c0010889133e0008ba0899300043d744b7800248e2256c00116d5129e00093dc894b00046a9448380022d82235c0010fcd1196000848288c300042d844598002186a219c0011ac50576000815c80f3000403c441d8002141a1fdc00126010f1600087f4877b000420e43a1800230221c6c00124d10e2e0008b2486cf0004232434f800248fa197c00118850c8e0008c348603000471e42cb8002129a15cc0010fdd0ad60008ad4856700044af408f8002023a155c00119f50a2600083c4850f0004710426d8002388a135c001269908c600087e8845f0004939422d8002492a114c00124f9089e0008908841f000492e41d7800223fa0eac001120506e6000862282ef000448040038002000a0b0c0010fd9057e000922e82a700045cb41239bea368c6f38e0717fe3812089c00125d504060e981d1007103de03b86190c1607341eb861d079e03da078c0010fe503ae000927481c703ac08083e10c3a4b3c30c842f01c603c44128e0709123baa080cd4b1b7a105c77540f7877e0d82078c61d0c3210bc6a586bf104a32dc34b8d3e81d7187430584a50c3210bc0e981cd1de63714707841717c603ac56580a1157103ae0e981cd102d038e30e860b094a18642178e0b1b823bbc795841709122092058c60b03a6073430e80b5016e0a6c24e401b846602c4720400183ae0004089801b01c60bec0758307066e0c2419c8d5501e245ec0a985170c3e3e2a075c0f702be038c0eb81d500364514089800109a613bc09180eb0a1226040bb862b02c2309c99685cd0201058607b81130002134c075850902ee048c0eb801b09de057c8bd81d5228a29f40b082ef02a6038c0eb81d5003645147c58101061e4ab41258a010b9a196409d82d31372005c4cb4177822600040eb801b09de45ec071916d01e2144c15e8a7482c3044c00084d301d6142400d81d722f2048c27780f702be038c0ea914505ba36b451783a3041e1b7c0088a811fc20e2c1bf816116a604ec891860d15a21e82075c1230002075c00d80f702be038c0ea914509a60bcc16e8dad07463e2c18f80eb19d201ac0bb85c1082e14142e6916c81d7075c00d81d5228a0bcc0718b2300020b741de80111fc236b408984ef09a620743a481b90a0a16fc2e180eb08d245d2075c113136e28b407589d48373075c0ea801b228a0bcc0718b23077a004412d816106fe35da091c00103ae006c08984ef01ee038c0ea9145164645cc09182f305ba0ef40078f8b083605dc9d78d210ace292a0bbc1d703aa006c8a282f301c62c8c00082dd077a004408984d319d201ac2e0837f0a0a06442b4856513a5048e0eb801b22e6048c8bd415f8036075c8bd81d5228a18c4317917302471d3c09140f781c6075c0ea801b228a044c00084d3062e355407b84ef05ba06e48b6815f0c6218bc2848101084a1bd43aa816114fa05dc1ec415f8036075c07183171aaa03dc0dc916d00020b7408984ef062207548a284d3041e003c7c581330202142466c8cbf0a0a45cc307843702bd083e0eb81d50036451459181ff169207f20dcc113000213bc0eb81d5003645144ba88cf1f1645cc0cec62f1b5903de07b801b03ae038c18881d5228a0bbc95682ab0002044c179917909e20c5c6aa870b09a6142453e8101002a0924500832f045620140bb895322da22d446784130e7905de0eb81d5003645141248a01001e038c18b8e93084a45cc37a8639006e0b4c53d41018036355408981d71f1604cc0bb40f78002044c00d81d703aa4514179917909e20b8407183171aaa1cbc374893b10d22374579886522d9038e089800109de038a077c2c904b9038e0eb81d5003645149a9819d01c61cbc00d81130002134c2848a3714ea0b6c17080ef127620b407b811f020204646aa419d81c61cbc000850f09ae235447b82db01df075c0ea801b228a0b8417986e922f1038e0eb801b02260004071819d22f213c40778728833b075c0ea801b26a645120c0c7270eee0ea41b040e383ae075400d914526a6044c00081d7003613bc8bd84d30a1228dc53e871101c5054e0eb801b03aa45140078153024645cc3178dca82a7075c0ea801b228a0bcc2e34123822600040eb801b09de134c091917881e3044c00081d7003613bc8bd81d5228a45b428984d711ae48a46f784011f16103c20a800f22e6094401e40ef8a1e038e26b88d5248638da01ac34100e1006e591803519ba006c01a81811936054a00dc0350226000407180f101de054c2778035005a0bbc01a80f11646067400d803527162f4a0ceca7d006a03c409989b9037206746248726837300d407882ef1031067601a8a37033a1c3c6248a84833b044c87d81211f39058608989b9145e03ac4eb40ef81de054e01a82da81df00d459182ef01de08f411b874f169e31241ba40ef806a084a071ce11000100d6089800109a60c4c18a816101c643ec01a80ef21f243cc27881238e62142453e4035862a0c4c07190fb006a058400084d305e601ac67485c10a0a225c2b2836b081643cc87684150a262932071c03502c20c54189830d060a0bec089800109a62c8c09182f31a1218c40358ccb19d204cc27385c101c6135c46b88330212) (ReplayFast.packedGroup 6 0x1b44357473583a6073c22a805d0116374a1b9c3cf07ba0f5c52a83e1255a213475d815b039a074408b81150a1e0bec39a800506e636c420b81e88e7f03c4571473583a6073405a8735016d1cde91481768e33133c26d470fa4d6212411640818102074c0e7880117562b6c02d8c808ddf005c04546d38e1e0ff2368c50f022d1abe2408923248e1132353c21d07391a661ee81d307c2074456f4541a78208c2267c00311bd0dce0e981d1006e00e410b840f196907a600187b683cf001c002860b039a073c309884d03ce05a494e859883cf155c35541e588ba063a0bfc45f031d059634f8656827f07340e8837281ef118c15540b19b7236946e084cf1b7501760e981cd0162017407b8061156a028456040f783a607340e78aa901422a9a02ec1cd039e017c04b805d169902c6058805d0e3102c60e981cf158e01845574017802e02c45728315042607942ff40e180a62c2a058c0e115ca03dc070801707ae0f8435780b081ef0f5c1f083e9269209f2076c05302d103865728017162a186430583d70c3a0f8452a80e107d203b42a0840d09461a643178d1881db1a9c07080ed002e084c17d83e1079e08441528ae502fe2c5430c86ef0d5635c4376850f01ee04fa076c6a7002e03841f48ae5162a0f741eb83e1079e079c0f4800b02ca1394271850f09ce38a40bf80ec831b1cc40c640ed8d0e36c2070c01714aa05fc07080ed1bd639347258e4f09022ab40af40ed95ca005c52a80e10c32182c2a2861d093e2c540e786d10da61cdc6dc8da31b7636942408aa5177603b49f347378da605fc39b8e2d1bce12040af47378da604845528dfa8da7145428e8f1c8da336d46ff8ef71c563ba4090851715491a9e00b8a551c8d038657286190c26005c52a860b0a8a138427280e10d4e14320b2c3eb15ca079416e81650c551a9e1f58ae50c620bcc16e862b02ca002a070c3d707c2038213fc51d02bd03de1368db081c7186430581cd03a2045c0a5853c802f038c07b86d1002e1a9c004800504fe2b9430583d70c3a0f841e786d303fa189413e92cf2692051424f86b68da72b940f9929d0dde1aaa353c00915ca0f5c1f0862f0d334a74369827c81ef2b94368801700120f5c1f081e903ca0b74353929d01ee09f21b9c317022907c664180ff928e083a071c6d104fe038c07f81f11d4503fe02080e307c20f3c150860b0c3a12740e681d11d823b5c75d8e4709021a6458c8be501fe057a0f8c1cd03a2045408b82fb0a1e3b5c0bc8eba81c7074c0e6860b0c3a12741f083cf05422b3200bcae50da2001413f860b03a6073430e83e1079e074439b8373093a0a8405d80e305b6079401b8dfb002e3b5a0b2c1650ef61aaa071c1d3039a182c30e827f0da21cdc1b9849d07c20f3c15080bb01c6139439f805502ca37ec0f882dc8e7f1b4430586131d3a1dec16e81d3039a182c30e827f093a0f841e782a1017637ec0f8c1f11dad0dce30583d70c260f84337827d1d3a03da071c1d30da20f841e782a10c16187413f849d1076143c39b8625000a2b94071873f1d81038e30e83e10daa074c41d81d100ee0b741b981e505e600dc17f865901c51cfe17d862505ae07f410b8dfb1d46082443888bb12463aea39bcae50da2002413f86190c160f5c30e861307c20f3c315827d0c5e18c40f981e926924b3c28686ed05ba0b6c4298145093e138c5da86b701c51cd614193f28e3307340e78b85012a2d6a388c3ff0e1f000c45e459b918e08b213fc1d3039a0f5c1f083cf04fa09fc02786d9160509fe37786ab04fe2b942cd81e90e1d166e1e781450dde1aac13f859b0e1f155c76b459b95ca0f5c1f0827d00222b840e881d3006e3b0437786190c3a184c312862f03e6166c2868c6b259e0b6c16e86b5176a138c386cec91cd23b6c4b48ed28d57182c1eb8613079e1aaa377c3d707c209f40288ae68db3074c0e68499016d1b4e30586130b3203da2cdcae500220fa430c860b03a618740e8862b0da218bc0f4804f006e128c5fb427f87ae0f842cd86af04fd1aae1b0859d00ed09fe13f8dfa8b3709fc1f083cf0d160a840e981cd016a37ea13fc3e1079e1a2c150860b0c3a0244251827f0da62ca42cd807701960d7c355459b8c16184c2cd81f115a11b4e13f860b0c3a1a2c04884a316520f3c305868b0c3a024425183e10542184c2cc80cb1d823b242be8ee28da30f5c1f08ae704f909fe30e868b0da24d8c13f46d18c161874345809109460f841e782a1039a0744426811505f607c408b850f05ba1a9c06586ab06be1b441058ea91d5615f475b46d190de251c76f80931dc51aae7608ec90afe39a2353c60b0c26166c1af859883e32b940e981d103e2079401b801684ff0f3c305868b0fa21a6430e809109460f8415083dd039a074418f827f16322f945f68caa8d330f741eb83e1079e1a6200bc60b0c3a1a2c04884a307c20f3c15083dd07ae3b046d892ad090a0a1400b427f87ba0f3c18f81d3039a12144868f0d04fe32b234cc2852559005e0e981d116322b3c00b8c368197074c0e6889101951a5e003862a831f13ec07540018002063a343c00118f519de0008af0834700040d145d18002174231fc001104118ee00093e08b9f00042e7463980022c22311c001192118860008814891b000424645f3800217ca30fc00117f5186e00086768bf7)) (q (ReplayFast.packedGroup 6 0xc8e240832290931ba4422c8f703ad210642091090a6a479a420c5330a6e43fa04cc66d0865008604c8020895f12bc272483f8c4a0b5c5cf480385ba2ccc01543b5876a200a41ec2d1066a0dd2414c7bf0cde1ad22f6c5ed06a22b4473b4031806204e2412c35b0f0a0ebc16f48218bba128a40ec04d103301147f445d5801233ba00bc01726a512ae02380ea8727175425588f885a70b4c72141ab872606aa40bc5e1037d20563128700900b0e9c0e048038bda06f2400c31505151fde5c892ec870f003402786c1070e021a38ec56f068a1d42174c71d0ac21794174476d87521db23fad1492346099c7f342e985d223b23f9c2150c6e326c16f87ef86f20e941ba47eda6561b241e8852d17791fa63128ea68fcf1cdc9ae47dd89863aba3edc1af0229137626e87088f734384874851321c91ede39b83fe8f6705dc914923b087a0ffa3d7c51521f5123e24783d08f5b14b41e847a183c622bc1f9479f897a02220ddc1bb037d1e6e5ab88e723811e5e3cb8b0112dd1e5e58090b68f27117c8d8477b867a04ca0e9c117023a15a40e947798e2614dc1f0816309c91d9e977885d0a6a146c2e685dd0dde30f42c683d08eb717842f384e48e6b484c947810a8e1b19a44364243847e090c1ba46ff8cde2c9a377c4e11116139236cc57d069d1b466538c031a010e3e25f84cb071d13de110891283bb45440ee84f6802f005c69c46bd802e3082355c01712611a6600b8eac8d1f005c71f4683802e39fa32ac017177d193600b8cca8c3b005c6114619802e2f52309c0171795182e00b8cd4886b005c21a45b7802e33722d7c017169100ae00b802a8a77005c29d451b802e146a1f3c01707cd0d5e00b8356854f005c1534277802e09da1efc01707bd0f4600b83d086eb005c1ba44f7a29613dc8ac857116be16bc0268a252242165c8a645af8cee454227bc5712296454433284f70372232c225450588ca2f1a27bc47922a22d7c31286650f12075c107891712c21a0c3b186bd0f4e1a3c359915289e714cc2728533095d12d60258002895f005c20685dd187a16ba237d2f706be0bec957878487c30c5c16f43c380a606d49cc42b787ea09a692181d684af005c2db85050a6630f4709840c83a70cdc09d41d189024bd20e7c667088907365b68bc083871cdc4784083801e020a0ccc4150225005e30e861308da005a0cbc6630371038633281b880ab14540af401783a60f0c00b845f08d23c0a00bc01704ae015473481cd039e038202ace2704ae005c6fd8e691d823b4c00188b10cce34b413580f70226139c23c8481081e4e742048ee8802f074c00b8055008a08bc4078639119a07340e181cf03a2365c7608e271da6117c0b985490cce2dd45ac8065160a13cc27b844f056e09a40cc8197095e2a5212bc25703a7074c0e786ef1ba5095e02b82571d82117c25a83e10ae23b0422f8ee30cda015c25a82b887c3138c27380ea84af3b0425a8ee31d9215f412b43dda74608521ebc5170e31095e77182571ba50f3e23c834e877f145438c42579d82117c33682b8840b49c411341e7881e01f20adc6df1681015602a8e46827f486c0bb412388ba023a080c0470cce2542076c66719fd038e92d8d348197006407a40c1900e08ba058c0490b021c6204ac21d03c1020624280778cd6317202acec100aa0204027861d0c16056c30c81cd077e074408b850f008201dc4268ebb077a37ea03bce6900ee3b2202ac0551ba5020602a8ae71ba501de2bf871880bb13bc180405582b6186430581d3039a184c1f083cf03a2017408b80950d56295409f805510c202d464382a10cde1b643be853d07d6138c37c850c80ab056c03b805d012a295404081cd03a2045416b813f0d56045c02a86190c160f740e9861307c200140048101006e095c21387dd0caa193429e877118ce138a04ac1cd039e03b2040c1cd03a2045417d8057096a01541ee83d707c20f3c9568db11d0e08742a0405d80ae015430e861308de295402e8dfb1d82117c1f083dd04aa3a1c1ee81d307ae0f841e792ad1b6208740608abe80bb37ec0e881cd022e056c1f083cf14aa0a7c309861d00ae11bc02a80170c16073c02e849f0946213420281010d3200140f381690c5a1c347378e2d1df63c0c74684ef00d1015652a801702b601dc30c81d3039a073c30e861307c20f3c0e88081022a003c080803704a2045c17d840f1d62344410b842d0a1e002c426846d011602540488055053e0d7c065805d1d82378c2be8dd8812b374c0e981cd012a02ec1418ea3040a21c44348c6d1d8102567018de727b63812040c1cd039e056c04a81690101025600b815b00ee0f740e683e103a2001408a82d703fe07dc317825c8103005c0ad86190c160f741eb861d0c260f841e786ff0d561b440a58095086e09740fb8a3f03f20014286862508da138c04087a501c61df43e886d9024602c4386841b1dfd02561e786ab002e182c0e981cd0c3a184c1f0862f03fe00140038011253a11bc15080b509460252368c15b00ee07340e88bd68d5f22e44a38c8286e703c443840959bf6374c02ec1d3039a073c02e889b012a319402d8b82812b025404c8c0e82b707340e88373022e143c0ad46a5a4ce083a0adc15b0ae21c6476443739d82213400b8a5502b615c40e6861d07c20f3c0e88ebb06e61a9414f8dfb0e6a) (q (ReplayFast.packedGroup 6 0x267e265842e8c3f011c22f861e932f08940f049258c5a32fa441c41712491f5602688828647012c1914141866a05021c9c7d507250f0e30383c2932b0c545a749938cd236122f6c3150bd916d633385b486cb04341b2498f96aa2d7a3a9c5eb0ea522e631688b8931b003c614498b8c5a31fa4c4c49908111dce1bf8772887f10fc763498781463ae24c2c7410c5a1c041c28c7e930732ec108487f8832088443f8e748eef04843bb488f8a2a10ca2f3c82519a114fe3968727111e14fc2f3856107a117962f185e50d751a9635284da9303099c81f497f89821aea4bdc7bf183925e613391d08a4f178c1e88527093925b605b849b12d925d627785d092df33040ef47b98f7225bc8c28515232d25be28b851d230125b624983d0837f17841d38163037d25ae2f28c1880570e9401549639b26350c03f495fa56206e24adc66318dd254e18b83e10a6e049c39647f38bfe0c543f949518bb61514306859c8dfb15fc1d042ed85da0bc41ba4463801a375a181c597273a2b441af92f70dfa4dbc3c083af0cde0c0c75942b588c60ad24a1c86911ba219249dc5811a3e337a49bc33d26c924c620b847f0e2124ae1ba860b049207da493c2ed1cd524966228c109223013c0678b44921b22c493888a9243624261048905a7da0782481c0470557117c15548af92fa22bc69a49018a3a048420c8bcd029923fe18987f291f7147417e817891cb02dc47280b891f3099c2318df691e341f44789082803334dc5a0801915ed23c6289908091d7001401c475387d202ac24f456f8e6e05321a2c56f068a1d4a46ac21d043e3e523b9c7731439221618987d08a7f181c30a853e90eb4c9498b8e7c90b7011c15c484585c6390410f897b127920c602383c4904f10545a34801843e2aca3fec7410c4a01fc32e82d104a90d9e14283668fa31fcc16d47cfa6a64ebc0354759882a05321d4c7290e4e0ea466744dd86f21d6431b84dc8f970f6c74a86250fd20b4432e47b78a6a1c3e0e984e08b57211472044df808a1c3a26ecc9b06e9072e3b984dc83930c5497b41c7897e133405b41c5882a218473e40a3887e3b1c0518daf038a07240e58417003e2024454885a8147028c21f8ec707d63afc023804b0b55028e3e581c7014637e20e3c7b71b5e071c26f8dd08f971edc6d78ebf038e37442408df909bf10fc76383eb16350ff620b843b07fa114c287857107e6139c26f47b78392072c20b87768b5b14940978118838f071c0e5822f101e2b7403241c58a1e16b2051c1cb038a028a3bbc0c1003d0df62af84e083231fdc66d837d03211b6633686d8892b0e0c3f08ca325b9123e24a848e8ed319b424086d88b5b07240e584170b5a007a3b0c217156510fe71284ef110a20ac45683f5110a209c46a882f09de089c26c843f1d7d1d5640388308e47310413e47159efa11747c046b19f221ab63338f9686330a5c18c469d8b0619da2d1c29915760ebc10a452b882a1eda191c45d064512b602792fe82772ea408a852b027510e61ba860b064f092c0fd418d87d64a720a0c31f046e0dd2092c7a7021a0ecc0a08347024a1ac414d86ad05260dd43f7835306aa0dec6198327062a2004189820d104619542728a3f081a10e40c68be119e510e647f818d11023e448d6897921dd0c9e0868141024a0a4c3f782da831b23fc368818d01e2478c8e291cf23c225242898714831b06343b480f112c506360c685810b0646b20c6d12f10ea10e486841258766043409287cf199e1f2c302831511f6298c9a98754824b06340a083b311e223e41618a3f06be04943e88c871d66179420688fe831b05041d988f111f21ddc1618a3f0caa0a441af82830f4e06340928eb2831b0fdc0c683272052409c815872306cd0c9e0e6913509121a7449288bb1a5244c20c6c1cd031a0c9c8df84ad240e48148fb84ed0902168a256d1b312d24762193c4890d3a249445d8d29238e46ec8e58969235d06363b09039031a41b4830896920e9063623f869d124a232c62e903a82830ecc141810d120223e416e82ef05e60dd416182c705220b7c18a83130fa21ff43e58c871d6623ac1a586050bca1cec19381fb0ea21034002865902de23ac0fd801111fe06240a091352262408443a9133226e44e48968485031905060a0903b21e212b48d64439887222d484384f1228124061d9810d05261ebe1ba82ef05b9050647381410a261eba47fd1a3233a467c5d1912a91f30ecc08682c106ea0e243058d1d00564f5c16c8315041a1ff43e58c410c4a1e0a478c35506ea043415048eb8c4a238a470c615257d2346025866b1761028e05182308da7013c0d786d306ea0d5c96246d3809e0a5406880b4887314543698003022610e46a748598cd206e20d5c5330dd9032606488590355233e2b5875091931974618865891731d0463f85c10e05195631786550c5516be1d181ff03fa0cd42d748ab8ace2b0a44ec4cf09ad226e2bf84d9009a133a44cc3c907aa0a7a3efc665041e25843ef489388d23042448c2c3053e0f2c12e488b8e624efc0bb488785ae4cca441c66d0b060ae2010c021040d21fe773802290eb21d420a8f7e90eb395c89e486f9bde4c5c608486d807a00dc266842c900b05a4402816c90ab21541fa48618a1e216e9bd83f290a719b48f0484d88fe0a2203ac41b044a01d2425c535095d) (ReplayFast.packedGroup 6 0x144c38c4ac792822b1a578c66d0372232c107926703ae490c2be845d0b6a0fc41fc8f388d4b19b43524aef89de1122575c45f008e2f22574c50f1e711a9628986a495cf10543d9c7b309912b96271895109c1248e7ee90d316361474491902895c711740e84adf882e068a56ec1a320512b6e00692ca95b3117c9924ad593fe2b5256bc40f12bd2b561b083cb05f12b4e336913a95732ae48974acf88be216c9c28a64959b1dc44d545ef85c217ba565c45f008e066255acab522592b262768448958f4e5454a4ac5808e2a2e4408b1b1fb5173e545840a8893173c20e80eb08922c32560c40f1bc12afe33391329573212c868450389da140a55bd133226e2af48424ab5a26611648424ab1843a2312557c2e1156d16a620c87e68233046410b85a89433286404945f7a56a17da556c21104260a0c17d82cb1b6e188a554c5131bdd2a9e17682dc90ff145443f483d8e8220f2552c51308322f6c73a4a9f8a2e0bf468a928f26fd2a760078016953711a415b4a99843a05dc0eb921b24b608249f680948ee718c4179935305ba1dcc4d5497d84d225f251bc51d029a2b1468a412789ca138416f872d0bbe049c3df93aa8d070fac3418c4f0eea3182389c4e509c2254c18b8713253e28da54bd36105b521fe090887e952b48a490d840115320822549c4290d96197a548cdef19820252546d36706e9211e1b9820a846708cc6158846951729542044a898e764eaa542c90b0dc92a0631693e294fb48ac23f8c1694f7144c0f84a758a1e257a539c58b06d917d61e8848f0be929c6242828894df1efc5618567146515a66db871882130824438880b106e04222aac209082a155201cc5690aca00e2534c37504820c7a530c0db047e00da101c2030071297e0da80b694af185409b4a558a42184a2b6c56d07a1294e2f487c8949b178c1e84a4b89821ad2524c3f907e506ee0dd8116948f11944e54a4588420f4251cd14d21aa21748a441359c8a04d251bc75b275528ce3928b790e59097e12f83cb274528c61d586b8834b0dfc0d24a2fa0720a148b74a2da2e20a1481d437d8aca0df2515cfa1024242ba513d10922021cc48834a259f4e04848594a1d87a21584263442d898a10b250dc2c91ad51d5668a875517b928664a488371a29285e19f8e94942747bc8af82671ff9283e47b86e4921f23940749397079a4dca37ac6f5121e04da15dc0e91d5e0aec1ed9262804f4bb40298afb016e0b1401340cd819a075a506c6670789282e69392472455272e46689ca94133454927926493db30f44f6840a940f136c9278d14940b194c6e74a0185f20b6a4ffc2df06f20b6a4fec2671fd527e66158c5293ef0bf474849f184d20fc24f7c4fb056d1af635e814493033efc4c0902e93db108c1e84237846e08e41ba42f7846e08e4318864d05ee0dd24aac30512a904265ee8121081e4cf408449e785fe0ce4467840a93cb222c99f81f08fa7262c3e98d9293c7117434449e185e601ac9a982dd13161d2c6d341a98c5a16dc94d8305061a0dd417681a880c30dfc384405f801e07ea02dc05b1562017c5d7405b80b60184575483f8c4a0d6c16f82dd075e20fc99749df8a26248a4eec0ed1a0927663ad8b7693af087c48441538b7e4c340a949d5934a20b2482c4ed0bf5029e3e88305110a1cac64a823b001e029c48282ef0d56227a482ce3918651abe17e851d0d5e39f204fc905199901c62108409098600fc04f80709213075c113925b251624224e9c66d044d24861d1831f07a60d82450c2dd05be35f419983c905f120f63a382f88faf0cfc17c47999ace2e3c641478180961c4624087108e57189c39540a7992a08ec053473d8a5a14041e845f785da271a053c005007a00dc05382c50bed1a7e3338d2d08ba35e20b2c62502c91a0e27084e507d618b46278c6102361d0427f869f0d0610a432b46eb85be1e0c3c0866f198d0d761e483d506aa27143c0866f1d6507be0f7838506b91ba628981b911ba350233fc8230cfd0b9e31283750d260a4c108883d05cd19fe642840c88af138c16e867f02d90f0628984f111390dc6240892086571f5c22b8cf911424b0c98483710e7a0f0419587990dd50dc637486e506e21e623ebc7d70fb21b924e7c04b077a4df407545bda7da08220c5c18b0b7a0db2320c4e105b61c1419c87210c8127361168003118e272e4588ddc8fdf0fa496c433b86761fba4e4c0530179269619a833b05b51cd619a89a48dbb0f3436e43378486084204fc337121d027604e873502162b2441a809f045102764e488bd0806028404e873e93934a2c654809b24251c5e39880ff0e2d271e1ae82db060a0dd24e2c2df0f060b741c2833306e9270e20a8710905b094c1ba46e19cce04ca36fc867105a2faa36ec2cf168917e62fc86dd192e1b8c65246dd8dc21b7c64c45f998ee31d436e8c70896b12d42fc49c1939a2dea34dc91f0d3526f627883008a3f03c428f49b98afe2dea0a3c2e31a6a219c41688dd09e22dec07c814701e124664a0926712310e9e1d380b4936f11946ab49b5830a11b24d9c04b01e11a962be86a49363367432b49af88ba34b41f889ad89ce103c4b1411b8e82318439483af023526ae38187090ace4eba140c419044223f414049a98d9a19624d3c5e3166d2696161820d04a9268e16082c5111916be16e85af05b5)))) (q (q (ReplayFast.packedGroup 6 0x2af47d2410780923e445af91b2818f028c04081070a32116c02480f110ce020431a80a307d61e0406388bf031a06ac4e6851116c506ae29981ab11561382288d0c50a223eca063c049139a1c9431680c724122d7c7d940c78a66031c0d584e10c2a20849d04725a7c647545818533018e06ac27087750ace1c923c0c08101460124118921b139a1e5412b8b5b1f2d1466040876708b5144610e8d3488b702040518b85020f46743b3804908b614440ca8229106a12bc2878533144a041a288c76720fe44247bb8b030d4e0b8c883445b809243bc118921b26fe08747c8432b8cde1efc4bf882884af199c87a40a38102095c02480a3065612045698b6d084b199c8e3432b9726028e12b8081084a18d4024875716de028c5ca818d000627341de8781139e24f487a8b630a22147428c845b07da0caa5cac481009207345694b6f87d642645b790ef17ea46ca212c13d0102338412b804907d610942408ad3077a198428781171c8a313c3764425827a0204670825707d6426421291b316df22fc571d1b1157a46d2212c0490912057c5b0850f05f6047212bcae316de020412b804916da212c5ca4257818e14cc212825709c1234610592a311a12e5687991cd0ff62e3628784ae96df2b8c0248b6e95c70204024800315c62e143b385590a1e14cc4e591d50ff643d25c2c0491707000c4e591a295c746743b385590a1e14cc87787fb236d1fbe2f187ee8f4b130424f477f8f7e19bc37f844d8efe16ec3d24081889a020481d49af8cce26ba04fc21f10ce21c404f4ac396da46ea040c081089a46b46898ca9119a46f4253c66715c51136040844d094d1d7e026923a894f129c81c804d1952237c230892f2476143c3af8b852025129e81c804d0afe2bcc822444d810201245b684a5117a11345c191af23920ef44ef850f0a2a47345c290f2889b12944668049089a46c42538a93a36a2af484c44a7809248ec31680490462202425288bd094e21c41008661039a2dac01082171f222e548db87410f7e2b0c32e8a9313521c9c4d38b8d0d752e5625288df1a2e366a226c4810f0215fc62e844d07da10725c2c317253d02060408d13235a16c650691bc810302042d8903896bb1f8c1e245b18fc617ca040c5b1172a2e4c0248003119a0204114926701e221c45c28b7d240a155c5ae8b628b632e542d88049000623345be80490006233404083e90452499c8e88b5d117e474a2d8c0490452499c11792430b6221948da45b1a3620fa40248c4f0b6230125cad19d0092000c4668b7d23452e1610f8b84972701245c8cb6d235d2e1e99782dc9707000c466808117052e1610493ed07392e0e5e891ae96f319ac3ca4b7784ce11a491a909896e301340248ba6955f143c3fd915692e32b4455792f68c8b4bdc1af8e0902dd00e606780388af315e432245558a9e3944073448b843e122c9f68554823f05cc0228229105608b44088b6b09de085c1f9925f01ea103c0ed8063823e018c05f803e8a533f0c234905e804308744b88417004104be294812f037515262a491c696df46845b6c21f16d703c41ce8b6990e216f25b2c04917a12d86024884696bf08741b993de8ff70bf42df46098c121fec7294205840a34d25adc21d26fd2d4e3358b5296b30b8417d880096ab1cdc4b84b5388fe2b4a5a8c66d12692d3e02583d6969b1d44996833f05b52d2628e8b41a5d206e259ec4f10b55247e48f9138966f1f2c74f4b35800622f41179243082a10ec1e24b3185c20e7258cc04b09020d3a574c04b1631284614892948ad3012c2b4834e8db31b640dc847911ba2ba420646c3848e2edc36184271a6618b4508865a965715f42e34a059312302c5028d8e956b117c04743a18afa0e820e8cab503a12c5e4a181b89517199c09141d195160742569c15f15734c341a74a8b8fe615420e8c1d1225d29c60258a70926b012c1e241d183a244b48908abf226206e4434893526ae2a2a49acbc501e120ee247869281b314b429083d114aa0a4406c883a9247034c472491fa26207c489b473d868e24d416e41d18e7a248c2a89139225a2b4c89d912b226606e422e8177117621a4465891f1822074455c8f7920422dbc89a4afd882e15ba55cc47f15fa25c41418bb71ef11cf6897855112464484896873d0d8644cc55c91371ef2421422e8ba48e7b2a0433881a9a6561b24257873d03512ade6ba8176924744bc89c9121156e15448968abf07d6221489581b9162e2b3c45d90d3124614746f78f80956f448455b912f225a0fa4627866122661174539853b0b9e22040474b298a1e0bec3114b2787a2107c2e74b1989da2c6243bc877037115462a891228de713843798ac2964b01041e24a3385f623122efc5df14652abe17d8aae964719841e24b1d88fe070a1d4c3a905bd2c562878b149633133c576476980961da258bcadf1517075446381d724860fac5678ddd15163de23e9c21f0fa525be1f0831707511f4e20a847f07fe01644b7411b823613922a8c7d3224244b42a884ef210915462a89132962b0c5c3944b0f88be2ff2584c66709da2c161348d2c8e2714dc3894ac588fe4eda3e9d12f224244cc896866707d62a647bc8ac513991a7e22e86670fa6139c34f87f90f0e0b842d94b038c5a0fac315853318c21dd42724b01842e36a257dc66d15312bde11088c495e7) (q (ReplayFast.packedGroup 6 0x10fc7c88ec3213213bc56884d705c2219c04a41b580a616540da816880bb017401a80210d2a0ccc97b82fb15a20b841f18fea866700d402e8695004200d497b82fb15a20b84559821706662bbc7e54695823e2b441708047213616c607888670de1047e023845f023e03aa285cfeb08c6467a26ac50b10cd031e84b84631f950176010803500ba4bdc17d8ad105c2031c26a85b115663fec10b83338666328a1f1cca30ec20cce067800d25ee2b44199835f00a60f8a2d8d2f705f62b4419982e106be13bc55982171fd200340678de1129e103c07d82350b79135697b82fb15a20ccc170835f00a63f34651800d019e2acc10b83e39bc2253c2158429035e336c2ea83e31615031e56891ad05c2031c84c410786be2b4402981af1a760e0c585405d95a24264083919d184a1564231850f1ff6073402e42aba5ee2b44199830f0da5041e17091ad018f46c4277846915e900d60e880c7009a00d408389cd08b63e5c01a83eb00422c6c063810703a201344e68b530c6a3fbc8e8818d16c62fe484f40c7806a041c0e88021018e0fac0228fe9163604267c88417043a243484c85d31aa2139c45984e10a1e37ba063c0c71f2208bc407803507d607440108b1b1fd22ddc8d8403583a200d48d6804d0b61041e15581d10212041c26a453b94e614ec2e744d5809a125e35683c4892312442e7853307ce162c1b685c1092e2cdc3f444978efa25ac3c1443b871a27347f742ab8212008421d8c251a66109c2ac8491092e0aac2e785210a660f9c2c5836d0b82133e5a685e70c4a26c2155cd3308f200842318c2503a200d4691804d05563faa21dc1d1021200d40268b83233d0e3600188cd08be38bc9c280ea82130e3401a8f91235a467410e851b21de12bc29991b705fa042484c438d83a200848ce8c2508c607341c3cfe90c72089a16ac04d195222c446688bd0afe48ec6ca843a83cf000c5c5417d8d9a20a20a3c2950d9a0b5201cc0d5006d00d601a803903a1047e5068bac8073133c3c04035870e42640e8802121de13bc0a3919d0a2a22d408f87a1081e01147c88fe9001a033c58d8de102fa080c01a803914ed051e277802109a608048d880691fd2013c56d8f91043a051c54f91b5236e2a045bf8927124a1ff417081e6870f07443e1838d070d133e2bf804d099e2cb21c6c1d1004215fc026863509de3004586845f083a0e345b191a31fde0b8c2eb804f15b61a9c356438d871a468a20ecb0d195210741a788df1162292426a438d8aae07341c6438783a21f0c1c3862d15c50e1e0e887c3004203ec0e884ef0fd6002400383e9233a047c0228fe90f423e4434a91b3070e16f48db835502960c5c3df883d0e4d0e1e06782350a26103c4ae93e71bc2115423c8d250d820e1c13c47a1843a24342e94695819e1a540a583e105c20d6c1aa888d04c20f7c56087a08d2b46748db82350ba2366c289840f11ae4f9c6f0921b0d2a4da208fc4ef018e32a45b58f911162085c1f9811f081e37847f447eba53a20043f54817a36201a47f44801808a3fa458d8f91039a2a623f5c00316d622c410e8f911636047c7f447c3a1321e060268a0d213d1dd60218fe88e6f14541de4725911222522d2c9cd207d135e43488dd07ea0fcc26b85a509b11bde0c98dda8de3117c0f180eb04ce139c277939d237916962e485a50a9a12c42c4417994164282010c1790de200840e88ad125ee0bec1708303100246ec01081d125ee0bec56882e110022bbc84e46f182f200840e892f705f62b441708801235d19d633787bf17361dfa0bcc179004207441818675207640fc22c90048ceb00840e8830306be012c37884810cea0a248de46758902012c02a804b0cea0f8487a826b20f519d602586750cce1bdc13590a48def1cdc4ef46f1809600840e883030de2467c54591bc8de313f4337804b004207441af8ad10cea1bc499787c50f861efc56892f70666080418f866f06be0be41ea89c50b1e1bdc2e6932b07a11bde84b8abd234d1bc6540826b212d19d6577909e89fb073449a4179804207440bc8303a6f2165c181835f03de1baa0bcd03909fa46b401081d115a20b840bc862d0a07140c8d84179a5ee0bec04e835f15a205e417d82e10ec219d204ec515013919d694e82e121de16f41878513236219d4281c503236919d617690991352361c27786f70de20c0433a8a8282f30bec8d981790a2a144c2ded0ef07c246da27ed0390b7a00840e884fd0c5a18941008ad125ee0d7c199932f075e46cc3e187bf063e46742e6932b07a2163c45b89c48b7b13f48d98557233913f601081d125ee0bec42387eb008246747f48adb12e23e4203bc47f00ed020604f88bb0101116e20b800303d222c4287937b0ba5041e02680c7843a03c45b486a68103122c9be8e7c8043008422d810700420204063804d16a601344e684fd07d622fc836445b88b640e20ddc85d0a6a164427081bb03a6357c1e588168a33406480f81f1203914460268b6c86e70dcc9bf412f90ba14d42c8812f0dd9116e0268b6d2079041e0638021206e141481f40c7804240e2051c8bb1ce90086024823124360084051810700922db47ca4021818e028c04080210902012465488bd119a22c41fe86ad15a5041e10e85bd0d4d008606380a3010201241f58ca9046222f4404921b020e22fc0108f6b1f46) (ReplayFast.packedGroup 6 0x2734026830303a11d3681f830303a2180e25787d10a1e0bec2df4551951643d2223c6350182180c2a8804d22ea111c8194719891e1aca301d39d09ce45d4819845d009603aa20ec603083905fe023817e8d071a0c2724713866a29a233dc82513890b8e171867a8dbb0b0c36e46f187aa268a2ddc6030b750916122874c8dbf4ad44e346ad809a35ca354c7790e251a9e0068a608d470fac00546a187d64a4234cc4bf134d0cee161833a8d2b130c3a9402183b20082255c45f0955194e1b384af032314840c8464980962de2223c4a513950306060903d238e083602589cc81830304106443b85be0d1c8bb82b322f508368198b5122f9030627987d10cfe06a406084f30fa219fc0d482fb095e143c8ac91530c46455a0d4c7d10d9213cc25781a9048a0832060c0c103a2111c82387d105f612bc28784f30875111e257850f0fa20bec2df84f30ece1752060c7d1095e0bec28784f30182411c21dd045083f188c82040c18fa20c3418284af0a5a1b2427987670096030420484470946130454082450cbe085c5348b311ad10306257852d0d921d9c20f83d101820734025843a888f102425184c1088e1fa22ead0fd21ee188c87d45cd89f61a1a2e1c5c305be0b6c1ac82ec8b872dcc21a85c2883b163420e84e28b7716ec34c84e2841b083420285cd0d524cc22e6c4050422173432486a127c517363f486b4841b102410686470ca64f8c3518210841b312c359820d0c4a1962223c30d060a111a2e1c2dd0fc2054447581668a2314442e1862322263ebc13690be8b87444485e826d1f5914468878fab04da42e226ac7d1061a0c142578b730a5a1484442842107a2163427185c302d620141a98435000a0cdc1628954892b18cc33893e2888f18b432d8a6905e235a2122c751265a091220ec5c310090d9e2c6836c8557139c53240c180a2180c0c2858d100901a62428366806b3fbc58d8f96804300841558069006a46b420e91ba804f03045f34021804e125418181d107d600842238b6d083a01148ce8fe9163642647c884f313ee46da24ac44700d210748d64447804e135418181d1004200d48d7804d2342427411780f1101e21c42239237238d111e1f5811f043a13cc9bf91cc813f117c0cc4027804e027c155c0810606074401a91af009a27348e3409f80d243c401384950a2213540108069237e027c7f582ab088d027e04f886915b114463e984d580d200d48dd449580d246b2013c4d5092a009c01a8021060614442e685d48c33262467284990c2f0df4626852d11c9175687b90f31312339424c821f081e0df429685d51faa013c2318c4d11c9175622f932904ce43d22e6c84b0a210f3e2b883ce8a2300d418181d10a224682013c021092a135403491bf233e43c44c4849907d217340e88053035e0aac0e380268b9b01340348035158512562e681d1060617340e88069233e0fa4010805300d22b441af90f1035e336c4b881670b1e12547c945cd8b9a144426a45cd89aa19ac03480350b990f3e376837d079e101a2e6c04d237643cc8d0853510ba16c62b884e109ce08bc1a7924308f225cc2034595a35a467426bc84b21dd13562e68069006a008426a81d1060646b226ac13d09aa46b48db871321dd13568d6919d21de0fac29a885d09c2162c2c884e7213221145c891b50082011427f86191fd2184c0698b1b01723e4414182328917011c7f642d58cd6468467291c8823f3fb458d8f9480d301a416a841d023d0b5603482d5023e027c45d8b6685ab01a408f802116da135c022919d1fd2118c84c89291f21047e16a85cd006a008423081d115a24bdc1af8b3305c20bec28a80fb15222acc7ca8217023e031c7f642d58b9a00d401082d503a22b4417091a109163fb4231909d11aa3e5427786df03c1122e02385b121390b5623288cd16fa471a063c00d019e253a034c069018e122c16a841d8a22135a16ac03521e6008426a803505aa07444b885951f290b56026841d05aa1c622cac3f700a62b4497b835f166606bc17082fb061e336c5858ab30b1e16541c182170c2e0dd47f692ed01aa0aac6f085d5038e1272245c0c7008e2db424544d783a22b445ac92f68917031c01a84d72139031e03485cd1a2e122a034c069018d173601a91ae89ab15c42bf81d106be336a034c4ef09aa112403444d789de00d4010805708be0fd458688b10afe49c40e88ad1020e0b8452e90f280d300d401090ef235e01a47f484631f22207c9f68dcc80d3015c08381d100d246c226ad19d092311648d140c7a132031c01a909d12e2111e28881d0818f42640108447018e3da2223c02100ae111c0e8810720f5111e22f857f2556216a221c1cd07890f8e23f857f066701341a741918a5a2c9a0b8c0470719042e0238b0e812b1fdc2e1819080bb30946998427092100d601a830300b901ce22384431339009e0d7802680bb01cc02e803512e23e4a039c05d006a01cc1998aef213e2b7c7b4407387c60174010803500a613541f4800b0026014c1f4800b15a201cc17084d709de025427792f705f62b44170835f00a63e5c7ba8ddf115222c4419882f01f205c458581b502da064c2c7810b0a1e27b226bc9711ed113567c7909709de2b4417080958d4e135404a43e380ba0ccc01a407386be014c0d785cd19b62c2c2c780730c2621ca199c13d0eae))) (q (ReplayFast.packedGroup 6 0x1d848b2466980e20c0c8b291610fe612bc3e88b2922c50b2e165858580e214ce27991b6859714cc038812706060b2c82b9015206a416c17e86690c461dc454c850f0ab23d6a165c071236601c42c290e30596442a2c2c07123721d848b745338a661fcc03891b68a67049c03891b3095e1f4417d850f00e2188c18191b8824f01c40e8858522c240c486c8603228e1bcc8b18533024e0bec5b046f3a1b2180c8a3864585fa2d822c2c1d100e21fa43fb858520ae4164379853320b6135433482688b0b07441fb8585220a4424420864521c6049c26a82fb1a35161602484a511621fac26a853323f646445af828516ca3e9c0b0858523e51fde3f480710fee415c80a86f3206a416c17e866915621e547ad804115b62dc23fbc7e900e21fdc40042cb99c60a144848a990596087c7bb84791a664402400c0491a0a0f123fbc0710fd700848b747e980e240e425787d105f6143c03885bf21dd1f8603890388fa7199411347b789ce1e2e7c88dcd235d1e0e46786588ef301c48b7476185fa1c323a6c04920711c167f4852323611bce81a80212061191686c802121c5097e31b825f0425159606e82028a370b7c6be8823146105ae0b582de89fb029c4c6416b96e605aa0dfc31f1401054e4908ad505b5045e2728a8909c1037e61e878318d5029629a9379022d01c605280710aca005c179800f037e0b72038c1532026054c07d807101be010402690210b2e4de4296864481bf054c5ae4071814a146c038801700221c62038c15300e2037c27e451b80e2054c06f83c48a1b4d4c179863105ba0e8c18f83d307ca386a038c4f302a6029425d80fb00e208041b784fd837221a481f9005268e410a0a9c4f302a5045e28d811682a7054c27e411799c214d442e811709c2162c3b98e450a1903be0fe80ef03fd054e3828071040206344258303107e35f41a389350cce2afc8ea815321e906fe42e81bf0f6d159629a84e10dda1594431436f8ec24d4c179863113560dbc16e41ab84d20fca052c0710e9a008481781ab00e21d3437980a50e9a0c0c67080710042134c1fb90d514724a0c2b882fb11a10296038874d060607440ca804b045a4a8405281ab0de700848a940a58096121405241ab8e9a01c40d58021205d06ae3a6807103561bcc425802121aa0c0c0e88021155e12ba379c18d0a661bcc3bc41ab8e9a212c0c6807103561e2a0a9c2fd02a506ae1f4866f189e06aa3c5c30303a220fc01082011afa0d1c86a804b094a054c4e582fd22d11dc617e885711891d36382902f00e212ec0b883e915320f147ab8fbf1946220239cca991ead170e22e87d489ab1bbc39c44478c664b22210c6d1078910261a38152854b19ac336916a847f339c0dc420d8cda456206fc66d1b3103063c489e280e3111c3a684f3095e1f4429093af054a01c435082f30f9e0b746748771034901c63a684af0a42212c27982a50dea03043e882fb0a1e083406f80710bea446c88b8a71203d037e257852d0a4217dc539823f07a2108406f803e80e308343a682a501821f4417d84af0a1e13cc03881d11102180c82390450c461e2a038c7d1060a12bc296852110960d9ca0384d507a2102403884c3047e170a3c5ca8b20d917d687e862321ed110e7ce826d2149107e7cc86231f3d0836060820d06062204221420d8e9a13cc06084af0fa20bec287884b0baa1d3425787d109e6030417d850f041a41143a684f3095e143c3e882fb0182083420f9046892b40341368f60841b012c106849514e23ecc13690c4841b083402585f504da26cc7d888591f6917d6863862321810a963c5874d0fa20a9406081cd06060bec257850f09e6111c3e986a70be91f4e0e6891e8f170a9418187d28e2b0c1418686df06ea0e1444346a7809a273224acfb904da432a1c6cfb704da4322152c74d109612bc3e880c1071a0c3424a867127c6148437a8715014e325435382a4871b030424a87810e322774545838c8efb07c488c8623223d1256060844709291c66023804b1f7d1c164d9877c81831d3425785210fa2111c060848f0d2717dc539883a891f13cc3e884af0a424ebc182830d0cfe123c1ea82f1197a0b741bf89ab0e0a18942808718891f13cc1f2837505ce1c043498501091d03063a687d1060a0c3422383e901824a74319841d9c2a2a32060c74d0fa21074182830d018238541ba82ef114a30cc38ac8810da21f4c3a687d105f612bc287884b09e62734047878b0fc217d413687148fa722043a68447139a212c8a190670c064432060c8810da21d3406081d1151617d219bc37505260cda2fac7d105f612bc287884b09e61f4c30187e0883b1d3427987d110961f0c06086d1095e148437a841d0bea0f123f0d11703e244523c5d0c503e2430a2fac04b200a40bc82290431eae13ec3c5441d895e14b4290884b280e17d426a860f083a4eb447547d3a0e207c483747c3860a0c3470a84350f5d1eb62cb937906be4bdc66387848f43199c582473989c21ce4203439987320c7a1c6c38d1fdd1e0e30284a28f0300449bb477d8da206e23bcca6f09c11d9e336917c888f111c3a682458c5e0fa411e86c914c608442798e3b021a18ac1228dfd0cb20ddc177868e8ec3278428084ff095e4cac3d647538022005a3a6d175041a40ca223c6350182111c3a687530a3643d23a6c74d0ea7) (q (ReplayFast.packedGroup 6 0x8429d858b07ce22845a6835d09ce0d6c0df83db134a179c24c8989253a19bc20786470d6e0fcc14188a92436488c86a423380020dcc672803513120df421b84cb098a133424c812704020a9446a80210a36107c119805326ea0d4c0e380b90026055c14a8ca0883f008446a8f9f1f2219b44844373806a049c1b982a5083b2e3420e80ed15323dd417e841e86e700d40938021054b42247c1914f13ee4352145c4e309ce06aa119c37d086e183c29684cd000216742ac89d909c6010405d84e706e60a0c11990f28353183c2dd8153189e0db42808619102a193c28d828b06c20a7435c4127806a06a41528617000212bc0c885870a1e45f48a2916f024e262420791750bfa24e40e888ad025e242c8bc88512119049e7c590df22de45f409391770c461ea442c82fb211a0b6c09080f10ef610ec2208b3a835300d41528617000212bc0c8850f0fa20bec186867f034206a432281d10bea107c320848e8c8b014c2c68353030f061c0b64641809a1902247c48f2371190613680f1214e216485046198c5a140417887088c2f000425781910c1e16ec18181d10b161bac1ae835b034217f22f3c5e70c4a23222fed1750a0a45ba0d0c7d1060a1c4c0d0837482a7054c45045b18b62139206cc0010fa20c3418284af06ce03642cac435154d113e00087d1061a12bc02785fd089e183c2dd85948c073f5c0f88fd88bfb000402785210a5a295449183d08ab3185c00045339e9e07c47a6444f85221b7410842bd80021f4422784ae854b00041529145229e12bc6ea87d10a1e454c8a582fb0cd607c43119155089e4562152c03500020a9486f90f321de3dd42578dd5044a1f442878d3d05f627942ea844f21f10a9601a82a50ab2000415e85cf0a6612bc6ea850f0bfa180a299d1730a664232301d1c9214214ce29988f28bfb06e4113883724e217f417d82db05be0b8426e899722e517f668a8623214d173e3b38dd501d915665c680011f161f446ea82fb083d0a9601a8303054a0742227ca7301b217da152c001054a113c6ea85079f1645cc7f0861f22dd113e2278f991fe2472430f91b2889f113c33582bc889f06e42f986211fd10a96000804f0c320af402682a51f3247243f290a0854b0af433582a4857b45bc8d78f91213212bc3e8841b044a0bec2878754854b06e440585fd235e3e444799098806b000423182bd006a30942ac8d330a1e017423c8507054a3f7c8a590d522a6456422f804705fa113c99d80928a0f1564000805d0a1e30942318507083a03b4567441da37243bc20e91b28a0f3fdc7ea8ff1083b0bf43114035857a00d420e850722b2454433281712295141e2e786d10a0e2b3c8d745cfa38e087c3688908883b008418181d1008a452c5239150806b0af40008463002a0fa420e811f1fee00d47ef821f0cca242220ec0211fbd0af62e7841c815b109c699855900021f441238bb7057a02b22e7cd3308f200042ac805d184a118c1f486c3039a19c4627860323163f8c8c98e71231e173c03c460392063f8220ec41d088e45ba20ec00108c6111c7f091750cce10722e7c2672289111e00083e9095e1f441988dd5020a0c14186860f0b760dd42ca84470b160d722cac2ed0a0219022c2c047156915ee4fc930e8a6b089c94582fd26fe2c0455b4533901205da152c2a51b1110366ad8a5308190836106914a89af214c8da405f8492017a26acf490f023e0a20ecacf228910268db8245a3be3fd40bf90a4825f194c0004105895e14b42908001148a173a056c0ad007d02968db8f9d239a187c7fa409b80863f6a038c57b037100063f0807109ae04bc00080a51d2618bc03884f327c619848db82fd1f22089c0dc909910724a2c0788121020a026c911412f814a00041228778814b16140978201000201c438580a5109610241b786d103ae23dc8dc91af236a46c484c87310f1213ec372440980e2135c03880a5060644b40c6812f05fa0804385884b107e10246be42e3973242c2052c071025e029426a84d6814b04bc3858071014a43bc17e91b30416486c0bb91b30cc21eb417140a5814a0002171c645225904be2c2800100e21c2c097884b05c610748c4919323160dbc8488665231e13ec10787310f122a1220ec00100e2134c1fb87d10f861654301912c85c701c409780010aae20fc8b782cb821a1072097c071025e45bc0388001095e1f4428782fb1a0a0b8c0ddc6710d41037e06f840c825f01c4165812f22de01c4181912d0c0643ba097c53526f204bc0dd4345868a37943a7824d00790b2e165939d09ce000403887810e090b2e038912d0092000431882ca89ab46cc3b091b885c70b8c247c62323650b2e59193e2824f356c17287c8800301c48a58071207201c4299848f00e2049c16584d522de1b441f48a9903723e4465180011fd11356425807103a20124334869309aa440c33283c48d270744334918b094a1f4a334c84b2216464c26ac4a50ff622c428784d4891f01c43f991b700e2049c16587d1095e208c0d4848f05f6143c36891af03e246d2171d1f503e247f2165c7eb060607443f987d1256a180c18282cb05c61fb494d858b06ea07bc1ae42e390961fcc88482cb220e1f4417d84af0a1e4404641893f05c641fa165c78d0d261f42093c84b00e2049c16591612062436433491470de613cc8b146f38606) (ReplayFast.packedGroup 6 0xc721e7c4ed1535065e23f8197119616d2144c28922a50f0e20a81c6873322f446688b107f90a261b7914b051240bc025884d22a10a268a5866b08fe0fac8a8838d05123e0c0238b1b1fbd0e3620b81c6870f13fc2d3437789c62684272409587d602542714373848e37821b7d14d06db452c5779088863b0bb416d40298052045208cc31d0232172a185c313035e2ea4185938a866720c47ef42d5808e3f7a119c2db04660ea215ed2e3062606bc9c58ba882f725bc0a583e10e8e1d040bd42bb89124e3a14bc22115490a2e20a84ef046909663eb8728848b0114114423385c21cbc37341e783ce453a09dc14b062e06bc72f813a83cf422420a81d389de06aa0e3c95f26fa06aa0dfc41903d106a611781e9248621820c8c53712a613920b1c82f17d5054e0238fca826b15f45a7412f8afa15a2093c04d01e104160238f4881b313bc43b40ad8afa38ba052c4ef091901c627681e680cf00048dd405d8cce46f201cc66722e900064258000806b06bc0e9400189e600e402e8001006a12bc1f493490322183c364862f27c608cc0d4840880bb00d48db803522ae00d4033807100ba478c57d8f9c80e300d4010830303a214148b44067806a45ec0008035007212bc287805d03221f4418682fb034219140e891b721f60134221405d800200e425781910d9200d47498427015a309402e807100ce46da038c60f169a054c450864506b227540df865f07b61b52033c039000212bc02e8c2501da3a4c0c88d3308f204bc1b681d10ae20cca01cc00107d2019c9a48039006a1022033c067007200d48e690a51f3a43ec8ef915709f62452033c035236e00e401a800108c6091201cc039020a00046ea82bd037500e601a90fb006a00e40528035236e000402780350072019c8bd8259026a01c40269157239a42947ce88d501b244e4748841b0242139c17d8b1109c60b7c1be843702c6071a06cd1cd214a304c7ce4071806a00e41178807214a455c8e688f31f39019e01c803500ce004c351804121f61f4417d84af0a1e110a033c0d9089d00e654e800108c600d4223917b22ae46dc01080350da205c47fa403580ce080400083e9006a4d2401c86c90c5e12bc31581910cc206a45a6812700a6163432284e308ae139c1ac8071050f1f2c32e89a506e909be2078534824f000431783e90c5619849a482bb070e44b201cc03900ce0a1c181828b024e1b4411381d702ee4a2c921894104de3ddc880907f17e6441a137c2fd05aa0dcc64191ae824f0a1c01a800107d24d2418186d1024e05c47ea4127806a00041f49349050e0c0c01c86d10516019c0ec826f024e143c1e784e484df0bf4023826f09aa3a447f6412780020fa401a934900ce0bf4093428b807200d4033820105e64d4c16e82fb07460c7c19c806b09ce1e2c01a8001050e014c1b383e9269200e49a9806704020bcc16e83a3063e0ce403584ff0c260f0c14b850f06060dbc1ed82a11392064c17d81d90baa0c9c02384d51fda3a447e54287807200d40338201020a00041f49349051644b41438f77220241fc7459106850f206417e80f110e20b5414383738a1e1edc270428781e225241438c8314550b568f8930f1f490a2e01a80670402041400083e926921ab416a82570516143c2d842d580020fa401a93490d5a00e40338201020a0fdc17e83730a1e339427284e10dda15c4273837d080e11e41a7866b05aa09bc6098f9886e70bf435681270cce3fbc137817f04da3e6a137cf69214609bc84e412782e214cc1368126820b0414286403980ce080401a800f00720d76351804108410a2e0b88fd71f8e3f6430184fb27da16aa093cfcf03e23f42033c00107d200d49a481270d9218bc74984af0c56143c0c8860f046645bc033858d09c6139c152828b21bd0a960238fe0851742343438f8a80cf00041f493491d2618bc25786c90c5606443078233035245bc33082a50d5a0a2c87590cf1fa641e403390e6851712bc2878ab50515019e2c184fb00cd0a2e7a38fc90b9a3f920d4c50113c1049e0008035024e06a48b7800107d200d49a4812726ea003c0d48372824f0d74093828b22de00041f48035269212bc6ea850f1a0a44b440c8376851700d400083e92692049c1ae85cf0d5a0a2c287837306ef00d40008dd50fa20bec0dd851103e21df41c68623219a09b47dd412786ba00041f480352692049c28343739f1645cc30f8fe0820b00040938773020a13921aec00107d200d49a484fd007245bc00083e92692173c0b88fe0864f324c11442bb8c56198435683c4854b000425781910c1e16ec2968e930c5e1b241f4934926ce14ec2ab858b05761bac267835b13b2101448780bb000a0a8496a8326852f1384272800105e613fc16e861307a22a3c0e38406851713943b98116820b0004181801705e64d4c6b88a73000a0b741d1836914aa0c7c05e83db054100e6000800f07d24d249b38017095e0414290858b03de1bd4375835b07320b6c1758375049200e2119c62f021a08f49ac8e0d1c761d4432c829706ea0bbc1bb41a9821a1f447068435061a1eba093d367021a4ad47068374806b0a941198001095e06440938201006a0fa41ae84991312103c36881a90b1a0a2a1aec4af0a1e10748ac90891f0643548a982fd14310a960008233095e064430785bb0a5a1b24093820107d2))))) (q (q (q (ReplayFast.packedGroup 6 0x12d48d2406787d6313a014c7f3015e46f405780f7005201dc50281cd235a46fc442845d21e203fc2318f93213604840478965009a47040e885f715a22844170807500cd03fe8d6845d13fa3fac57588671236078c4ad82e12376284436f40af815e01dc50281cd23aa221487a8427213d02be07b8077036a00a450292b50fa20c1407f86c30662118c20e86df0bee0dd423882e1070a14243cd845d1a9a02bc3fc40ff80ee28140da81cf009e03fc0d08459214106861c5845924863da49ab909c81ff01dc01487d1060a4ad444281b501ee28140e68a11069a068436f85f70c4a0e0c17089e71bfa23244d882170846078407f92711aae07420e7c077140a07340da83e900264bb421b41b5a36e01dc50281cd110a43bc0c3c427213103fe07f81b507a10346068888c81ff163c1ab818681ef079c03bc077005203dc14d864b110a467c8de90f1238646b428e845d10de21d47c98bb7237503de03b8029237e467c8de894b235a11fc07b8feb08ba2b144ce91bb1f2648cc1a64077839e311c17d8029110a19bc14d87f300ee46a48d1919d21da145c333828f15761e9c07f871a851f073c6c78217005222143378c470fe64ad403b832714221c4c2fb86df06aa0b8433d81e10ae2219c46e88ef09b1073e3f98077064e00a48d291a92346198c1dd838b24ce251c92d919d110a43b428b85c707c624bc2b891a103a20dcc1598ad1000e328c17089971f1d01de03b832700520a44337829b157622143f9828f23aa46dc0e790fa851f1e9c6c78217188e0bec289871b127e496c19287a7188e0bec14d8d8f0dbe17b416780bb08f20a3a148c029064e01dc6c78217110a19bc62387f3256a284438986df06aa0b8433d857103c2219c46e84db0a2a2cb4478428f8a261c6c973894880ef1fcc01481cd051e476c8db81b9163a232c87d80771afe0742147c029064e073414881d724b606e446e851306de0a3a1f1d2b514221f4436f82fb060a0b5c38d83750f4e0e14952428f83a224bc2e8828f23690a460eb925b256a17dc1488a1107c6075c92d81b911ba22ec28983f703a224bc8d78e751f220f14488881c87ef2b44170879087c717dc148860886e74bb4314846e86df4ad497b8ad106be014c18282e103c2085c108829106ea0e0c740816c869b1fcc50887150fa10c9e8a48885229643540e791508633270484b430b82a6426215ac459212d0ace8d187f5056a3f9a147c4f121310a2e3d891ae84870dec3474205a3520acc8d24193a1de171c8db40ed9f222bf48db40939f1e314c8d040298126426c0c98a050fe61034049893307ee45348e291bf238646b43d4802903a205d42c180ed040a16142854205a1e23e4c3708121168503b66c1831306320a44109831d042e08148e040298fe6470c8d683f7005243c407680470a163e4c5568859044e085c405927111e634d48dd8507238103b628f91ac8127064c07681d1140a090c3f991b3236e46e43e882fb0626024c87740ed83261fcc50280290516429484c90a720f603b4595428b832600a43f98a050516029407691e3084e43f2145c0290fe634148778427236d090e07689b683cf28140cdc36f22a5064e0c9919f0326467484b80a52355064e3f981930336343c0e885f32359066e0c981d10336090c14d8c47176e0a2c0f38461051d0a2e8db9099051646ba121c243236e46e468286e88337064c0e8819b0afe090c62382fb03ce3e7485284cd051f0c4c87d424381da079c1f191da83cf15fc0268af2833746dc8dc912d1f22144c6a088d724522aa20c9c7f30326079c0cd8543048646b468791c321e214743ca84330ade011c8dd840f06e63faa121c13d01220804185868b0536311c6c788a3176e0cc421a830d04862a9c1b1879b0a120c9c22785151a1a33141c8828f0e4a0d32227d0fb1a561742193c4f31b564262185c327061634148db897521310c2e2868d8d0d4a476a0c9c7f3099e363c10b8c4705f60c2c0c991c321363e4c878851d082e1d520c9cc47061a0bec14d88a31b1e014c28885210a3615f40c9844e8a37145418682fb214e478c7cf8a091202478428d91ce8a43145418682fb236e42647c88a09120246d48d7851b94221652288c30b0a21133e3f984ce8a2343bc577907a899f0c2c2678933235a470c8df909b238a3e4c878851d0f5228646df8a7c899f0c9c267850d1b1a2bbc850450d95de429a267c3270a2a46cc8db91b921323e442478a18864f43bc87d90fd1b1643da13fc51d04fe487c19341938326272405a87dd01a2133a283ca110931141620c895e89e7440483f828b2211066e18985b7033513562dc8598899f0c1421a8375030605b40b385710326113a15ec0cf001a00da0f3d14d051245648a5820d03ce15f48448c4705f60a6c5db8f83099a0af486a44cd8a2a281a265c69b02ed12be92c8ab689331f4418683050b29123e17d87d0891b1e0c32d4477882a105c7d0444f8a2a370a0b4c16f07b205a2223ce5509c50dbe1b780010d16101a221c517064e1bdc1eb443b894a11da049c5170126350221bc9b703a100a61f492ed06160c4c0d780290425109e27785fa883f0c4c6c18e9b2745024e5c78092883b260c16886d6881300048a44407851245221f3c3cb07cd101620b840481ef011c07b44058cc6071a1fec04b15720ef21f3c3db060e) (q (ReplayFast.packedGroup 6 0x6560ca919e85c732a40e242d1a36a05c47f942bba1de1abc8db4093a3461174049420d8f8a0832152c38d1f323e447bc8293809a2d4a147d1b1236a0f3c7f4428b8cce068c1e2841b009641a2141c60b03f5097612e889105a220a2019c4150f7e0a0c17d929f0e4e143c39780328507082465a886b0a1e23d42bc426f90520cac57f4257884a46ba120cfef0cce3fa2106c44d0f09081e14e81b7016906b68ea91b715be3e720cac1952359066e3df866f265e19d40ff4195a37a2b7c7c94187a346199c8ce4069a346469481b8069234104fe09f8209040e0bec14183b680df3e448d791b700de43ba0b0c65d0e3a00fa0afc2db1b4e0b720a7c81d0d5a44b209ac7190eea40e2060c665018104be00081ac82574aac171412380020dda080c2a522dd026e000832c8093012404d40ff809a1d32014c029008503de438932081db18e40e240a3a05e0d5c05140df86be2e1a051c0a3078902c63328a9a8147012c8a540778a3a09bc2b7405d837214740514043808640bc02e8043229a01dc021840880ef010c06f80430fe601dc8a580ed009602c2076c303041a455c5a4914a8163074424084a502c2270c45e80b10506323c5db9166816322f41cc8c8f1f1101de021914d00bb1fcc021902f0086455c021805d01be1cdc8a5405d80ba010c03b80b101da452c07b915881db456c09a915c8163083405890d721b204bc86e40b19d320c4c31b831d22964564574915480ef017402180b1110a435497b82fb06be19bc8a5804b00ed02c602188850162435206fc88521a902c628b837303a101760cd80438086017405883030976000481b9039071a2b3c7ab94071f7d02c6021805d207222042d2408f901a23ca03ac001206d01763f98043110a017403a8303011e0e1411290ee811f010c02e808f0162143c28e84e109ca46dc27385710096120422988c3248634b48ea40b1811e01745a0808f0086017407681b9051e03c2047c07500860c0c36840758086221402e81d100ea43bc442834d21e901d602480750a1e147427291b70ae212041a7866723a901d61de8049094a16fc22d81c505f60a2c7c8405d808601740008d91000203fa02ec001060607440248b830002467202acc0d01e1010e021903b008646b4025805d0f29010e02a8043084501563f980550086411428b903f08ba361c8024055a072010e3f9807500aa1cdc021888521f501d602a804300ea1fcc04791e301ee46a2047c04b256a192c33791a907d21f44114822f060a499c921886523be10442fb83d523aa0cdc9ab8f9c80ab010c3f991b68087010c28983bd011e010c2898055237202c40e8851301be1b4431d40df8a260dc4368843307c646ba02acec3087e023c0218757256a221487780550092074497b8ad1060a0b8428182f121320cdc4bb40558a260efc02a82310906057c44e85770ae611f44198413082e0654277812a811f010c289870b039a0aea021c04301be023c08090ed233a46ac1898e99029e15f4109831d042e0c648d3410181be023c080804b0fa20c4c2a841018086037c04790ef06263a640a78213063a085c8da84ed213221e469a408f811e467409a91aa811f023c02580f70da2048c8eb408f8a2e1084247808e81bf037c44290ef0096095c3ca40df8086037c08092f706be2b4417d82e1233a012c22184b700a21fd2080c043110a1c2c21680df8a2e1f4417d85bf03a20d7c56882e101be012c04740df8cde0f5c1ce8571042e19ec1498210811f01043ba8adb1f22103484c40778a2e08c448c822880eb010c03a91a9233a469418a83a10dfa0b7c8d5835f03a101d63f991b723b6012c335808f08ba4752021c07700860ff41f4841f21ee43bc33581b9136e2bac0e88ca31fa9010e03a83e9020227741e280df0082010c56d8fe88203145c3e882fb0b7e07446518ad105c204040258b79096e25e47f841018a2e07341e28301008613bc7e6407780ee107c877804b1a7a1e5203bc07701f61c2c4ee836f030e037e02586d916f2477203bc0770a2e03ec38584370cc2189408087d105f6037c2fb824104220b1c25740df8a2e1c2c4f38dfd1362103c66984ed236a19248ec40778a2e03ec38584370cc203fc06f807716e60bec2df81d106be1e54020804b02de15c40c9444f88b23e5a21bc7d1256a03ec17d87150b7e0f540e8835f15a24ccc47181010df64f8a208d1cd189e477a0afc515113a0f5c0f4815f09d613a420884870b1110b68d4912b21da012428b892d1139109e20b8f9c88472214809441d8c76410a206c4ef1a2a20e45c543fd910a43b21fbc15d20090f8e94d8498870b43f433290f486e346d41b891e085772d040dc88bb05750dce24785be838317840e0436fa35646a48ce813521d904068cf90ed1f1e46748d191a50dfa012c24281d1020207241af92f71fce46a417d8051088501d603a919c838b22c445e81c486af452c3339150869b199c11242bba36646dc15d91ac864f3fbc3328ff6864b1a3c24642b3919e196a148c42d00750a3e024804b00860744a038fe884bf01748d641a1a36a06848db422589020ff203fc6cb00fd079e3a08701130a0f920e7c661071906d62aa87ab0a9d06864c591ae8203040440988f881ff24d48ce40f78afa19b42b440af844a106c0dc822703ae21a493888f50c8501de12f821480eb) (ReplayFast.packedGroup 6 0xa9201bc3eb006e19c46f6403780de1b6c00e820100ca026401b862f019a0b7416d835901e60c1c06583750d9a26a432d856b169903ce389831f0c220f6c13e40998db60262032c06f0da218bc36d801d019a39b4216806501960dd436689a90cb61d142078a750dd903361778d68819707ac1258d6906e9026631785af003a01bc032803785de1b440378001019a1ccc04c86ed169a032c01b842e813318bc1f5862b05d60bbc00e837d0ace059432b865d0d9a085c04c8374819b0bbc36884e10a1e285c56b80cb8c5e0fac31586d1003a059432e8287042e02660aa8359027d019631785af05d60bbc1f5842d06ea092c36681fb1352196c96a87450dda0ba435c93750d31018e89885ab227101163c486650199007600e804500de44b454e9137210a05fc7ed404580de007454e800100c63f9c84b91a7008a13ec03282e1033a468c23483f505c609a2032c4fb12ae4672031c06f003a2a7403290a31fe607a40228063082a472a032c06500de02647f480f309f603b42a4409980ca01bc00e8fe9008a018c84c406580de007454e86ad00ca428c7f9845f00c606648e5406580de1ab400e80650132032c22f818f01e703b484e40cb9fda10540d4409987d6067c04c806316a6428204ccb531fe1019603786ad003a2a7408b850f00ca032c22f818f214e026484e40cb9fee02647f6406580de1ab403280cb08be018c0bc40cb9fee2cbc7f8406580de00de54e800f0c5e0674128808305de09f41d0803713521aa438e4063833a094404182e104c205cc12281e9045a20ac207881100c603ca00ec06f0002007489582091ef1007607a806f000206b47f390971f1e01140b9801d195208b411491a711622044415863105e603e416e81cb233a138c22f84e700ca032c1f741e9808a091414881e8835b01bc0d6831903510a46415850f01f106b607a806f07d6067c0d68209882e06a60a781a8835b3d247cc804516a63e4207cc17309c21394273857101f217bc26f419f8c5e4a7207ac00101ea44ac7bc841714ce071a07ac06f000206b47f38f8f008a03c4438801d234e4d4c179819e803b00040378fe7008a425c114882b01e221c465488b102e613ec5a38bf101ea0b8400e8a96833f0bec16e820907460d8410b837b033d06b603781ad0d5a06b41488327008a299a148d12d071a01147a4428b852a0b4c05d406f80224ddc037425d882e28da0f2cf9b1f3a3e5435885aa835b03c40d484171f3e03847cb406f87d601bc00881ad00160104000820104ba07948ce912b23561a748d1425d8d5200449b38421010e106414884250845079602081a9081e10540f291c7139a46ba0f2c01104a236cc04141ad87d601bc58d8011002e00040f28413082210842b881ad233a468c4408676835b000412e888105c606b212ed1af057646d20d6c88115a606b41fc81a883cb004400b83eb00de2c6c0008e6d02a2107c08b850f04ba467484b91a7234622040f2425d8da206b489681b581fe0f120d6c881077a1692049c225200901be000825d01264d9c1f58011002e01bc9188087083610dc20681ad0d6204ac12b82211a8e46d414591d2810f0c3c1ad82de80df004400b800104ba024c9b38419040210442c58591065218541be8a1d08da01bc0da8041010e10e421b4087802218bc1ae81fb1aba022a037d3670832000400880170402013c043808d017e0d7421b831900de103433386b102562f643bb90f4886f425c8d38f8f23423a2c8d4435d87d618bc94e85af26c633d432f409380021b441ae81b910d2024c206c319038d0d76008801704ba045c209852507d648c4670862f0b5e1034175830f1c690a9632c865d0d9610ba12ec011002e10dc1ae820126ce39b459080d10c1609741524439863206a2152c1cd05490d76008835c854b00040dc82a510d2024e049919c886f0fac0088ded0cc22c943514433874a0f8a216c31107ad108e00882df05ba35f418383e306ea108c0f680db0b0e11b4262803a884b0c1c16b892a85234d9c008800105b616b417583e306ea108c0f680db0521108e305837501b6022a210c011002e4d9c1f5862f04a2020c94e841b06b60b7c18784110b220ca430a837d1be1107e736801100024d9c590892b07c60dd420d81ed01b6107c1be803e883f004449583e303da21b212ec77f12f6097416b81f68837004431785af05d610e220ccd6f088d104e208800112a2045a208c4e30e76048a194c0010651034602780110c1603441ba440d802216bc17582ef002e0dd430581fb059e104427184e10bb64ddc2ce8d6f081910463998411258e26d496f4411822e39543ff840d8b0e022a1fec15506b2164c46d43e386ea182c02f43d786b20b7a1dfc00f04a21c8c04142e3830e0b8c12b43a1801e0944041819d188200dc27c833d113d0e6684e8aef23750e1627c894e86ef014c05a81af129d0dce0a78ca886e3053c9ba813486df088420c888a804703c4438822f100e468c87a91c7044206fc20c930f1542008a1a6c87f1fa902b685380ad21310cde853866d213108d60a783c4834309a444940358db62a6c20b87f1047e38c411a850f006a000c458879307dd00d609a804721de00d40d04319882a0c62196d09b1f2625f48e0403783f6310427c8036865718142ed85de863b410c8ec91df11f643e218cc4171f29))) (q (ReplayFast.packedGroup 6 0xb62034c02300d2003c2d74069806a008c5688063253a0804085801103fe07f4077827506120d0c16c81810c55018e00385ae804700d417082ef05d6008c01b810507c60d6c0368127039a021c0319099236a46dc0dc88dd09e221249c38a2680c700d417782eb004604141f1835b024e0734034806d006e0b8400e810700c5049e337820c80d300d4175802305de04141f1806d079a00dc97b8051061e0eb41d78adb02d2037c2b886610cde48cc0c98069063a2c641fb4107837223743cd822280c7018c8424105820e053c08281cd2475041e08281cd006e008c17582ef05c200d40838127213246d48d78b3d236d049e08281cd035200da085c1cd0469041e97b800f0f760c441ba8249070a017a082c03705d60bbc17080350aae06b4082814f024e041c037c12b00dd041e083814f021608d2083cff5227242940e591de820b00d417782eb035a19bc2ab80370046003c10092f701be0bec3e28375063e092402f810709f204d401d840f020a049e84c91b5236e0f048ce4105826a0414093812b2146427453d9096824f04d41e2810b830e199c1e091d2820b46a4388904480db0c440364037803a426c00e91ad003a097c00e81b910d247049a391bc804700dc84c80370256008c037c1b9024e421201bc023006e01bc17582ef006a04140e68557035a061c0858257236e088455291b482172afc333889b09e2474a082c06f00460b84082912d044e0f144178be102ba13c4474410595de01ba031d13709e2018a011c037006a4bdc17d8023025606ea011c03525ee0bec01b8023002201bc17582ef0402041433081cd01be155c0d687c5030e182c18f81fb0da6085c3f18541009646bc8da8aa5236d041601b802300de0bac01a92f705f6014400888c50372085c11088dd03f6472c5bd82730c1615c41d68168806f01bc01b81051ed63dbc7b889691ec9041601b806f1f221ac40dc88dd1f3626e47bc406d8f82307201bcf69006a4bdc17d86b10046004403782e102160f147c88f9b1f2a3e5c01b8f9909e207540eb88c50882212448388f50c7a01b2011c06f020a07940a782eb05de00d41188235039a155c0d68187004646bc14091b68047061c0a78abf08c2008a0f2c6b1020a08d20e5c57f167106b63bf82d712f50416037803525ee0bec0828f91235e42648da84f11b99041601a806f020a155c0e681a9878a011c7f98b091fdd041601a92f705f601bc08281a9039a06b40ddcaf7213906b61e28135008e041c7f3834d1fd906a6082803506be4bdc17582ef040219bc3bf80df0f8a0c7c07d8107026a008a0ccd0a3212e429414b909c804728340114105820a125a085c6b1006a4bdc17d835f00de0bbc170866f0efe037c3d3810b09de0792085cf711eda1c5c7b9406f803a46b4037801d04be17cc897406f80de251401a92f705f600747c981990216117c2bd91ba80df0074037818fa35a426c8e091bd225e1174026818e80df007412f803525ee0bec7c9806f033347b48f590ad09f63732037c03525ee0bec00e806f0af6373422e879680df47fc03790b482ff47048dd836f238502c617982dd26a618c4058410b9e963ffc800845d0af502c64d581a50f4618343e740ad88e614a415b409989de174421381aa806b007404c91ad2372426427780ad05e6005c9a982dd0022003c17d83471fd23e446e6893b235e44b401a919d150246c433884690a46257462d9038806b3e447f4909909de1b4401a40ad803a02648d6909909de46e40588011015a042c8ce83e91bae328c81c843b2259042e05680b1013246d484c91b9003a46b4368801109de0f142e883010bae06ac02085150b0210542de912d235e03342cf835901ea0f8a058c0991fd200748d691b9213213bc05840ad81321b447c891b5003a46b484c897d162e467204cc0990216005c008817f1f960c2c19b859b015905fe04c810b002e0044277817f09563fda0bfc4ef002e0044336857d15da2be446c88c71c5e3fba085c0990ea60074687809905e63fac22f810b09ce096c0358787002e003c9a982dd1f260bec19c83a306fe15ec1ba91bb049628fc13083fb2379026604c801d02f31e6c22440c19f2e174c8d14099803a343c8e291c101323fac84d91c1018200440bc89ef037211544d986c1207505e6196919f1bae30341e240c184c246f49a3847b0181026600e8099213505ae2c0912c82ab013c067829d02a905961758c5482ab02d40d9888c81eb18bc175824f03f901be4be91e8806f05747cd401d80de0074066803706be4e742cb937908ae316407a4117819628fa07cc22d04da231c287857508a100de00080371b22467403781711fcd03d6029816a806f00dc03783eb022e18c407a92c8816302c48d840f5803a0334037803701ea045c17993530c6203e41f289aa827f011c54d93850ced03d60378037022e06ec0378037003a045c1798367153a4d4c066842d1cda0dd4000847107ca096c67485b309ce13fc390871f086213942c983d10d9e0c6407a411789ae0b4207cc2f305ba0d643188a9d26a6005c066800107d60f9470d825b06ea032c27f86cd147e196c96a842f0c0e12fc6ac86b881eb168423c82d309a103ce249828a8133117c4f74037806e01bc3688099001e0dc491d4099837221a41c681c7082a11dc7b693471f510196000865d06fa) (q (ReplayFast.packedGroup 6 0xcc038803700e600840038ac90f2a012c02681d100fa024c8d180d903ad024e010809302160294578909e8217003449391d7208e1a7c0858261003a060c09380c68127024c5788a991f2d024e0108f9f23ae087420b845d121a0fc203ed1d3234e2bc48f0407380421e540238ff7014a3f2a01bc071006600dc0394065a38a170c8de403780ca0034003802100fa46f422e8093124e1a7c01b8261009a303400e81d1019e060c085894f024f0554416409388ba47045ab8a6480fb01f431681e70d06140427f807f8a5e01fa03ec3eb16361e54025903f206e411c821854b012501960ca80070042080409387410c5a249c03381e700ca1ff4273821704aa103c1ea83e50b660b8403e412783722a6404fc8691f2e3e6c9a38f6880e700cc0388021078a011c7f58fef08ba054c4f78ff30c5a0aac0f34071806601c426989d7073101c60198071013e049c039919e824f0fac58d8127234240dc10f804b16d5049e04082252079027e46a890880e300cc04f807123762b2c7f5407180e2087c0b88fec813f3f9c0b8919e80e32dac040848a8067001c8a5812d0066001c0518127009e4524038800d109e027c3df813b0bae45543a08c610e4e143c17d8a95115242246ef9150827715c42bf86ff06be448204fc007014617cc890810b088a4352038c0072292001c7c1841703464542019c12d013e001c8a791490066001c0388f828067001c8a780a3009e0034427813b253a00cc10b8de1057a341c1c78cfd0ad904ee8a780a3111e17cc86a810b2241027e003914f22923f7c16a809e825b04b4003914a825b001c096914d000e0e348a4412d800e049c8a6800701460fac58d8f82824f001c199407f87a210a403f4113843a105c48683f309ce13842878da11bde0bec4598d8105b5042e18b83e1027627fc02780cf024e042c0968112824f0a741d3411386c20dd414a8e1e82171b1c3ed8360820b15f40b5409586ce014c04a40f787d62c6c0278367035e1c3c298852507a2034c4b64095812a06bc2c9838701eb0f4406b896c81df0bf407880f704fd03ae00880350c62182c60383e281bf18c417a824f03f103669218917135d03461d587b480bf182c02f82a081333d5456e407395ce46ea038c417166a01cc3d9405180a2033c24d8a5e80c70ae49c282b6806f32a40758113123a26b201ac24d269500ae1f593488047189c9a4401d809e28d2003c035003a008c0038d3105e601a40ce81cd005600dc03180d92131018e0118037006a001c540801d1a6201a4179819d0056073469880170772004427386ad020a000c13588cd22663fbc3c98672806f00740118007006a34c403482f3033a00ac09381cd006e426404c919c806f00dc2489096806f01c400b80110d5a24c450691d0805746b48de91bf225e3e4c026893100062f1c8cf4007804618bc01a8007005600dc0b2810a806f00d40118007005600dc00e879b01de07340dc88dd10d2018c8db9099236a35ec8ce40639a5a0302015c0350046001c0e6862f003a018c0ce816500560bbc3cd818f089244b41e280ff051e2c840684063804600d4003801d00c61e6c06f80ef839a21da06fc063006a008c00381cd003a05e484c91b51f2225f48ce406d80220a0a031c035003a426c8d691c1237a3e4c3cd80df268e2b443dd88b105c2058c878402b833a0bbc31781650f762c841f183a0800f18bc0cf80ef000e018c03680f50056020a093c2f30c5e16cc4c588b900c61be444b876a8217020c128800f0c5e041c24683bf26c6372406e8160820f18bc12581fb059a1232077c19f000e03d49b3810701de0dd2083c62f049626a436682b2805718bc0cd835b0056182c0be827680db18bc0cf866f0f7e00240038063265e03d49b3835b05ae0dd494f872704961b342b0865b25ca1aca011c06d039a00d40118d31002e004411a406d80da008a038c44f1ed101b601a80698c6219bc34b8016804700740118509006a4d9c034879b020e46b48db9099236246d48d7873109ee3e44085812715a20b6c89682fb00da03fc3cc851300e2061a093c2e105d607cc42a874f0cf2325a085c1b90ba221a446e88652339041e00e879b0892097c58291bc80db003c3138b1b031209040b98345178501a60118627006a1d5c00e843f0f3601a40e6806d235a42648d991b1236a46bc76189bd02ba17240d582b70c360a3c2a684b108ce3e4458d81b50b1101b600e879b00da112406fd1bd225e11740268bfc80db01b40078069004600743cd803525ee210c17d8449040246fc6068a2d0e7d01b600e879b01be01b2082d0851802427a06fc01d0f3600d497b82fb089246ec6e68f9280d3008c00e879b006a4d9c31287bf0efe01a406f835b05b60bec1848107020a1e2a083c375001e24ac12481f71a3a09ba082c79b00db11248dd912f1f260134235406985d606b2011c035004601a40078165020a07fc0fe81cd042e041c305835b00d901a6034803500462b4409381cd02ee23f408591b7236646c48da91af1f2208840b4410b839a05dc47e8227021632a40088bd9009a07f489b9131226a33dc89c41698d7e4e6a093c069006a00742ab812702d22bbc8db91b5235e3e4414b919c82d306647b4412784be467c0bf8f92820b003c0b281ff03fa0414083ca1b05b90416305827501df0d6c093406d9466) (ReplayFast.packedGroup 6 0x1e4016408b8046083c9338b1280f30434355821080d708ec0868153042630cc053830d0c15006e00c90370086006c0078193047628f4570904300b6405c80c8271203d016e11d8e8e80371fcc011801b003240dc021805b14c605fc821806b1eba25f4804406b8046083c0dc926710d2066c01185131af63d44282900a80b7008c00c90370086405c7a9901f042608f42d490188037006481b83150626405c7a9901f004605e200cc0430fa20c3400d8019021a13f43058c328033016c00d82dd0fa20c3417d8043021a067c3f986310c5e1d3c8218885034604bc09985090c1a18543ce806b1c2a0b9c07383d906f611b42fc808b026a0062035c12f0c2a067200dc05b0fa20c340218631208618bc44287f3021a0b8417781f503da0dd410882c5129e01e400d405b80861fcc086898d00d6410c02d82e105de058c03c88ff0037405c7a9901f09da006c80c4079a08601e48328f63202211cc0564163847a298c192935880f3410c03c905d13d23d7c80580ad82c633c203cc023208611cc2d5405b8046016c130804300d6410c3f981a3021a1f4418683130c1601e40568fbd079e406a056c023015a250c7e290711236151a03cd04320be14a403c40ad8046241202dc04303fe0044011804300d611cc43b80ac803304bc00c840b081e008c23981aa8033008c28490430a1e157c28c849508e61e2402d80191e8904be6359393025d01ae3f9810d05e638ec0d4806b0e06336465741a991da348420541a3a08e067e81d90050346067c82141a387d2010c1798d7125224adc0d181a9062a0f720d4c2f30c620b745669352834718c417992b70c9a08f49ac861126ce4b520cfc02309e206e418088690a1e102c2078b46833b1e3c62884a30c0a2934635419ba09a4044413906a8333008c4f84195804605da0bcc4170fcd05ae01185d0829b008c0eb41438b6622e46b48ad10f4503fe465809881c3008c5924099804606e203ac07501fe410a03ad03f00ea1fcc01180990c6a40cc0bc800705ba0b6c051834705f605ac3c480e103ae07540bb88c5122e4a4c90d821903b61d9490980790d0a0e7c25986911992050a03ad03f207201d407f9043013205340c99033000e0fac823845d0faa01e40e88ca31301064e1a48042829b064c0a69032832702640008043021a03fc11e862f031f12340c3836b06fa267a0c3ce95098e1d420a6c023000e1ce40514099830e40cc02180ff208602640a6802d0d1a008c1c681ab09f63d420a6d03d0046061c81980ff062a05dc914809903ae490c8218415104e063c0a69010831f061c8198313200502660118187206603fc82180750002413c824818f05f60c5482681d703e223dc287809909ca15c43ef904a831f03fc821804300020b6c01682e11eb2401c27d801b0fe641320c3c001030e40da07fc001206e008c03a81892066001c05180ff0f2906260218e3b0c620bcc1b282dd19d2069438340ff87d604d407f87530086028c0e890330226328c7ab4187800e028c040903c83034d4c17980b19ad238ec18a80b082ff0c4c9a9417d86b60d5411b417985c203840b5c075208d0596011885e81c340cc011804509ce138427185710fbe1e240ea92930ec60e540eb88f70dce154c3ec850f24b6038445d8001000e028c27a81e303c20994131821b130e40dc1e384010726100a04cc023068e0b7416f82e105f64dac3ae871680eb026403a4161804617ca04cc161008605940b581790c7e2d4c2878041009a4de4395809882f305ac0b080430c5e0574829416ba0720584021898d02ca11fc0118b551ead05960b2904082d303fc0a5416582ba0584021866f0caa40f20b0c023078a0554646903482bb008c1e14155800e008405141538476307a0a5c023078904ee07f93491039031e063916c82570bbc0ff4127a24618e47f0410b991a45ba01cc33d068207f2011c10b002a1b440e68039024e1f8c6c78a050536061c011813b00520c0c3258885236e43bc28e812b13a246bc36e8041037d04ae01c81cd024e1f8c5028187027600a41f583570046363c10b810b0cc2313c8da88af025504ee36881cd0cc200e409387e31b1e054c62383351c1a2a32011c1cd0072049c3f18a05030e363c33380231fde011c09d823d166a095a09dc66700463fbc02381cd0072049c3f18a05030e042c22d80288047199c0e68039024e1f8c50281870da2042c011802906062f1422d40238cce073401c81270fc628140c38d8f042e0a6c368810b0cc2054c11e802302962aec12b818d23a61efc12f8aa523a900e609d803882a70a649ac85a2829700443188e1905ee01b2093c1cd0122010c09386d08217042c09dc0070da200841ab412d873a0772093d2b50595042e01c81cd0da21ac40858029008606346c78331048e17dc319410b839a1b4464a8299059500e601c916e820b014c05c40d980524512063c007229200848d54093a2ee3e2c202917480ff0f2c1d583b10766034405b8c1d0e5a1d0c3f7407d8592031a038c3db0586031a01bc52b087a1322019c037006601c48ce8073804246e40dc89d711ba46bc03987411a2e06e446e8cb306022c5487740738e16001c8da85d70c762c4c082850f0b7a43bc1a9831704b2052a038c0370066467401091ad010246bc8d88a930c5a079c089850109fe3e4403f8682806f)))) (q (q (ReplayFast.packedGroup 6 0x18a400e805900a2150c3dc805d206600241a583b1005e0aa42f58086805f0fa43148a6b0d760292004c03b000e0fac016805d20660fa400e80510f72150c02c90df0c4e00344f9800914d6028404b8a2313320eac51d80fd137e00c40178a4f03fa07ec49b807b14ee0fb452d4009803a01741f4800d11c2002424f8d030ac900261f4805d11c20fac00e80510a8600b401d80070f7227cc02c90df001218a42ee85e9150e01cc1d18a3b01fa04dc4df405d87d200741f5802d0076001c02887b90a860164004862900fe0a741d983b1074a01c402e85dd00e62a1a02ec3e9003a0fac016803b000e01443dc854321be033c02c805d147601fc1d889f301fa26fc14e807114ae127203fc0cf00b2017404883e9003a0fac016803b000e01443dc854300ae005492a8a23018a1a2c05b405180b200740048085019e01fc05a81b300a101fe04280cf00b2017400e803b07d2002414e83b300fe01c4396825112ce0a9c6f040879496127a042c03b000e0fac016903307d2007486f805fa2e245b439b916e80b3189c01d800d0c1604ac1f1401d8c4e00ec00383eb005a0024006801501f6016402f80eb00da182c1f180dd003a09440ff836311320e0c3a785091cc202145108a43142a29fc0178391055a040c4dd405f8076001c1f5802d00b2017c085814a80e71e140b78cea80bf033c0db805d023a01cc2b1811480b3002402c80cf00be081c00ec03b0c4e003430583e3003a07fa02fc05900e202dc1f4805900e2259c06780910076001c1f5802d001a015c059805f00ba0ecc1d2811d0a4e0a9c25484bd098237844ac8251027a021c8b9841522d9021e528899114b229044f582bf0bb2032202fc62700760fac016805e80b300ec00383eb005a0fa48198087011a0aa415180a500b2287c06d80e70ed245f2046c08700760fac3138009001a027407a80eb00da182c1f180dd04a207fc1c180d10656135404640f587d218a418d87c70e5a1aec35a85e50f49037601d8627001a182c23a83e281a30274043803b000e0fac01686270012003406880eb0c160f8c0ff838301e90346314831b0f8e1cb41db86bb0362041a04ec0870076001c1f5802d2066189c3148009113204941f183cd07660ec4068831b0e5a14e4097816f020e33ac3598a6d13ea027404b874113360374967412f87d600240ba8599030a059a043c03b0c4e4d9c04383e2824b189c01d83eb005a226421940f582da03d2083c3e90012003429c849f0c1e130c25e85f0818b0fac1f485430f72266451d82b1018a0e5c146881a81670fa400483b10d2a02cc2f581450f3e127a07acceb013902de1f482a9019e259c004800d016a17ac24e8615097a12fc4ac8e1f040501c61f5802d001200340679255016e0ec415086f110e601c2073c4a12305036e517918c814b02948bf8485230502962448481231902761f58e610a1229e2045c023247501ce1f583e9001202dc08e85e30a79019601188c480a30fac1f48009019e244405a805d076a14fa01dc051007607441f58073229a00841f58065235901ce01d81d102c201ca044c0230f2901f6011875e80e700ec02881d122960fa48ce802100e6008c8dc86e9236d01ce0118072803b0e0c00e405d80120172028c03b03a20584028405d87560eb405a405187d600b48b7403b804601441f5802d0076042c1e2405987d645c201dc051014600ec02e802305b624d401182fb07d60fa431391ad233a02744eb817721de46bc18b91b70a262b1a01dc02300a20554051803b0c520fac1f482e100b211e402e807d235a46748dc848913ae075c8d991af11ee1aec35b86cd236218048da82ed075e0f5a03ec3e9009612048d583eb07d2467c2be8677234501760aa83eb07d240e481b903b208e2bc481f405980a205541f58059207240ec82380a520090166011805105c2017405183eb07d2189c03c91ad233a01640eb81c3235e05dc92d922903c20ffc9c78217081e46dc2de865d17020d4c3eb4079804624d202ec1650145014601d8009001a033c70f80b500a20f6c02e815700fa12b202ec05107b600ec00480cf016a06cc92a85eb08f2387c1f5802d07d2003416f82dd063e0ddc1ef82530112115425e849d07d60fa402e803321be42348b688d322e500ce011803280bb25348cf40518076002406780b50366003402882dd16660dd40c183810039014601d8009019e02d4006835302ae09e400e403b80760f6c1e9827900ba0fac01683db053e0a8402880cf166600240068089258e17140ab80f502620af419d8e96807701741f5802d001a00ec14f837506a6060c401801c8077002400682c301b60b0401d8089081e11540cc405d87560f5a016c627131a00a200dc02310ed00660218019206e006c01680790bfe022c073862f00b9039e02180790bfe0434073823d1c7618442468a6326b2090c16e40e7805a01e42ff808b0036006402e90368117006481b801b0a2a00b4021808b1c76008c0dc88bb0d1a1002045c5150046107203cc02d003603ec00c90370086043417982ef208601e4186831502820dd404580ad8c5e041c24682c713f5029e30a875106d501e602182f3208600b400d8019206e298c03c808b811601767ae905d00ba419203cca6305e62654092821480bb008c02e402d803603ec021810d001e08ec03582ef129e) (q (ReplayFast.packedGroup 6 0x472c7cd808900ba0984133808322a900c60098787082a11a4271808900ba099c4c780c30ede000c338401381120264465801309c615c405991b48027105420b840f08d2059c02b800109c613842b885db016646bc31680a50e021c242b082e10a8a02540458f9100622d2c00940958c5a1c24170868b006249c46f9825b0511004e00980070692000c8bb408b9ef244c489a813703a102264838070810305bc377407d800208148d540798eb62a3c091407780023e3c84b91a7043a038a039c0011b3d018617c815e806f000484780e71ecd00d6273809c8017038400540138512004c0514027800246748d88fe9023a3e4200fc14f0295000e00186a907ce007c003863102fe4d4c54e82f322de0c3c16e8141006e009c4d587cf0b820dfc3b683d106ea00d418181a4806b4d4c00380010ea61dcc2728e330a1e0da4079807500e645b2013c003003e2a74354817f000e45bc17982dd0c6205043a99353061e0f9c00083eb117e009c1b0806109ce00d201bc75b0a621c3a01ace33024e1b12013c0170ea64d4c31880cd0196037c1ba8d1d059a196c21784bf0c0e31f435c401f8006221400f8001233a45248b680cf01a23e3c7f3800902a9007e0018885004e007c0848031006a40e404781d1001204d404540358006004c0178372803f007c0138003002601f2013c003110a45bc8a280e7020603447c58075005e3f8200fc10300e9004e1f592ed01ee025400940038136030405486db0002000c8a2914921aa00cc8ab8037131e01dc8a740038136009c0548001000645b40768089019e03e2001c07921be42340858fe1003e45cc01a81c51f16000c0178c8c803f042c7f0917508ba2734646802f1f16105c608812101ea22a48bd8809085a050c34f8bdd003e0bb41308217017e051a03cc10b0102044c000803306ce0fac064807901d6085c03a840f023e18b432e865b0e921d2c36686cb02be0f441fe82ec81f3012c81b802f1f1d03b6000810b1fcd026e04d80c1800e02a401380c121be42349a98753153a0bec0808fe11f16117c07c40c18c6206340c040a9800246740548631027a26340738f90815343bc000919d013645bc0b880330c5a01dc8db409b80860a6c4518d8f188e009c1f592ed00a61fcc186859506620b241678013020a02d4249809b02b230e2013c3eb0152001c06080ed22de44b45148d8f0276085c11e909921de3e4401391ae81db058405480c107d644cc9a4814f139903060608881029503060548631000e45bc0c68188815302a40b481d0815303b41f588bf02e6139c05481d102ee00bc084804d0002000c35388b101810426000916f233a04248a5417781da0fac45f817309ce02a40e8814f02ee426440b914a82ef1a9c0bac08b22e905ce316800103ce2b920b7c00112a2026a074c75b0379034e1e9837906fe16cc0af40a987d603b445f862d0002311c3f98d8f14220a6c1868ae5048e0bb45538501034a2764381865101a6004c35180a90176026c43e86ee815302a407486b90c0e31e2069c04f168a02f4069849b143903be7f48267236103b60e8800101de013c0c5816f1b1e09ec238821701da05d43fa90a91ff247940b9846916e905d68a58041045e000c92d81c51426077a076c6a70002468c8e380ed1fdd05be077804f008205bc0b88003038a042c7f6416f83a200040ba40ef83a200040b780ef02eb4674232800113a6031a077c16f03a203bc0b8d16f229602048d740ef82de013407784650d4e07148cd416f988e363c14d86a3061a1b745a2802513a103be0008231006648a4077915721aa1d648a740ef96d6087c87980ef239901f603e81d082db00bc03a415582aa07420b3c6210131058e18487470751055e3d09385032d0556017808f00e9021e0a6925b04ce11a406d81e30dc6021a0a9c04716a504a630386150651029e094862f047a12346e480a726c504a63178129191637241b54145805e40ca0a0c4ff0e0e15842704129847204a2056c23d015904fe31781628197093c065413182624aa209ec00722dd006603a8018805b0fac0164139805e064a09bc2510c5e196c36683be82670744026919c826304e42b1840a81c7038c0a6412f9182053201bc099006e03c208bc00700420a22030c37900c1037e06f8359022e005a095c51500fd04a6645865880bf387402f40238046275a092c023106100de011803680c7008c031411d8046068208ac023027d03e601180f88217008c0b84107804627ba03bc02300ed040e0118224815f008c05740fd8046132a07dc023047d03d6011856e81d7008c0e340e780460e3206ec0230355036e0118a9a81a3008c56740cf80462a62064c0231211031601185aa816f008c42d40b3804638ba052c02312c5028601187e6813b008c15b409780461ef2047c0231555023601184c8810f008c1fd408580460d3a03fc023060101ee0118f2280e7008c1cd40718046075202fc02308950176011868880b3008c3b2405180462d5201dc00122d900e601181d2806b023c0e240098012328a018c023044d00be0048b1a803b0034004800a802b05b40e081668013003400a862707d20fac016803b03b2001c00483cb0642093401c8c57006a315415e85091cc20cfc35e9033144226ec5018a7f055e156c115887b263a017c09440098076001c1f5802d07d2) (ReplayFast.packedGroup 6 0xad48cf40238626298a006c0010019007e003801f05aa052a00fc0210d4a008a006c3490051002600f8007000600348448021019e429c0388f690afa231c05980091f95008e0928ff6803f000c006908d0026428c473801f214e15f425c909e803f000400990a30052043495a81c915a24d9c1ba90a505c202b4062909c80270004014935305e634c4058400d80de4262001d09b0003004c001800d0002076404781d08027052c00680010006012c00980090079004e0098134801b004c03a4001803e004c00040038026028c00f8013000e0006819800122da45d4006908d22de000c8bc84a7248a4d1a009c0270056009401180131fd23fcc22e81071f9500ae001800c804f00040118fe7004a11a40398063233900960118fef003e46c40238174804700bc00680030056008c015802f003e00ec012802701ce3e32013c01f228a0034001801f157a45e2012c01f006d008e0128023007a452a012c00100ee4522011c00d00060264073809e803f00343e8801f0f86003400f83030fa20c1417d88850fe60fac0218d8f0536014c9768217004601e41a882dd05c2009c05c86bb017e00940188001025e4522018c031025e073c7c24031806204bc7c391692116097486d403188ba220c0978f82804f007c00687f3110a1f4418280431b1e0a6c1f592ed00461d6c09181590ae20c3403c82dd07be0b8410b8479092602ac61c812f004e0b548a54027810a452a011c053139202d42498025059e3abc21a93d0803f1f44186800d110a1fcc07480230086363c14d8027010202ec167801f009e2edc96786b910460b943e64027801a0fac94e80230086363c10b800303a222143f986332536091c4ed86df08f20b840138031009a01447c84031801a000c20886330c6a04b2013c00102660e742044023801a22143f9802305ba009c03a8d8f000605f42094027801a024401380690311009e01188850fe6009c36f8412804f385400640238fa20c34006830505de38541ba401f8c1e181c2ce8122801b003416f82db09ba0034013801f25ee045c8b780230526448a011c027003e045c8bb401f8046003416d8027003e0bcc14480590046015a00fc023007e46e48d8801f2369008e0118001001a27fc1f28027000e0a24018804500ea0a8c15482850912330c0138489001a0b6c170810302ca03f433e91b0808b00c4003802f004e0a2400682db05c20594077815702a63fba018c007004e0a248d980d1020600c200fc00d05b60b8416f8347008a4e143ef400d803e003402b800d004e01741448059807a00fe01380e71f2e055c7cc403d819e3e42018c16d1fe1003600f800d004745bc013917500b20c8c0a2400d8046009c02e8289004219c4033802705f6019410b80991176008c030803d061206440188151001900f600f805d00be008c01e8129063e0f6c19c8aa2807b008c183818700da003632f803d007e003407280d501ae1b52030c40f06fa0524200405f87920f2c187831100c10176011862f000e007c8b7805d00f600442d782ef08360c3c18884110ae2001c013805f08fe45da02fc00701fe017a03dc01f000e0164013406d8222043a02ec007004e1d4c02cd17500263f8202bc093004d00c617f87450dd9007e01187f3060a00c40218a1100ae1b7c00f867100cd007e01188850fe6015c16e8079061a0c14018804314220dd46b48001030e007c12387350252013c5e7849c803f008c0218a110fe6221402c80230272007a02bc30d060a008c3f98031008628441ba80270512221417082f1030e104409486d5025e085c02b865f08560ca42ed86ec80b304a402bc02300021b5402b865e809f02ec05e804f1d5d00c601180010c5e0d2411e8e3b031d009e01387f30fa20bec0188001233a0c0c0b0912a806300040138023110a0c341828031069238ec0c3836b0252015e1be842e806300048d491ab234a468c01380232292010c1dd8a110c46258428784e50ae201f44c983470f122a9c8d340278002468c8d280c722da1d5c0039149004e46a41c5925b019e3e3c01882fb0c461c34287903709ca00bc2b887f50e7a01f2018c027000245b40039149018e1d5c8d491a500f64a4c8d1838b24b61ea416f82db068e0b8403e80590ae2138c27381e30d020272013c00122da001c063875700460fac0c8816321da009c3168c4f0e82046c0f390970752143c297855d0a020bec18883d100622e043fe89d504a6034c55340318002001c8a4840f08523e3c10e8754804f00048b680072292031c3ab91a52346469c1978789029a0654067890b24b6486c7c7823305f6082c81b802f1fce2c1c84b4023804e00048d0805d006245b40038023014500c602e802700024684021805700623f9a02bc0010fe646a48d291a300ae1d4c8d591a7212e0e2c3c4873109f6283a02ec027000246848d183eb00623f9c0178f8f269202bc8a440318002009c8d181152339009e018802702ba47248d783eb08ba11fc191899d023e40f202bc10d0ea61fcc00892b503de4d9c305823700da07dc31288870fa100d620a809910d22d1a018c013004f05748e34013806215c40098469004e00d40038115010e452a01ac0b722dd009e009846900ae023408a8087235e009c1a4914a806311a401a84e28027004c27380da802711a40cc8469082e105400987870062))) (q (ReplayFast.packedGroup 4 0x34749d4829b0132006400a804901e1004e0038003211a3f8427780db22e9003e0018009001e001c8a7908909de00e400d84150049003e000800300120364008800f213a3fb427780db238d003e000800901b2003c00880030132004c01c831917120092009c09910d23da47e581a718a50036016800a80070004004914d000e45c400680250006004c3a991bd225e3fac8d68639178d000e000802121e200248a6800d000e45c401280030fe604348e0879b0a12009c8dd8e93047a04fc5318f9302620bbc4f381210c222c7c59f838902b5009e0008009229a001c8b887f3238647043cd80c501f60b840358f9280430004004914d000e45c43f991c30046016c189817f23763e4c10991c10f36085c489400d800200248a6800722e200348dd802121e205fc84d803523810086000800d23761054004914d000e45c43f980f5238500360008009229a001c8b887f3238608f400680231f2643c484d8417270628da004c009000200847f58125235900860008009013246b40108f93005e0152010c00103b200a40678026801300ac2778009004243bc095802500724cfc03f402189de006c00084ef03b200a40138021001200940b58097236e46bc019817a80132bbc004402b80124262013d175000245bc8b884592119009600091a3233a) (q (ReplayFast.packedGroup 2 0x202c8ef88a7080243e42878118801313b406e40018002002c01280030012003406c80a3080e00bc8a5801f0066455a006c00d000e052c020801d02010036002800c80170fa40058005800a003e004836d00050016007862f00220014009823d14c64d6408687f300460c3471d848d058e1a3c1778611014e) (ReplayFast.packedGroup 1 0x1e001400b800f000e00040058025000a000c00680090632105c30e8f8a801b002c01280011f36105c007800722f2000c04c80a11176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40852 : (runProg 6 (evenMask 217) (s40852,get4 s40852 0) p40852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h73 h74 h85 h89 h98 h101 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s40852 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3337,(R Z7017 u118 118),(R u1 Z13 1)⟩,⟨Z936,Z4285,(R Z7823 u118 118),Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5263,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6136,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z292,Z3528,(R Z7181 u74 74),Z292⟩,⟨(R Z1147 u118 118),Z4665,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1990,Z5464,Z1990,Z1990⟩,⟨Z2754,Z6348,Z2754,Z2754⟩⟩,⟨⟨Z522,Z3767,(R Z7371 u101 101),Z522⟩,⟨(R Z1382 u25 25),Z4910,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2168,Z5712,Z2168,Z2168⟩,⟨(R Z2993 u121 121),(R Z6608 u101 101),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z697,Z3946,Z7598,Z697⟩,⟨(R u96 Z1556 96),Z5105,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,Z5862,Z2314,Z2314⟩,⟨(R Z3154 u121 121),(R Z6788 u118 118),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3395,(R (R Z7070 u21 21) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨Z999,Z4396,Z999,Z999⟩,⟨Z1851,Z5293,Z1851,Z1851⟩,⟨(R u49 Z2501 49),(R Z6176 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z320,Z3618,(R (R (R Z7234 u21 21) u74 74) u85 85),Z320⟩,⟨(R Z1196 u85 85),Z4732,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2026 u101 101),Z5504,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2816,(R (R Z6401 u21 21) u85 85),Z2816,Z2816⟩⟩,⟨⟨Z567,Z3821,(R (R Z7399 u21 21) u85 85),Z567⟩,⟨Z1413,Z4992,Z1413,Z1413⟩,⟨Z2217,Z5749,Z2217,Z2217⟩,⟨Z3035,Z6660,Z3035,Z3035⟩⟩,⟨⟨Z741,Z4041,(R (R Z7654 u21 21) u85 85),Z741⟩,⟨(R u32 Z1582 32),Z5143,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2347 u101 101),Z5951,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3207,(R Z6857 u101 101),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z194,Z3437,(R (R Z7114 u21 21) u85 85),Z194⟩,⟨Z1022,Z4516,Z1022,Z1022⟩,⟨Z1880,Z5373,Z1880,Z1880⟩,⟨(R (R Z2650 u50 50) u51 51),Z6236,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z354,Z3660,(R (R Z7283 u74 74) u118 118),Z354⟩,⟨(R u96 Z1229 96),Z4799,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),Z5562,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2844,(R (R (R Z6462 u21 21) u85 85) u101 101),Z2844,Z2844⟩⟩,⟨⟨Z621,Z3852,(R Z7465 u101 101),Z621⟩,⟨(R u96 Z1456 96),Z5040,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2238,Z5786,Z2238,Z2238⟩,⟨Z3080,Z6710,Z3080,Z3080⟩⟩,⟨⟨Z775,Z4101,(R (R Z7670 u21 21) u85 85),Z775⟩,⟨(R u32 Z1632 32),Z5173,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),(R Z6010 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3250,(R Z6893 u101 101),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z267,Z3489,Z7154,Z267⟩,⟨Z1095,Z4609,Z1095,Z1095⟩,⟨Z1932,Z5416,Z1932,Z1932⟩,⟨Z2681,Z6288,Z2681,Z2681⟩⟩,⟨⟨Z400,Z3708,Z7323,Z400⟩,⟨Z1307,Z4862,Z1307,Z1307⟩,⟨(R (R Z2133 u73 73) u121 121),Z5648,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2962,(R (R Z6488 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z659,Z3870,(R Z7542 u101 101),Z659⟩,⟨(R Z1516 u85 85),Z5068,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2274 112),Z5813,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3121,(R Z6743 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4189,(R (R Z7686 u21 21) u85 85),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1655 96),Z5224,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z6092,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6959 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3352,(R Z7046 u74 74),(R u65 Z30 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4301,(R Z7844 u118 118),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5267,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),Z6148,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z296,Z3540,(R (R (R Z7203 u21 21) u74 74) u85 85),Z296⟩,⟨(R Z1170 u21 21),Z4681,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1996,Z5477,Z1996,Z1996⟩,⟨(R Z2759 u50 50),(R (R Z6355 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3774,(R Z7375 u101 101),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1390 89),Z4926,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z2186 u74 74) u98 98),Z5724,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z2997 u121 121),(R Z6616 u101 101),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z718 u74 74),Z3985,(R Z7606 u101 101),(R Z718 u74 74)⟩,⟨(R u96 Z1560 96),Z5116,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,Z5868,Z2319,Z2319⟩,⟨Z3163,Z6804,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z181,Z3413,(R Z7077 u118 118),Z181⟩,⟨Z1009,Z4417,Z1009,Z1009⟩,⟨Z1863,Z5305,Z1863,Z1863⟩,⟨(R u113 Z2516 113),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z330,Z3633,(R (R Z7257 u74 74) u101 101),Z330⟩,⟨(R Z1200 u85 85),Z4754,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2030,Z5511,Z2030,Z2030⟩,⟨Z2823,(R Z6418 u101 101),Z2823,Z2823⟩⟩,⟨⟨Z590,Z3827,Z7422,Z590⟩,⟨(R u32 Z1425 32),Z5012,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2224,Z5759,Z2224,Z2224⟩,⟨(R (R Z3049 u115 115) u121 121),Z6672,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z747,Z4057,(R (R Z7658 u21 21) u85 85),Z747⟩,⟨(R u96 Z1602 96),Z5147,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),Z5966,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3222,(R Z6869 u118 118),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3445,Z7139,(R u1 Z205 1)⟩,⟨Z1027,Z4541,Z1027,Z1027⟩,⟨Z1891,Z5381,Z1891,Z1891⟩,⟨Z2667,(R (R Z6248 u21 21) u85 85),Z2667,Z2667⟩⟩,⟨⟨Z377,Z3666,(R Z7287 u74 74),Z377⟩,⟨(R u96 Z1238 96),Z4809,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),Z5583,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2866,(R (R Z6466 u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨Z628,Z3856,(R (R Z7503 u21 21) u85 85),Z628⟩,⟨Z1476,Z5056,Z1476,Z1476⟩,⟨Z2242,Z5794,Z2242,Z2242⟩,⟨Z3092,(R (R Z6719 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4117,(R (R Z7674 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z5184,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),Z6026,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3258,(R Z6904 u74 74),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3496,Z7160,(R Z272 u2 2)⟩,⟨Z1115,Z4625,Z1115,Z1115⟩,⟨(R u34 Z1943 34),Z5427,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u49 Z2692 49),(R (R Z6302 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z405,Z3733,Z7330,Z405⟩,⟨Z1333,Z4868,Z1333,Z1333⟩,⟨(R u34 Z2138 34),Z5671,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6574,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z666 u73 73),Z3875,(R Z7559 u118 118),(R Z666 u73 73)⟩,⟨(R u32 Z1522 32),Z5072,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z5828,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3131 u57 57),(R (R (R Z6752 u21 21) u74 74) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z922,Z4212,Z7776,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5231,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2435 112),(R Z6104 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3319,(R (R (R Z6974 u21 21) u85 85) u101 101),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3375,(R Z7051 u74 74),(R u65 Z67 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4333,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z1819 34),Z5280,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2479 112),Z6156,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z300,Z3572,(R (R Z7219 u74 74) u101 101),Z300⟩,⟨Z1180,Z4709,Z1180,Z1180⟩,⟨Z2010,Z5484,Z2010,Z2010⟩,⟨Z2796,Z6378,Z2796,Z2796⟩⟩,⟨⟨Z548,Z3797,Z7386,Z548⟩,⟨(R u89 Z1399 89),Z4942,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2198,Z5734,Z2198,Z2198⟩,⟨Z3009,(R Z6626 u101 101),Z3009,Z3009⟩⟩,⟨⟨(R Z723 u74 74),Z4012,(R Z7610 u101 101),(R Z723 u74 74)⟩,⟨(R u32 Z1574 32),Z5128,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,Z5872,Z2333,Z2333⟩,⟨Z3175,(R (R (R Z6821 u21 21) u85 85) u101 101),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z185,Z3422,(R Z7087 u101 101),Z185⟩,⟨Z1013,Z4457,Z1013,Z1013⟩,⟨(R Z1867 u98 98),Z5312,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2557 113),(R Z6208 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z342,Z3641,(R (R (R Z7267 u74 74) u101 101) u118 118),Z342⟩,⟨(R u32 Z1209 32),Z4761,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),Z5540,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2833,Z6436,Z2833,Z2833⟩⟩,⟨⟨Z611,Z3831,(R (R Z7428 u21 21) u85 85),Z611⟩,⟨(R u32 Z1432 32),Z5019,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,Z5767,Z2228,Z2228⟩,⟨Z3054,(R Z6684 u118 118),Z3054,Z3054⟩⟩,⟨⟨Z762,Z4073,(R (R (R (R Z7662 u21 21) u85 85) u101 101) u118 118),Z762⟩,⟨(R u96 Z1606 96),Z5159,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),(R (R Z5982 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3228,(R Z6874 u118 118),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3454,(R Z7145 u101 101),(R u65 Z225 65)⟩,⟨Z1031,Z4576,Z1031,Z1031⟩,⟨(R Z1896 u33 33),Z5393,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2672,Z6270,Z2672,Z2672⟩⟩,⟨⟨Z382,Z3679,(R (R Z7295 u21 21) u85 85),Z382⟩,⟨(R u96 Z1245 96),Z4821,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2079,Z5608,Z2079,Z2079⟩,⟨(R Z2887 u118 118),(R (R (R Z6473 u21 21) u85 85) u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z640 u9 9),Z3861,(R (R (R Z7507 u21 21) u85 85) u118 118),(R Z640 u9 9)⟩,⟨(R Z1489 u25 25),Z5060,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2249 48),Z5800,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3101,(R Z6731 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4148,(R (R (R Z7678 u21 21) u85 85) u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),Z5189,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3262,(R Z6914 u74 74),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z282,Z3505,(R Z7165 u118 118),Z282⟩,⟨Z1121,Z4637,Z1121,Z1121⟩,⟨(R (R (R Z1973 u98 98) u101 101) u118 118),Z5436,(R (R (R Z1973 u98 98) u101 101) u118 118),(R (R (R Z1973 u98 98) u101 101) u118 118)⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),(R Z6320 u101 101),(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩⟩,⟨⟨Z478,Z3758,(R (R Z7336 u21 21) u85 85),Z478⟩,⟨(R u89 Z1340 89),Z4875,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2146,Z5686,Z2146,Z2146⟩,⟨Z2985,(R Z6584 u118 118),Z2985,Z2985⟩⟩,⟨⟨Z671,Z3880,(R (R Z7571 u21 21) u85 85),Z671⟩,⟨(R u32 Z1532 32),Z5091,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨Z3140,(R Z6761 u74 74),Z3140,Z3140⟩⟩,⟨⟨Z926,Z4229,(R Z7805 u101 101),Z926⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5247,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2457 48),Z6114,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3323,(R (R Z6978 u21 21) u85 85),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3388,Z7062,Z159⟩,⟨Z990,Z4357,Z990,Z990⟩,⟨Z1828,Z5287,Z1828,Z1828⟩,⟨(R u112 Z2483 112),Z6164,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z310,Z3614,(R (R (R (R Z7230 u21 21) u74 74) u85 85) u101 101),Z310⟩,⟨Z1192,Z4720,Z1192,Z1192⟩,⟨Z2022,Z5492,Z2022,Z2022⟩,⟨(R Z2809 u51 51),Z6394,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3813,Z7392,(R (R Z562 u67 67) u73 73)⟩,⟨Z1403,Z4971,Z1403,Z1403⟩,⟨Z2207,Z5744,Z2207,Z2207⟩,⟨(R (R Z3023 u51 51) u57 57),Z6640,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z737,Z4028,Z7617,Z737⟩,⟨(R u32 Z1578 32),Z5139,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2342 u101 101),(R Z5922 u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3182,(R (R Z6825 u21 21) u85 85),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3430,(R (R (R Z7110 u21 21) u85 85) u101 101),(R Z189 u67 67)⟩,⟨Z1017,Z4489,Z1017,Z1017⟩,⟨Z1873,Z5342,Z1873,Z1873⟩,⟨Z2646,(R Z6218 u74 74),Z2646,Z2646⟩⟩,⟨⟨(R Z349 u67 67),Z3647,(R Z7279 u74 74),(R Z349 u67 67)⟩,⟨(R u32 Z1216 32),Z4774,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),Z5551,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2838 u115 115),(R (R Z6457 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z616,Z3847,(R (R Z7432 u21 21) u85 85),Z616⟩,⟨(R u96 Z1446 96),Z5027,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2234,Z5779,Z2234,Z2234⟩,⟨Z3067,Z6700,Z3067,Z3067⟩⟩,⟨⟨Z771,Z4093,(R (R (R Z7666 u21 21) u85 85) u101 101),Z771⟩,⟨(R u32 Z1627 32),Z5164,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2376 112),(R Z5998 u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3234,Z6879,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z257,Z3464,(R Z7150 u101 101),Z257⟩,⟨Z1038,Z4588,Z1038,Z1038⟩,⟨Z1927,Z5408,Z1927,Z1927⟩,⟨(R Z2676 u115 115),Z6278,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z389,Z3701,(R Z7312 u101 101),Z389⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z4854,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5623,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2892 u118 118),(R (R Z6480 u21 21) u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z648,Z3866,(R (R Z7511 u21 21) u85 85),Z648⟩,⟨(R u89 Z1504 89),Z5064,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2260 48),Z5809,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3107,Z6739,Z3107,Z3107⟩⟩,⟨⟨Z883,Z4165,(R (R Z7682 u21 21) u85 85),Z883⟩,⟨(R u96 Z1651 96),Z5203,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z6074,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6929,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z288,Z3512,(R Z7175 u74 74),Z288⟩,⟨(R (R Z1143 u85 85) u118 118),Z4656,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1977,Z5450,Z1977,Z1977⟩,⟨Z2744,(R Z6332 u118 118),Z2744,Z2744⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3762,(R (R Z7340 u21 21) u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1359 u74 74),Z4899,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2155,Z5703,Z2155,Z2155⟩,⟨Z2989,Z6598,Z2989,Z2989⟩⟩,⟨⟨Z679,Z3884,(R (R Z7575 u21 21) u85 85),Z679⟩,⟨(R u96 Z1546 96),Z5098,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,Z5852,Z2310,Z2310⟩,⟨Z3147,(R (R Z6781 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R Z931 u81 81),Z4241,(R (R Z7811 u101 101) u118 118),(R Z931 u81 81)⟩,⟨Z1770,Z5259,Z1770,Z1770⟩,⟨(R u48 Z2463 48),(R (R Z6121 u21 21) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3328,(R Z7001 u101 101),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3339,(R Z7037 u74 74),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z941,Z4288,(R Z7824 u118 118),Z941⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5264,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R Z6138 u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z293,Z3531,(R Z7186 u74 74),Z293⟩,⟨Z1148,Z4668,Z1148,Z1148⟩,⟨Z1991,Z5473,Z1991,Z1991⟩,⟨(R Z2755 u50 50),Z6350,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z531,Z3769,(R (R Z7372 u101 101) u118 118),Z531⟩,⟨(R Z1383 u25 25),Z4911,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2183 u98 98),Z5720,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2994 u121 121),(R (R Z6610 u101 101) u118 118),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z705,Z3973,Z7601,Z705⟩,⟨(R u96 Z1557 96),Z5106,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,Z5863,Z2315,Z2315⟩,⟨(R Z3156 u121 121),(R (R Z6794 u21 21) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3397,Z7073,(R (R Z165 u2 2) u3 3)⟩,⟨Z1002,Z4400,Z1002,Z1002⟩,⟨Z1852,Z5298,Z1852,Z1852⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6184 u74 74),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z322 u3 3),Z3619,(R (R (R Z7235 u21 21) u74 74) u85 85),(R Z322 u3 3)⟩,⟨(R Z1197 u85 85),Z4741,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2027 u101 101),Z5505,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2817,(R (R Z6402 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨Z568,Z3823,(R (R Z7411 u21 21) u85 85),Z568⟩,⟨(R u32 Z1418 32),Z5001,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2218,Z5752,Z2218,Z2218⟩,⟨Z3044,Z6664,Z3044,Z3044⟩⟩,⟨⟨Z742,Z4045,(R (R (R Z7655 u21 21) u85 85) u118 118),Z742⟩,⟨(R u96 Z1599 96),Z5144,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),Z5958,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3208 u118 118),(R (R Z6858 u101 101) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3439,(R (R Z7115 u21 21) u85 85),(R u1 Z195 1)⟩,⟨Z1023,Z4528,Z1023,Z1023⟩,⟨Z1881,Z5374,Z1881,Z1881⟩,⟨(R (R Z2651 u50 50) u51 51),Z6238,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z372,Z3661,(R (R Z7284 u74 74) u118 118),Z372⟩,⟨(R u96 Z1232 96),Z4803,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),Z5564,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2862,(R (R (R Z6463 u21 21) u85 85) u101 101),Z2862,Z2862⟩⟩,⟨⟨Z622,Z3853,(R Z7474 u118 118),Z622⟩,⟨(R u96 Z1457 96),Z5050,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2239,Z5787,Z2239,Z2239⟩,⟨Z3081,Z6712,Z3081,Z3081⟩⟩,⟨⟨Z777,Z4105,(R (R Z7671 u21 21) u85 85),Z777⟩,⟨(R u32 Z1633 32),Z5175,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),(R Z6012 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3251,Z6894,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3491,Z7155,(R Z268 u2 2)⟩,⟨Z1108,Z4613,Z1108,Z1108⟩,⟨Z1934,Z5417,Z1934,Z1934⟩,⟨(R u49 Z2682 49),Z6290,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z401,Z3716,(R Z7324 u101 101),Z401⟩,⟨Z1327,Z4863,Z1327,Z1327⟩,⟨(R (R Z2134 u73 73) u121 121),Z5649,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2965,(R (R Z6490 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z660,Z3871,(R Z7544 u101 101),Z660⟩,⟨Z1519,Z5069,Z1519,Z1519⟩,⟨(R u112 Z2275 112),Z5814,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3126 u57 57),Z6746,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4197,(R (R Z7687 u21 21) u85 85),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1656 96),Z5225,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),Z6098,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6963 u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3357,(R Z7047 u74 74),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R Z962 u3 3) u51 51),Z4305,(R Z7845 u118 118),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5269,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2476 112),(R Z6150 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z297,Z3542,(R (R Z7210 u74 74) u118 118),Z297⟩,⟨(R Z1172 u21 21),Z4685,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1998,Z5478,Z1998,Z1998⟩,⟨Z2787,(R (R Z6356 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3793,(R Z7376 u101 101),(R (R Z538 u3 3) u9 9)⟩,⟨Z1394,Z4927,Z1394,Z1394⟩,⟨(R (R Z2187 u74 74) u98 98),Z5727,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z2999,(R Z6620 u101 101),Z2999,Z2999⟩⟩,⟨⟨(R Z719 u74 74),Z3989,(R (R Z7607 u101 101) u118 118),(R Z719 u74 74)⟩,⟨(R u96 Z1561 96),Z5118,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,Z5869,Z2327,Z2327⟩,⟨Z3165,(R (R Z6806 u21 21) u85 85),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z182,Z3417,Z7078,Z182⟩,⟨Z1010,Z4429,Z1010,Z1010⟩,⟨Z1864,Z5306,Z1864,Z1864⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R Z6198 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩⟩,⟨⟨Z335,Z3635,(R Z7262 u74 74),Z335⟩,⟨Z1201,Z4757,Z1201,Z1201⟩,⟨(R u48 Z2035 48),Z5524,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2827,Z6422,Z2827,Z2827⟩⟩,⟨⟨Z591,Z3828,(R (R Z7425 u21 21) u85 85),Z591⟩,⟨(R u32 Z1426 32),Z5014,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2225,Z5760,Z2225,Z2225⟩,⟨(R Z3050 u115 115),(R Z6674 u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z748,Z4061,(R (R Z7659 u21 21) u85 85),Z748⟩,⟨(R u96 Z1603 96),Z5148,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),Z5970,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3223,Z6870,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3446,(R Z7140 u118 118),(R u1 Z207 1)⟩,⟨Z1028,Z4561,Z1028,Z1028⟩,⟨(R Z1892 u33 33),Z5386,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2669,Z6258,Z2669,Z2669⟩⟩,⟨⟨Z378,Z3668,(R Z7288 u74 74),Z378⟩,⟨(R u96 Z1241 96),Z4816,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),Z5586,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2872,(R (R Z6468 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨Z633,Z3858,(R (R (R Z7504 u21 21) u85 85) u101 101),Z633⟩,⟨Z1482,Z5057,Z1482,Z1482⟩,⟨(R u48 Z2243 48),Z5797,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3093,Z6724,Z3093,Z3093⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4121,(R (R Z7675 u21 21) u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z5185,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),Z6028,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3259,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z276,Z3498,Z7161,Z276⟩,⟨(R Z1116 u21 21),Z4628,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1948,Z5429,Z1948,Z1948⟩,⟨(R u49 Z2693 49),(R (R Z6304 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z471,Z3735,Z7331,Z471⟩,⟨(R u89 Z1335 89),Z4869,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u34 Z2141 34),Z5676,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6578,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z667 u73 73),Z3877,Z7563,(R Z667 u73 73)⟩,⟨(R u32 Z1523 32),Z5077,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z5832,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3133,(R (R Z6756 u74 74) u101 101),Z3133,Z3133⟩⟩,⟨⟨Z923,Z4216,(R Z7797 u101 101),Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5236,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2436 112),Z6106,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3320,(R (R Z6975 u21 21) u85 85),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3380,(R (R Z7056 u21 21) u85 85),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4341,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z1820 34),Z5281,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2480 112),Z6158,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z302,Z3589,(R Z7220 u74 74),Z302⟩,⟨Z1181,Z4713,Z1181,Z1181⟩,⟨Z2013,Z5486,Z2013,Z2013⟩,⟨Z2797,Z6380,Z2797,Z2797⟩⟩,⟨⟨Z557,Z3799,Z7387,Z557⟩,⟨(R u89 Z1400 89),Z4956,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2203,Z5738,Z2203,Z2203⟩,⟨Z3018,(R Z6628 u101 101),Z3018,Z3018⟩⟩,⟨⟨Z724,Z4013,(R Z7611 u101 101),Z724⟩,⟨(R u32 Z1575 32),Z5133,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,Z5883,Z2334,Z2334⟩,⟨Z3176,(R (R Z6822 u21 21) u85 85),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z186,Z3424,(R (R Z7095 u21 21) u85 85),Z186⟩,⟨Z1014,Z4465,Z1014,Z1014⟩,⟨(R Z1868 u98 98),Z5318,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2574 u98 98) u118 118),(R Z6212 u74 74),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩⟩,⟨⟨Z346,Z3642,(R (R Z7270 u74 74) u101 101),Z346⟩,⟨(R u32 Z1210 32),Z4763,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),Z5541,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2834 u115 115),Z6440,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z612 u74 74),Z3832,(R (R (R Z7429 u21 21) u85 85) u118 118),(R Z612 u74 74)⟩,⟨(R u96 Z1440 96),Z5020,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,Z5770,Z2229,Z2229⟩,⟨Z3055,(R Z6686 u118 118),Z3055,Z3055⟩⟩,⟨⟨Z764,Z4077,(R (R (R Z7663 u21 21) u85 85) u101 101),Z764⟩,⟨(R u96 Z1607 96),Z5160,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),(R (R Z5984 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3229,(R Z6876 u118 118),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3455,(R Z7146 u101 101),(R u65 Z231 65)⟩,⟨Z1034,Z4577,Z1034,Z1034⟩,⟨(R Z1897 u33 33),Z5394,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2673,Z6272,Z2673,Z2673⟩⟩,⟨⟨Z383,Z3680,(R Z7302 u118 118),Z383⟩,⟨(R u96 Z1247 96),Z4822,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,Z5613,Z2083,Z2083⟩,⟨(R Z2888 u118 118),(R (R (R Z6474 u21 21) u85 85) u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z643 u9 9),Z3862,(R (R Z7508 u21 21) u85 85),(R Z643 u9 9)⟩,⟨(R u89 Z1498 89),Z5061,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2254 48),Z5803,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3103,Z6732,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4149,(R (R (R Z7679 u21 21) u85 85) u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z5192,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3264,Z6919,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z284,Z3506,(R Z7166 u118 118),Z284⟩,⟨Z1133,Z4645,Z1133,Z1133⟩,⟨(R (R Z1974 u101 101) u118 118),Z5439,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2736,Z6322,Z2736,Z2736⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3759,(R (R Z7337 u21 21) u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1342 89),Z4878,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u34 Z2151 34),Z5692,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2986,Z6586,Z2986,Z2986⟩⟩,⟨⟨Z676,Z3881,(R (R Z7572 u21 21) u85 85),Z676⟩,⟨(R u32 Z1533 32),Z5092,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2302,Z5848,Z2302,Z2302⟩,⟨Z3141,(R Z6762 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z927,Z4232,(R Z7806 u101 101),Z927⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5253,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2458 48),Z6116,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3325,(R (R Z6979 u21 21) u85 85),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3392,(R Z7063 u118 118),Z160⟩,⟨Z991,Z4361,Z991,Z991⟩,⟨(R u34 Z1834 34),Z5288,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u112 Z2484 112),Z6166,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z314,Z3615,(R (R (R Z7231 u21 21) u74 74) u85 85),Z314⟩,⟨Z1193,Z4721,Z1193,Z1193⟩,⟨Z2023,Z5499,Z2023,Z2023⟩,⟨(R Z2810 u51 51),Z6396,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z563 u67 67),Z3816,Z7393,(R Z563 u67 67)⟩,⟨Z1405,Z4981,Z1405,Z1405⟩,⟨Z2208,Z5745,Z2208,Z2208⟩,⟨(R (R Z3025 u51 51) u57 57),Z6644,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z738,Z4032,(R Z7618 u118 118),Z738⟩,⟨(R u32 Z1579 32),Z5140,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2343 u101 101),(R Z5934 u118 118),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3184,(R (R Z6826 u21 21) u85 85),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3433,(R (R Z7111 u21 21) u85 85),(R Z190 u67 67)⟩,⟨Z1018,Z4492,Z1018,Z1018⟩,⟨Z1874,Z5362,Z1874,Z1874⟩,⟨Z2647,(R Z6224 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R Z351 u67 67),Z3649,(R Z7280 u74 74),(R Z351 u67 67)⟩,⟨(R u32 Z1218 32),Z4775,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),Z5555,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2839 u115 115),(R (R Z6458 u21 21) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z617 u74 74),Z3848,(R (R Z7433 u21 21) u85 85),(R Z617 u74 74)⟩,⟨(R u96 Z1450 96),Z5028,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2235,Z5780,Z2235,Z2235⟩,⟨Z3075,Z6704,Z3075,Z3075⟩⟩,⟨⟨Z772,Z4096,(R (R Z7667 u21 21) u85 85),Z772⟩,⟨(R u32 Z1628 32),Z5166,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),Z6002,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3235,Z6882,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z261,Z3465,(R Z7151 u101 101),Z261⟩,⟨Z1039,Z4600,Z1039,Z1039⟩,⟨(R u34 Z1929 34),Z5409,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R Z2677 u115 115),Z6282,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z391,Z3703,(R Z7315 u118 118),Z391⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4859,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5624,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2946,(R (R Z6482 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z652,Z3867,(R Z7531 u101 101),Z652⟩,⟨(R u89 Z1505 89),Z5065,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2261 48),Z5810,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3108,(R Z6740 u101 101),Z3108,Z3108⟩⟩,⟨⟨Z894,Z4172,(R (R Z7683 u21 21) u85 85),Z894⟩,⟨(R u96 Z1652 96),Z5211,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),Z6080,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6934 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z289,Z3514,(R (R (R Z7176 u21 21) u74 74) u85 85),Z289⟩,⟨(R (R Z1144 u85 85) u118 118),Z4657,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1980,Z5453,Z1980,Z1980⟩,⟨Z2748,Z6334,Z2748,Z2748⟩⟩,⟨⟨Z512,Z3763,(R (R Z7341 u21 21) u85 85),Z512⟩,⟨Z1360,Z4900,Z1360,Z1360⟩,⟨(R u34 Z2156 34),Z5704,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2990,(R Z6602 u101 101),Z2990,Z2990⟩⟩,⟨⟨Z680,Z3885,(R (R Z7576 u21 21) u85 85),Z680⟩,⟨(R u96 Z1547 96),Z5100,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,Z5853,Z2311,Z2311⟩,⟨Z3151,Z6784,Z3151,Z3151⟩⟩,⟨⟨(R Z932 u81 81),Z4245,(R Z7813 u101 101),(R Z932 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5260,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3331,(R Z7009 u101 101),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3341,(R (R (R Z7041 u21 21) u74 74) u85 85),(R u65 Z20 65)⟩,⟨(R Z958 u51 51),Z4289,(R Z7833 u118 118),(R Z958 u51 51)⟩,⟨Z1796,Z5265,Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z6142,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z294,Z3534,(R (R (R Z7190 u21 21) u74 74) u85 85),Z294⟩,⟨Z1167,Z4669,Z1167,Z1167⟩,⟨Z1993,Z5474,Z1993,Z1993⟩,⟨(R Z2756 u50 50),(R (R Z6353 u21 21) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3771,(R Z7373 u101 101),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1388 89),Z4912,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2184 u74 74) u98 98),Z5721,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R Z2995 u121 121),(R (R Z6612 u101 101) u118 118),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z706,Z3977,Z7603,Z706⟩,⟨(R u96 Z1558 96),Z5107,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2316,Z5864,Z2316,Z2316⟩,⟨(R Z3157 u121 121),(R Z6798 u101 101),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨Z179,Z3399,(R Z7074 u101 101),Z179⟩,⟨Z1005,Z4405,Z1005,Z1005⟩,⟨Z1853,Z5303,Z1853,Z1853⟩,⟨(R u113 Z2507 113),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3620,(R (R (R Z7236 u21 21) u74 74) u85 85),(R Z326 u3 3)⟩,⟨(R Z1198 u85 85),Z4745,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2028,Z5506,Z2028,Z2028⟩,⟨Z2821,(R (R Z6403 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z573,Z3824,(R Z7415 u101 101),Z573⟩,⟨(R u32 Z1419 32),Z5002,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,Z5757,Z2219,Z2219⟩,⟨(R (R Z3046 u115 115) u121 121),Z6668,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z743,Z4049,(R (R Z7656 u21 21) u85 85),Z743⟩,⟨(R u96 Z1600 96),Z5145,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),(R Z5962 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3210 u118 118),(R Z6860 u101 101),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3441,(R (R Z7116 u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z1024,Z4536,Z1024,Z1024⟩,⟨Z1886,Z5375,Z1886,Z1886⟩,⟨(R (R Z2652 u50 50) u51 51),Z6240,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z374,Z3663,(R (R Z7285 u74 74) u118 118),Z374⟩,⟨(R u96 Z1235 96),Z4804,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),Z5566,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2864,(R (R (R Z6464 u21 21) u85 85) u101 101),Z2864,Z2864⟩⟩,⟨⟨Z626,Z3854,(R (R Z7489 u21 21) u85 85),Z626⟩,⟨(R u96 Z1458 96),Z5052,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2240,Z5788,Z2240,Z2240⟩,⟨Z3086,Z6713,Z3086,Z3086⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4109,(R (R Z7672 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z5178,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),Z6014,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3252,Z6899,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3493,Z7156,(R Z269 u2 2)⟩,⟨Z1113,Z4617,Z1113,Z1113⟩,⟨(R u34 Z1936 34),Z5422,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u49 Z2686 49),Z6294,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z403,Z3719,Z7325,Z403⟩,⟨(R Z1328 u25 25),Z4865,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5652,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6492 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z664,Z3873,(R Z7545 u101 101),Z664⟩,⟨(R u32 Z1520 32),Z5070,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z5815,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3127 u57 57),(R Z6749 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z920,Z4201,(R (R Z7771 u101 101) u118 118),Z920⟩,⟨(R u96 Z1657 96),Z5227,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),Z6100,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3317,Z6968,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3359,(R (R Z7048 u74 74) u118 118),(R u65 Z62 65)⟩,⟨Z967,Z4309,Z967,Z967⟩,⟨(R (R Z1817 u67 67) u115 115),Z5272,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),(R Z6152 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z298,Z3564,(R (R (R Z7215 u21 21) u74 74) u85 85),Z298⟩,⟨Z1173,Z4689,Z1173,Z1173⟩,⟨Z2002,Z5479,Z2002,Z2002⟩,⟨Z2789,(R Z6370 u101 101),Z2789,Z2789⟩⟩,⟨⟨Z544,Z3794,(R Z7383 u118 118),Z544⟩,⟨(R u89 Z1397 89),Z4931,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2188 u74 74) u98 98),Z5732,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3005,(R Z6622 u101 101),Z3005,Z3005⟩⟩,⟨⟨(R Z720 u74 74),Z3993,(R Z7608 u101 101),(R Z720 u74 74)⟩,⟨Z1572,Z5122,Z1572,Z1572⟩,⟨Z2328,Z5870,Z2328,Z2328⟩,⟨Z3166,(R Z6813 u118 118),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z183,Z3418,Z7079,Z183⟩,⟨Z1011,Z4433,Z1011,Z1011⟩,⟨(R Z1865 u98 98),Z5308,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2550 113),(R (R Z6202 u74 74) u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z336,Z3637,(R (R Z7265 u74 74) u101 101),Z336⟩,⟨(R u32 Z1203 32),Z4758,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),Z5531,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2828,Z6424,Z2828,Z2828⟩⟩,⟨⟨Z599,Z3829,(R (R (R Z7426 u21 21) u85 85) u101 101),Z599⟩,⟨(R u32 Z1430 32),Z5016,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,Z5764,Z2226,Z2226⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z6676 u118 118),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z749,Z4065,(R (R (R Z7660 u21 21) u85 85) u101 101),Z749⟩,⟨(R u96 Z1604 96),Z5152,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),Z5974,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3224,Z6872,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3451,Z7143,(R u1 Z212 1)⟩,⟨Z1029,Z4565,Z1029,Z1029⟩,⟨(R Z1893 u33 33),Z5388,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2670,(R Z6262 u101 101),Z2670,Z2670⟩⟩,⟨⟨Z379,Z3670,(R Z7291 u74 74),Z379⟩,⟨(R u96 Z1242 96),Z4817,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),Z5597,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2873,(R (R Z6470 u21 21) u85 85),Z2873,Z2873⟩⟩,⟨⟨Z634,Z3859,(R (R Z7505 u21 21) u85 85),Z634⟩,⟨(R (R Z1487 u21 21) u25 25),Z5058,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2247 48),Z5798,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3099,Z6725,Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4124,(R (R Z7676 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z5186,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),(R Z6036 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3260,(R (R Z6909 u74 74) u101 101),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z277,Z3500,(R Z7163 u118 118),Z277⟩,⟨(R Z1117 u21 21),Z4632,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R (R Z1971 u98 98) u101 101) u118 118),Z5430,(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R (R Z1971 u98 98) u101 101) u118 118)⟩,⟨(R u49 Z2698 49),Z6316,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z472,Z3739,(R (R Z7334 u21 21) u85 85),Z472⟩,⟨(R u89 Z1337 89),Z4872,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u34 Z2144 34),Z5678,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2983,Z6580,Z2983,Z2983⟩⟩,⟨⟨(R Z669 u73 73),Z3878,(R (R Z7569 u21 21) u85 85),(R Z669 u73 73)⟩,⟨(R u32 Z1530 32),Z5078,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),Z5833,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3135,(R Z6758 u74 74),Z3135,Z3135⟩⟩,⟨⟨Z924,Z4217,(R Z7800 u101 101),Z924⟩,⟨(R u34 Z1723 34),Z5237,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2437 112),Z6110,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3321,(R (R Z6976 u21 21) u85 85),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3384,(R Z7060 u101 101),Z141⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4344,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z1821 34),Z5283,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u112 Z2481 112),Z6160,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z308,Z3594,(R Z7224 u74 74),Z308⟩,⟨Z1184,Z4716,Z1184,Z1184⟩,⟨Z2020,Z5487,Z2020,Z2020⟩,⟨Z2803,(R Z6384 u118 118),Z2803,Z2803⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3800,(R Z7389 u118 118),(R (R Z559 u67 67) u73 73)⟩,⟨(R u89 Z1401 89),Z4957,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2204,Z5739,Z2204,Z2204⟩,⟨(R (R Z3020 u51 51) u57 57),Z6632,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z735,Z4017,Z7615,Z735⟩,⟨(R u32 Z1576 32),Z5137,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,(R Z5887 u74 74),Z2337,Z2337⟩,⟨Z3180,(R (R Z6823 u21 21) u85 85),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z187,Z3427,(R Z7099 u101 101),Z187⟩,⟨Z1015,Z4477,Z1015,Z1015⟩,⟨Z1869,Z5323,Z1869,Z1869⟩,⟨Z2628,(R (R Z6214 u74 74) u118 118),Z2628,Z2628⟩⟩,⟨⟨(R Z347 u67 67),Z3644,(R Z7272 u74 74),(R Z347 u67 67)⟩,⟨(R u32 Z1212 32),Z4769,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),Z5543,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2835 u115 115),Z6444,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z613 u74 74),Z3842,(R (R Z7430 u21 21) u85 85),(R Z613 u74 74)⟩,⟨(R u96 Z1444 96),Z5022,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2230,Z5771,Z2230,Z2230⟩,⟨Z3056,(R Z6688 u118 118),Z3056,Z3056⟩⟩,⟨⟨Z765,Z4081,(R (R (R Z7664 u21 21) u85 85) u101 101),Z765⟩,⟨(R u96 Z1608 96),Z5161,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),Z5994,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3232,(R Z6877 u118 118),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3456,(R (R Z7147 u101 101) u118 118),(R (R Z244 u85 85) u101 101)⟩,⟨Z1036,Z4581,Z1036,Z1036⟩,⟨Z1924,Z5400,Z1924,Z1924⟩,⟨Z2674,(R Z6274 u118 118),Z2674,Z2674⟩⟩,⟨⟨Z385,Z3697,(R (R Z7308 u21 21) u85 85),Z385⟩,⟨Z1250,Z4828,Z1250,Z1250⟩,⟨(R (R Z2105 u9 9) u33 33),Z5618,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2890 u118 118),(R (R (R Z6476 u21 21) u85 85) u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z644 u9 9),Z3863,(R (R Z7509 u21 21) u85 85),(R Z644 u9 9)⟩,⟨(R u89 Z1499 89),Z5062,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2255 48),Z5805,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3104,Z6733,Z3104,Z3104⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4153,(R (R (R Z7680 u21 21) u85 85) u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1649 96),Z5197,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6920 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z285,Z3508,Z7167,Z285⟩,⟨Z1138,Z4649,Z1138,Z1138⟩,⟨(R (R (R Z1975 u98 98) u101 101) u118 118),Z5440,(R (R (R Z1975 u98 98) u101 101) u118 118),(R (R (R Z1975 u98 98) u101 101) u118 118)⟩,⟨Z2742,Z6324,Z2742,Z2742⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3760,(R (R (R Z7338 u21 21) u85 85) u118 118),(R (R Z481 u2 2) u9 9)⟩,⟨Z1348,Z4879,Z1348,Z1348⟩,⟨(R u34 Z2153 34),Z5697,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2987,Z6588,Z2987,Z2987⟩⟩,⟨⟨Z677,Z3882,(R (R (R Z7573 u21 21) u85 85) u118 118),Z677⟩,⟨(R u32 Z1534 32),Z5093,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,Z5849,Z2305,Z2305⟩,⟨Z3145,(R (R Z6767 u21 21) u85 85),Z3145,Z3145⟩⟩,⟨⟨Z929,Z4236,(R Z7807 u101 101),Z929⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5257,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2461 48),Z6118,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3326,(R (R Z6980 u21 21) u85 85),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3393,Z7065,Z161⟩,⟨Z992,Z4389,Z992,Z992⟩,⟨Z1843,Z5291,Z1843,Z1843⟩,⟨(R u112 Z2485 112),Z6168,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z315,Z3616,(R (R (R Z7232 u21 21) u74 74) u85 85),Z315⟩,⟨Z1194,Z4725,Z1194,Z1194⟩,⟨(R Z2024 u101 101),Z5501,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2813 u51 51),Z6398,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3817,Z7394,(R (R Z564 u67 67) u73 73)⟩,⟨Z1406,Z4982,Z1406,Z1406⟩,⟨Z2209,Z5746,Z2209,Z2209⟩,⟨Z3031,Z6646,Z3031,Z3031⟩⟩,⟨⟨Z739,Z4033,(R (R (R Z7652 u21 21) u85 85) u101 101),Z739⟩,⟨(R u32 Z1580 32),Z5141,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2345 u101 101),Z5942,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R Z3205 u118 118),(R (R Z6827 u21 21) u85 85),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3434,(R (R Z7112 u21 21) u85 85),(R Z191 u67 67)⟩,⟨Z1019,Z4501,Z1019,Z1019⟩,⟨Z1875,Z5363,Z1875,Z1875⟩,⟨Z2648,(R Z6228 u74 74),Z2648,Z2648⟩⟩,⟨⟨(R Z352 u67 67),Z3651,(R Z7281 u74 74),(R Z352 u67 67)⟩,⟨(R u32 Z1219 32),Z4779,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),Z5557,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,(R (R Z6460 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z618,Z3849,Z7455,Z618⟩,⟨(R u96 Z1451 96),Z5030,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2236,Z5784,Z2236,Z2236⟩,⟨Z3077,Z6706,Z3077,Z3077⟩⟩,⟨⟨Z773,Z4097,(R (R (R Z7668 u21 21) u85 85) u118 118),Z773⟩,⟨(R u32 Z1629 32),Z5167,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),Z6006,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3236,Z6885,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z262,Z3467,Z7152,Z262⟩,⟨Z1040,Z4601,Z1040,Z1040⟩,⟨(R u34 Z1930 34),Z5413,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R Z2678 u115 115),Z6284,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z392,Z3704,Z7319,Z392⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4860,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z5634,Z2110,Z2110⟩,⟨Z2958,(R (R Z6484 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z653,Z3868,Z7538,Z653⟩,⟨Z1508,Z5066,Z1508,Z1508⟩,⟨(R u112 Z2269 112),Z5811,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3109,Z6741,Z3109,Z3109⟩⟩,⟨⟨(R Z904 u2 2),Z4177,(R (R Z7684 u21 21) u85 85),(R Z904 u2 2)⟩,⟨(R u96 Z1653 96),Z5213,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),(R Z6084 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6941 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z290,Z3515,(R Z7179 u74 74),Z290⟩,⟨(R (R Z1145 u85 85) u118 118),Z4661,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1984,Z5455,Z1984,Z1984⟩,⟨Z2749,Z6336,Z2749,Z2749⟩⟩,⟨⟨Z518,Z3764,(R (R Z7342 u21 21) u85 85),Z518⟩,⟨Z1380,Z4903,Z1380,Z1380⟩,⟨Z2159,Z5706,Z2159,Z2159⟩,⟨Z2991,(R Z6604 u101 101),Z2991,Z2991⟩⟩,⟨⟨Z694,Z3886,(R (R Z7577 u21 21) u85 85),Z694⟩,⟨(R u96 Z1548 96),Z5103,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z5858,Z2312,Z2312⟩,⟨(R Z3152 u121 121),(R Z6785 u101 101),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z933 u81 81),Z4249,(R Z7816 u101 101),(R Z933 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5261,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2466 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3333,(R Z7010 u101 101),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R Z7044 u74 74),(R u65 Z23 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4297,(R Z7843 u118 118),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1812 u115 115),Z5266,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2474 112),Z6146,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z295,Z3536,(R (R Z7194 u74 74) u101 101),Z295⟩,⟨(R Z1169 u21 21),Z4676,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1995,Z5476,Z1995,Z1995⟩,⟨(R Z2757 u50 50),(R (R Z6354 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3773,(R Z7374 u101 101),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1389 89),Z4916,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2185 u74 74),Z5723,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2996 u121 121),(R Z6614 u101 101),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z707,Z3981,(R Z7605 u101 101),Z707⟩,⟨(R u96 Z1559 96),Z5110,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,Z5865,Z2318,Z2318⟩,⟨Z3158,(R Z6801 u118 118),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z180,Z3412,Z7076,Z180⟩,⟨Z1008,Z4409,Z1008,Z1008⟩,⟨Z1854,Z5304,Z1854,Z1854⟩,⟨(R u113 Z2509 113),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z329,Z3632,(R (R (R Z7237 u21 21) u74 74) u85 85),Z329⟩,⟨Z1199,Z4751,Z1199,Z1199⟩,⟨(R Z2029 u101 101),Z5508,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2822,(R (R Z6404 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨Z588,Z3826,Z7416,Z588⟩,⟨(R u32 Z1420 32),Z5007,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2223,Z5758,Z2223,Z2223⟩,⟨(R (R Z3047 u115 115) u121 121),Z6670,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z746,Z4053,(R (R Z7657 u21 21) u85 85),Z746⟩,⟨(R u96 Z1601 96),Z5146,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),(R Z5964 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3211,(R Z6861 u101 101),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3443,(R (R Z7117 u21 21) u85 85),(R u1 Z201 1)⟩,⟨Z1025,Z4537,Z1025,Z1025⟩,⟨Z1887,Z5377,Z1887,Z1887⟩,⟨Z2666,(R (R Z6246 u21 21) u85 85),Z2666,Z2666⟩⟩,⟨⟨Z375,Z3665,(R (R Z7286 u74 74) u118 118),Z375⟩,⟨(R u96 Z1236 96),Z4805,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),Z5582,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2865,(R (R Z6465 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨Z627,Z3855,(R Z7493 u101 101),Z627⟩,⟨Z1466,Z5053,Z1466,Z1466⟩,⟨Z2241,Z5792,Z2241,Z2241⟩,⟨Z3087,Z6718,Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4113,(R (R (R Z7673 u21 21) u85 85) u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z5183,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z6020,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3255,(R Z6901 u74 74),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3495,(R Z7158 u118 118),(R Z270 u2 2)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨(R u34 Z1941 34),Z5423,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u49 Z2687 49),Z6300,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z404,Z3724,Z7329,Z404⟩,⟨(R Z1329 u25 25),Z4866,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2136,Z5658,Z2136,Z2136⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6572 u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z665 u73 73),Z3874,Z7555,(R Z665 u73 73)⟩,⟨(R u32 Z1521 32),Z5071,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z5816,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3130 u57 57),(R Z6751 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z921,Z4205,(R Z7774 u101 101),Z921⟩,⟨(R u96 Z1658 96),Z5230,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),(R Z6102 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3318,(R (R Z6973 u21 21) u85 85),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3372,(R Z7050 u74 74),(R u65 Z64 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z4317,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1818,Z5277,Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z6154,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z299,Z3566,(R Z7218 u74 74),Z299⟩,⟨(R Z1174 u21 21),Z4701,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2009,Z5480,Z2009,Z2009⟩,⟨Z2795,(R Z6372 u101 101),Z2795,Z2795⟩⟩,⟨⟨Z545,Z3795,Z7384,Z545⟩,⟨(R u89 Z1398 89),Z4932,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2189,Z5733,Z2189,Z2189⟩,⟨Z3006,(R Z6624 u101 101),Z3006,Z3006⟩⟩,⟨⟨Z721,Z4009,(R Z7609 u101 101),Z721⟩,⟨(R u32 Z1573 32),Z5127,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2331,Z5871,Z2331,Z2331⟩,⟨Z3167,(R (R Z6820 u21 21) u85 85),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z184,Z3420,(R (R Z7083 u21 21) u85 85),Z184⟩,⟨Z1012,Z4441,Z1012,Z1012⟩,⟨(R Z1866 u98 98),Z5309,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2552 113),(R (R Z6204 u74 74) u101 101),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z341,Z3639,(R (R Z7266 u74 74) u101 101),Z341⟩,⟨(R u32 Z1206 32),Z4760,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),Z5537,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2829,Z6426,Z2829,Z2829⟩⟩,⟨⟨Z600,Z3830,(R (R Z7427 u21 21) u85 85),Z600⟩,⟨(R u32 Z1431 32),Z5017,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,Z5765,Z2227,Z2227⟩,⟨Z3052,(R Z6680 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z761,Z4069,(R (R (R Z7661 u21 21) u85 85) u101 101),Z761⟩,⟨(R u96 Z1605 96),Z5158,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),(R (R Z5981 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3226,Z6873,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3452,Z7144,(R u65 Z221 65)⟩,⟨Z1030,Z4568,Z1030,Z1030⟩,⟨(R Z1894 u33 33),Z5389,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2671,Z6266,Z2671,Z2671⟩⟩,⟨⟨Z380,Z3672,Z7294,Z380⟩,⟨(R u96 Z1244 96),Z4818,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),Z5603,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2876,(R (R Z6472 u21 21) u85 85),Z2876,Z2876⟩⟩,⟨⟨Z638,Z3860,(R (R Z7506 u21 21) u85 85),Z638⟩,⟨(R (R Z1488 u21 21) u25 25),Z5059,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2248 48),Z5799,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3100,Z6728,Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4141,(R (R Z7677 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z5188,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),Z6044,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3261,(R Z6911 u74 74),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z281,Z3503,(R Z7164 u118 118),Z281⟩,⟨(R Z1119 u21 21),Z4633,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1972 u98 98) u101 101),Z5434,(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,⟨(R u113 Z2718 113),(R Z6318 u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z475,Z3756,(R (R (R Z7335 u21 21) u85 85) u101 101),Z475⟩,⟨(R u89 Z1338 89),Z4874,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u34 Z2145 34),Z5679,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2984,(R Z6582 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R Z670 u73 73),Z3879,(R (R (R Z7570 u21 21) u85 85) u101 101),(R Z670 u73 73)⟩,⟨(R u32 Z1531 32),Z5083,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z5834,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3139,(R (R Z6759 u74 74) u118 118),Z3139,Z3139⟩⟩,⟨⟨Z925,Z4221,(R (R Z7803 u101 101) u118 118),Z925⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5242,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u48 Z2456 48),Z6112,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3322,(R (R (R Z6977 u21 21) u85 85) u118 118),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3385,Z7061,Z158⟩,⟨Z989,Z4353,Z989,Z989⟩,⟨(R u34 Z1822 34),Z5284,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2482 112),Z6162,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z309,Z3613,(R (R (R Z7229 u21 21) u74 74) u85 85),Z309⟩,⟨Z1191,Z4717,Z1191,Z1191⟩,⟨Z2021,Z5491,Z2021,Z2021⟩,⟨Z2807,Z6392,Z2807,Z2807⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3810,(R Z7390 u118 118),(R (R Z560 u67 67) u73 73)⟩,⟨(R u89 Z1402 89),Z4962,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2205,Z5743,Z2205,Z2205⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6636 u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z736,Z4021,Z7616,Z736⟩,⟨(R u32 Z1577 32),Z5138,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2340,(R (R Z5907 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3181,(R (R (R Z6824 u21 21) u85 85) u118 118),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3428,(R (R Z7109 u21 21) u85 85),(R Z188 u67 67)⟩,⟨Z1016,Z4485,Z1016,Z1016⟩,⟨(R Z1870 u98 98),Z5332,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2645,(R (R Z6216 u74 74) u118 118),Z2645,Z2645⟩⟩,⟨⟨(R Z348 u67 67),Z3645,(R (R Z7273 u74 74) u118 118),(R Z348 u67 67)⟩,⟨(R u32 Z1215 32),Z4773,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),Z5547,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2836 u115 115),Z6446,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z614 u74 74),Z3843,(R (R Z7431 u21 21) u85 85),(R Z614 u74 74)⟩,⟨(R u96 Z1445 96),Z5025,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2231,Z5772,Z2231,Z2231⟩,⟨Z3061,Z6698,Z3061,Z3061⟩⟩,⟨⟨Z767,Z4085,(R (R (R Z7665 u21 21) u85 85) u101 101),Z767⟩,⟨Z1624,Z5163,Z1624,Z1624⟩,⟨(R u112 Z2375 112),Z5996,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3233,Z6878,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z247,Z3460,(R Z7148 u101 101),Z247⟩,⟨Z1037,Z4585,Z1037,Z1037⟩,⟨(R u34 Z1925 34),Z5402,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R Z2675 u115 115),(R Z6276 u118 118),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z386,Z3699,Z7311,Z386⟩,⟨(R u89 Z1281 89),Z4848,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5621,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2891,(R (R Z6478 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨Z647,Z3864,(R (R Z7510 u21 21) u85 85),Z647⟩,⟨Z1502,Z5063,Z1502,Z1502⟩,⟨(R u48 Z2259 48),Z5807,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3105,(R (R Z6736 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4161,(R (R (R Z7681 u21 21) u85 85) u118 118),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1650 96),Z5198,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z6068,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6926,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z287,Z3510,Z7169,Z287⟩,⟨(R Z1142 u85 85),Z4652,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5441,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2743,Z6328,Z2743,Z2743⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3761,(R (R Z7339 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨Z1351,Z4887,Z1351,Z1351⟩,⟨(R u34 Z2154 34),Z5698,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2988,Z6594,Z2988,Z2988⟩⟩,⟨⟨Z678,Z3883,(R (R Z7574 u21 21) u85 85),Z678⟩,⟨(R u32 Z1535 32),Z5097,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2308,Z5851,Z2308,Z2308⟩,⟨Z3146,(R Z6771 u101 101),Z3146,Z3146⟩⟩,⟨⟨(R Z930 u81 81),Z4237,(R (R Z7808 u101 101) u118 118),(R Z930 u81 81)⟩,⟨Z1765,Z5258,Z1765,Z1765⟩,⟨(R u48 Z2462 48),Z6120,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3327,(R (R Z6981 u21 21) u85 85),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3394,Z7066,(R (R Z163 u2 2) u3 3)⟩,⟨Z993,Z4392,Z993,Z993⟩,⟨Z1850,Z5292,Z1850,Z1850⟩,⟨(R u112 Z2487 112),(R Z6172 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z316,Z3617,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z316⟩,⟨(R Z1195 u85 85),Z4729,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2025 u101 101),Z5503,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2815,Z6400,Z2815,Z2815⟩⟩,⟨⟨Z565,Z3820,Z7396,Z565⟩,⟨Z1411,Z4984,Z1411,Z1411⟩,⟨Z2212,Z5748,Z2212,Z2212⟩,⟨Z3032,(R Z6656 u118 118),Z3032,Z3032⟩⟩,⟨⟨Z740,Z4037,(R (R Z7653 u21 21) u85 85),Z740⟩,⟨(R u32 Z1581 32),Z5142,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2346 u101 101),Z5950,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R Z3206 u118 118),(R (R Z6828 u21 21) u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3436,(R (R (R Z7113 u21 21) u85 85) u118 118),(R Z192 u67 67)⟩,⟨Z1021,Z4509,Z1021,Z1021⟩,⟨Z1879,Z5368,Z1879,Z1879⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6232 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z353,Z3658,(R Z7282 u74 74),Z353⟩,⟨(R u32 Z1221 32),Z4790,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),Z5561,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2841,(R (R (R Z6461 u21 21) u85 85) u101 101),Z2841,Z2841⟩⟩,⟨⟨Z620,Z3850,(R (R Z7463 u101 101) u118 118),Z620⟩,⟨(R u96 Z1452 96),Z5039,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2237,Z5785,Z2237,Z2237⟩,⟨Z3078,Z6708,Z3078,Z3078⟩⟩,⟨⟨Z774,Z4100,(R (R Z7669 u21 21) u85 85),Z774⟩,⟨(R u32 Z1631 32),Z5172,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2385 112),Z6008,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3248,(R (R Z6889 u21 21) u85 85),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z263,Z3488,(R Z7153 u118 118),Z263⟩,⟨Z1041,Z4605,Z1041,Z1041⟩,⟨(R u34 Z1931 34),Z5414,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R Z2679 u115 115),Z6286,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z398,Z3706,(R (R Z7320 u21 21) u85 85),Z398⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4861,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),Z5643,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2959,(R (R Z6486 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z654,Z3869,(R Z7540 u101 101),Z654⟩,⟨(R u89 Z1511 89),Z5067,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2273 112),Z5812,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3115,Z6742,Z3115,Z3115⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4185,(R (R Z7685 u21 21) u85 85),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1654 96),Z5217,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),Z6088,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6947 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z291,Z3527,(R (R Z7180 u74 74) u101 101),Z291⟩,⟨(R (R Z1146 u85 85) u118 118),Z4664,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1989,Z5459,Z1989,Z1989⟩,⟨Z2750,Z6340,Z2750,Z2750⟩⟩,⟨⟨Z519,Z3765,(R Z7362 u101 101),Z519⟩,⟨(R Z1381 u25 25),Z4904,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2165,Z5707,Z2165,Z2165⟩,⟨Z2992,(R Z6606 u101 101),Z2992,Z2992⟩⟩,⟨⟨Z695,Z3898,(R Z7597 u101 101),Z695⟩,⟨(R u96 Z1549 96),Z5104,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,Z5859,Z2313,Z2313⟩,⟨(R Z3153 u121 121),Z6787,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z934 u81 81),Z4253,Z7820,(R Z934 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5262,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2467 48),Z6134,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3335,Z7016,Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40852 ok40852)
