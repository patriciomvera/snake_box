import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s28455 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 130304812884133) (lf 8855419025868775440412) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858267791) (lf 129751768203276) (lf 114912858267791) (lf 114912858267791)) (lf 16040714415)) (node (node (lf 43433863536651) (lf 878294296514854936) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416622757) (lf 8043600163634562908200) (lf 12416622757) (lf 12416622757)) (node (lf 9003002018649834406084) (lf 8560172038198548529174) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528440393785)) (node (node (lf 1253401) (lf 5829873768000938803216) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 1125988427595989014) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 107763280150566) (lf 138003542139091) (lf 138003542139091)) (lf 3260675)) (node (node (lf 1315079681447624741) (lf 7896017195049270280216) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762355195970) (lf 8707745983091911983112) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1712289) (lf 8781695129655400267858) (lf 1712289) (lf 1712289)) (lf 3162411))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (node (lf 97318524477583) (lf 7379472335485979164702) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448785) (lf 8781325797102559870990) (lf 5436448785) (lf 5436448785)) (lf 1085497268139327664)) (node (node (lf 927837191354318991) (lf 900827138461597726) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819292327) (lf 7822320302841473335342) (lf 12819292327) (lf 12819292327)) (node (lf 135804250415303) (lf 891802890870751258) (lf 135804250415303) (lf 135804250415303)) (lf 1702428837122097210)) (node (node (lf 50031738724379) (lf 7379400274593406222360) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 1125991177113255974) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 8781695105466144456742) (lf 8389369933) (lf 8389369933)) (lf 3195149)) (node (node (lf 100067236446375) (lf 7822347312344609701912) (lf 100067236446375) (lf 100067236446375)) (node (lf 99135754527527676485877768) (lf 9076743914961557405704) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132506789159081) (lf 3440961))) (node (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 7583703085) (lf 7527109338470707314718) (lf 7583703085) (lf 7583703085)) (node (lf 12470404365078758056002) (lf 108861181181966) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 1675407239156768820)) (node (node (lf 114910844559497) (lf 981877083783847976) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639513) (lf 8043735281518988918842) (lf 8120639513) (lf 8120639513)) (node (lf 9076770979996205891734) (lf 1062964968028782618) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 68727732084797)) (node (node (lf 12684861581) (lf 9150296712871999160344) (lf 12684861581) (lf 12684861581)) (node (lf 1056817) (lf 1126029660020228204) (lf 1056817) (lf 1056817)) (node (lf 6376087583) (lf 115462009143366) (lf 6376087583) (lf 6376087583)) (lf 3326231)) (node (node (lf 97318121824393) (lf 7895918118056491204636) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906121) (lf 891789696731136012) (lf 128107668906121) (lf 128107668906121)) (lf 1639378441600868428) (lf 3490121))) (node (node (node (lf 95117487743115) (lf 3539325) (lf 95117487743115) (lf 95117487743115)) (node (lf 133053390700724) (lf 8043708244528061857822) (lf 133053390700724) (lf 133053390700724)) (node (lf 12544200349672429731908) (lf 9224317870850037137422) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 66528440148023)) (node (node (lf 30238650343447) (lf 1080973869248479299) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845873339) (lf 1098966828892192776) (lf 16845873339) (lf 16845873339)) (node (lf 14564368585) (lf 9076689887159191650340) (lf 14564368585) (lf 14564368585)) (lf 16846282943)) (node (node (lf 999887088878010510) (lf 6420241640352802766872) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 680003) (lf 7231799291609604079624) (lf 680003) (lf 680003)) (node (lf 778321) (lf 130855977467986) (lf 778321) (lf 778321)) (lf 3490079)) (node (node (lf 3154485259) (lf 6863008536317934354460) (lf 3154485259) (lf 3154485259)) (node (lf 130305886822541) (lf 7748515293456293724172) (lf 130305886822541) (lf 130305886822541)) (lf 1135037413930401964) (lf 3539285)))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 1062952877965025444) (lf 6420223629252828135454) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 131405532684431) (lf 137448349712396) (lf 131405532684431) (lf 131405532684431)) (lf 62129722695761)) (node (node (lf 9961593105863934074890) (lf 711654507528044572) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16443154597) (lf 8043618178033072422952) (lf 16443154597) (lf 16443154597)) (node (lf 48934106488855) (lf 8560181045397803286550) (lf 48934106488855) (lf 48934106488855)) (lf 113643749955258445950812216)) (node (node (lf 84628054252200188107210760) (lf 7895918111459421437968) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 270362) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051474) (lf 8560181054193896308774) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3326211)) (node (node (lf 99517413531813) (lf 7822239225953552613400) (lf 99517413531813) (lf 99517413531813)) (node (lf 113263121064130) (lf 7748524298456525225992) (lf 113263121064130) (lf 113263121064130)) (lf 1990851) (lf 3309867))) (node (node (node (lf 9740205152083120300036) (lf 3482023) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131403384938639) (lf 6862972508620426952734) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448525) (lf 9529671694) (lf 14027448525) (lf 14027448525)) (lf 2007283)) (node (node (lf 26939175854089) (lf 981871586225709086) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577388711) (lf 7379517383576880857140) (lf 16577388711) (lf 16577388711)) (node (lf 135804653068499) (lf 13153894426) (lf 135804653068499) (lf 135804653068499)) (lf 16980598971)) (node (node (lf 50031738707979) (lf 6346391613663047041048) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819292319) (lf 945863684692525124) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 127556503011396) (lf 14832853197) (lf 14832853197)) (lf 3211535)) (node (node (lf 12215238823) (lf 7896161310237346398232) (lf 12215238823) (lf 12215238823)) (node (lf 128106595147973) (lf 78074720927756) (lf 128106595147973) (lf 128106595147973)) (lf 131957033337000) (lf 3547567))) (node (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 8043618172535514284062) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 115458251046926) (lf 120410953392339) (lf 120410953392339)) (lf 139104664576213)) (node (node (lf 7674638256168252850312) (lf 1116987273641484332) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 9298140900131284402234) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 8781397866791225835556) (lf 5973401685) (lf 5973401685)) (lf 114852675792889672658288700)) (node (node (lf 17044242358287) (lf 6641584554839210524696) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564849) (lf 7305541231908302716936) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 134153707094086) (lf 14967070935) (lf 14967070935)) (lf 3490073)) (node (node (lf 128104447402121) (lf 9297870667660967264284) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 7231862344203410636812) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057873101) (lf 3359055))) (node (node (node (lf 112711552835723) (lf 756683906732064784) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 9150566932148176764958) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 10066542614) (lf 121510330785989) (lf 121510330785989)) (lf 205616661053494)) (node (node (lf 1252030385236410391) (lf 1135019264605519939) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124085) (lf 10805673996) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 129753378816036) (lf 14564270233) (lf 14564270233)) (lf 137455464071358)) (node (node (lf 1318945) (lf 6862972505321892069400) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9127018504) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 129757942218856) (lf 1056857) (lf 1056857)) (lf 3260709)) (node (node (lf 163831125229578) (lf 7600896313666168111132) (lf 163831125229578) (lf 163831125229578)) (node (lf 1062970472298815628) (lf 9076680866765797359628) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 201218144985134) (lf 3359067)))) (node (node (node (node (lf 4630585349) (lf 3228009) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 7379454321087469649950) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416623758) (lf 9076743917160580661260) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132507192107241)) (node (node (lf 113809185431691) (lf 981870486714081308) (lf 113809185431691) (lf 113809185431691)) (node (lf 65425170161703) (lf 9150485872852442087464) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 130851950936086) (lf 47834326425623) (lf 47834326425623)) (lf 1121531563521933528)) (node (node (lf 12416393353) (lf 8043555114444149587984) (lf 12416393353) (lf 12416393353)) (node (lf 1564735) (lf 115457378631706) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 115459861659686) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 12080971941) (lf 9297978751853001097240) (lf 12080971941) (lf 12080971941)) (node (lf 57729259987013) (lf 129751499767816) (lf 57729259987013) (lf 57729259987013)) (lf 66528037642281) (lf 3359023))) (node (node (node (lf 110512261243017) (lf 3277173) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071953480082833550) (lf 8043564129339985739806) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432137) (lf 7305649321597894688782) (lf 14027432137) (lf 14027432137)) (lf 16846315731)) (node (node (lf 82209907429036952849072140) (lf 1134993975838007326) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 7379535399074901999670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 14093533210) (lf 135804116164759) (lf 135804116164759)) (lf 139105067032763)) (node (node (lf 1286173) (lf 6862900447727854010392) (lf 1286173) (lf 1286173)) (node (lf 1564831) (lf 14093918290) (lf 1564831) (lf 1564831)) (node (lf 16980353237) (lf 135253084520516) (lf 16980353237) (lf 16980353237)) (lf 3457297)) (node (node (lf 57727112241161) (lf 6420178592157042720796) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 7231799293808627335180) (lf 128107668906183) (lf 128107668906183)) (lf 16846266603) (lf 3293509))) (node (node (node (lf 24740152582149) (lf 3244411) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879686289) (lf 7527172388865490616350) (lf 11879686289) (lf 11879686289)) (node (lf 1089988771796639938) (lf 134149948997646) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 136905641074869)) (node (node (lf 14295670937) (lf 1135002771931029550) (lf 14295670937) (lf 14295670937)) (node (lf 12416524441) (lf 88520082333708) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 9002893903664964468772) (lf 8120901717) (lf 8120901717)) (lf 139105067180221)) (node (node (lf 52228882915343) (lf 7527028270378879615000) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 8781280757807751200776) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 8781596043866528170054) (lf 14967038159) (lf 14967038159)) (lf 3277083)) (node (node (lf 128105521160357) (lf 8043537106642709839900) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249052440094493409292) (lf 8707601870102859120652) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 130307900154029) (lf 3162451))) (node (node (node (lf 918828891648401546) (lf 963849490866397200) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1515701) (lf 9150368779262130241576) (lf 1515701) (lf 1515701)) (node (lf 14295916741) (lf 7748371183765775745046) (lf 14295916741) (lf 14295916741)) (lf 16712130743)) (node (node (lf 100615985504407) (lf 981902379597906006) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 1098966829294845966) (lf 4094074925) (lf 4094074925)) (node (lf 51133398278171) (lf 137449960325156) (lf 51133398278171) (lf 51133398278171)) (lf 1056889)) (node (node (lf 270353) (lf 7822203197156533583896) (lf 270353) (lf 270353)) (node (lf 11953868503918561476612) (lf 7748371176069194350600) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1827033) (lf 137454523727976) (lf 1827033) (lf 1827033)) (lf 3211559)) (node (node (lf 7315234853) (lf 8855274910680699322396) (lf 7315234853) (lf 7315234853)) (node (lf 52232104501263) (lf 8560181039900245147660) (lf 52232104501263) (lf 52232104501263)) (lf 132507192090831) (lf 3318163)))) (node (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 4228243471) (lf 8043537107742221467678) (lf 4228243471) (lf 4228243471)) (node (lf 1712209) (lf 9076870017950147264524) (lf 1712209) (lf 1712209)) (lf 1085498367919587536)) (node (node (lf 113810124955787) (lf 819741998096760862) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639143) (lf 9150548923247225389096) (lf 12416639143) (lf 12416639143)) (node (lf 103367511432038939215151126) (lf 9002956946363166375958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1121530463204868280)) (node (node (lf 32437673631771) (lf 5829873772398985314328) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309039) (lf 11007172644) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 134151559610406) (lf 6241869853) (lf 6241869853)) (lf 3211529)) (node (node (lf 161631296618535) (lf 8043618169236979400728) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259986953) (lf 137448081276936) (lf 57729259986953) (lf 57729259986953)) (lf 1621357445551554600) (lf 3359031))) (node (node (node (lf 109962438312073) (lf 3252619) (lf 109962438312073) (lf 109962438312073)) (node (lf 3288719405) (lf 8043591150937750011934) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 9076536752677232869390) (lf 14027399313) (lf 14027399313)) (lf 68727597867093)) (node (node (lf 97316511015049) (lf 900827139132686376) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639449) (lf 7896107285733515526202) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 16375513114) (lf 135804116066455) (lf 135804116066455)) (lf 138004481663163)) (node (node (lf 10478164982626875817996) (lf 7822131139562495524888) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1056831) (lf 15973228654) (lf 1056831) (lf 1056831)) (node (lf 16980353181) (lf 8781695121958818873412) (lf 16980353181) (lf 16980353181)) (lf 3211543)) (node (node (lf 97318121824421) (lf 7379409283991684235292) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 8559964867118130970636) (lf 128107668906181) (lf 128107668906181)) (lf 68727060930637) (lf 3227975))) (node (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686353) (lf 9150485867354883948574) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369477) (lf 8707809036785230168078) (lf 48933972369477) (lf 48933972369477)) (lf 1117027414004367540)) (node (node (lf 14228553880) (lf 963877534855512118) (lf 14228553880) (lf 14228553880)) (node (lf 67624059232283) (lf 137449759055994) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384981) (lf 8560181053094384680996) (lf 14564384981) (lf 14564384981)) (lf 1139548161054572732)) (node (node (lf 86441664369572614550765582) (lf 8043537104443686584344) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 855787295642878112) (lf 78074452492296) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14966972575) (lf 8781695123058330501190) (lf 14966972575) (lf 14966972575)) (lf 3440925)) (node (node (lf 6789194545579406164104) (lf 6862972507520915324956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306155323589) (lf 7231871351402665394188) (lf 130306155323589) (lf 130306155323589)) (lf 139104127393965) (lf 3293523))) (node (node (node (lf 43432789811215) (lf 1116971880478695440) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443220149) (lf 7896017203845363302440) (lf 16443220149) (lf 16443220149)) (node (lf 16443449557) (lf 91269531746326) (lf 16443449557) (lf 16443449557)) (lf 1117028513516011702)) (node (node (lf 117658348617879) (lf 1135039055815114819) (lf 117658348617879) (lf 117658348617879)) (node (lf 8389107757) (lf 1044923634303172630) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195803) (lf 9076743930354720194596) (lf 67626341195803) (lf 67626341195803)) (lf 3195139)) (node (node (lf 1319057) (lf 9297942723055982067736) (lf 1319057) (lf 1319057)) (node (lf 116561655931074) (lf 7748380183268449107976) (lf 116561655931074) (lf 116561655931074)) (node (lf 1810641) (lf 135255903092846) (lf 1810641) (lf 1810641)) (lf 3326247)) (node (node (lf 97318390243469) (lf 8043699236229295472668) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322848423588720590862) (lf 9076689873965052117004) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 132507191861423) (lf 3473761))))) (node (node (node (node (node (lf 548869) (lf 3195235) (lf 548869) (lf 548869)) (node (lf 130303739076749) (lf 9150566931048665137180) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 130851279847436) (lf 131405666967695) (lf 131405666967695)) (lf 1080995317913600174)) (node (node (lf 43433863667727) (lf 878297595049787416) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443187381) (lf 9150404808059149271080) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 8707745990788493377558) (lf 1761367) (lf 1761367)) (lf 66528306077785)) (node (node (lf 48929945346057) (lf 6862891436130552741904) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091067) (lf 90170758299674) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356819) (lf 8781532975879558823974) (lf 138003676356819) (lf 138003676356819)) (lf 3285391)) (node (node (lf 1315075283132653572) (lf 7379517368183718068248) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1468220762757849154) (lf 8781532959386884407304) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 999920078052524192) (lf 9224416987425234813010) (lf 999920078052524192) (lf 999920078052524192)) (lf 3195179))) (node (node (node (lf 22541666230281) (lf 3375473) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221927) (lf 7895981169550786134046) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965257) (lf 738668406630465550) (lf 7583965257) (lf 7583965257)) (lf 16577896691)) (node (node (lf 927837191354310794) (lf 927828389891956766) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12819292311) (lf 7896107279136445759534) (lf 12819292311) (lf 12819292311)) (node (lf 119311441649815) (lf 11006148634) (lf 119311441649815) (lf 119311441649815)) (lf 207815952777274)) (node (node (lf 32437673615371) (lf 7600761203478323494936) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819325087) (lf 13153894433) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 108864805060676) (lf 6241755165) (lf 6241755165)) (lf 3244301)) (node (node (lf 100067236446375) (lf 7896134288639582126104) (lf 100067236446375) (lf 100067236446375)) (node (lf 99135754527527676485861384) (lf 9224317867551502254088) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136904835670185) (lf 3473729))) (node (node (node (lf 1812062219) (lf 3424633) (lf 1812062219) (lf 1812062219)) (node (lf 3288670225) (lf 7600896314765679738910) (lf 3288670225) (lf 3288670225)) (node (lf 1522263958689046594) (lf 7748524301755060109326) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 1675405039931916340)) (node (node (lf 6493974569610265067656) (lf 1080956277062393896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639157) (lf 8043744288718243676218) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 1071984262045827098) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727732019261)) (node (node (lf 14832345229) (lf 9297870665461944008728) (lf 14832345229) (lf 14832345229)) (node (lf 96718788214909369626001440) (lf 5534653800828964536328) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 127556637229126) (lf 6376054863) (lf 6376054863)) (lf 3408153)) (node (node (lf 128104984289447) (lf 8043492070646436053020) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 9395453964) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1639378441600868396) (lf 3391821))) (node (node (node (lf 112709673787531) (lf 3383707) (lf 112709673787531) (lf 112709673787531)) (node (lf 16241836212) (lf 8043735266125826129950) (lf 16241836212) (lf 16241836212)) (node (lf 12544308438262711230532) (lf 8781695092272004923406) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 205616728432726)) (node (node (lf 47830836387863) (lf 1117002666804314179) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845889723) (lf 1125988426656464904) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 9224263839749136498724) (lf 16711885013) (lf 16711885013)) (lf 16040845503)) (node (node (lf 999903581619609750) (lf 7600833261072361553944) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1614019) (lf 82472499068936) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 134154512400466) (lf 761945) (lf 761945)) (lf 3178789)) (node (node (lf 1342104577880981514) (lf 8043600157037493141532) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1062970472298815684) (lf 8560172032700990390284) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1135039063399170220) (lf 3359063)))) (node (node (node (node (lf 1589386) (lf 3342691) (lf 1589386) (lf 1589386)) (node (lf 1062946280693858444) (lf 6641584558137745408030) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131406606491791) (lf 8560235083095773691916) (lf 131406606491791) (lf 131406606491791)) (lf 111225898279995991998988336)) (node (node (lf 9961593105864873598986) (lf 878288799225069596) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1499191) (lf 7822320299542938452008) (lf 1499191) (lf 1499191)) (node (lf 65427317907539) (lf 115458787917846) (lf 65427317907539) (lf 65427317907539)) (lf 113643749955258445145505848)) (node (node (lf 10330573028833030774792) (lf 8043492064049366286352) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12684992669) (lf 1318938) (lf 12684992669) (lf 12684992669)) (node (lf 137453853442267) (lf 8707755006783841157158) (lf 137453853442267) (lf 137453853442267)) (lf 3350935)) (node (node (lf 98967590600869) (lf 7896026202248525037592) (lf 98967590600869) (lf 98967590600869)) (node (lf 117661167575234) (lf 8781541966586139164680) (lf 117661167575234) (lf 117661167575234)) (lf 16242262210) (lf 3326251))) (node (node (node (lf 9740205152083657170948) (lf 3506545) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131404458745999) (lf 7379481342685233922078) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448521) (lf 945833992576516110) (lf 14027448521) (lf 14027448521)) (lf 16846348531)) (node (node (lf 44531361898505) (lf 981891931754414110) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577388695) (lf 8043618184630142189620) (lf 16577388695) (lf 16577388695)) (node (lf 122609976631447) (lf 1044942872669356058) (lf 122609976631447) (lf 122609976631447)) (lf 139105067229371)) (node (node (lf 10404224882845128286218) (lf 6420178589958019465240) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564855) (lf 13288874054) (lf 1564855) (lf 1564855)) (node (lf 16980353243) (lf 129755526299716) (lf 16980353243) (lf 16980353243)) (lf 3244303)) (node (node (lf 1384489) (lf 9150548914451132366872) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 7748272099076415275020) (lf 110514274869385) (lf 110514274869385)) (lf 136355079848104) (lf 3178821))) (node (node (node (lf 9530605707) (lf 3539321) (lf 9530605707) (lf 9530605707)) (node (lf 11879702673) (lf 8855274911780210950174) (lf 11879702673) (lf 11879702673)) (node (lf 133605092925651) (lf 127552879132686) (lf 133605092925651) (lf 133605092925651)) (lf 139104664576181)) (node (node (lf 7674638256168252833928) (lf 1135001672419401772) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 9150539933640156676168) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 7305793448880598712356) (lf 8120901719) (lf 8120901719)) (lf 114852675792889672121417788)) (node (node (lf 34636696870935) (lf 6715371531134182948888) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564833) (lf 76974940848136) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 135253218738246) (lf 14967070927) (lf 14967070927)) (lf 3522841)) (node (node (lf 97318121808009) (lf 6420223628153316507676) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 7305649320498383061004) (lf 1679437) (lf 1679437)) (lf 132507057873069) (lf 3408207))) (node (node (node (lf 112711552966797) (lf 918813493921603600) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325524299813) (lf 9298140884738121613342) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206611) (lf 7231862349700968775702) (lf 134705007206611) (lf 134705007206611)) (lf 16712130803)) (node (node (lf 1252047977422454807) (lf 1135020364117164099) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124077) (lf 1098966829160628236) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 130852890460196) (lf 16711884953) (lf 16711884953)) (lf 137454927200446)) (node (node (lf 270367) (lf 7379481339386699038744) (lf 270367) (lf 270367)) (node (lf 46734143692805) (lf 945830694041632776) (lf 46734143692805) (lf 46734143692805)) (node (lf 1056849) (lf 130857453863016) (lf 1056849) (lf 1056849)) (lf 3309861)) (node (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 9224254819355742208012) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1648379043718479918) (lf 3391835)))) (node (node (node (node (lf 2483134469) (lf 3260777) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 7527028273677414498334) (lf 1433647) (lf 1433647)) (node (lf 1071978771065200782) (lf 9224317869750525509644) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 132507192107217)) (node (node (lf 96217938927759) (lf 981891931620196380) (lf 96217938927759) (lf 96217938927759)) (node (lf 65425170161687) (lf 9150512894450206359592) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426781003799) (lf 134150485868566) (lf 65426781003799) (lf 65426781003799)) (lf 1121531563521933496)) (node (node (lf 14563877001) (lf 6715398548333900709904) (lf 14563877001) (lf 14563877001)) (node (lf 4228341815) (lf 130852689133594) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 127554489745446) (lf 6241869909) (lf 6241869909)) (lf 3514795)) (node (node (lf 12081004709) (lf 7379535382582227583000) (lf 12081004709) (lf 12081004709)) (node (lf 40136939708425) (lf 130851011411976) (lf 40136939708425) (lf 40136939708425)) (lf 62129453998121) (lf 3506479))) (node (node (node (lf 92369178460297) (lf 3309941) (lf 92369178460297) (lf 92369178460297)) (node (lf 1071961176731410574) (lf 6862999530218191224862) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948557) (lf 90169483231246) (lf 16174948557) (lf 16174948557)) (lf 2056435)) (node (node (lf 82209907429036952849072136) (lf 774711499381112872) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515577) (lf 8043618185729653817398) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 15570108442) (lf 135804653068487) (lf 135804653068487)) (lf 16846250203)) (node (node (lf 33537051025421) (lf 7379409281792660979736) (lf 33537051025421) (lf 33537051025421)) (node (lf 516157) (lf 15570108449) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 137452107808836) (lf 14832803997) (lf 14832803997)) (lf 3490065)) (node (node (lf 57727112224777) (lf 6641539521041959993372) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 7305586270103599759372) (lf 128106595147913) (lf 128106595147913)) (lf 16846282987) (lf 3342661))) (node (node (node (lf 24740957921293) (lf 3277179) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686381) (lf 7822320294045380313118) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970819895490) (lf 135249460641806) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 139104664330421)) (node (node (lf 14295670941) (lf 1080962874132160564) (lf 14295670941) (lf 14295670941)) (node (lf 16711622825) (lf 88520216551438) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 9224254832549881741348) (lf 5973385241) (lf 5973385241)) (lf 139104664527069)) (node (node (lf 52231030431771) (lf 7600815246673852039192) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 9224002615577585745928) (lf 1515697) (lf 1515697)) (node (lf 1827031) (lf 9002956972751445442630) (lf 1827031) (lf 1827031)) (lf 3293467)) (node (node (lf 128104447385737) (lf 6862963500321660567580) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124497688531337228) (lf 8781388846397831544844) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 139104396091597) (lf 3195219))) (node (node (node (lf 918828892453732493) (lf 963877532305375248) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443187381) (lf 6715425583125804515368) (lf 16443187381) (lf 16443187381)) (node (lf 16443416787) (lf 9076536757075279380502) (lf 16443416787) (lf 16443416787)) (lf 136905775308983)) (node (node (lf 118209782161559) (lf 1080981571400237142) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074909) (lf 1107974028549603342) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 8560235096289913225252) (lf 67626206978075) (lf 67626206978075)) (lf 1056881)) (node (node (lf 1319071) (lf 7895990173451506008088) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 8781388844198808289288) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 135255768875116) (lf 1827025) (lf 1827025)) (lf 3227943)) (node (node (lf 7315234829) (lf 9150422815860589019164) (lf 7315234829) (lf 7315234829)) (node (lf 61028197523471) (lf 8707754992490189996044) (lf 61028197523471) (lf 61028197523471)) (lf 132507192090799) (lf 3375457)))) (node (node (node (node (lf 13745036271621) (lf 3244397) (lf 13745036271621) (lf 13745036271621)) (node (lf 7449468943) (lf 9150341752166807830558) (lf 7449468943) (lf 7449468943)) (node (lf 5436465229) (lf 6051207674188580175886) (lf 5436465229) (lf 5436465229)) (lf 1085498367919587504)) (node (node (lf 783713206245908618) (lf 837756396606275614) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639127) (lf 8043618180232095678508) (lf 12416639127) (lf 12416639127)) (node (lf 119311441748167) (lf 9076743922658138800150) (lf 119311441748167) (lf 119311441748167)) (lf 2056315)) (node (node (lf 50029859676187) (lf 6198808653873847435288) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309023) (lf 11006910500) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 135251071254566) (lf 6241820749) (lf 6241820749)) (lf 3227913)) (node (node (lf 161631833489447) (lf 7600959361861928157208) (lf 161631833489447) (lf 161631833489447)) (node (lf 44535120437257) (lf 8560235080896750436360) (lf 44535120437257) (lf 44535120437257)) (lf 1621361843598065704) (lf 3350935))) (node (node (node (lf 900812294652559497) (lf 3277175) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288719377) (lf 6863008537417445982238) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 9224110705267177717774) (lf 16174948497) (lf 16174948497)) (lf 68727597867061)) (node (node (lf 114908697059465) (lf 918826688061136936) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639541) (lf 8043681238323460374586) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 16509747226) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9298289549712696230074)) (node (node (lf 10478164998020239958042) (lf 7895918115857467949080) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 499769) (lf 16510099574) (lf 499769) (lf 499769)) (node (lf 1826911) (lf 8781713136357328388164) (lf 1826911) (lf 1826911)) (lf 3227927)) (node (node (lf 101716168335525) (lf 7526983236581629083676) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 8781325796003048243212) (lf 119310502109321) (lf 119310502109321)) (lf 68727060930605) (lf 3260743))) (node (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856885) (lf 9298059819944828796958) (lf 12550856885) (lf 12550856885)) (node (lf 64327672045651) (lf 8781596013080202592270) (lf 64327672045651) (lf 64327672045651)) (lf 1135041812513849524)) (node (node (lf 14228553884) (lf 981886979388497978) (lf 14228553884) (lf 14228553884)) (node (lf 4228341787) (lf 725162012505718792) (lf 4228341787) (lf 4228341787)) (node (lf 14564384969) (lf 8707755005684329529380) (lf 14564384969) (lf 14564384969)) (lf 1139548160517701820)) (node (node (lf 122606218043535) (lf 8855193843688383250456) (lf 122606218043535) (lf 122606218043535)) (node (lf 1597507) (lf 8559928836122088685576) (lf 1597507) (lf 1597507)) (node (lf 1826975) (lf 8781713137456840015942) (lf 1826975) (lf 1826975)) (lf 3473693)) (node (node (lf 8560118009301034123428) (lf 8043564128240474112028) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724033677) (lf 91268860657676) (lf 114912724033677) (lf 114912724033677)) (lf 1135039063399416012) (lf 3342675))) (node (node (node (lf 43433863553039) (lf 1134986279256612880) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482917) (lf 7379517376979811090472) (lf 1482917) (lf 1482917)) (node (lf 134705007206597) (lf 7748380190965030502422) (lf 134705007206597) (lf 134705007206597)) (lf 2039929)) (node (node (lf 117659959230615) (lf 1135043453861691459) (lf 117659959230615) (lf 117659959230615)) (node (lf 8389107741) (lf 1062938032812687382) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 9224317882944665042980) (lf 67626072694811) (lf 67626072694811)) (lf 3219847)) (node (node (lf 1351717) (lf 6715425574329711493144) (lf 1351717) (lf 1351717)) (node (lf 116561924366530) (lf 8781397851398063046664) (lf 116561924366530) (lf 116561924366530)) (node (lf 1810593) (lf 137454926381166) (lf 1810593) (lf 1810593)) (lf 3424553)) (node (node (lf 130304007577765) (lf 8043708243428550230044) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920488879407095822) (lf 9224263826554996965388) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 16040943823) (lf 3490145))))) (node (node (node (node (node (lf 548875) (lf 3228003) (lf 548875) (lf 548875)) (node (lf 130304812884109) (lf 9298140883638609985564) (lf 130304812884109) (lf 130304812884109)) (node (lf 131406606491847) (lf 134149814779916) (lf 131406606491847) (lf 131406606491847)) (lf 1974385)) (node (node (lf 9961448981879765196810) (lf 878300893584719896) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12685058213) (lf 7379535391378320605224) (lf 12685058213) (lf 12685058213)) (node (lf 65426915254355) (lf 9224254824853300346902) (lf 65426915254355) (lf 65426915254355)) (lf 66528306077753)) (node (node (lf 10330428900450345598984) (lf 8043483056850111528976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685058221) (lf 91270269943834) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051474) (lf 108862791794726) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3293443)) (node (node (lf 1315079681179164676) (lf 7527091320773662916632) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 118211393167559) (lf 9076680864566774104072) (lf 118211393167559) (lf 118211393167559)) (node (lf 2900034) (lf 9224444021117626990696) (lf 2900034) (lf 2900034)) (lf 3244331))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403519221903) (lf 8043555122140730982430) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436416017) (lf 882783596853805070) (lf 5436416017) (lf 5436416017)) (lf 16846332147)) (node (node (lf 1187857) (lf 954849988058832926) (lf 1187857) (lf 1187857)) (node (lf 16577454263) (lf 8043681231726390607918) (lf 16577454263) (lf 16577454263)) (node (lf 135804250415255) (lf 1071946878649925658) (lf 135804250415255) (lf 135804250415255)) (lf 16980599027)) (node (node (lf 50029859659787) (lf 8043483061248158040088) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564859) (lf 13154656324) (lf 1564859) (lf 1564859)) (node (lf 8389369885) (lf 8781541999571487998020) (lf 8389369885) (lf 8389369885)) (lf 3293453)) (node (node (lf 11678318759) (lf 8043708241229526974488) (lf 11678318759) (lf 11678318759)) (node (lf 114912455614661) (lf 8781695088973470040072) (lf 114912455614661) (lf 114912455614661)) (lf 136355549880520) (lf 3506497))) (node (node (node (lf 122891) (lf 3449251) (lf 122891) (lf 122891)) (node (lf 7583703057) (lf 7822257243650597011486) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157712302146) (lf 8781541969884674048014) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 1675407238955171892)) (node (node (lf 7674566190327676371080) (lf 1116985074618228776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639145) (lf 8855419042361449857082) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 7231871364596804927524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329366077)) (node (node (lf 990895282853224588) (lf 6346436649659320827928) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564861) (lf 6051162634893771505672) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 129755660517446) (lf 6376054815) (lf 6376054815)) (lf 3424537)) (node (node (lf 101716168335497) (lf 8855148809891132719132) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 945832893064888332) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1639371844329504812) (lf 3457357))) (node (node (node (lf 95118293049483) (lf 684626312694005776) (lf 95118293049483) (lf 95118293049483)) (node (lf 16241868980) (lf 8043744273325080887326) (lf 16241868980) (lf 16241868980)) (node (lf 119311307530437) (lf 9224480000436622770190) (lf 119311307530437) (lf 119311307530437)) (lf 205616728432694)) (node (node (lf 47832447000599) (lf 1135017065582231619) (lf 47832447000599) (lf 47832447000599)) (node (lf 137451705696443) (lf 725157614727577612) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368537) (lf 115459727441956) (lf 14564368537) (lf 14564368537)) (lf 137455464202462)) (node (node (lf 999903581619609742) (lf 6641611576436974796824) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630403) (lf 7748308125674411048968) (lf 1630403) (lf 1630403)) (node (lf 761937) (lf 135254024044626) (lf 761937) (lf 761937)) (lf 3195173)) (node (node (lf 163830319906826) (lf 7379535384781250838556) (lf 163830319906826) (lf 163830319906826)) (node (lf 990906280989720716) (lf 8707745985290935238668) (lf 990906280989720716) (lf 990906280989720716)) (lf 1957999) (lf 3424599)))) (node (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 1062952877965025420) (lf 6715371534432717832222) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1071978771065200838) (lf 8707809035685718540300) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 111225898279995991730552880)) (node (node (lf 87420906365067) (lf 837755297094647836) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508519) (lf 7896107275837910876200) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232641470487) (lf 127553416003606) (lf 52232641470487) (lf 52232641470487)) (lf 113643749955257345633878072)) (node (node (lf 10268893321) (lf 6715371526736136437776) (lf 10268893321) (lf 10268893321)) (node (lf 16980091053) (lf 1056794) (lf 16980091053) (lf 16980091053)) (node (lf 137453719216338) (lf 8781541983078813581350) (lf 137453719216338) (lf 137453719216338)) (lf 3416479)) (node (node (lf 98967590600869) (lf 8043600154838469885976) (lf 98967590600869) (lf 98967590600869)) (node (lf 117661570228418) (lf 115457848393736) (lf 117661570228418) (lf 117661570228418)) (lf 1908841) (lf 3457325))) (node (node (node (lf 92919001391241) (lf 3539313) (lf 92919001391241) (lf 92919001391241)) (node (lf 855780697969049742) (lf 7600842271570151194654) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948559) (lf 1107963581577773070) (lf 16174948559) (lf 16174948559)) (lf 16577880275)) (node (node (lf 26939175837705) (lf 1080950779504255006) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015642742935) (lf 7822320306140008218676) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 1062957271447273498) (lf 135804116164807) (lf 135804116164807)) (lf 139105067163867)) (node (node (lf 10404368998033204142090) (lf 6641539518842936737816) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819226783) (lf 14093533217) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 130855037943876) (lf 14832853149) (lf 14832853149)) (lf 3293455)) (node (node (lf 22542605918217) (lf 6198817663272125448220) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 8559928838321111941132) (lf 128107132035271) (lf 128107132035271)) (lf 1117024664621220008) (lf 3195205))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 9150422816960100646942) (lf 16174686383) (lf 16174686383)) (node (lf 8929206034056162730178) (lf 129751902421006) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 139104933028053)) (node (node (lf 12147990681) (lf 900827139535339566) (lf 12147990681) (lf 12147990681)) (node (lf 12416622745) (lf 9150548940839411433544) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 107763145932836) (lf 5973401625) (lf 5973401625)) (lf 114852675792886373586534460)) (node (node (lf 52228882915351) (lf 6862945483724127797272) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 7748263089678137262088) (lf 1548473) (lf 1548473)) (node (lf 1827035) (lf 137452242026566) (lf 1827035) (lf 1827035)) (lf 3195163)) (node (node (lf 128104984289445) (lf 6862945485923151052828) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551661581) (lf 90169349013516) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639757) (lf 3457359))) (node (node (node (lf 774704907479523466) (lf 927820693310562320) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1387141674337476644) (lf 6641611585233067819048) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14832804051) (lf 7305649325995941199894) (lf 14832804051) (lf 14832804051)) (lf 136905775538359)) (node (node (lf 1252047979033067543) (lf 1080980466318344259) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124061) (lf 10805690382) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 134151425392676) (lf 1794139) (lf 1794139)) (lf 135255903944894)) (node (node (lf 270365) (lf 7527055291976643887128) (lf 270365) (lf 270365)) (node (lf 11953832472922519257092) (lf 7231862342004387381256) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 106390194915959185433296928) (lf 134155988795496) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326245)) (node (node (lf 4094009381) (lf 7896044218846057807900) (lf 4094009381) (lf 4094009381)) (node (lf 8707854109071898083468) (lf 108861046964236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 201218077605934) (lf 3440987)))) (node (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 3154436111) (lf 7822176178857304195102) (lf 3154436111) (lf 3154436111)) (node (lf 8781650092566125265038) (lf 8707908114877520871436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192107185)) (node (node (lf 113810124972175) (lf 1080949679992627228) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424633159703) (lf 7896161319033439420456) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907479) (lf 135249997512726) (lf 65427317907479) (lf 65427317907479)) (lf 1121531563521802424)) (node (node (lf 7969822190145161576584) (lf 7600842263873569800208) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 882795697723179044) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 129753513033766) (lf 6241869901) (lf 6241869901)) (lf 3547567)) (node (node (lf 1368103) (lf 7600896311467144855576) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 134149546344456) (lf 57729796874311) (lf 57729796874311)) (lf 66527500509225) (lf 3391797))) (node (node (node (lf 109961364504713) (lf 3162487) (lf 109961364504713) (lf 109961364504713)) (node (lf 8781505959783715618958) (lf 7379508364282998194206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 7748371179367729233934) (lf 14027432081) (lf 14027432081)) (lf 1990867)) (node (node (lf 82209907429036952849055752) (lf 783718698635870248) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655861) (lf 7822320307239519846454) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 15838576666) (lf 122609976533143) (lf 122609976533143)) (lf 16846250171)) (node (node (lf 51129237069837) (lf 7526983234382605828120) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 15570575464) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 8560235113882099269700) (lf 16980353229) (lf 16980353229)) (lf 3522833)) (node (node (lf 89464347826477860678582280) (lf 6715326497336932417564) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 82472767504396) (lf 128107132035269) (lf 128107132035269)) (lf 137454927315179) (lf 3162439))) (node (node (node (lf 42333143965709) (lf 3342715) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879653521) (lf 7896107270340352737310) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970954113218) (lf 137448483930126) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1135043461982863572)) (node (node (lf 12080873624) (lf 1135006070465912884) (lf 12080873624) (lf 12080873624)) (node (lf 16711622809) (lf 10805583898) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 108862657576996) (lf 5973286937) (lf 5973286937)) (lf 1139548161054703836)) (node (node (lf 34636696838159) (lf 7822176175558769311768) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515681) (lf 5534662808028219293704) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 9076743949046417866822) (lf 14967038111) (lf 14967038111)) (lf 3326235)) (node (node (lf 128104984289417) (lf 8043555121041219354652) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249124504285802504204) (lf 9002749775282748817420) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 139104396091565) (lf 3227987))) (node (node (node (lf 1171471) (lf 981863889644314640) (lf 1171471) (lf 1171471)) (node (lf 12685058213) (lf 7379508369780556333096) (lf 12685058213) (lf 12685058213)) (node (lf 134704738771141) (lf 9224110709665224228886) (lf 134704738771141) (lf 134704738771141)) (lf 16577880279)) (node (node (lf 118209782210711) (lf 1135026961187029059) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 1125988427059118094) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195859) (lf 8707809048879858073636) (lf 67626341195859) (lf 67626341195859)) (lf 3162371)) (node (node (lf 1319069) (lf 8043564126041450856472) (lf 1319069) (lf 1319069)) (node (lf 954875284611965122) (lf 9224110701968642834440) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1826977) (lf 137454792163436) (lf 1826977) (lf 1826977)) (lf 3260711)) (node (node (lf 59926403915789) (lf 9297996768450533867548) (lf 59926403915789) (lf 59926403915789)) (node (lf 61029271330831) (lf 8781541968785162420236) (lf 61029271330831) (lf 61029271330831)) (lf 16175194319) (lf 3408225)))) (node (node (node (node (lf 22541129293829) (lf 3211631) (lf 22541129293829) (lf 22541129293829)) (node (lf 61026049777679) (lf 9297915704756752678942) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 82472901722126) (lf 5436465225) (lf 5436465225)) (lf 1085498367919390896)) (node (node (lf 927828394321764490) (lf 878304192522305566) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16577405111) (lf 7600878309163263246382) (lf 16577405111) (lf 16577405111)) (node (lf 135804250415315) (lf 9076861016248450646038) (lf 135804250415315) (lf 135804250415315)) (lf 68727731871803)) (node (node (lf 32437539397643) (lf 6420169582758764707864) (lf 32437539397643) (lf 32437539397643)) (node (lf 4228243487) (lf 1098968479837356068) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 137450094542886) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 161631833538599) (lf 9150485864056349065240) (lf 161631833538599) (lf 161631833538599)) (node (lf 48933166948361) (lf 8781596009781667708936) (lf 48933166948361) (lf 48933166948361)) (lf 136905372803273) (lf 3375425))) (node (node (node (lf 1138699) (lf 3309943) (lf 1138699) (lf 1138699)) (node (lf 7583703087) (lf 8043600158137004769310) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 91268994875406) (lf 1728595) (lf 1728595)) (lf 66528305913909)) (node (node (lf 97316510998665) (lf 927833887450095656) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825541145) (lf 8043699252721969889338) (lf 3825541145) (lf 3825541145)) (node (lf 8191327264458147414166) (lf 16778215450) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072701)) (node (node (lf 85837127663781805736280076) (lf 8043492068447412797464) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 16778535034) (lf 499761) (lf 499761)) (node (lf 6376087639) (lf 9076861041537218084932) (lf 6376087639) (lf 6376087639)) (lf 3277079)) (node (node (lf 92919941079177) (lf 7600770212876601507868) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 738667307118837772) (lf 128106595131529) (lf 128106595131529)) (lf 62129722466349) (lf 3293511))) (node (node (node (lf 81000834017453136196747268) (lf 3473789) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16308953269) (lf 8043699237328807100446) (lf 16308953269) (lf 16308953269)) (node (lf 64327135158341) (lf 9002956941965119864846) (lf 64327135158341) (lf 64327135158341)) (lf 1135043461982617780)) (node (node (lf 116560313417880) (lf 981891933633462330) (lf 116560313417880) (lf 116560313417880)) (node (lf 67624193450011) (lf 10805641224) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885015) (lf 8781541981979301953572) (lf 16711885015) (lf 16711885015)) (lf 1139544861982818492)) (node (node (lf 122608365592719) (lf 9150341748868272947224) (lf 122608365592719) (lf 122608365592719)) (node (lf 565315) (lf 9076437670186895654920) (lf 565315) (lf 565315)) (node (lf 778333) (lf 127557442535506) (lf 778333) (lf 778333)) (lf 3490077)) (node (node (lf 8560118009301034123400) (lf 6862999529118679597084) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960629957) (lf 8781397853597086302220) (lf 130306960629957) (lf 130306960629957)) (lf 1135039063399415980) (lf 3391829))) (node (node (node (lf 25840603750411) (lf 711652308504789016) (lf 25840603750411) (lf 25840603750411)) (node (lf 16443154597) (lf 7600878305864728363048) (lf 16443154597) (lf 16443154597)) (node (lf 14832804037) (lf 9076545764274534137878) (lf 14832804037) (lf 14832804037)) (lf 66528440393833)) (node (node (lf 963870386419859607) (lf 6715299469142098378768) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107381) (lf 1071945232067444758) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844770185298) (lf 9224471005331995918372) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3227907)) (node (node (lf 24741763391493) (lf 7379508360984463310872) (lf 24741763391493) (lf 24741763391493)) (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 137455329034356) (lf 1777873) (lf 1777873)) (lf 3457321)) (node (node (lf 130304007577741) (lf 8043735265026314502172) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929432590) (lf 115458116829196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040943791) (lf 3514795))))) (node (node (node (node (node (lf 141841429250052) (lf 3260771) (lf 141841429250052) (lf 141841429250052)) (node (lf 846773498580074636) (lf 6346436652957855711262) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 135249326424076) (lf 122609439662223) (lf 122609439662223)) (lf 62129856946281)) (node (node (lf 9961593097067841052682) (lf 927848735823216664) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16443220149) (lf 7600896320263237877800) (lf 16443220149) (lf 16443220149)) (node (lf 48934106587159) (lf 108861718052886) (lf 48934106587159) (lf 48934106587159)) (lf 113643749955258445950943320)) (node (node (lf 10330573028833030774806) (lf 6862900443329807499280) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685058205) (lf 107762944606234) (lf 12685058205) (lf 12685058205)) (node (lf 122060556427474) (lf 7748524314949199642662) (lf 122060556427474) (lf 122060556427474)) (lf 3318163)) (node (node (lf 1315079681447600132) (lf 7600878297068635340824) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 963883583378350274) (lf 108860778528776) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1990891) (lf 9224480052113669275756) (lf 1990891) (lf 1990891)) (lf 3260715))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 40134926016521) (lf 40134926016521)) (node (lf 131404458746023) (lf 6715398556030482104350) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965201) (lf 891790796242763790) (lf 7583965201) (lf 7583965201)) (lf 16443662547)) (node (node (lf 9346855575561) (lf 963877533244899358) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282290327) (lf 9150485876150976970798) (lf 12282290327) (lf 12282290327)) (node (lf 122609976631495) (lf 11140382746) (lf 122609976631495) (lf 122609976631495)) (lf 16980599019)) (node (node (lf 50031738740763) (lf 6198817661073102192664) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 13154394180) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 115461874925636) (lf 14832853205) (lf 14832853205)) (lf 3162383)) (node (node (lf 12215189671) (lf 9150512885654113337368) (lf 12215189671) (lf 12215189671)) (node (lf 119310502125765) (lf 9224434961141814099976) (lf 119310502125765) (lf 119310502125765)) (lf 136355549880488) (lf 3522881))) (node (node (node (lf 221195) (lf 3473785) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 7896044219945569435678) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846519874) (lf 9224263827654508593166) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 139104933028083)) (node (node (lf 7674638256168252850316) (lf 1134999473396146216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 9150566947541339553850) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 91270471270436) (lf 1777753) (lf 1777753)) (lf 114852675792889672658419772)) (node (node (lf 1302559) (lf 6420223625954293252120) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 7231754255613330292744) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 130855172161606) (lf 6375989279) (lf 6375989279)) (lf 3473689)) (node (node (lf 128105521160359) (lf 9150296715071022415900) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 6125057699778824273932) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1639378441399271468) (lf 3490125))) (node (node (node (lf 112710479093899) (lf 711647910458277904) (lf 112710479093899) (lf 112710479093899)) (node (lf 16241868982) (lf 8855419026968287068190) (lf 16241868982) (lf 16241868982)) (node (lf 14564368595) (lf 738672804676976662) (lf 14564368595) (lf 14564368595)) (lf 1684412239320891446)) (node (node (lf 47832447049751) (lf 1117004865827602499) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 738678858970333196) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 127554355527716) (lf 16711885001) (lf 16711885001)) (lf 137455464202430)) (node (node (lf 8191210140627843072142) (lf 6715398552731947221016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728707) (lf 882780298318921736) (lf 1728707) (lf 1728707)) (node (lf 1056861) (lf 137453047332946) (lf 1056861) (lf 1056861)) (lf 3227941)) (node (node (lf 163831125213194) (lf 7527109337371195686940) (lf 163831125213194) (lf 163831125213194)) (node (lf 1062963875027648652) (lf 8781532961585907662860) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 201218144985166) (lf 3539287)))) (node (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763625100) (lf 6862945487022662680606) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 999913480378695822) (lf 8781596011980690964492) (lf 999913480378695822) (lf 999913480378695822)) (lf 111225898279994892218925104)) (node (node (lf 96216999387275) (lf 878304192388087836) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508503) (lf 8043681228427855724584) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 129752439291926) (lf 65426781003847) (lf 65426781003847)) (lf 136905775554793)) (node (node (lf 12416393367) (lf 7600833256674315042832) (lf 12416393367) (lf 12416393367)) (node (lf 16980091037) (lf 115459526115354) (lf 16980091037) (lf 16980091037)) (node (lf 137453853434066) (lf 9076689888258703278118) (lf 137453853434066) (lf 137453853434066)) (lf 3449251)) (node (node (lf 11544101029) (lf 9150404799263056248856) (lf 11544101029) (lf 11544101029)) (node (lf 1646665) (lf 127552476479496) (lf 1646665) (lf 1646665)) (lf 66528037642313) (lf 3506477))) (node (node (node (lf 110512261177481) (lf 3178869) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176731410598) (lf 7895990176750040891422) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448465) (lf 7231862345302922264590) (lf 14027448465) (lf 14027448465)) (lf 2023667)) (node (node (lf 44533509398537) (lf 1116979577060089886) (lf 44533509398537) (lf 44533509398537)) (node (lf 135801968320663) (lf 7896107282434980642868) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 13288128538) (lf 118211661586583) (lf 118211661586583)) (lf 139105067163835)) (node (node (lf 10404369013426501148682) (lf 6715326495137909162008) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564847) (lf 14094180434) (lf 1564847) (lf 1564847)) (node (lf 14832804045) (lf 134153572876356) (lf 14832804045) (lf 14832804045)) (lf 3440913)) (node (node (lf 57727112241189) (lf 6346391615862070296604) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 6051207673089068548108) (lf 114912455614601) (lf 114912455614601)) (lf 16040960235) (lf 3260741))) (node (node (node (lf 15944059559941) (lf 3219847) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879686313) (lf 9297996769550045495326) (lf 11879686313) (lf 11879686313)) (node (lf 981902380739748034) (lf 130851414065166) (lf 981902380739748034) (lf 981902380739748034)) (lf 139104933028021)) (node (node (lf 14295474329) (lf 1116988373153112110) (lf 14295474329) (lf 14295474329)) (node (lf 16711622837) (lf 9150566962934502342742) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 8781532974780047196196) (lf 5973385289) (lf 5973385289)) (lf 139105067245805)) (node (node (lf 34636696870927) (lf 7379454317788934766616) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 8707493781512778776584) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 8560235114981610897478) (lf 14967070879) (lf 14967070879)) (lf 3244315)) (node (node (lf 101716168319113) (lf 7379454319987958022172) (lf 101716168319113) (lf 101716168319113)) (node (lf 59929625468941) (lf 7748371178268217606156) (lf 59929625468941) (lf 59929625468941)) (lf 139104127639725) (lf 3539279))) (node (node (node (lf 918820095555379338) (lf 954842291477438480) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11363716799950966136868) (lf 7600842277067709333544) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704470319301) (lf 90170020102166) (lf 134704470319301) (lf 134704470319301)) (lf 16712130775)) (node (node (lf 1252047979033116695) (lf 1135023662652096579) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107771) (lf 1062938032275816462) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978131) (lf 135250937036836) (lf 67626206978131) (lf 67626206978131)) (lf 1056893)) (node (node (lf 270361) (lf 7600842268271616311320) (lf 270361) (lf 270361)) (node (lf 11953868501719538221060) (lf 90169080578056) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1827037) (lf 135255500439656) (lf 1827037) (lf 1827037)) (lf 3162407)) (node (node (lf 3020201997) (lf 8043618171436002656284) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 7748524300655548481548) (lf 1695823) (lf 1695823)) (lf 16175194347) (lf 3539291)))) (node (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 7895963155152276619294) (lf 7449468967) (lf 7449468967)) (node (lf 1071978770998018190) (lf 9003083041655174840332) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 132507192074449)) (node (node (lf 113811198713999) (lf 783713201077731358) (lf 113811198713999) (lf 113811198713999)) (node (lf 11437512784544570728470) (lf 8043744278822639026216) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65426780905495) (lf 8560235088593331830806) (lf 65426780905495) (lf 65426780905495)) (lf 1121531562716496056)) (node (node (lf 17044376608779) (lf 8043618164838932889616) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228341791) (lf 11006148641) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 130853024677926) (lf 8389369947) (lf 8389369947)) (lf 3178761)) (node (node (lf 1324087980348211239) (lf 7896044216647034552344) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57730333745223) (lf 135249057988616) (lf 57730333745223) (lf 57730333745223)) (lf 1621361844068098088) (lf 3424565))) (node (node (node (lf 109962438246537) (lf 3211639) (lf 109962438246537) (lf 109962438246537)) (node (lf 1071961176664227982) (lf 7896017198347805163550) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948553) (lf 8560027918612425900046) (lf 16174948553) (lf 16174948553)) (lf 2007157)) (node (node (lf 79724190736521) (lf 900812289283219496) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655833) (lf 9150485880549023481910) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068439) (lf 15972810778) (lf 135804653068439) (lf 135804653068439)) (lf 16846119099)) (node (node (lf 10478020867438799962124) (lf 7600770210677578252312) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516145) (lf 15570313320) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 8707908145663846449220) (lf 14832738461) (lf 14832738461)) (lf 3162391)) (node (node (lf 89464347826477860678565896) (lf 6862900449926877265948) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455598217) (lf 7748308127873434304524) (lf 114912455598217) (lf 114912455598217)) (lf 1941613) (lf 3211591))) (node (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686377) (lf 8043681222930297585694) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 8560235084195285319694) (lf 1744981) (lf 1744981)) (lf 1135043461982863540)) (node (node (lf 14228357272) (lf 837769590745808950) (lf 14228357272) (lf 14228357272)) (node (lf 1531963) (lf 134151224172660) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 7748524313849688014884) (lf 8120901657) (lf 8120901657)) (lf 1139548161054703804)) (node (node (lf 52228882882575) (lf 7895963151853741735960) (lf 52228882882575) (lf 52228882882575)) (node (lf 1450145) (lf 6051171642093026263048) (lf 1450145) (lf 1450145)) (node (lf 1827023) (lf 8707908146763358076998) (lf 1827023) (lf 1827023)) (lf 3391773)) (node (node (lf 128105521160329) (lf 9297933718055750565916) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114897932) (lf 9224110704167666089996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057627309) (lf 3277139))) (node (node (node (lf 25840603766799) (lf 1080943082922860560) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548469) (lf 7600869298665473605672) (lf 1548469) (lf 1548469)) (node (lf 14564368581) (lf 7305658333195195957270) (lf 14564368581) (lf 14564368581)) (lf 16577650871)) (node (node (lf 100066162573463) (lf 1117024657037197379) (lf 100066162573463) (lf 100066162573463)) (node (lf 4094009373) (lf 10805755926) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905947) (lf 9002956954059747770404) (lf 52232909905947) (lf 52232909905947)) (lf 3187075)) (node (node (lf 1319065) (lf 9150368770466037219352) (lf 1319065) (lf 1319065)) (node (lf 112163609419970) (lf 91268592222216) (lf 112163609419970) (lf 112163609419970)) (node (lf 1810649) (lf 134156391448686) (lf 1810649) (lf 1810649)) (lf 3309863)) (node (node (lf 90673421238059478307602444) (lf 8043681221830785957916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920488879407095878) (lf 9002902897670079692812) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 16175194287) (lf 3440993)))) (node (node (node (node (lf 40133315338245) (lf 3244399) (lf 40133315338245) (lf 40133315338245)) (node (lf 91277957943850287122137102) (lf 6862963501421172195358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465169) (lf 7748308128972945932302) (lf 5436465169) (lf 5436465169)) (lf 1085498367650955440)) (node (node (lf 927837190414786698) (lf 900806791725080606) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 101717107859607) (lf 8043618181331607306286) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 882795691481792538) (lf 119311441748119) (lf 119311441748119)) (lf 207816020156474)) (node (node (lf 50029725442059) (lf 6862891440528599253016) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819325111) (lf 11141390374) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 9076743931454231822374) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 100617059377319) (lf 9298059816646293913624) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 9002956938666584981512) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803241) (lf 3408193))) (node (node (node (lf 1812045835) (lf 3342711) (lf 1812045835) (lf 1812045835)) (node (lf 3288702993) (lf 7379535385880762466334) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 107761669537806) (lf 50033618231379) (lf 50033618231379)) (lf 68727329169461)) (node (node (lf 114908697043081) (lf 963862685005930536) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639529) (lf 8043708259921224646714) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571222) (lf 1044950569250865178) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727732084845)) (node (node (lf 10478164998020239958028) (lf 8855148807692109463576) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 466993) (lf 1108000967859552338) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 9076870048736472842308) (lf 6376087631) (lf 6376087631)) (lf 3293463)) (node (node (lf 128104447402149) (lf 7822131141761518780444) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 882782497342177292) (lf 128107132035209) (lf 128107132035209)) (lf 68726792233005) (lf 3342663))) (node (node (node (lf 86321394720907) (lf 3506557) (lf 86321394720907) (lf 86321394720907)) (node (lf 12483739828) (lf 7896134291938117009438) (lf 12483739828) (lf 12483739828)) (node (lf 102762974726248130400632900) (lf 9076743918260092289038) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023543)) (node (node (lf 1237015) (lf 954873077803057219) (lf 1237015) (lf 1237015)) (node (lf 8254873627) (lf 1071945231127920648) (lf 8254873627) (lf 8254873627)) (node (lf 14564384921) (lf 9002902910864219226148) (lf 14564384921) (lf 14564384921)) (lf 16846348527)) (node (node (lf 855771900802154638) (lf 9297915701458217795608) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 581699) (lf 6051207670890045292552) (lf 581699) (lf 581699)) (node (lf 778329) (lf 129756465823826) (lf 778329) (lf 778329)) (lf 3359007)) (node (node (lf 8560118009301034107016) (lf 8043591149838238384156) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793800333) (lf 107761535320076) (lf 121509793800333) (lf 121509793800333)) (lf 1080994218401956012) (lf 3424597))) (node (node (node (lf 43432789794827) (lf 878288798956634136) (lf 43432789794827) (lf 43432789794827)) (node (lf 2007221) (lf 7822239234749645635624) (lf 2007221) (lf 2007221)) (node (lf 16443416773) (lf 107762206408726) (lf 16443416773) (lf 16443416773)) (lf 66528440393817)) (node (node (lf 117659959279767) (lf 7895891089861657165840) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685107373) (lf 1098966829831716886) (lf 12685107373) (lf 12685107373)) (node (lf 12765570287955625000986) (lf 9224480012531250675748) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3252619)) (node (node (lf 29139809902597) (lf 7600869289869380583448) (lf 29139809902597) (lf 29139809902597)) (node (lf 1468216364308684866) (lf 107761266884616) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1777825) (lf 137455463252086) (lf 1777825) (lf 1777825)) (lf 3506473)) (node (node (lf 103915460010125) (lf 8043744272225569259548) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 127552744914956) (lf 131405666967751) (lf 131405666967751)) (lf 131407411798191) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p28455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a434d868705660d1c1a68e0712d2249c16582c5125a24bc2b382e519fd25a61a6834705a238841728a0e914304bc3ea874f90721d3a343c0190036037c4b48149003e003c006801102e202ac00e80e90d0e228416f8a1d864a24c2450c019003625a409880d5143a0bf44504a1d8d36287258acb1506b1287617288a185be24c2343c69b0262037c24484c70aee139427484eb09be386406d88a1142229545298a59068a0d2428f86f104f6077c2c68379143a18dc23187dd0e1a1fd4420856d092a1a1a50ec6d919a218e452d40e98292037c00f801b003a02a40b880750022003400780e9178e0d1c70381311c4a0d4c1a68131059a0b4416a8a111436282c17980db1c56062c5038bc908fa0dcc23f8a1317aa148c31d813f143a1d6c36e87110b6e1e340fb4e2b8322081a700c5a10c412f1e00c800f001a00440b880ab003a006c00f8e0101d2037c4b48e2f026205247158bc701a938e62d885e097af0bdc23e8373126a148c09f875b0e221e340fb85b70b7e1b744a14bc784f62f5c5e38e3785c60a8471ac63304cd38ae09880df0912131c27284e909d6137c06d88a1142229545298a590a3e1bc471a8a2105ee38aa71ac18906f22f22717c1491c5d38ce2d186989c5f04c470c8927126638bc06a892901ae09ec13b8ae717922f5c1ac837304ae24d449f85bd17a238c62d885de9c5f0354716c24f060a062457383589c3304c406f84891c32131c27284e909d6137c5108a5514a6296417b851f0de238ae09f87570eb21c3438787f50fbe121c230456785e6159a714c3730901389e0bb8358934b18ac2c5496980ea05cc0af896902422692712c9271c470b2c06a4e2185da0acc16682d1058e282c50685678626159c1364e1982ee122427284e901b62844709c305049e0d624d2c34b00ea058419685710a9e1564244897500f62692703c17302bd378e2d8858a92d30d2c03a816106460cb42b885590912265403d896899ff283c168893099f71d741a187130f492cf614081bb032128ae06a8b3d01b51c0e5158115125506861b18e0681d30684098814901be006c0078019000603a431786330c6a1c0c67f8cfb092603ac22388039bc61ce2381c27b01aa036c0c882d1167903a670081490036003c0018e13198e1c0c10980e903511c0e0d081490036000c38180e9851603a440187388e07000413382d7025e1d44381878703d1384e0d0814900360004709828b01d21ce437d874d025e0b5c70ac27b04c92cf6272848883c709ec06a41a183c6084c700813101be003c00c81a10c66347459e8cf11c32385270ec5890015385668e8b3d034609ec0dd8e148343078c0908e010292003c0d080091c3a36bc678821b1c2233aa70cc27b1c31385606a8e1501b5387600d800f000207ac7108e1c8343078c0908e010262052400d80a50022003c000806d00de07ac7118e2104ce0bfc666821307c2331c0d082089c4704c4052806d03d604840a4801b0002384c710c28b01d21ce437d878303cd387e1b1800a8e5316cc6ed411582ee13a408a448982ee04520f1c1211c020524007848903c618cc68e8cf1035209ec0c9825f03fe0c8417244898036000414580e90e721bec3c181e883c7078c00485190242052400d80ab02e2003c000826304f62c6c0f487830df61ca439c808b01d60fbc29f848309120e3466a4e1d84ce098c17e8e13198e33c458c82e304e20d6412381a1849e06820f1c1210262052400d80a50022003c000806d03d6078c3c186fb0e7203a4145800b06c616247098ccc9c3705cc191815e9c33036c06a82991c291dc66f187709c2f022c24687b89c1f0bec7074e1589ca0452246c8390e55121e24684870ad9384e13d82629c2316cc2c5438786ca0e1a707c6ef0a4a0d0c09f879f1c1b21643ab4e0b8de61834704c343104e20a43d14e0788e2114a3f4c7d509fb20e442844898922122427e856d0fd2218c3f94e058c5e162a3f1c8630fc51f2643187c89033213440c45c18dee20642e04e038512064a700c01d042a000c6ffcdd10331200e37d8797900616122b3c7950f2e1c34387879f0eb20d0c2b3813e9bfb1dd439ec8210e79379e27d8de68f7b1fc43de4dfb808e37c46d146fd8dfa001a6fcc03d001537de022821503d137d66cc8da29be737143b7470b8e161e2a6f8c7890e0f001c382c7070e0937be38587789bdb1c2c3df4deb8df60d7c3db83829bd3213c3944de786c2123c1c184471bcb1edc6f1c84f0fa537861b88ddf8f561bdc37ac6f5000d37761b0845d1b9d1db6385876c9bb718cc2c5444586c211126eccdc50f01375e6db87d09b4f001c6d381868fb31fc43ec4dd590421f5a6e9c21703c937462c28771109e200a6e7c4451b9b1f5c38188069b9708740ce4dc98c6236fa6e3c1af0335201e40385849b8b21343b14dc390721bf26e0c36708e20dea6dfc3670b1536f63c186fb0ee206626ddc6fb0ee236e6133828b033936de42687aa9b6b012405b809e9b670a2c1334db186e60f8a6d7c27b032536b613f86569b5706146d4c0071b4f1d8c42686f49b4b01240054da3808e07a26d0c8031b3f213c3db4d9d8b0a365c0f4478590721e1237fc6ff1b3720142c24d998b0a365e3c28d95907220126c9cd8b1b2306746c7c7831b1b213c3b84d8b808e085c0f4444186c211026c4c3850785) (q (ReplayFast.packedGroup 6 0x33ee270842b140e01bc668c37307892f5e2a585828e071c0c49b4aad86c6152c5568a1297ab10dc3104bbf8aea0d62583c3730a5e0f9255ac54b08560d2c29485830826103c1d8822703b91c0e03d80790e052ab6293852906f524de49b807712dd296e3cf834292c316146cb81e4923b327c5df8b0703fd073652d8923003e006c0e6891d126601dc197896a923b2f540e68a5b01d20294008800d001e006448e8aad0856035c270834b069201d44b08321064e386464f83c9078a06240df8073046214bc202858292c3334406b491d94b6035c5ea81cd124603a400d80a900220034007801919f62ef45df818905120cbc1a28171123a25845eb8077156933ee06b84e10696029467d8321064e386464f8189051201b40398009086214bc2c183c50902129c1c64e1986920d1423e847f06e601cc0c481d903be08241338e370b42161c36c85da99f70294668ccd104f6327a668c34906e601cc0c481d90542159a5eaca5b01a92f1e30385ea9337039c4c341cd94b6248c00f801b00ea0734499807700f225ac4cd82491597180411941cd94b603a4008800d001e00640e680d4942710ac5098582839b029406b81cd155b09ec5de4967925e01dc4b341cd955a07340394ab580f225ba0e6c4e108620dcc64f83c9160e0a140e68358955b06245818e1283ff07fc1ac4a5b81d2037c008800f0032122427284e914a2296613d80da94ab113c22886310a15294664f836306f2327a50ec36306f128560c481de82c305cc0b04a13874e103a503c3650015264e15889838c5e09924b0c96100f6258a421c7150ffd1e3e4c1897d127e264a3a6c1a704591ce63878842827304e437dc56d0eae21643fa46ab95962ab455a86f104d90c4628983108d5333ec09b43118a7a2f1a074c171015602a400e801b029203a4188807501be0d1c70386a9124e0b4c4a08001001e0b2c49682c5125e1bc449f812b0e9a1bec39c80eb099633fc48c834d05661e3c14986370c7a18ec49c89430a661b643558262927f0c4c136478f82e202ac054801d00360524074831100ea037c1a38e070d52249c165892d12320d541a682f105ea24a44a18539028a019443f800a8d530d341598011001e000416682d1058e0b544d68a0d1416286c0678a150c7a134414982f105d2281c09583d10e9a284c37d851b0e72125407542938de209bc3ca870d0f3e21041a182930d110c4618886a906920d140a4801b0032003c006801102e202ac054801d003e03a410c8923123224cc49380d3127229444948a55126a287428d8a59127e10dc2d086210b6e1e3a50ec019001e0034008801b003e05c405580a9003a052407482191246246449386a9068a0c44528892905d6287252ac14900360064007801102e202ac054801d003e03a410c892312321aa41a2817510fe2952528c0d3029221fc0c483d106f628d45e443d182ea14dc035814486230064007800d002205c405580a9003a006c00f814901d20864491893301be1aa4496832f0e0601ec49b8349068a24640ba8927062224a417883d1127e155c51081450a6614dc49c8a5912690f462d0819303bd0c4635483450292006c00c800f001a00440b880ab0152007400f80e90432248c48c817514a224e418881450a2214b429b8539127a24d44a18a5b0dde18fc50e869d0d92217438887c507a10c460a4801b12460064007801102e202ac054801d003e03a410c893301be1aa4197870300f624dc48c817502860c4450e4bc7899210fc2b68461162b1fd43eec8590fb90c4621583110656155c497858304da139c37889408ff71c4c3fd856c94b71aa44918019001e00440b880ab0152007400d801f029203a410c82e91439294635483450292006c00c800f002205c405580a9003a007c0748219124624640ba887f0a66051451ac06500151aa60a4801b0032003c006801102e202ac054801d003e03a410c8923123228d41838175124e21fc069893914a224a41ac8257127e1aa452c893514ab14dc52a814494b3146c2de878e94ab019c00546a9803600744938919060e003c006801110fe034c528892905d60be449889430a7209fc35486d894a30c1c1278e2d031201ac1bd8b14946b052400d8019001e00340088171015602a400e801f01d20864491892d1266249c48c8a3505ce0d3c185830f028224a44a18a51126a29541b98939032618fc0ef8bd50b46197252ac1931791294e26384db09ce138449d894112720aec31e851d0929294629085bf0f1f07dc1eb878f0f8f1ff43e34a3582e202a400d814901d20064007800d002202ac00e801f0432248c496891902ea24cc49380df06b2093c12b8249125224fc38182f10de601ec49b85571442051428885330a6e14e449c8935128618fc2df81f70d9a1e34414885c944305d40a1842b0b06138406c4969909e1ce2491c0df00ea057e0b9833102bd159e0d481d884db0ba415a83430ace09b248ec91d00f6248a10cc0df00ea05dc24484c70ae215dc27284e909d6137c0b08a1114aa294c52c89b90de2033451a863d0576086424a851b0a3a294452d830f06b20514188806b14420bc4343c26f0686159e3ca88590f3d125637884630fba1c343fa88410ada12543444219849e0924510870305e209bc3ca870d0f3e08641a140e98292037c00d801d015205c403a800d001e) (ReplayFast.packedGroup 6 0x10ac0ba853309c209b2067c171059a0b4416382d50262055c03c80cf14ea29ec54886f1127e272c54240cf85aa0b1c16882cd0566037c27480cf02aa10ac10c826f056a15441c2893505cd0ad653c8a99152a2a5c37884d10c7a144c343426f81ce2a045398a7f1506144c268863d092905565498a7714fa1bc449f89cb150d04c616a82c705a20b345058a0d14361bc449f89cb19fd034e09b8923003e006c00e80ab02e201d4008801902620554493894f00ee01e44a3895304de220415a80d312aa0c642b8857709b6255c188813912b109be4a4894f085622040ba80df056a09bc4aa8319098e15c426d84e712ae257407382bb0c7a252c24a83270a3a257c1878359082617fc111858b0c5e0ac218cc9550856220410c82e712b20c444ab426f929e138413742b58de20ad44ae42e7885605d42a883850b0610fc1e242b588561bcc4ad8601049a2822137c319129d055606f81710912045406785710aee13ac26f88b915162a4454686f1062204e45474131826e248c074801f0036007405480ab02e201d4008800f003204c40aa893300ee25ac13780d304f62942137c24902ea0cbc1ac832f04920c04187899f0dde1d343c741558032003c00880ab0152007400d801f124604dc098817501be0554183826f056a15c42bb84db09ce138417382490e190b9e03b8171110625cc4bb89710de20c4409c8974856b0ad403b80df02e201d438181f712e6034c17389708d0f15b458a846285cf10ac10c897506221bbc378897912ee193c719426f84de0ad612483070f2909be43f817100ea1c0c13785710aee136c27384e11276250449c86f1062204e449e426f885607dc49d82b512821bc413742b5885638cc32882190c9e24e449e89430dde0c42137c219127a0c440698938843305d435441558032003c00880ab0152007400d801f124604dc09880e902e201d410c815500f21aac34384c709b6139c270892b0f3e2334124817504de262c4d589a9056a1bc431e893f0526265c173891c84df09240ba80e7131e262437882bb04de18f41888359092a263428d8ab513091e7e4d188cd13351a1e12480df110a1a1c48d8921119a1e7a490c551070a248449ac36709791e7e0ba879f131626ac378893f132e0c0448e479f81ce263c137879582ea1c3619783588d5314b45eb426f85761bc4173830f068626443cf863b0e1a1e541374687849205d44668987065e1a1c4d386f1127e1aa44ca488581be22144bf892112572604073897b119b0c9c4664921885615441c284bd0986105431685ff0b15246e124832f0d0d1aae03b817501be05c403a870312ca10ac35584c70ae215dc26d84e709c225cc4bb8971057618f424a851b12da284c1f2806b0326327a355c42b00ee05c403a86ab12ee1bc40fb8973123605d4136491b8a5a14cc4ba831112e107de21581f68d5701dc44185a309961a5c4b980e70ce2259a10cc019001e004405580a9003a006c00f8923026e04c40748075125a0864124832f119a24bc355868712811aae09b81751246006c0548171001e1bc435548cd84921d360cf822c8d5724fc49886a986020d62343c1750b460d640ef830b0325086606f817100ea1c0c4968175043215c42bb8a5312860c3c510814487a3146c1e88934843321fc265821889cb05d4180831f06b1132e21581750aa20e142c183c50a6610fe29b837a843324b40ba821912821bc415d842b1276132c18c89390c7a1254188851117ae24f218cc42b02ea14cc136c5570b050866215887f09ce168c71983c9078e1a5c23f83850c462ab449c893b089a24f421f8b11062104c606f81710912045406680cf0ae215dc27584df026201dc0aa821904921a1c272831904da0ad415d8ab689cb0c9c0cf899284db0c64272826d0de22b340738ab68d0f0c041908e2684db09b435582e9156e18f434344e59562039c55c43199552039c557421982e22a8455188cd154e1bc41888aa50273295428341318262086209bc92301d2007c00d801d015205c40068137056604e418c894f1422273c16682d502aa29d42728a9086330acc16582d105a625f449989211256267209cc13706a60d1c159892301d2006c00e80a902e201d400681390632249c48d807702aa01e44a3895314da1aa4179894905861d32536c42b06a61bc4379895d12b61804504c59d0c3d0c661598075059a0b1c16a831906a60d1c3a649cb869a0d1c4a6c2e5128b18cc131431982e20c6403b815514da272c2728a70863326b45058a1b141a282417986f106321aa2495c15509cb0bcc37886a8839b01ec03c892a827304dc1688e22826f248c07480df003e006c00e80ab02e2003400c81cd026e253c50889cf0912055c26384e509d62a2c548851f0de204e209bc1cd124603a406f801b003a02a40558171014a01d4008800d001e006408a892700ee01e44a3813712a5247619083588f1b18942c5413781be04544938137177a121e13d8190826f037c08a813708560c9c4a580e712ae07de2a88385081d04de06f811512360354581894d05da04dc3ab875b0e1a1c443fa878d01be045448d80d516062534176842b01ae33ec243894500e607dc1b9852f0b6e0f8a243c42b048e24741828069177e0d642388951081e2c3c56a8523070a121c4ab4b0385fa035c13d8b03193e0d641b9824700e5))) (q (q (ReplayFast.packedGroup 6 0x5b409e413b82da04ea1b7c35d06dd0db61ae836c8d131bc434443818dde1b1a0b8c35f070102d60b880b4816305c4058460f8de6183a085c16f0215041e0b78106820b05bc082410982de0422364c6ef0d911b3637786cc8d971bbc365460b8de6182a3cdc7fd0f811d863fe8760800f1e6c00347558f361d523a0c79b0e811c7e3cd871e8ea71fc43a9473f8fe21cfa392c7f10e491c763f8871c8f9b20a43e647c590521f123f2c8450fc91f7e42287de8fd721643f547c390b21f0a406c82110611d464108750901320e440d472390721c8a3ffc84f101d1c6642787188ff3213441747f7909a20322c2c8090b0915b63ff856c8feb1fe42b647f38fee15b23d2c7f50ad91e8e3f9856c86871e941a147098f460d0a003c709000d1be637c800688870d84221444786c2111a1c1c3631b4902ce0b880b282d70d7c1c1415982d6056249cc179127123360b888cc898f1bcc26340d389c2034a0abc17502ad05560b98154928710c458340cb82f2032a062c1790189030e0bc80c2819305e4064437786c60dda063c179018d05160ba814482cf05cc0b3416382e6058a228c36708a1113e1b3844e889b0d9c226437586c60dd21c5c36507150e261b2838888a70d9c229445586ce11520b2c17302c9210e0bc89428e2b0d8c38a477b908a1dea3d3c3430ada210c3d349538c0a180a3b7c7630edd207e18c81828f3b1e741a147a986861ea43d34417809202dc038438d86ca10241c644118b0a365440f4237882e15cc208423184620d2411b48638086254a0e6c35f03991e46431879092f7067c2d349799b3e1d924bbc1ab124125d61af870c92e7010c0a48e168e5b1fc43964971892e0e0a395c8390292010c395808a92db19f4333483b904220ea429c82110a525ae03d80831211259e1af83831b3e1e0a1bfc35f06fd201637b818689fb1afc2c286a109fa2012428c839103d1d8e426876303051bfe6c687ac8d471a8c37f885092cb0674382c0070e0a1dda4b1c585000e1c14404495f854e03fa42ac49112bd1fa635187e9088d1e2e3c586a30f3621524afc35f07061ede00387b7109e1be24aecdcd088d256e6f881e8903b213c40e495985be37d24abc07900f628c24aac5851b420dfa4a9c1490116001c6e1872a92a305b415e810a929f009411f80530bfd1926324858a9293153437645e98bd2164433249478546099c19180f6928710ec12c80c892830c3c36d493f886214a42c1460d8de6183249cc439018d24de32989338a621b62497c2cf0c9e1a52496c2fb0d9524ae2b7857307d124a626d85510856160a3cac56d0f2a05621bdc5d906f504fe0b880550a4604fa493c16d05ee014c09f49238c4e0d9c23984528e630b0426b856d0e62041a0e6c1cd033513460b882c109ae134405949219ba2066a405c80b0b090afe15f81b6923b147c3ab491b90561cce3fe8732919b091421380b091730d941d583768ebb1ff43ae48878c46162a442c62904fe0992441c37307d92206704860e90ff0eac01b485785be079a41bc3ab0069209e292880182da04fa3ebc16f0a4a1e7a3bec8290ef91d5e0b787568e8b21143a247a18f420d0a2ffc16f0bfd1ec63a288450e5d1e6643187988e931ff43a447ab81e612223cfc2fb027d125631d84948e271c4c0b7874902151e563af87f28f1f15b4398c745108a1fda388c7110e611d7e431875e8ef30d8c1bd46f78dee1d8a3abc10b0d5204fa3a6c84f106d0ace159836e8def1bdc37d426f84de110a380c701000d1d2e08680fa8e2f0d8c38b47358b0e195238bc47f06f51c561de837686230c440c2470f8e2a1cd2386cda10b091c0e15983708df720042c246ab8622060a354c75710b21d0a343c711104d17fe05a84d18e5e1c3c3a2810a899736dc3da44c7848a109c307449585ea1b3221fc2fb0a4a1a34366884107a3216442b43199be6066a188c76b05f31fc43d842f18c4e162a173c7150e950ad61b682b38b0a1eac42688008527111c137c0070fae20843804219909a1c5a0fbcdd1033907363bc8ded0701062e25780e882af14b40a241558646059209bc59f0d3104c609882ef05d6275a098c9d305f227d2074c3650719034e2188cd0819f1bec09f406b803e006c00e80a9015605c403a8011001e00640748923026e05d406982b3019e04c4493894f00ee01e44a3895314da10ac0aa89550632131c2b8857709b6139c4ab895d01ce252c16189490c7a125428d895114260f94035818b193d055621581750a6613842c1855112ae039c4a58353068e0a641164131819e05c403a82cb058a0b4c09881cd00f205544ce86f113961e3a0aac15502ae0d4c1a38aca82af0b4c16282cb06a60d341a382b3110e25fc4c389a71342134431e829305e2055c4b1415585a60b1416580df09c207dc10c8921131626044d586f1127e05544cb421985a60b14165897f130e269c378893f02aa26520fbc4e10a660b140ba80e7130e10ac13641cd85a60b141658171125a24bc4a086f1127e055467f4157845a06ec103806b06f6327a0aac2c50596272a098c2c5019e01d40e68967126e04c403b80e712d607dc4b94131819e073449b82c512ce0b4c165834d056605c4499892d12821bc4098893909a218f414982f11252055426d893b07a212520aac42b10fe132c10c893b062224f2098c1cd126e) (ReplayFast.packedGroup 6 0x187a794c7bd10293c9e2388779143a114422983bb0a9224fa792c4370c313c8e2aa81609e4303bc0b587410f7d1c8635b826680b7016c01487190e4119866c68d9f02e219840cd4f1f84fa098278ecded0cda378a78dc6731bd93c6626e86969e2f0c1417f82649e2b12c431684509c670b4c719413d8a4a0f4470686cb05be04f2789c2bb0c761a22787c5531e1d3c46050855501ea0ca40b14f0f865619dc3744f0d861a176436d4f0b8c3a3c2636d85b31e0f1e3436e4f05897203a2354c6a9020d05562aa81549e07192c184858b0b661b6a780c3e106ed3bfe1978efd8c22180a77dc5290a5e114a77cc577028611b406d80d7059a122277bc6110bbd022e6f4896901161bf40774ef59dbe29aa779c11b13e920ce3ec88328623005c188836e9de30fbc1bf4eef837a069a776c63508a93bae0de82a7034d213622e884c944b1e5c3ff8ab8943f27e452e8119157926be4d78a250242287a774c0b7006904ee42f875d02753b9e0d881989dcb0b7c0f44ee38e16079a6e6cdcd10613b8633e860711ed3b7e564811914093ace0218eb29dbb12bc22a4edb802e3b6637b81849daf18ec2e14ed5802e0db2769c7390fe5104620885ec9d3f11741b746639d3e198a768c04501113b3e0a38213014525761b0895c9d9b37446e54ecb89262572764cab1011503965238a3b01ca24c2763c20900d91b1636287a692ab0fbc4aa4e218c6a38823fcc7f90df53b160c4820886e3005c1b84ec3835e0662760c049140d1aae00b86aa9d7f06646f788169d7b0a2c13482629d7716c46ed4eb98b5e162a75bcdb706dd3ad633e86629d6705240454eb18f7a0dfa757c1ab03d63a723c5c78b03d11e1e4298786856b0e4415a4ead89062542755c21d03313aa610b81989d4f0f443d24ea5898e246c4664ea39c4a166a0fbc21703ed3a863328e9f9076201a74ec01703053a6e1b882f906ba161274cc67d0f2e1ffc2cd4961842e258274bc72f1d2b1d1408547138e260d0a749c78503d13a4602081e49d1f07bc405876d130d3a3630086ec9d170b2434b4307828a0c1c06c4e898a4e142a743c6331c293a16185820c838f071c0d34e83849a1872118c231046609240d34e81865a059273fc4e109b20e1a73ec3a714392efe3038bbf0b8939ee33e85969cf30e3c2d44d9384ca098c16b828b1b2539de247816a9ceb155c2064e73871e0e2a57ccaf906b139c610b8dfe9cdf124c2214e6d8516069a735c1bf034d39a614a819a9ccf120c22b84509ccb06f40d24e63860a091c1ac4e61837a063a72fc67d0b35397622e86448c8319f43204e5b9c5e095c1bb8e598866188272bc2530c39395613d8e5383a60642728c6671c9f06ac726c67b0b55392e41d87749c930a2c0cd4e478d8a145c3d34e4583d6063a721c10d00692abe2498aae9c83123c0b84e3f885a0e2271ec1bf034938ee13e82629c5f2f5412b8253031d38b60f9805a9c571abc32d4e27888638961c784830715388e24186688acf159c0d14e2188e2114270cc3bd1439384e257818b071610ac1c58b150762140a707c63108a6114424d85029c130ffc5524df58d760cac4a44df38a260dc26f6c2c90d29377e1ff83ad07111aae355836c9b9b2a643b54dc9828203523b3c7670f0a079a6e1c3ab071536ce2d98dc89b4311bc50e4d9788da114a6cac469134d33fe2388a1c99f70b4c34a4cd187961de2281c5010a06160a64fc3a906ed2f5e14a8dc6977f206437d4bbd88de1de25afc6310b152c5631884549623377c1b64b078b661e32581c7bd02d52b560e3829f034d2b363de81709573181c2cc4ab784462ad60e181a495631cb43c44aaf852a03ba554c3ab14392a9e16087a6954b0e941c44aa387520e22418c1ad10612a8621483769533003c3834a97842a2a5614a819c95271d841a14291842a0672146c291051a1e9a548c7cd0fe92a3e1d4838a951b1e5c2c28d9f0fb2110c383836b02e12a2e3868170950f28741bb84d90a5e160a542c5a90b4a0b4c541c4dd0d292a061c78a7f88ae287253ec1ad1bfd29ee1b2858a94f30b5c6d94a77842a079253ac39102e129ce05b803694e3043401c4a6d873205c252ac1eb14aa06ac0c74a55879616f41bb838f0b31294e2d983631bb529461538262944306f40c64a1b8cfa190a42cc8590b0928460b88a0d9bca110a505c0ed0e7a1c02504c10d0065275e0088706939f16cc4e5c3651bb526ae27580d893530a140c946a58d4a162a420c84107a21b224d3c3df0ef1268623e8778933f07c44ca499d943a0e3c0b8499b872605c24cbcb5f002231aa4cac1b31063003c0c146fd8906247237ac6fd0dea1e146e281e7030e0b5c4184993835606924c8c2290349254e1098952931f0a9c0d4498d8c660a9c133498b83ca06ac4c4c2130349261e0098182930b0d8c3c649818cfa1e5c4bfc74d0ccd25f617f820c92a31174221494f86c6162a496c10d01ad24761f780e890b31f64221484f8df2367c0b8484d8886375c1b8484585ae09a441cc63304c920c61348264905f182c414c6870fe91fa61b087e8819f05b40674821884a253a398c16f0e6110fe377843e90370d9c52a480f89a624723fec16d1c1d1fc6269895086f70d8c1bd47c18dde24b224ac6f109291e7e0b6879e8d8f0b2c709437186ba0dc2346c6f10d191a2e378868a827b)) (q (ReplayFast.packedGroup 6 0xd5c2c086211402163c4fb8179120a109c26b82c10dde05cc4e181690b72287c14b856d05b30534083429782ea16042bd851d1b6227f2073c23f047609144ea89db140217dc72b40e58d7a15fc2ba83550696039437686e90d2a16cc31286ba81cb0bbc377817302ea270c18b8179120a24f405781690b020d5c0bb865f0ce219bc4f180fd01c20adc58086df0c3a2804122879d0f320a5a057c57506961a6c37482d90ce219bc05782df02e605dc07e857b06a21a6c36d817902d205d42c083571492245c56489ef13322b0c55986ef0a4a0bec07384cd0a8a0adc18d8afb0d7e2bfc3478621158a091421387a6815f1a6c2ba834b0dd2197c375857b06a21b6c0b9816902ee13cc27d84f905ba0cd477986ef015e046c19c80e5148e13343f987e5093102be377817302ee03f40bc816902ea26dc48189e113da038415b831b099a126457d87e70fc61b0c173879d0f4602bc08442dd82e605d434e42d98af60d4434d86db02e605d416c82dd0d3b049c090869d13910b7634d857506961ba432f86eb02f205d47ee82dd0d820ce408d8903084e107c4f885f513d11b0619a84d7058215ec1a8869b0db63bcc37784f909e605e40b481750b020d5c76987fb0b1a212431086890d821e9c48f811b120609144f8491f82f205cc483824514950b762bd83510d361b6c77983350aea0d2c37585e50dd2197c48f82dc9fbb05cc0ba8a4d023627ca779c17302ea3bca48fc17902ea0ce408d831d1206276421385f713e10ce60bc8173120e109c20f8a4b0bea290a19ac17302ea05dc48f811b12610b7619b8335067213e4279817302d205d42c0835709ae3b4c3fd858d109220ac31086890d7e182c525811b13e10b6634d857506961bac2f286e90cbe15ec1a886db02f205cc0b4858106ae05dc7ee86211fd20b645248917159226645638ac50dde0bec16084d7048a109c7f282e70f52052c08342d982f205cc0b482d905ba24f408c8a6914d6242c7f38a669fd305e40b4817502ee27bc5028a03120a249450082d905ba3f9e37782c109ae091421387a91fcb212c41686890d7e182a7eec69b0aea0d2c374865f0dd615ec1a886db0b1a0b7c7ee4fe3940604645344fe18bca05e40ba89050f62107c50085f513f53f7e08c852514d524f60b9817502ee24f408c89249da71bc416084d71da61a2a7eec5e502f205cc0b4817502ee292448b8ac913de266456386ef0a4a0b0426b868b108e212434387b1158a17d455f8547083e1fea7edc58106ae167c3104fd981661c443844a9381c20adc54981589de73bcc5274fd78c5e099a763c35706a205d40bc8ec69fab07bc0c14f639f9a3d8a53bc04514ed2a2e1af839115153f4e3748b070dd93f4616786510d3111ee021800688eb11d423d85829f9f011c0034fcd871610ac0744fcb83ce37640c34fc9861a091c1034ec99d9207a2450c90909f622827e3c5b10c4a1b3c35d4fc58ffe1d92798c2031f220f842ef8f310bc13f0e2ad86e89f83117450d4fbf8b0e1954167865a9e7b0c7c0c98f3d03213ef62328a1c9f7712b40744fb985c60a941334fb78a623ed629a87789b9f0d846e74fb3875216a26f5cdeb0fa5261e0fa89869f63084c2f64faf89261fa27d6c27d03213eae314858a9f530e3c0d585aa9f4f011c5854fa58d1e195a7d1c04115d11aa608387450f410cce19983350d5220027d0c2fb0d913e7e0708ada9f3b18a41314eb79d6e1ed27cdc45701b93e6613480dc9f2f1ad43754097885e025a7cac2cb0586069a7c9c39f0cfa0dbc7a9859a9f23080c0c9490989f6111a47fc3b30711083e48480e111fd082e105834f041d3e3e16181909f1b002412a8249013d1ec612284270c19131616084d702121ec405944c1898a15c42604f8b86c60d942bb857907853e2626d84ba9f0f01dc18e81589f0b0b043444e1b86ba348a07ac63501ea099c70d832302ca12ac7c240f58c6a0ca407a81651f0b153c22a4f8389f611127c0c5871eff06a40d3826304ce0c8412482cb04f20d627bec4e109b20e2a7bdc56f0af2104a0ffc20103f60d620fcc1f903fd3de62218dd79bae0dba7bbc32b0aa619dc3764937861224da7a9c2f910290de61b283851ea60ddc29783789eeb03a430185b31e1d3dce7a58e3f0c3d2f565ea8e3f0c413cae1268f2b1e960e221bdc37b0cb93dc626e8690855b0ab40d44f6f8922110a7b6c42d0c313dae0de8e3d032239847b4c1a7064e0b0c7314f67858e069a7b2c38901d2136c25f4f6387920e2a7b0c3310ab605927afc52b0db53d760df82c9034d025e1258097018d3d6e27384e306f13d662ab8f5786561ba27aac24d0c413d4e494855106f213642c14f51871203a479fc5491e7d3a062aa8e809d4f3a9c3644f4f83260b2c0c741cf8502073c0c84f4d873e0db27a5c4370c3d0fae0de83ea9e9308a40d443eb831e0c140c843e787d615e41f34727805208643934e8d8aae3a327a3c2d101ed3d1633e8f290b353d0e1c8836e9e8307240d24f3f89b624fa336ce8b0cda162a79ec2c51e7503d619480f502cf15540b34f3b849e0bfc1ac4f39837e16aa79bc17902ee06f401941e382ea05dc0f14f35808a001a4d1c17502ee035a49dc17902e605dc4d188ff00f224ea799c63508a13cc618485d3126e1de2797c5dd0bbe0c24796c5350db13cae21685f9049a) (ReplayFast.packedGroup 6 0x1644070819b00361c1217ac17506a215ec28b89f506361b6a16cc0e5023605d4073857506960b6208ec0e701ca046c2ba81750696047416cc6ed0dd6197c16c8fdd05ea145c4fa831b8d4e065a17ac0e5066a135c160817902ea046c4818427048a1bcc073854102d20d442bd83571da61e9c3fd85911092273434486370dba3bcc09882f51d8a277216cc57506961bb40bc81750236240c21382450de6223c2a0833506aa05cc0b483510af60d5c0bb87910efa278407e89ed01c20adc57d84cd15fa181c57c868f0dba2bfc7238ef2823b05e40ba811b1206109c379888f0a820cd40b485e50bfa18044f48079032e04747ee87910efa27844f680e1099a1e5208ec4d70239065e0ba888f06a215ec28b851313ea27ac0a7c6490db904760bc81751206109c12286f30afe05a42c087fb0f4615b441587c90e1e18341fe80b30b1a163c1be8019078e2792073c17902ea039408d8903111e22340928335015e0cdc0a7814b063a0c6c4ec89e1052e1e444f88fdd084e1314011801b0e0e27343bb8653033e065c3618b210bfa1b7c38940e582e6039452480e7158a047418e8297153d04760ba80e513de05cc52488dd0b020d5c0738ac50c3a1aa476f82fb0a4a05dc4cc811d158e135c16082d90b020d5c30e8179122e05cc5248169052e17d454f8abf0476151c20f87a68e63210434646a986a215ec78440e782ee03944cc811d158e0b640ba89ef02f2245c0b98a4902d20d442bd81531dbe1b6c36e88dd01cd054e12284d705820bec3988153029a1aa2398c2fb0a4a109c12284d705821e9c0a58730823b0b6407288dd02ee266408e82b70fc10b6607288dd02e62924057817506a215ec3778ad91dbe1a9c783411d81ca1f8c3cc811d02ee26640ba89ef02f2245c0b98a49015e15fc1aa816906a215ec1ab834314b61e8439987490f9e0f443bd8abb05b22a2401187f115821e7436e86991dbe16342ce85250f8206dc562817b084e16ec05a8a9b009a084216cc0e50fc61e6408e8179122e02bc7ed82d9084e2b123f1c8dd02e6292418d87e18f222aca3ccc17501ca27bc0b98a4906a215ec17982fb15561e6476f42d982ee26640ba89ef02f2245c0b98a490afe05a41a18a5b0e920f443e78abb1c661e74560851f09a60b643d347cf8e92135434e479d8c6e193476f85250d9104760bc8917048609145448fdb158903960b9893d01ca0464455811d099a135c5328a690efb15fc2ba8355069619bc15fcfd30d2904760b980e5023205e448588ab05da24f40b4811d1432008c12182bd0f3a299c379842707020c4c51e879114d216442ff82bd0486008c0b9817506a20d5c0268053135e042c108874702f61df415f4381857a0e023cec17902e6242c0b4858106ae18742fa829714c20284518841f12ae0c545698fd8823b05cc0728119115624f408e82b7058228f43c88a688f33193c36e47918afe15d41a586711fa637b208ec2db02391c4e2ba834b0dd218cc35d46c386ae0d2c117465386a215ec36d854581ce1b7214bc58106ae0a5a08ec0e5023205e40b9890b0b020d5c08e823b048a28c453382978bee187208ec0e5023215140bc817312160bb449e80af0afe05a43d487a110c21d1434e8a57052e28e408e8a691c6618dc3278fdf0d9229aa08ec0e5023205cc14b8a39127a05e448581690a8a0bb43d0874506861a7452b86c114ce1d743d487e110c222a408e83510af61b0c36e86370ca6298c28f8462852f05a407281190a8a0bb43d08745127a0a5c0854463821604fc231801b16211b0e07282ed023202bc0b9817506a20d5c7ef8a6b0f821b2431d85bb14723b144d746c18b020d5c700469d804a042a2a2c1730de61bc45338fdb14d10a5e0b980e5023222ac1a885810af60d5c14b86f30dde299c7858a6a852f03940b98119127a05e4485802514ae09a4176816902ea16042bd83430eba04fc50f82971b62298a14bc17502ee3e6a072c17506a215ec0bb80e5140a1b7414b864f0c9a03721c0c02304861c4a14bc57b06a205d40728a050dba18dc0b989c302460c5c0bc8905127a16041ab8a030582135c14b862114020914213838105d60ba44ea89df0a8a274401185910d1a211c13e87110422013405a454586a20d5c762438182ea05e44828427048a135c16086f10c6e15d40b4834b0f521e741a1884b105a1d7c3c887330d1a3e142c785910cbe27dc37685e50c160e040ba8179120a05cc4e1857f0b02151c2a2815113f627fc0598385093300641e3438182ea224440585750696197c37685e502ea05e4482824502e6270c6f7870b0702276c0f28e8d03e627ec03c88cc87033e1c03b8e69043d0a5e0ba8a030de215ec1a886db0dba18dc0b989c3062e05e4482889302d216041ab858d160e1a3430e884b140209143d482eb05d227544ef8ec50b4d039e2ba834b0d4e221c7e940e582e605d44e1831702f2241449e858105de039450182970b1a039c26b82c10dde05d40bc890502e6270c2ba816906961ea442587cf105a1a2c32f86ed0bca3f847058a010bea27ec2a3807907f50a5e16084d70dde05d40bc89050aea05a42c08357069618845008245084e1ea41a1884b0e920a5c3458e0b0cbe1794376429790c205d41ab85810c42280405781730af6163c4fb829707021b2c31c852113fa36c450f429782ea)))) (q (q (ReplayFast.packedGroup 6 0x236c011801b15121c1c0c4876b0302162c3258b1c8c9f091421388808c9b05d40bc890513de2c2c057823f048a27542ea85ee8c93109c41484c68c7f17f40578fc702ea18ee447855e8bfb02bc7e38b0b02e605d409081271116157a2f7c17302ea280408c8a668b7716041ab86230d1e3ae430f455f8aea0d2c37586e90b5e221a231cb0b08c62b1a2a2cb0b02e605d477a446382e605d47f143ed961605cc0ba8ab31476046c4f043378c56378a18dc0af062b16c435d83138b621a9215fc21301410ae631684ad08a9087e3178eb8842309143054197848a109c417414f89ae2a9a08fc5810af60d8c1f1411d9be23a42073c68f0b49039634785a6815f2c2c0cb85e5023e05d407280e7024e05e40b98121120204744e284270de6222c0b483510af606dc05787b110561fec28b8513139226fc36d86dd0d4e1922057c0e501ce049c09081b7032e047c0ba817902e6240408e89c5084e09143798177123204a4057857f06aa05a41a8857b06ae16340a7865f0dbe1b6c5a089c90a2e0bbc2dd87a50fe61fec4d783d10e721b2431b8699138e0b042c88f13068626b44d98313031226d415481da829f16340ba8173111605dc48c857f0aea0d541a8857b06961ba434b85b3138e0b04108821f0a2e144c4e4814f137d087e0db817502f205cc48084270de605dc48c81691d2a1fca108c17502f205cc48081771232222416c4197832e05d407280e7024e05cc0908211136615ec1a886dd13920bbc28b811f02f2240408e89c5084e09143798177123202bc0b4858106ae06dc3d287f507a21c4436585b90b7626ec4d783e9041201340c480b5004626b2108c0e702e60394093812102ea15ec1a886dd13920bbc28b811f02f2240408e89c5084e0914379888b02ee24642ba816906960ae4376865f036e1fcc3d3873906263c4c4da8791138d06de0ba8173111605dc0db8918832f047c0ba80e501ce049c0bc81730242240408e89c5084e1bcc4458177123202bc0b48637032e272428b82ef0d92217c3fd81b7899a135c4e0877d138d065e0ba80e501ce049c0b9812111160d442bd86db0c4a1a9c2c5411f81ca039c093817502e604842ba834b0a7a13dc29f89c1137a087c0ba80e501ce0484093817311160d442bd811f05de0ba44e489b31e061b7208fc0e701ca049c090817302ea14fc4de860113620c542f281771232222c29e89c10efa271c160855f02f2240408e89c5084e0914379857f02d2160470583430b1a163c3a489b9070a0f1c00c810a823b03940738121024e05cc0ba858106ae187408e853f0bea26f208ec0e501ce049c090811f023a05cc0ba888b0b020d5c30e86a913920bbc28b86ef02f224040bb8919015e15fc1aa81690ff615b442f82e70d9218dc0cb89b9004a06dc4e38fdb0d2a00ec36f8ae2836f05cc0bb817512320b040854197823e05cc0ba8179120205dc48c81970d82271c4d682c10046042a08fc17302ee05d448c84d509ae26e40cb89c6823b039c0b980e5024e04840ba81791202107c10889bc81cf05e40b980e7120e0474213841f14960844521411d857e039419a811d1fba135c0b9817501ce26dc28c8169036e15b4160811f02f2241c44d829705b3006c4b1429785ce042a0dbc0e5023a3f740b980e7113a15d41a5853d09ee14fc5238a430422292c0db82970bf60bd416c86e90cea162a16cc6df05b10bd60b98385147e163c59a42d98afe15d41a8857b097618c435d814f08a50a5e2ba834b043f1bb42ba8581081a12b459741b781ce05cc072853f1486084429e8a47066a04747ee84d7058205e448385750b020d2c2c681b70dda197c34588490f9e28fc1c28e74836f163407381731496039419a811d1fba135c1608175136e14640bc8907113a02bc2f286a90f623bcc415882505f61d741e887310f8218e431d85b90b7629145198a41036e26ba108c58106ae17d430e411d857e05cc073889d01ca084414b811d0a7a087a15fc17301ce227405783510af61bbc56c8545149d0a5e0b980e7113a039419a84cd043f1df452341978b020d5c0cb421182e605e4483858106ae109c2128a4b147e065e2ce8620823b03940b9817501ce26dc28c8179120e0cd40b4858106ae1fec3d2856d10be1dfc70687dd05ce047452586211fb616745078a3f057a1a7208ec0e502e605d407389b7023e14640bc8907066a02bc2bf835506a216042bd8605048a047431b86dd0d323bcc2c687c10b7216ec52089af032e29140db8a3305721f5c34e804d110628fa0dbc17302ea26dc17d81b7009a209a0dbc3510b0215ec1ab821107da06241b985a8832f05cc0bc890702ea26dc1a883570c7e1e7c519804d042205ec0c48a0f00460af40db411d82e605e44838175136e226c1a8857b1f42293c36e864d0c9e291451982b905e61a7423140e781ce05e40ba80e50236240c4478541015e15fc1aa817302d216041ab811d13e2187414b85f50bde1aa44ec89e90142065c779823b00ee107c5778af50dde1b7c5838af30d2a2bc47ee867f0d021b1208ec0e702ea039408d888f066a02bc2bf857506aa05cc1a58177023a0b6410f8fdd0f221df44f080fd01c22c0436f82be843f17940bc81750236240c4ec8077084e0914379888d024a150419a816909ae0bd43fd87a30ada1e4c415875f0e1e087c3068f870166) (q (ReplayFast.packedGroup 6 0x1b62071c17702ea02c44928179120a038c4f78b0b02e6270c091889100361c1c0ba80b111221612071c0d3027a05d405889ef02e6270c18b8179120a02bc2bf835502d202cc399814f01c6118c34a813f125e3f1c4ef8ad905d20d0a071c17502f202c4482813d01661ccc06989ef02e6270c18b8177124a02bc2bf857502d21bc416084c50686037c07080e305d60ba44f189ff13aa277c25f85cf04ba36fa0a7c17502f202c4482813d01661ccc0b989c302ee24940a78463098a038407189e30cee27fa0a7c0d302ea02c44f7817313860c5c44980af02d204fc0a7834305d627542e78336829f05d40588893015e0c4c56c413f82ee05d4058892511260adc3c889e281a705d40b980b1138605e448288930aea0d2c0a789fb01a601dc4ed86011d1a1bac315831a81a702c40ba814f13f6151409f851d13fa05cc5858521143e15744f782ef0dde04f44e1831702ee24940bc8905112605a454989e30f22118c160870906861c443b080b302b2006401280e313ee27fc1c280d2829f05d40588545027e14744fe81731616148450f855d13de0bbc377813d13860c5c0bb892502f22414449816900f22a4c4f1879108c60b0438487110f9a02cc00c802513ee034c1be83f8827f05d405889ef0a8a0bbc377813d02e6270c18b8177124a05e4482889302d20bcc08c89fb00f2151c549814f027d046634d8575069605d458580b10dd2197c37585e5112604642fd8fe9066f19ac2c542f382ea02c44f782ef0dde05cc4e1831702ee249444980af0b6e05a436588610f520adc160813f827e278a09ec175016227bc0b989c3062e05dc4928179120a224c58580af0b6e15fc0b4856b0aca1084213841f143e17bc4fd85d70b92174c2a2813102321b2c43087a9057a0adc16089d113c6118c2cf866c823315d41a581078d3617d437540b19616041c09e811905b602c208cc17902e62c2c0838119121602bc0ba86f30dde17bc53585d30baa2974039805515a104f60bc81731616041c08c890b015e15d40ba834b047e08ec12289af146217bc2e585d50bee1bac37681358c561aea058c1731616041c08c88ab127a02c426684d714ca1df423140b182e62c2c0838119115624f405882b7058204fc51e40b182f205cc58581070232242c176893d015e16dc2bf816902ea16043848a5b06861a1c3a487cf14ae04f41c080b1026a1e9c7ef85230a3e287c0858a630ba600641b985ef0792163432741359616041c08c81731432295c0bc890b015e16dc2c08357026a182c2f785a10c3e17d42fb895714c104d603a81731616041c08c85750b0217941fa841314c102c60b4810705da296c09e87a910c21c24343871102f205cc5858119121602bc2db857502ea0d2c09a80b10aba014c02a89af143e17642eb85450bde1b2c108869b0bca1baa09ec17902e62c2c083811912160bb405785b702ea10842138a1f0bde174c2eb8545135e014c09e4107815e2374199810682a716bc7d541358e121e9c38881350161041e0bb899907da118c3788179122e05cc52488dd161602bc0b483510af6041c5628153159204ce18986d8820f05cc52488dd015e15d41a58107063a2a7c2fb81178dd60cdc376410782ee26641f6846309ae1bc41798107022e05e448b80af0b6e05a40ba858106ae10fc2c6861f09a61ea409988611536014c57580730ba6151429286cc89a705e448b823b0bee2a7a21fc6f10b6e10fc3468ac9109617543d4823f15350fb61798107022e05e448b8177133202bc2db857f06aa05a43f183ed15ae1a642c6864f158a04dc2ce8a890076008c57043ed91ba0f5605783339f8e157a179c1771332237415b82c107da04fe3c88462820f05dc4cc88dd015e15fc1a8857b0c6e0bcc56486d9020e0adc16083ed1e3a118a083c179122e04fc54d823f022e05dc4cc8169020e15a42b184d7124e118c3ae87e30685041e05783510af618dc1798ac90db216c40bc8917027e2a6c0bb899911ba2c2c2bf817302ea208455d81070a46147c50f8ac106e62d7c240410782f2245c0bb8999027e2a6c4108abb00a608fc31b811702e62924585857f02d2249c3ab87590eba008c3a28a89020e38cc0a584630de20d0a179c179122e04fc54d8053047e05dc4cc817314922c2c29282f308c6135c16087fd02960cca179c63702f2245c09f8a9b047e0f5456286ef022e05dc4cc857f06aa05a434c87e3026e16745448abb057a1f3c1a1413f8c6e045c0bc891702ee26640b98a49161602bc2bf835505e61514377852502660cfc121824515122b1409b85d708c62af426b842100aa20040678759029a1d14083413385e615142928179122e02bc2db83d5158a175c55e842100aa04cc0bc8917015e0bcc2a283d5158a175c55e81170eb604fa1eac6ef022e05e448b8177133205cc52488dd161602bc2db857f06aa05a40a984630d321f8c2c684c7105a1ea419dc2b70f220fb2179c11702f2245c05785d50bb22b1455e80550a460bcc3ad880085e705e448b8427015e16dc099c7c507a9045e58581731492045c46e80af06a215ec19d833d05ee04cc17982fb15362aac56485d50b9e2b14269864b0c6e376c36c44d382f2245c2138177133202bc2db857f016a17fc39984d309ae20ac56084630c1e16347e8464b953602bc2e78aab02f2245c0bb899911ba) (ReplayFast.packedGroup 6 0x3bcc2ec89e6815b05d40548b0b0162046c0bc8903111a049416c833480a305d40548b0b0162046c0928335015e0d442bd80ad0a2e145428984f11de6279c4f586d90b9a041458580a90162046c0ba81791206034c4f88427048a22340928055066a0b0426b80e1029204243a38711016a01444b1410582ea279c447888d02f2240c012801b13ca2c442c583730c622ca2070c17902ea240c213824509a102b60bc817501522c2c058811b1206034c4f88427048a22342a0812500aa0cd416084d70de205a42b6870f05b202b405940d382f205d40548b0b0162046c481854100aa0cd416084d70de202bc2db857502d20d2c08b80e1139a034c2b687f50ff61c3c17387c510be042c4e9823f020e279c2e9810502621a6c3d3831d0dd617dc4ec410b822e05e40ba8903066a0b0426b85b706aa0d5c2ea8ef3092a27740c4810b003200940ef85a113c9041e0bc8175120615fc2c0823f00ae02d41eb8019004a0da44f285a10791041608b85b702ea175c2e981310d963bca069c0a9161602c408d817501c227340bc8903083e10944f489e50b42034a070c0af161602a408d811702f205d4481854100aa0cd416084d70de215d40b4834b020a107c4f48107023605d40bc890302d20cd42a08117020a10844f385d31de6175c0988023048616dc07086cb0296216c3a28108822f05d428b85151de6174c4f341058046090c071c0ad0ada1c3c05940e182f205d448185b702d2159421089e70bae174c0988ef30f52218436540b182e622740bc8907015e16041ab80b1123e08ec51480e30bee187a058c0a902e605d44db8519113a05e4483805516160cd416084d70de202bc2db8169016203842c680e30c92292a071c5750696184408b40e182e622740bc89070afe05a42c0835701c2292c30f80d30bca0ce42fb8a430f4615b451487c905ce0a5c03d83fd0d3a00641be83c7147d03862db857502d20d2c0cb85e5022d02c60b9889d161602a419a8055015e16dc2ba834b0ac214fc29e8a43148e02c40698a4b01c21bb43758675062903860b98179120e0b0426b857f0b02179417a8211105620b43e78297093228fa069c58106ae17d430f40b182e614f45238561113a16dc2ba834b0b1a02c43078a4b0c221bb437586751bc502c60b984f902ea26dc28c889d0b6e0d442bd882507a21f040998ef280ab02a458580af0b6e15fc1aa817902e605dc058811b0242241c498889d149a01540698e330d3204dc51f858d1496131c415833b0f9d034e0548b0b0162046c0b98121113a0f5202ac0a9161602c408d8173024222740578a0f06662c2c05480b1024205dc0b9811b126205e448380230486293444e80af0b6e15fc1aa81750d2a1a6406980e1016a014c02a89af1482174419b40e182e605e448383550afe1a64069858d02ee24c40118243057a1cbc39987451056183c525859d023228fa069c427084a292c2ce8a3e816302a458580af0b6e15fc1aa817902ea038431f80d30d3202c40718335120604140948427084a27c42ce89e4825305e40ba8903139a008c1218129016504160bc81751206273401182bd02e626dc1aa857f0d3216342db8075029201e44f4813d13e2131c4158749020904f62ba81790b0205dc2ce86110076105456d84b9071504a60bc8175120627340118243057a0d542bf86990b1a1cbc39987451056183c4f8859d13ca046626a810a81c70d542bf80a90c7e1a642c68b0b015e05e40b9817502ee049c4808919135a0af4121802301c627142ce8611007626e456f84d5084a04643bf81b502523a5c0594129832a05cc0ba8357069601d410e8235136104660ba817902e624042128177123213542ba85810e661e6c05983a100ea0df41f984151379038e0b9817702ea2c2c0548127123205e44808023015e16dc263882b036e1d2415e810a81632c2c05480e106aa15fc31f86990b1a02bc2db817302ea02c47198119024e222c071411982f205cc0b48175066a240c44689b713e2279409285410de6091421384c709aa009441587330f361fec05a83a30a2a144c00a8de081c70d542bf80a90c7e1a642c68b0b015e16dc0bc817302d205d40bb8129024e24044448919138a26e43798245084e131c26a802510561a1c399879b016a0e8c00a80070f66038c3fa85151be5038e054817302ea14f43be89c081c305cc0ba8fdd024e271a069c0a90afe0d5431f8694816302a42bf835502ea02c44f9863f026d02c60548b0b0afe0d540b98175024e271c2fe813681532c2c057857f06aa05e40ba80b1112627bc48280d3048609144e885ef0152118c09b859f0b761a5a054c0af0162034c585817513de05e448282450bde02a43268545047e27542eb89f90a4210842e5833f068205cc4e18177124a224c2db816909ae038c08480e1029a278c3fd885f092a277c12e858a81c702c4069864d0a8a05d40bc8905047e27540578b0b13de09142f785d713f21484210833d068205cc4e185b702d21d0c3a283d10fe61b2c2a3811913f502b60a481510f1e0422054c17502f2241412189d10476276c11f89d502ee24941aa858106ae006401280ad015227dc2d081df03ba187c101822915c9034e0b981750162270c0bc890501a601d403b807913b627ec1ab834b1595034e06981750162224c05783510af6038c34d81238abe))) (q (q (ReplayFast.packedGroup 6 0x6942d4803708763a0a1f5c3eb1cca06f473081a70322091c1938f9506b11d6620488fe8eaf38f40df81911ed2063a3a8cf951cc51d2620482291eea3d22167c65b0caa0b3c78c4747808e37c46c5474589720e32397c1af0e5d15961f785ea83eb0d741e681f50ac91d0e1c7845706dd1ce60f881e48e67086c43147319f8a2ae2397c7051d551c4e20384010b051c46259840701d11c3e0f88e9c813b155404e47099ba20a42381c40501d11bfe02384a28de707c42f746f180822f0a377c0470dd7005c25145d1871a10241148f4913221b742e88f108dbb0e3420482291e922644788802f07111b363a8812e8d971f6441e46c99c4e0dba362c49305810fde54883f68d87005c1ae856c8d8312841c545d386ba174a35bc49110991aa63d187c907f51a9602385fc8d430e4428e469d86be1edc28e42b586be0ad234cc017002a2f32345cef11b691a263de851c8d03005c2fe467f83e6079a306c1490c1919d6009804103de369a336c55902c519ae0d7823e8cc306bc3b78ec28ca711747b7464f8a3a37947b7464d879a1c0a325c49108ba283428e464984a61882322c35f0b0918fe22e8f428c77125c54546139c2e0dfa2ecc35f002e16141af85d88c1f07740c6460d892e03ba305c6070c0306c475f85988bff1fdc2cd45fd86be258a18cc319030917d60f8876b0f1217be4c58e9c8ba7005c2e945d9808a1c1a2eac3ef0ab9174e02289628ba309542b545cf816e00ca2e6c2a91ddd01b605b806c8b97123c54545c987de16fe4ba853c8b7700042cfc49106be2a322cec35f0adb010c4b1456b834a06a416281de8ad300d4019838f03561aaa2b2c5851b361bec17c88091b8a3b542e285931d39158e386851c8ac30abc0d3455f84960d622aec2131b6915160238b668a7b12440b54523892237ac7b7452186be2552265c36f0996147624881708a330a640d445178a963a22289c10d0e963a0407b450f835e06b45ad450d802e0ace1ae82b280e3094c12c807080bf137c26d80d700be00d227cc1f1008e369a26bc17502f201b226ac2fd024d134e0d5818489a33dbc00883931bad131635f86a089470d744b144998392069a24ac3af0069120618f846288db0c0c36c429f853e3d1c0d34463864206a221fc1c5034d050e236814301b510961ff86131ee90ec60bb817501a9081624d83b1071507f610281fd06b110866ea8f6e883f0aa4131441585a61a621fec21715290fe610b8ec287eb0b7c6c543ed85ae04921ebc49b07150f5624782c087a30ec4251838a8747124416043a1835e0e0614a819b1c9625b21b8c49f08ce11421a1c71f102d0d06080802a867f0dbc26581708677161419ac2f906760cd219ec3ef11fd04661c881188677120c16043398ee2110a19bc3b307150cd6739836e86671bfc1b7431b802e0d74403880b052e20343b686450b7e061a18bc23d10150c562488a8a86270e441594311835e0e4418842f587960dc2179c393035a0c42177c8330c850bae73f848085d3122408a84df070d0b9e22e82c085bb0f2c1c782bc85b7085c6c942d980223e4a02dc00d00b50b061b08858857b0d7458842b7808a3b2214bc0171d35090e0208e2c847f004c7ea423d86be001a11dc2c51f1d08d62d989a484230d7c4b841b7884e08420dac5251f41065e23f8a1c82d30ee47de41598b5e3bf20a8c5af1dfd053e3148f1e829b18d470a4055864a01520a5c4e31fa104fe1988fc2827b0d7c70d41379e6e3daa09ac4e71c6504ce1b18f5a8263137478d41298a6a3c32093c63504cd049631a8264824714e44a041218cc2166a08cc45d1c82123c506411780220e7c1b7410b885e031a084c6110b4d041e1c88ed4820b143c2b7850c81c7088c0d440e1821a1d2c0aa80f681a7125c0b840b58c5e0aac13140b18c521962057c247045902b6101818e815308f430640558d6e153437540518aea05cc0ba834b015e16dc58580a900a2048409380ad00aa15742b0853f137a02c44e482ef0d96217434380b50dd61bb42d88134816b05d40bc8173120217942fa8211138902c60b98175161602a40288127024202bc445831306a215ec09140ad82e605d4090812711160d442bd869b02460b7202acb0b00a20b6c0b98175161601540548051024205dc093891909ae05e4480888b0de202bc2db8575069602c441680b5135e0bac11f80ad0aca145c28a89c91376174c4e2860b0bca0c4c37540ad90c216dc0b9816902ea15b436580ad139102d60ba817902e624040b480b50ada108421389bb0bae271205ac17302ea034a058c055161602a4028812102e605dc0ba812712320b040bc89010de202bc0b480b5135e02c4069c5170a2a27242ec89ba81632c2c0ba817301520144093816900aa1bc40908179120205dc48c82c1016a26bc26b888b015e16dc2ba834b016227242e785d5138a065c2f286a50dd502d6175823f0f5102c602a8b0b01520144090817302ee05d409389190582135c0bc89010de202bc2db816905de1b2c3d4885f048a08fc3fd89c5135e10842eb89ba815b05d40bc81731202108421389bb0ba62712028c0a902e62c2c05780511f8e02b408d889d0abd02b60ba80af00a23f1c31d405180aa2c2c05483350582135c37880af02f205a40ba80b10a82046c48180d313e20914213805113a602b407185170a2a) (ReplayFast.packedGroup 6 0x9fc10480350ace27cc2c5406f80d215d42bd896f0a0d006e034896f0aea15ec0ba817909ae0d5c4f781e30a0e01441a58a0300ea08b407c83550b0205dc1d880d704fe096c104803503b228b42098b1f042a006c0378389122528b60348a53023d280e57681e309ae01a44f783e100923b1a4f6c4970701135e0f18b1900262ba21f2c025010d01a62c0857b14060f941f1806909ae27b2514c6311bc5289e31a847304fe196a50fc1ab143308546de8a7694230d844b14a03964a284400a8a0313df05e40ba89ee8e8f1d1c10b86f905ae36ea390c62b05521c82508c35d02f205d403480731f46258a501c0171405283e248829293ff0d441a582e513fd28362498292940b01040f78767047d280e0f18ae69403085c58949ff80a215d42bd850893fb189c53d49f380d20d5c1a585b313e608ca26bc00909ad27ee07c8af693f301a426b42098afe15ec714401b8036082410e8ade93ef115c79947058e0a066207cc0f900a205cc0bb80f713eb096c1d8420982f205cc10440f98aea15ec07c850693e7012426b49f1802e0612427c35f109d03e60b9817502ee03e24f7c06900e525be0ba817708e2035a4a5c00f035a36aa3c6c98b0ed51ae635c878c922b06ac1c781cc921b08546ff48fd855206a2010c21b082100762488497167d006e0bc8177003a243400d894a803b05e40bb8021003a23f2489cb2b07e62ce2037c17302ee25bc516806f1f3d082654e891300f2289a034c1e300d101be0bc817712de24540118a6e80d301a41ab8351040e08240bc817500de00244f6c11f0b621aac2c540f981f2112406b411f8aea15ec285811e8acf0d541ab856680d301a41a883570412081c1f08b2493d70d7c595456987e605aa034c06906ae0d440f18206823f01441a8834b05c901a62b480690406047c005456980d20f2c1a883570412175c2b446ab8aea0d442bd834b0c6618d428282e500a115a60f58b190ad22c645038add06d215fc2c083c516560e4c35581ab036627aa2b4c17902ee15a24f5c5a91669269e4f489a71cfa160a4f4c47708fa160a4f3c62f04c5279612781dc93c70c9417249e18c5238ea4efc7d91edd27762a884be826704cc34b49ab89c626aa058c47f0161276e1cc859b1e5205c24ecc9c503520cb41ac49d78516274a128c1cb04a200ea4eac391067d19b631a83230cd9274e13d8918812f025c01d44d58552135444949d189ce37b24e6ceed124a13642a884c293930aa44e249c78a922492409c80d102527160d382490351270e0e082210349270611181a504ae3dd236dc6d71ebe266436d49bf86060b924a4c6ed1292154c77649bd875e00da20fc62f083d26ee26d8d889373095406541898312196a4dbc4d90a62160a4dac32901f605824d9c2e110711ff665787fd1a8126c618582068abf0c9c2af49af8396063a481c62904fa240a4d6c24f1d090946128818e934b043406a499988d624023d5c2c70f55262e1b0870692e318a47bf4957853a09c413142ad844e0ab2299c0d501b214cc0a2495585ae25063148264927b2464092819103260a6c1518f3a9267149c2a685828f3b010c3ce49319952349c27d8d32925f328c67884fb19c9249e6888d1d09f6329a492c63508a5247e13d80b481fb3c5425882ab016a034407e45ed903a17b2336c32904cd027e04d866d013d246631a8262922f14e40a2490b854e068a483c10d01f124160b180a092073cf413249018c4e114a348c4e70d210c4e00b835d0625237630888db8bbe176c1868932919b149c26c85490b0522864508a1c915726ac32c48a985860b2432b48a18ef23cfc229489d875a38fc2d2466183e2198244dc2d704cd017e26c805e85270d8414948938c5a107a269c4d30b55224602282bc911f3abc20b488d807a258a212c74913221094445c25717a92226127830d0419221e1d985aa910710dc72b488187261a7226ec8ff066e0ecc0e485510b56137425f48619b5220c242fc01116e91f9e47f83b303921f9a3ebc6231f4917ae2f587d690bb1b3c71c485b8c221692426c48f1099216636785dc8faf367c6c6837f0fae066242bc45d1421213600b8f788f4f18943d3484b8512394a424c3911d6e1a82420c391035e07321b5c35d0b0a1ef4247817106d60b02419c191032606ec0fc482f8926352a413c433104d20b61c7851c905316ac413c2570c392096247844290430a240df8190862f0d7418b48038c461a3c32a4801808e215a3fec4fb1a991fee36785da8fe7011c65e47f1829222823f3c1a5012e00da3f2c25501911f8e2a986e48dbb200c221442588120e347a482290dba0e2426d842507911f8630885a88faf06ac73c47cf807200d412a81da8bd718142f547c58ba218443a447c18e0a372a3dbc7ad1b1a372a3d3c6cf0cb5022e0a4808a8f4701045d447a1808631223cfc35d13ad1e760a4812e8f37086c0f4479988ba0cea3cac1ad12411b2622e86c88f27085c0f8804703c91e460238ee48f1f0b7c6fb477f9bde066a3b7c04302921dbc380477d87de3ec2366c04302921b34380477b881226442e887490b420e2219cca9509260ce21fec7971b1a0ff23b8c8190b851dbe39e80ee8ec3201c41d86688ebf13ec5cc43eb9e6e0faa3aec6230d1e19623adcd790812314a2fcc8ff076607243ad81a50bf216a23adc3b30392)) (q (ReplayFast.packedGroup 6 0x11439c4167865a059a34bc25703b513ae4ba80d285ab13ac16a869693e72c2c4f98b7a961706b40d78ba4960f30040f88bcc94d706cc535899e960b18d41538af904c512f62b9857d09792c061ee83d901f1100620083a5070d2bfe743827b0762251257ec1af0631052e271814b1d16098a57dc91915f31204093490188de2402578c39101a5120617e8481138a2bc257bc27713652bd622a845315e7129c23480f88ff31fe450d4af19f2a01ba4f7c779143a1ac621883e88cb3189c35889ee896f161c32c44a5894a12dc07c4aef8b0a0fcc58149dd871627741c44aed8c6a2672575c63113392ba608680f6803709ec00d4aaf8e96043420f89e91f1228724ecc40513b11b7624986dd155d284e6e188fd07110a1e172825e8507043406c82870506284a573c2691f392b9613f8f9c95b309ec56bc62f15b209ec4c1450395ae140c59e827b0b06064c23181b905420a9c0ff8e851455140e56b8b3d04f6140c1508462907f25b407787418e8220fa571c14114552b860d5858295bf18d456ec27b15b7099456cc3b104c52b5e00b801116dd2b4e14c8a2a850b2cf41424ad1967a09ec153846295970d9c6d24ac98a92142a563c227065606a2142c503050a01ba562c29512792b0e15881b900dd2b061a482a103b91bc602386f094970724525441f8c5e255c20f82a91392099c51881a8957f12b455ec45508a311442fdc0e91f9a152c2938f7d01f113360748557064a17ec7cb416f82de133255dc54b085203e2559c4e70d292ab61b086f8955715441364903866e386445c88ff09b214bc2a8890301f12a9e34786230eba14c432b4a4b834a0d8c1de8715006e10d4005808f00c6292a54fc22103452a761f08714845b0d141a7822c95370f340f985c68f3701143cd4a93951e2a8c548c3a911f92a367be8a1c951318a432d894114b7296c06d4a61842e3a4212ec25b04ba37d20ccca610331030e12a80c2950f0a2470186230252196a409c67d0c82204c2cd4837871203a41d384b501f109461bb8a1d08521602063c373021a20dc128843500c6031c2c084b5021a241c01a815b0176160253fc255018d29be0868039006610e41e14a6b9f8a166a534c1af13e1299e3fc864294cb299464a84af1a95299625684b1190d0c1e18380d694c301ec0144a5d9c4603a22adc3310ab5296e181891694af095c162806e93ff136c1c289fe949f01240b24233868a0d3c1194a4d87560e22525c24b018d29262a58412948f0cbc3744a4588d21de2521c5db1f92177a48dc3490dd11ec6181806e81671ec448d80b28d8f1b1c4f04a4185a601ba51fc62708e6114251ec2570b423d2a346c3b914390aee15d868c8ab7156c0b14a3b8a5e28e621880f8884f13ac16a86948167109c0594a339466336c0f98bca946707c40f78bf28b47168c09a86970c46196a518c2fd064201ba355c2a70d55118e0c9819104be118c1aa4a2d9eea06a2514c6071572171440488108b0706940d38191031e0c9c2c14a138a1203da501cddf040a03e4500c4a70e05119623280f88e6306cc398899e93ff10ac1e349fb86be1c3472049f9885e26e24fac011002a2d124f9cd21036633224f7c4490cb512ee2aa84ba93d731dc63e848f18f527a62aa80f7098127661ff80f8936f0f843bc411d83de004c08e49b5936a05924d3c24f0bb9268e29f841b07f5210e2ed8253040d133626687a4848b210c12c838d0c3d02ce12280b2933b11c42eb4971821a0354032830b0a650d2e0c584af0696145a4b7c04117b524fe2a785551dd924f60ce893b9bfa03ba499c2df042e1e2a494c2df0f15244e0e081c500dd240e21483b506ed23f62a88377085209b228bc4510a2e1152466c62708de175a450c367145120ce1d980368eaf38741334751869a0b2c299471389b212ea04ac0951ec1175e2eb84508037006c49e46c78036240a355c01b12e1175e00d88a08b07006c3a8455f8036157a2c0c01b13d115fe00d89b68af7006c4d34575803624ca2b3c01b1199142600d89d88a07006c41944d780361d5a23ac01b0e2507f600d81fc889b006c23a444380363d420fcc01b03f107fe00d81fe881f006c79f43b180363cf21bcc01b1f010d6600d837886af006c793435580363cea1a8c01b1cc50d2e00d8e1284db006c543420f8036383a0fdc01b0a05078e00d893e82f3006c494417780362ab20bac01b04d905ce00d86c6823f006c50940f98036160a037c01b06b101a653f82c080a30aac7eb4025831e0ddc2eb85a8803b07ec12b818e803701a400d857506a215ec1a582e503c6014200dc01d00de2bb408f8b3b003605d44f58b0b00861be44b4847b0f7e15d42c0840f023e15fc07c84c3165627ec0bc817302ee183424b80d3041e24ec1c78025006a2b72037c04913f10076034896f1f4601bc22b81751656047c4fd801d02ea27ac00d87011baa110c597406f823e15fc07c857502ea130c037835516563e9c4fd817513d6047c00d801d0df2367c4ce806886ab18c42264175823e05d44ff89cf069615d4376411f80d225bc1ab811f0aea15ec283835500a23e9c16b8b0f06c2006c4ad8213140223f45824357965e011c1b0801b12c50d56034820986c608d20f1c96f0a1105d64b78068803701bc02889f509ae078c034817913de047c355801b06c605dc4a2896f1346) (ReplayFast.packedGroup 6 0xd746918625129e1acc480432b8cde154c1ae835b090612bc256832b1b663f4c7bb832f03522db41d48da08657189433784ad0aa60d6c1958e110dd90cae312866f095a12bc1ae835b09060d1c19586e1065e3c640d4858b0d4e1cd42378b6d9a6231fc6808d2d1603085c5b6466f86c20d746eb835f1a82154c312835b0b161a9c337844d1b2e2c02337c7351f7e19bc78c83a9032d1ac65de86b11b41365e2148aa496031de422683a506ed0f661ec835d1602375c256835b1142365c75c87e29b2f0f641ae86351bad1d0631885ff8a02365a1d6c0ed0e7e20f4334402386ba34bc1c78d31075a10e469486910cfa25b43a08879106a008c2ff4e2586ba375c145829515f634021ecce251c8e0f741ec8e4b8aa603e2723c77916020ddc1d285530b0138fe1b08bfd171a029c6244b01960238f61af83611a8138ee1388a829c73084c7a04e2d86be0d742388d2296030d741af8d231c4a38b42388b010ef138ce1ec83b706ed38b61ae835f1a4638a62a4847112491d0607687410ccd389e1c78f009c4b136c26c8a1d06c20d7409e849b1a4d388e1608a8113f538761c78cfe83f718c407c81fb0956115270dc64507e63ac270bc62d13391f3e1d58aa901a21f3a70ac2630b12097c086800b15d20384046c08d0069384e6f78e0f8e160a426fdc3ab032d246e48d8bd485d30d846fd40d781b60ba406b41e19bfe1bec0f087629c1b13ec16f87e8911716844454df184ce0bf413149539dce254c6f84e0b9bb22652700ca470dd2180c1a48e5896db0a545b68a949bfb0a547348b6d9c9619a25a3cb47002600345b64b479792003c5a34c25808a011c6124df3808a011c6114df183621662174c2cd05d137ae0d689f090c3003c4304de583e607c45e44d9181661712530c2171b2229820dcc1b9037601ba2f7c1ef00821db438585ee8ba317441d48a3a956f0d8c6d28a88859304c41648ab30715149674c8e2513010de63148379156e0a64150806f04e60994181865a82db05b42928ea69483093c5204de18f721f546edc51d15023dba6ebc3611a4d37460d78dbe81e303c404d418183e20602177c45d05de2542271c4e31e65372e14589209b7f0d7437d880b1b8a37bc4f8819b1b7b09a41458918921b06bc486426f88ba124c1374dbb915625e4536484d88ba21324fbc3910c8a1ef417c81711576120c4fb4db58e1a266a505c1011415276e14589808e4306cc4ed44d589aa1c844f14db1844a02826d4c1ab14dd25260d782691db51b2e4a886cb12d905960868e430072095404681db068e059248bc30f122d0b5616a865c9273129c23580f8849709cc68f408f807200cc047824b12711aee1a2834f05c21aec2d98948951309fc5444da78726215a148cdf714f20a426c9c48f0c8a1f644844b5b83822a7a4b3cf0f1eb203a23cdc3f312ce1e6a537c37114dd21860f7886092cb0f6c1ba493d96b6098a3d8c3210f6100b6168802d091124d61b28934897b0e2425e41d9858a0762382c43501890bd622b82f4813f0d2404f40838b5e3bda040c913034901fe02282150e0901f61af807d127a03bc790873d01021c0203ec35f00fa1efc0b5808300fe259203ecdef047a01f40ce4d898cfa3a8247ec38911fa0e2a690c3f30421347e4d98945053201ba35dc63304ce1aec1328309058601ba14dcaf700de09c414d89449a1f075403745ed85be17b2683c2df0f390f5e1d383d699930b7c40087870d3d2f0602380411781027e12a809e95630cb45588eb28d830e9c36041619e4605842ac80e898fb0b447b34c7b8b0203e463bc3df06e92f2e7928f6d0711186e126861a9277052449d4ba5835e31aa5b0c00f16c12dee191809a96eb0a2c04548278b56209c2d24829905216925b3c6570cb6138c7454b5f8cfa3a8c4b649b589723c14483810d0ab226d25adc48104cd04861cc81b10ffe04822bac4e10ae92d165d581ef1869141e2a586470a0e14a440d41d98492067c0ec4b418d1e03942d58437078922ae0d9800f03090476020811c88f311e4455464d802a19324f9c17b13e52bbe1af8aee95870b145614a8d874e2a32494c047125124ce023893291bb16bc46e413b85f604ea560c34715812a2623f8a88942b0b2c50a49f5802e27d259fc28907612aee00b836e937710ac4dd40b184fe02c251dc409071124de2948aba8c8f138451d45e19e020f8410180ad1f2228f471885e08bb7162c32385da8fcb10e401787e48bc3063c3bc8377126e178c2f085af14792cee15380fa8c9b0d74326426f86c209ba59cc04719652cd61098790965f128407c4b2b83de1ce20dac1f1179d04ee0da8525027527ae4f58b2b1a1e124468f4b2b8926125c68349ab93561a52594c04714212c560fd8b14964b0c841a84a15849e2852129c2530c3d2c86294854901f11e9e13f87a6963f0d8476545078a52152c283402186be0fcc0104acd959a191257cc05500a1224e44982a915f12c762a484c30aee142a266c3650c5e0144266858a84e709cc13c806e8117010c04545ed8f36086c2f68782944b181c1c78f2511862892364c2f90fb21b222e0c6fb0c0e170258cc77906ee10ac2c04a138756284a589c0d100692c4603781f903960632587c049016e027a585c7b30eda1eb46c6819b13e225d61458ae6804b074c1de80248e733aa46c78a60865b))))) (q (q (q (ReplayFast.packedGroup 6 0x31040178d490d7e05a471684a10af21b544778965076a27fc3f2813511d621ec03c807b02ce23420b4c35f01ba12b4254849d06ba348c238835f06ba348c6ca86b3143900be2378bbd1b2a28e450e402381ba008c0b4802f02f20704255849f038b23340e284a083a70c346a141c587b60edc38a811483830d7c6a583d91a8a03246a680dd033e136c1de84c31a8615bc2a489230d2211320cfccff01b905e624d84a7075614c407c847112c900be017802302d203740d583d906ba04f46988d2b187e33342578c7f02f234040e281c90382389478c8f23195234a45ea8149115a22bc44c86070b1e067c696889f13763dd20bcc003052a07c440f402f804605a406e81ab06ba120c0de802f027a34c461f8d01095e31fc14a8e69127632a2017c02302d2074c0de80dd06be120c6ca83c909b60eac1db802f02f231046a58d0501f215542558caf190e052444b821315890f2650e837709b211bc224844b07b62bd408a416981ba0d741af8b8716fe14441f2402381ba00640b4846100460f941e4453188d231da1f2c49b095e129c2388ef912ca03e21e4c16906ba30fc06e8461095e31fc698802309363c8c6548149113e00640028483071238941f7889901de1eac39d887d091a0f92011c0dd02d2118425384af09360064064835d090614446988c7f079238942bc80230a16248a288c4a709360e94250cd9501f1118600c80dd01920f641ae835f1a9a348c6a28d4b1a86110c26d83c70af20f6c5de8f71089b352436a832a8887110c06e411586be350c6a583d91a8a0d7469180c91a9a3dc408a8d4888870d7c1ae8cff1a450cae35f830d8cfa23ea0b4c0dd06ba0d7c1868d231b2a33fc1ae835f1a4605a41da8e2901f10c3606e84af06b2006477c8a0282670d746eb835f06c22a4c6a040dd86c20d746eb835f1a820374551835d1bae0d7c1b08d41152203761ae8dd7065611fc1b080dd07b20d7c6a0830d06b20cac1ae8dd7074a0e1426d80c91c960d746eb856f0ef214d470087351f7e04ca1acc0c90fc50cae1b0835d1bae03746b28d5d07b2357c0648d671ac63dc435f867d11f63edc36a430d86c203746b28d5d06ba375c1ec8d5f0192359c1868d631ee2045635f867d11f61b542988114861b0d740cb8dd681bb0d746eb835f06c2350406e8dfb06c203746ae835d1bae06ac5c6819706ba375c1b0835f1a8212cc064838f074a1134467877904db188c29a86550cb619ec134859b102e1db44558a8719c903761ec80c906be0d846a084b3094210541368d5f1ace358c35f8d5d061a35845e5860711ee23e436a86d70af20c2406e88d2861b0f64064835f06c2350425984a1082a09b41ae8dd71c120c341428e5b0d2d0c361af83611a820d746eb8e09119e128420a83d91abe03246b38d630d7e0cac47b88fb0a6a1b5c473830d0b7a2322195c35f06c235041ae8dd71c12233c1ec80c90966128420a826d1abe359c6b186bf1aba2cc4596868301ba0cac1c283ab0b0214447da835d06c223e447788eb11aa182450a88cb08c216f43ee88e90f4a110c29f88f486570d7c1b08d4106ba375c7048358822b14d41ba40dd86be0d846a088cf07b2357c0648d670d7e09a431e80dd022a163c47c853111d90456472853111bd03761af83611a82233c25c84b306ba375c1d581150b02037429c88ee84db0d846af8d671ac61afc6ae835d1bae0d7c6a08353069a0b2c36b88d511f618f44778bd511f2181c6b08e090b0103262c983d90d4e09b42ca835d1bae17fc70480c9050b18847aa8257034903261ae85931bae1a9c2a986010d4e17fc136874907b21654563835d0b26375c70483611aba357c1958d630dbe28b41c48d651ee2088c1c783ab0cfa03245c68a6b10f233941428e3e8c030e1412845ff8b261a9c1ae8dd70bfe0e945508aa48bff1a9c2ff84b306c2164c6b085951aba09b41ae8dd707b2357c5098b8d0b0223f42bd8779071e2ff41e5873103e628a45708ce48b2b1a9c1ae85931526375a1acc359071109b635389cf0b2a09b42ffc35d0b26375c353832b07b217fc37683a915060d4c169861d0b5117fe1b085931aca35841ec8d5f0656358c6ae8f710c323b82136c3610b2635842c9836106ba375c35385ff0b260d84353861b09661654688835d1bae0f646af860704da0e3c1d586011719198600186608c370d8410b8d108b2b164c1b08d110d4e165425c835d0b26375c1d28aa1097917fe5498d5c8b2b0d742c98dd70d4e38242ca8a9306c2164c6b08d6507b2357c1958d631aba3dc4303867d0c3516561b085930d4e0d746eb8e09042e35822c9c6a70656120c24d84af094e12b42ff8741114603e22c8c59111ee238c2c988c48b23164445b858f118516462ca859111c1228e1ff835d071238241d78d3118fe38946cb46399b4a2f7a2ffc6310bfe228a03ccb2f00f221e431c887a965f22bc31c88b091472bac59748978292228c433807b112d2cbe353849b094e03e425684af06ba31fc1ae8d310d4e0cac2418e25165e0ebc6cbc02316fd2cbe353832b07b20e242168a851ee22cba5b6c3a514392cbe1ae8d291a5a34bc6988ee11a55253e26d84d91439233e2598b2e8ddb0ea4414461b919e186c47b46a78d4e38f2370cd8f1d511ace1db80f88d4f0d7c1ae866f95d6348a312c1f11f950cae195835f0cde) (q (ReplayFast.packedGroup 6 0xdcc79940c599fe030a013c35f0206030c1ec801b018a03742bc83db086a1ac40138037170d03161af8103019235341ec8d45195e014c62080c30862136c20780d7077a2e1c4808d490d7e04541ef853517da03140b3411586be03246a683d91a8a352435f80f90daa155425588b10292321a081c0c30272040c21883a901ad040e02980c3022a04e479184ad003603241ec80dd0af210cc7d98da11ee21b542c88c4b19663234091810282730d6c06180e9026a11c4294854b0271045625780e9095e0e2c1b98507089d030e08a80c306ba0d84693835f1a463bb4799854b0c8e0e2a08ac35d0382030e0618429033d030e1ae83611a4e0d7c69184af18fe0f641f3849b095a014c61f83e3164214d42978143133238ec6978ca902c2030a029c35d06be06d42148053022a348c0bc83d900360e1425783e707c629cc77c4179836a0d741af81151a46101c02981c50c8e05e440d41c586ba0d7c08a838b1a450456029847100a6045450e840f124904560da81d30816071408a81e283a7074c02981b5085210342a8854b0269074e0e281b508520ea406e8a8e838b06d421480d700a6071420581d303c615dc40d41e380a606d449b813483a714bc23241c5836a10a406b8053038a074c20383a703c604d20e9c1b50852035c02981c506e610342a5844e838b33fc029c36100a60d7c6a0835d1bae06d421480dd0715014e1b081b506be35042048d6106ba375c21483cb074e0eac1d48475171a35741ee83df0a6e357c30c8bfd0c0e225402981ab0201014e303838f144a28a44fc805310ed06d61ae81b51bae0d841af8d411546071478281d306c20d746eb835f1a82035c704835883a706d41b0835f01d235020e2c36106ba375c1af8d411546071421880d701d107161ae8dd706c20d7c6a08aa3070e12f406b41798a5205e20e0c35f01d2348a0dac35d06b60d7c5768d23036a3ccc1c38da5128506d657686351df60f641f1819f88620f92013c35f0192353400d8d451a921b5435f887b11ca009c46341798a5e113a0b4c431070d04f663086bf18b904d6238844e822b0ee412840c38292030a081c149116103b621883c281af037406b835f06e6103c1b089251a81035e06e837309b62aa41c280ed094e12bc06b80f881db03741b98aa9071e006c06483d906c203b44678535171a35746b38d5f0202231c13686bf1ac504060d981b119ca160c68840ed81da03741c2837301920f641b083e9125635746b38d5f1aca14d41ac8e010b0e04041678f7082030d8439a832b1ac503b606e84db07be392a06eca1d09b214bc07c8aab01ba0e241b0835f1a823684254811481bb2aac5518a1d013b0d841af8e2d1a8101ee579877880f301e460681ef19e901e60f981b4805f093c4be40238ace1de200dc0c907b20d7424180dd003604f425784a7095a31fc01183850206006c09e80dd095a0d62011c01b01ba04f42568023019228ec3f1401b81ba006c24d84db0885006e06e807908d2287400d807901ba01ec234802f070a035c04e40c3965e229204ec0dd148a01e203dc0dd00f215bc0178e17098501e603c8383004501e603d83d913dd00d623a8aa501f100be06e847100460e0c06e835f095e2fb41ec8d45019235341868d49195e1afc0f988010f02206466885c68037006c01180dd07b20d7c0178035129e01e406f84af095612c45328d4517da03e403d8e190792074c0f98d43082a352408a867d026a222446440798046006c01a80dd00f211a457980f90952070203ccaa900f2070201ac3b7017600d2017c02300360374774804902d205e405b84db0186130c2a8809c8037008c01783830035030e25581c4803700bc08080dd03560f641af8003018635145f680ed075a2e1c0cf838f00561c643b28987003633521d6c0dd01da12c401780c300f600c41868e19022903b601782d109be0374244847100622872061c2d109be12bc2448471155100be08080dd06ba120c09e84af095a31fc6988e250759008e06e81ab07b20d742418023005e04f46958bdf093612bc2568c7f1a62030c08082d10912389407687370e7a37143ba89871cd233340de8d008187008c0618a7f01ba00bc09e80c306ba12b469884af18fe3894017835d01ba04f42568d31095e31fc0118bdf187e0f6469581ab0006120c6fe86691a0220f441a871d1b8a261c66681bd037e06ec5bf8d29050a3c64053887710f2163c0144103827a0d7469881ab1bfa34041c4888b148e28b2061c02f06ba037409e84ad095e31fc0118bdf07b20f9c61f80c91a562c8c593841908922dfc06180a710ca21ac08183cf06b217941ff886d07ee151c09f886687ef0d7c1fb4449827a0ebc1f2842f09290f961c4813c805f037423880dd005e129c257849b155228741d489ff074a03e43bc80d78a6e035a1e4c627059e14d45de41239ae235a435f8d6c805f01e406e81ab01920f641af8d4b00f600bc70c8d4303a60c346a48115071e00c409a881302463e62186c6270bad074e1af83d91a8a03246a686bd0d7e352431382ce805f01ec1af802317da31045c380c3014e037406483d9119a00ba0b3c0a710f504d61af8d491a960ef434881d280f711c406e40799c2e0372017c35f1a8a35346a486bf10f63ed436a402381ba03241ec835d06be008c25684a9096212746a68d231a8a) (ReplayFast.packedGroup 6 0x19c0a240c980de070c15840ab868e02ac18f89e71f3a26aa055c347130622144d540a7989635ac1f98d42814b0e4c4fd409d80063a3c5fa407b800637fa03bc49b08e901ce0f78a6080b7155c372405980062562029c0030e1100160018004804f0ebc07c401b8de230a400d8acb1961006e1738ae51971001622e8a6680070d74013800503d6000c1ec801b1a5607c40c78ccc804724fc7444005800a000e1ae835f004e348c0438002800b001401181e50f061d341ae835f004e348c0018483095a12bc6988c7f1c4a19a2015c2030105009e03d8003804e0d741b0835f1a82375c015813300a633941bb83ab074a000c00d87e513720e346b085e10139000e1b0835d1bae0d7c6a080270266014c672837707562e341c78d5d0056029401180050006063c08081eb005207943c2871a80a700ac1b0835d1bae0d7c6a0802700a629341d58dc306ea1544217858080a70d846ae802b014a0d746eb835f1a82008c0138003171a06cc02981eb03de07c45fe8d5f1e020f641c783a5048a00a4718871b1ace1e143c88cb080a7008c0028e0b03c900ae1b0802b06be350402983d906ba375c03b80e880a700ac1b0835d1bae0d7c6a08023004e00146af81331aba014c1bb838f07562e3402c8d111dce182c3b98d610f0a0e340f2801b1c890166013835d1bae04cc064836106be35042c18749013a3582029c361005604cc6ae8d5f06ba375c1af8d410046001467281f10cc2079468887810ba237146b08995013a21fc5c6402b86c20d746eb835f1a82009c624805310fe2e340158d5f00b2327c6ae405986c2008c08080cb19ca063c2c181eb14323442015c36106ba375c1af8d4100a621fc5c68c491662008c01380030b6e0f645478d5d020222d445d88bf10d202ac05383770ef20f4c1c783a50f8e1f0c41580591e5603a42fd80d7082623043c1853b0a2a1c640b7802a80b3008c45a85e5036e17dc461405386c20d746eb835f1a82009c00d805900a6016c51e405380a601ca065c32d1bb2267a029c36106be35041ae8dd70036014a039c36106ba375c1af8d410036370c5c68059071e06ac6248d6100e602742f08e3f123a032a04ec36106be35041ae8dd700362a3c6ae8059071e06ac0118d5f013a2ae440880e910a21592039c3611ac2009c1af8d4106ba375c00d8a8f1aba370c5c68059071e06ac6248ce50e6203a46af83ef1ef6032c71f877901ae1e046e2899503d638c42f18073061e11fc36c40d786c2008c013800503d207940f58e311ace0b7c65840cb8046000c3938ed080b30d841af80591a8103267178376818b077c1a3823081872de45cd81af16e1008e0618022811310ac0ba40239c7a030c0118213034a022204ec3611aba181c6af4077880e0272011c01b01d2008c2038077013b009c58c402380360e2c0748fcd00ee0e9c06280230bca0d8404e40c58046179403a8f7b02e9030e03d8076813b292409a8c488113186c01140778046084c1ae80770036069410b8d0080ef0d741b08d2706be021c691402384260d741b0835f0046348c6938d2d00ee30fc10a8d01034a006c043c635157901de1ae835f1a460d846938409071a3eec0c583d90192129c6988c7f1c4a01dc2c389670dd20c9444d88d680ef102451d8603086e04fc374891b014602841a488ff0092032a038c4e109b63cca011c023013a01da02bc5870c05008e03d802306c23584029c02700b5008e01388b90426006c0d280c907b2014c03d808700ae009c1b0802300e20e146af8d671a222e340d888c31176230445e82150b7216f428a89a30a7e33243e587eb09fd008e0388027074a008a043c3611ab901ee238807680e3009c1bb405980360e2a02bc0590426009c0438057071a38241eb807a80af014c01380c308021864129861f04ae096400e88b9034a33ac4f988b3117621a402b8c03009201c2043c059010e0224061c053004e0f647928376811303a47e68a490269021e5008e0907ae03e42348077804e1de202cc05306c23584013805907b2016e074840516310166704836100b2312414282151a2101661b08d5d147610241c68aa507560f6400d8b8d0c92357c717810119ca07c44594053993e009e1b0835f004e350402980c3018a2a3a029c0c506c2009c1af8d410186370c061802706c2357402c805b010e0f7c1f08d5f035603141b08053004e31241af8d4101860e2c074838f023e1f941f784050ab2358455c8607102221dc456885100ee2f1a043c02706c2030c1f08d5f07be2e34062835f1a82014c08088c30c0e35841c580e9080a047a02dc0c300b20f841b08027171a357406e8053189218847aa828504ae34440808215116901661b08027171a3574062835f1a82014c3828e3f00b606ac02c86051ce6000c2cc83430051016e1b0802701ad01660298705018a009c71f88710186040c1b9886f09920e3c43b836117fa2e346ae8c4916622cb41af8d4107960d740028003035600a402d871b0e3a0904391848d102a01642cd851f05ee03a41f78177010e022443a8541063a046c27f87ef0fda1ea43ef868508bd040e0138361018a0d7c1c58d4081bb03141b0835f004e35042148168818b0d841af80271a82030c029801b018a0f6c21984351f6621fc6ae8b8d1c7e035e0808868818b030c06b83a901b9009e0618027018a))) (q (q (ReplayFast.packedGroup 6 0x234658801b00aa0a7415281311972055c7998eed033e329c23380fd04d2260c16b81b7197a2c541df80c0836f000c00d8cb11dda13b427e81b681832bdc68780c0836f000c658801b00aa0a2c1b38cb5043e06da060ccb100363ccc2338b1515ee01bc060803681fb32c400d8f3302ae3bb407e83bf0ae903f6658801b011a01541458ca3002e3bb40cf8ca7063206ac33885aa80ab3bb479981270a9a015436f8e8880473bb47998af901fa1b7c01141579962023400d8eed033e328c0ab8b68833f0aa426a812682af32c400d8f3308ae04e46578ca7024606b40ab82f30f5a09a46c68e49123102360468ca3003632c479981231976067c65c8cb100363ccc22b8635027232bc0e08cb307222aec3d687af1b3e20340698a1b18d209a452841c1800632ec0e08b69196204e46578499160a0a2c63484970ec10706658801b1e66048c0078139195e32c400d8f3308ae0e4c19f8497160a31a2046cca31976329c046801b027232bc6588f3308ae070465981af08e232a412281e3802e032a0e0cca3196218d40e08cbb194e32c40468017048a078c0d581d703aa0c641348919024a0c7c27289a50561078e0018cbb011a067c1298c6903c60ff465b41e3800632e400d8cb11dda13b479984570c6a0d9c75c8cb5063609a42338919024a37b416b824109fa078a129c01b196229c47998eed0a4e0efc03880f90a9e241a122c01b05160a540fbc74b18d1078e58a8cbc833f32c400d8a3e811b2da40d6808d03361ddc17c801b027232bc65886351e66115c0e0815787262aea046c01b19620a2c14a8c691e66246406880fa8037006c046819f0006055c6598139195e120c0f1419f87d62da20abc08d09ae006a046c01b1962224c0468cb3026232e4001848302ae260465d4131833e328c00b8cb1023f0d9c08f800a811b02346518003027232bc00d8157090632c41b38b0518d204c40e48a4b1952005c0fb800b007200f450541f789060e3c038833f0986115c4e34131996218d45b481310381078e3868a6c82af0a2c0ab419f995223346584131890604c20abccb1033e120c09c8caf02ae05d65458cb282af006c241849916d204c600181391b6a32ba00dc131003632cc65384831962055c651819f027232bc1c881750399055e6588483194e006c65981310c6a04e465781af10820734654839906ae2da2098ccb10516246413d8cb10262078c65d41318906006c659828b1962329c09c8caf123204c46548ca315ca32e41d0867d18d21c842558b6906ce002c31a8df108e206844968ae902ae19b4527413184d229d43da8dc514d209ec651401b803632a409c8caf090632c470e8acc8037329c098801a831b000c0fb413184a606342418139195e091409880030c8a1e5c3de8d8d02e23ea40cd425393ae32c2122c9d31961006e00d8cbb011b32c433b808c84830efc30b85ac83c70a2c046c62d06ce078c2c5401b9946329c2418177196218d40c68cb90cbe005c09c8caf09060a2c14a891918d238ec24f801b08a6115c19f838f0b5606ac6df401b800604e46578cb105162464134824116d2049c16b829518d218d41b384ed003632dc75c8cb509fa32f428081fb0016043457480e1077e023200dc00319620a2c09382d7027232bc3518cbd114232d457781f100362582120c99b12f237aa118c2890eb906360c681c58d8e328a0c6ccb1031a32ec254862706ce162c23981c483c737c409381d38d6a278a0e2c803124a14ac356850a831b32c4313818d03832674654418d827232bc2418cb1002e063422b833f071e189c6df81c103560a2c2d5865104c506366588139195e120c492818d159a0e3c0e0c003100e36fc41d8e50831b000c2768cb106ce0a2c09382d70d721a8c65e416f85162b9209cccb1010e070409c8ca902de32cc6588483095a063465c80031976276c57d41c1994e32c409c8ca902de388400184ad197612bc6348295090632cc0e0818d895a129c24d846f07922db407c413982de32c41b4818d027207141c583eb1ec615dc2b884e11035071609c818d02de32c400184ad1976120c6598afb0516070457d82a10c6a0d9c178827d16ce049418186af05c904e66588139010d070e00187c0836f07dc65b4139996206342568cbb095e04e203bc077071106366588ca3031a06da0e0c981197106de658816f1966374465341b58c6a12bc2288edc82df32c40b7819f95da32a20b7ccb102de329c0c6cafb010e18d455f8003051632ec0c5c4830ec105e6145817780061d820b7c16f19462b64001816f194632c431a834b18d232ec4058def1cd205d60d5848682df32c40b78cbb095a0cdc5b481ad1b7d05be0018635069631a414a816f196e1c246df8c29035a102447f8b6882df000c31a834b07fa31a20b4c919076204920b3c65f003209f431489e116ce2b041538ac3060609920a6c0031db104fe6538c69052a197c09f41439232049418f82b1058a0b1c01c413f80060ecc4bb8039084e16aa09cc65f06ca09ec0a68919063e0ac41a682c5058e063406a8a350a6504d608f8a06826718b455f412388e232a208fc0031119026625c8f05136a0264483411b92e2064a08ac00312c1040e001848f13010406001880681bb0eec359408f87062d6c489800b00de068c166808e81af120413140cb83360e4419940678a6e) (ReplayFast.packedGroup 6 0x76c40587bd19661db44f88269048a32ec031801b087a029409c845701b20434089803113b9029600181a5034e084c14584110dfa1d82014cca3197632d403e801b00c600a465b80a5195e094e3e285d3185100a60018cb50036005c2c2880b0df61ef417c876d0fee27c474e826903d6089c6578029073e045c7a685990b36115c1e586050cf612dc2ef4227891e266a014c0030036202c3b689f11b362144403883b0b0a1c7431b8017044e0a2c3b086650906121415d80e90716211c1f7838f0d0e179c2638028844f000c405876d15ce27c2084c7e113a2042203ec01b197632d403e8cb908ba06ac362850d18d20e3c1138a7116d1089e65c81ab1976018c00d81b301fa32cc6578ad50b560f4434a407d800606ac031807d16d2090465b8991034a30a41098223044e01146ce82d704e62502120c00300c6201c6cd883b10a2076c1208cb2848b32bc24786a106261d84634845705160a0a120c1ab034a069c109828b0bd1076e00180630036126414587610906123c19b8cae80fb06ac00b81b3196601f465b81318fc20e3c03189911852042430885af003627ec65783650bb60f2c448407d8006006c0318d9b10a201f4241848f195e06943be80e880fb000c0318e6d0ec1018e0318ad9026232bc00181db18d2006c03e824108ae28741c785628483076c63483a3003504c6503803d0006018c098807d07560e2c241801b19460b044b1845700262db41ba8bc307be233a0edc00300c618bc1558df1026201f41b1800b007a01446518ca7021a03844a3838305ca2f0c0f7896103b508f600181ad101606dc3b6828b115609a44f341db8dbe32da0c5c4b90999046e001880a818f22e45548363018e002a031ccbb0036046c634849300c6062c653827b1caa06443638cb303560e0465c411b80fa018c0c583630235018e6518cbb194e018c65981af03b631a40fbc295036d076e6538ca300c632cc0d7807d031632ec00d81f7195e071465c81d7071e29c4721813f04aa385413881da838b04340e241f7831601f46518063033d075e7a28e40838b11fc13f80d8833f0eac08540638316006c65d8ca700fa1c541de8e191206115c657848f104a1f4c3ed8d8d0e9a018c63482951ca239a2031c07d06c6002c01e823d00262f0c0318e42831732ec098818b04f606440c9824f03ba0d1c1a682c5129a097a0c5c18b195e006c2478e2300f9062e549807c829b2a047204131800601f45b48ca3001e0d8c446800a81830a2c0db409186c609fc442847f01b60c043bc8067001501f665380c101222b646548ca3026232bc0a68cb9002e067c03e8c69016a062c1348afd1965062e00b814d1972067c03e8c690556062a03ec01b08ba194c248807d0a461f4c3ed8c2907de25a46c6823d01de067401e8ece833f006c0a68cb908ba005c145819f19662754424848303ed067e145818b8036053465c80170c5e255c4f38269031631a432984910c961f44177838f1b8a19ec269418b9be204343a58947090601bc42b81d5071e29c205ec0bd03aa00ca0a6c623002e006c13f895715ca221405a828b054a31a4248884119661a3c0cf87d709960c0c1c7806f03aa16aa098cca90262053465c41318006005c098414d9952005c572828b000609fc503803d0e0e1ddc6e38cb30d1e0cdc3ae87d7113a12cc2bf413f9c8604fc5384091997603046548ca70036062c65c80911caa32cc0a68119195d053600d8ca9197632e472a8cb3029a31a41b2811b801609ec08d414d89260a543654091831632e465d8ca9194e006c6518017012232cc0d78095029a0e44657414d803632a465180171966329c0d78095071e0304503803d04de31a4085ce4314e2042c09fc255058a076a085ca070e962ba425a8164812b3a7c7a98e5e812332a400b801b031632e422e8cbb194e03040488caf091e21341c780950516042c634826f0a460ce436e807d007a0fbc1098147014630a2085c28b14e206ac0db4095995e32ec00d848f087a025463484c1052a09bc46c8df8812b29c4086874b1c2a2ba40eb81d513d209dc25d871300de15dc191830700be1d5a048cca9002e030447f83b3027e281c538810d012a390c0d581d703aa0a8c048814d00de042c1348dc8812b2ba404a8e42831707146548ca7031632cc0d781b700060a2c4a48f9c831732ec0608ae50316115c13f888501b2044418f8239821a0ac20c5cae50516062c65783d50035062e001818b066d08c622b823083830d3451541b780062482060c0c119522da465381b71972070456c8ca28383070414581e380061e520e0c01b08ba18bc4f382691bd61dac3b487d9101a190c33d8ead0cf106de65486c7194e2da40468ca2833f115c0abc27f0eb903065b48ca7018232ea09cc0030676006a060cca90022006c0608cb9024632bc654800302631e6400d4123891e369a060c1c5000606b400d808d197203f465780c1124103f61c9884c818303043198cbd00362c24586800308ba06b42c286fb1bfe14343ec8dc5071e0e741cd88311bd60e2c11c826b0906110427784f50519030600181ad018209a46e582628183000c37b8dea811b000c0d687970df636346e2819b12ea37aa00dccb115be0234651801b027232bc6588f331dda115c0cf8ca700aa0a2c0608cb3035e11c40f18ca8818332c400d8f330246)) (q (ReplayFast.packedGroup 6 0x19ac5d540e18556038402844b182fa1182244c017091112be10a832c84732bdc13f888515ca14cc17182c7047112a60f88460894b0e3c72f44a1842e01ea01dcf890075127e10781ef04d20a0c05a8c88893b07c424ac76305a912360d7848993160e6c242c77704d2066c240c28b128911ee023828c8677010c19d4477841e09a416d447597120dce10b83728387010c0e1407f835e01fa237c6e10f250eee00781ad07763aaa107c01303de083c0c3446983de0a0a232c1af074911861e78a7688bf06bc1cc8dbb1d7a0732229c01303de079c422818682971b3c3d3814b1b5911262248c2a82eb05d40c3445182ea079a227ca271246221422783031ebd113e5138923147e1b4c564444d88e61e9a225c2d706ad11266d28bc4888707bc179444183de0452219c38913ba15442be841288631db44cf4031952600c2149c48f052510be14583ec875b115c1d64429854e24f2213c57b096a1c0a20ac28b12790f6e31983db13091046009828c881f088455a44078bde046a06bc633054e035c4c643198632046a200c7bd04210ffe109835a87fb09a412f43f78392221a1bccddf13fa0814043893906f10fb64bf82c087d306cc1cd43e783ce1e1c26243e5801e0a32058c7ff058102ae23f80b104fe221405589bf0cb50f7e23f89b715110f6e23f827f1c5622121ecc2d70d3d0f5e46e877887a707c41e8cee302350f3e385811a8793251c17243c785ae36e21e1cdb705a90eee15d8776876f07c417941e1842e0d6a001c00303c10ec60018524875b000c3fc43a580063a3a1cfc00312190e760018dcc80ff000c03f439b800636aa1bdc0031b110dce0018a7c86df000c4304361800626021afc0030b810d760018e9886b7000c6ce435980063b3208ec00302390d5e001895a8687000c3a3434180061b3219fc00307f90cee001872e866b000c3b74333800615b2195c0030e650c9600184f88647000c33a431d80063f3a18dc00308f50c660018f348627000c331430d80062efa180c0030d450bde0018a9885e7000c37a42f180061be2177c0030e010b5600186fa859f000c6cd42c980061612160c0030f2d0aee0018706800f000c00342b58006218a157c00310090aa64478a72854b12943a5429d8f4e2c2c22b8aba851b000c4b14285800606bc73840238962008a141c3f91b1e374a139c1f1042a0cb46ec883084db20742f5426b8016059609f816484c3287442d87e108ee33ea0b2cae90e9615540b2425984b218d423881a11e662c7424f84ab0a1615e477d852d06ea24b41e342598c6a370423881a11df63ccc253850a84ab19ec30285a484a70d8c75c424b8516091613489448483000c4a542318006202c3b681ad001e078c75e8184841f37646e941f796da083a0dec3631bc506261b386351d7105d613483ec80ef01dc1c54167871e29ca07bc1af03ed01961b28eba805303dc74080fa803700a456c801a80c717842d78f30803732ec0318caf003604e40324063800632ec032802900c6160c0d581bf1966059c65c82451d31059e65d80630052160c1f58b69037e059a08bc2891c0611fc1bd40659952000c03181750052006c0328cb908ba201c37d85851baa36dc0c48caf0ca631a42b081bd037e2da408b8cb28313006c22e8063031232cc08b85cd16d10626031801b026e140c3644065800600a40ba8065195e0624659806307d62da41c9850300360c54545880b18d2120c38f81db8ac20abc07d81ab0681062603183eb16d20e4c281801b037e08c42b084cb18d10196001806302ea00a41f585030c46006c2c2833508ae281c7d682891c06036c0c48065122d05d6001801b197605d465c845d100e37540ed8825195d076e001801b197605d465c86fb1b6e202c3858807101a1174014806306ca076c659811714362da41348e651442002c10981eb007a07920edc1371cd6140c1648e9f071e3ce20bac01b197600a40ed8caf091e05d4410806283b7000c014806307d62da428181db19660e7c37d8db706de115c50382891c06036c06c8065122e0b520edc063104200a20e9c38f00d100a6031841f005100c6154862f06c6069c4e48a131c0a077c1a68f9503a60982014c003003632ec65180311972090465986fb0fee19f401481db14262da40d9859b048b0e3c47e4241803632ec0148a9303b732bc09cc48f1c4500c665d8031195e006c2478e23005100c600180291946284c5b48a931966202c3b68031133e32d2018c003194600a45098b69001e06cc405876d030a09a437d87f711fa11fc1c787790b360f8433d865d122e036a014cca9006200a2098ce3704950296344864480fb005c09a4031883e018a014cca30052000c65d80310dee1c3a018c00300c606ac0188cb71322069461482131b320cb2018c03104822da2018c1ab0006006c03186fb101616146e2870b0f7a089c65781a504260cb437986f11d8230a2014ccbb194601f40148cb9006202945b440fd83920ecc3f040a58006006c22e80630d8a202c2868c690eda0e3c4f88269054e3852018c01b197232ec07e8caf0006006c65c845d002e0cea014c003194601f465a8cbb002e00a45b48031196e16bc0528cb310161bec3b687f71d3a07ac0988caf056a0e441e585990c0a177a098cca304a6018a052c063039204c2018c003003632ec00b80630b0a) (ReplayFast.packedGroup 6 0x7c42838c9081330d8c1c1823517da2f0424f8d46812b00fc03480dd012a0e0c04c8c8d08ca2ed204cc099021703741c180690c660654118819f1695026604c81af00d2037402081ef0cd60dbc14187650ffe042c5cb8b9307b628ec2528b94821706540cf409981ba0e0c034819517fe01040f7819f073a2e3a04ac36300d203740ca8d4b1a86321c6d283db035e2fb45e08d4903de19ac1ce8765170e1ffc252826a809b01a45c781ad1672122201fc06901ba065401f8d2918fe348c0d78ec117be08fc0f780410eca0a0c6c687ff1a5a16cc2048a3b0e8a0e3c6988e5f12a634bc11c8b7e807f00fc0d6801b008e122201fc06901ba013400d803f012a3b045a58099176902563158d43190e02540d782ab042e07ea04cc099140d00fe3158af712ae132c037803f012a0d9408582351725042e38880b9140e02646488163081236c204ac6df1a8d00fe01f84d3093e281c04c84691919013600d806901ba01340238441021602545c38ec116950256319806901ba12d427a8ec11b4a02dc6a18c87035e04344a38ee900660a6c1c78f8b049e3e3404a8417080635240a583e289eb273c5f644b59a8e3b0460144419a963b04603410b8bca078408a810102360b5c0f8880d0eda12d42d88633107238d444282691bea29a435e8e5d1ad9013601f8441009a32444e78c86809b0134034819515ee1354335876b0ed20be4406810b139e352c5c3810d047214cc6a482691f81042e6a38b93021608e41c78e9f1aed13562968d4289a711a45c744bb802612ec11f44cf801e28421b7c04106dd12d66a28ec1180101a625a806901ba133c318899d096a005c00980dd00d2133c1b38638899f004c26783631b4a2ff2267c0171a4d12d625a8aeb003601a425a83631c3e00f415d86330e5213146b044cd857613d225bcda516a112d625a83bf8d4a006a05dc0bb077e390a25ac01b008e12ac691863300ca12be1db8d2a8747046c3b683a289571bbc00d4453870630021e0c383180d01a600d804701ba101422983c106c61ca4007801300d211bc5c9406986c60f1c1de8da5176a124403443c188a6006c02383c101b9121657b863309550f060078013002e01d45bf8bdf078e0f046d280b718fe12442378d2d090a34ac0f8811b0b7e1c2c1f7855d03c912162c685b70c2212142a9893488a7004c00b845301b912ae4ab84cb161e0894037448590e63a94479446f896a1282229c4531a460e0c5f64453952611367608bde880b2ca400d43c78c6604344a3829b03aa02e401943a38e16114a1d0c73d020101ee10a807a81bb037400d4053852a014a142ca971b1e12ba120cd4f1a6a284c5cd4209801e06b415d848504810376142801701ba0824318899d187d0a1610480dd05090dc624b83a086970e3c1ae42858c620d9c02382bb0eee133c1e38eb9189d09164918a3f110a09fc32c40dd84120374122800f002e18c44ce8b7e83f72514133826905ae06146ec8da281bb0a14122801704121d0407a863103f6037457682150c620d9c6948c7f1d86052426687731a5a1e142578d2b089a34bc1a582351a610d2e24b8295107d07ee318899d03f631fc2668db31a5903761b38195120e0d2c13584ab01b90d2e1be8367032a241c0058ae914de120c0b2828b12290a16122837104120a140fbc47103ed0a161a589cf002e34a41428d2c869718c40ca834b07660cdc24d84ad094e1d040a180f904fe38ec44e4371848a005c3378208864b26746914245848a08220fdc7410c620d9c0058371009607ec1df80bf1c8509160218631096d08262698c4909a60c940078b5909a60c9400980170002082461f83a3189618cc0d7818d189e094c626811b036e1db4145824503010e8e70c8457175202f41d18c1c8413134c1928017032a310461f890307561354625810b189a06bc60e846f189e06dc1c48209052a1d6a02fcdc3080a017c63d44b1835e0d7203dc4b100f513c6025800a89ab0d8c1d5800b1e02012a269c3250c660004269414b8c66052a240c1af0ed61ddc2408184864b1a9419244cf876e3132199c4f709e2107426786a884db0fcc10e826c864b0c9419984d51885092e15d824a89ab1e8403284f918b1104e47f83371066154405f841284971ddc12540bd8c6604344a380bd05350c9626a852f064a312c0d7849d18990c9629784d5064913e60f884f8864b3104626804703e20e745ac8903066e30fc241831d13160c943ed878904d225440f3895518a114be26a8065188114b64e78d6a849706bc125452583562822061c195035a030a125c19b04960e6a0dec62b0379147e3f08a4110b50bd63d382f50b623f1c367885d05c2210a28ac3ef065514465f784c71aa1141e0208282841f010410744ff835a003c001828c8623010427040cb835e032c75e831089fb010420844f98c660bca0d8c1b100f513d63bb83c7842e0f1c1ab44ef84fe0b6a270c01505191356319804309a9137e2418147120d063610b818c89a70854269805289b318cc26bc2c10236363470744d593160a420c6c18d09a729e41ad43c18782044c77444cd842a13141f9872d1d65132e3198fb8898f085c08e44c58f121ddc10b83c71b1512f63de87d9029912ee15d876a890309a42408dc689731f6c3df814d829a209225bc2bb05231ddc3c48290896b05f408a44b398ae)))) (q (q (q (ReplayFast.packedGroup 6 0x70e0da8273187a307462580f7038509ce31a8893010e24f46298483051605ac0928c4b06c23142130c9cf00a901fe02a8db304c20a1403f8273002e0ad41b286351d72006c02180170c6a08541d083b71ae90ad61b286351d720b6a139c3650c6a3ae46988d011a5612b419b827316fd01fe1ed80170266346c03f8d6e850b098402a81b50c6a0d9475c8285002e0b6c02982b485b7345402283b6856b12a46474285836a31fc68082851a5509860da86351126021c49e84830516098464a8d31002e0b6a130c0551b6618d449e808702d604941458483036a098400b82b505b70cd400d42b5991a0d8464942619a520d846974055836a015210ec4d7198d070e0998c52817f08c45ac4055803601546758c33017e03760998cee817f31bc06e8cc7043a05240218ccd052a2a5456281c30eee120c1c280110ea63bb45b784ed017e04bc11cc2df19e103760a48ccd0c6a021c49e823909060a2c28180ef0e761e1410d879119e22bdc3a0834280ab006c1e0835900aa0c0c61f8c5301ba12b41e182da80ab0f6c00b801b06fa09846488c9514ca0de463c805505b60a2c3db4261802e010c18d87b304c20b6c2568d791a360eec10e833b172e0ad419e8d6e85b718d416d4261802e0c6c3d980331a2e346c256851504c10f6e0998d3086b30d6403e8c3e86b30f043618d2d18fe0d6468043c186fa224c04383c118a62994698801704710f0604384830c6a0ec60bc893c875f0ffc0d243ad9566169a1d0c2df06ad0d6614a8358870f0d9427843858d322f7c0098ccc86f331bc0198c7881bb30f406e8c32818b271406281a686e3331c00b8d00860730fc00b8c32848b0914227414382920c0a05fc1331e66119c58a83af017e2c4c0a143438c6a021c49e8e370936129c14c8081122603e42af89bc8667333c0088b728613086c3954303874203ba17dcb61132d0bd60c889e503250b8e0c889ad03250a061408190809b01345e842db8a2e0982169c5b50b1509e631a84d684bb0a6415081f700de0c2412e412586ca054c0998635127a021c24d8e8b05320a841698279024a0c0c5b342d38db601bc32a89c108d62762168c06f0446020214ec5d704d20eb2141cf3304c2119c4ec42619e661d0c1c3424f84760ac20d2c1a9034a0a2c0d583b084971e7c1644239810e2bec241828b066905b617d816c84132cf423140c382f6030a055c3db0155032616280c8840b065c130409f8492027a0fdc2d10ea100fe000803e83ef38dc68f41d793ea2d1a0e9c5b110b107360088f4c838f18bc4ab403382f600ca0e2c2d30b45067e1538aae82d72bec1028133010e18d41bc816b033d06f60e28efb037a178a0e2cf1703fa081c1238080837b14ac2bf8924833f067c1c28a850be229ea0cfc389033e168453d85f30349067e4bd8f7482d71a546f681c681fb03f42fc410796e200345e740a59b4a2d32034c47b003500ce0198069002e004c575803306ce18e406e4069814a05ac0348b390bf9032e0098442806718cc052803300d2037403a8d5d16622cb40cf81bd17fa0e0c693801701960e4424087bd05f229d41bf81070992150c20d851b0d5106f6019806908ca35720cfc03300d235740d780dd16562ff41c18d27002e05aa0c5cb4907062df2052c0a501ba062c0b58367002e004c04a8da503ee2fb20c5c03301ba35040b580131d822ff2052c06901ba350c319836500362ce426a8da508ee2ffa04cc49103a6029201fc1af000500ce04c8013000200fc01980dd0316067c1b183db1b4a18cc6028371031a301c36f8c02833f03741b18da5001e004c0008bed16960eac51d846f0969062e009806901ba0d8c088cda517fd026601f806901ba05ac31980990222053601e8e1e82230d8c55682ef099a0edc6cf8dd51ad635a410f814d1add0266319838317fe010426684d4807f00cc01f80990316005c0098bdf0c66124422f8b7f035e037c06e81950036067c697827f110a2b9416d82e3051634b40e68485071e0ac40888ee8833f005c0098bdf0002037c1b8846f1a621214696409981ba0264019818b807e05ae1258165808e006a026c3651d7100fe0348d29007e013400b80690c66037400d8b39063a0edc34e84890fb61ecc6b4838f0356194c5398d6d05ea13b4507403f80d2005c319801b16720d0c26a4033806600fc0b5801b03160d8c06e81651b4a2ed20b2c0dd0316011c104824b07b606bc1b18069032a0e0c0058b4b180a05941c7846f03ae300c11a83c082d70d8c03480dd00ea0e0c5ff80130082006c59b8b330c660c7426687bf0fb635ac11a8d6f091e0a4c7208825066605aa019c03f0216067c0d7803318fe005c1c8848105f218fc649829d093a323a019c1af0c6601a406e81bd002e003c5ef8b7f1b4a02dc0868ee9128e00cc1c7829b1f1a0fbc4dd837f0e961efc145877e837b006c023848c833f01a406e8d29191a2ffc02680b716721494244418b80260104246410b80820e8a01fc03f0316067c06e8ec1001e004c034810b17722d0c0d783ab094228ec5dd419f83160d8c01f800f002601a406e81bd07062fc45a481af09422fd40e28235033d06f66d28bb2833f06541c18e1f17f22fc45a48bf702ca06bc1a5418b807e037404cc017002602562268d22807f00fc04a806901ba02640de818b0706323c4e78c8d176a) (ReplayFast.packedGroup 6 0x101c60442f1803e3372174cc751b2631ca16dcd271aca18ec6ae42d39ade2a2c69841c38082070a15cc3ad0b510ad61cc873085670e441c98b8e855f13ec148c2df1f5d0a1627d878a84e70a9c062898e84db107c6788cef003624bc16f89291f5e084c4c78c6e84d72f340f98ce88473217c66941e9925e2c7a0f3c00d1799007e00f8cea83b70e440b841d780220e4c0b8c2c11b3e05c473382b2817b36940eb401f83b60d9c00f81e9017a31bc0f383851b4a30cc1f9821b00363acc396864483cf079c61983f30656006a0f3c3671b4a2f340208316817b07a40ed8367003e0df411c801116de0e146d2801b1866079c16b82df19e202f44c68004829b0a9c4af81270906053211cc1e90dfe006a0f4c01f1999076e6758ce503b6007c66681650b3e31ba0edcce503b6007c1be8ccd03d2331c0028217047202d4028862f05ae0bf400d82e9070a02f408683c8847307a46638cef091e006c1738ced0c5213ba0f4c2a7083e126467785cb19cd079e1f9821b056e137c3cd41db803e076c199847b1949076e00f81db199a33945b7816518de004444041db803e33346728b6f003605940088393109e0c741788483091e1ecc38c8cef1d3e076c6768cc70c4613320dac45d0565067e2008644803f007c675414d85ae1e6a00fcaed003d051e153841f021a067c3a589e90e25014e0a3848312bd007e6728053003d023e1f981b480a70534672837d00a631bc1398cc7000a085c70c8457067233bc317801b13be1312029cce506fa014c6638005042e0ef453881ab1d521ddc3b9878503d20b5c02884bd19dd014e6728a4b083e339c677848f00a633b433e831280a7339420f8cef091e0a9c1b186291f3a37c413382d70f3630cc0478e3704d633c200fcb6f06fa079c1398cc7000a006c0298bcd070630cc1f98239003e18cc3178cf11bce33ba00fc3f3042e384c14887bf0e5a0dfc00f8ed0847309b41784053842e003402983570c6608e2139c41f04e5079e022804103ce30ca141c041179909ce09c8cee84d724bc3f44261808219fa12ac2d50d7e1dc211ac277145505ae020816a8343125c580412187e617b2055c3f31ced016610981ab1215001666a805919ce068467280ab199a0e444fd8cef0c5e2a2c18a848318de02d415582690cf219ec002827f19d902ae6728cc7024233bc31780ab0c5e094c6748ce50202214c16487d90f7a046c1b18ce7162e2c6c2f28ced046a31bc24885bf0a3a3dbc223841d072e116c29f87f50f9a384c1fd423599da08d412a8cf082430d8c6638ce7024227ec5b7838f032e09ac6768c6f052a040a0d0ccc719ce0d9c31a81a1199a0e4408d8a8b09063ccc22b82b3070a36947098c32834318d416487bd04c233bc23881a11e6615242418171071e0dd436f85290a15098666382c90f7a0d9c673812116de233467684711e66120c0b88361071e0a541358c6e84ab1afc1ec805080b3331c675821702ca0164319818c80b3006c02c8cf080a7003402941f58726004415941e787062f32090c1210581078e1cc884e836b14f418487b8812f06d404b41cd857617d20e1c1ef03cd06d619b84990ce60fda099c92f12b9022e04582c0824b0f3418640fd85ce3462079c9710015025e0138337076623fc07e84dd093207247a080f30826025a07bc2c10426022a013c1b502662bb456f8026810f0f0c0e64027804e021c1b2800b007a1bac6774087804e34c2029c0410999009e56f802700a63b040eb8068809b07c4400402780a6009c0268759010e31bc19f8cea810f0cdc029848307661d647608087098e078c648408783c62ed2026c027010e03dc092863500a63b042db8311009a2ebc19f8bd2824b014c760811b0eda04945da866b1919049608d8def00a60a5419f8dc7024a35aa07bc02700a63b040fa805302361db46f780f7098e0e9433581c3024a34e207bcbb117ae2f8a043c0270032014c03a80f704aa021c67481f3079a010400a86350c9a045416782c908ae1c8c3c2880905f23ccc12181e70b8a0db424182d70166099c2c7842e810f010400a808684ab03dc01380530c6a06f40facc6b067e049466741bd8082032a07bc02700a63b0407b81bd175e0cfc0928bd2837b06f400b805306ca12740d78110837b374460a40f797622f8c07b8bc8804f014c7608635004e1d6419b88ff0766120c1f781bd03ea331c0bb8ebd064507d65ee82cf0626214412a85e6837b014c76087e6804f07d401380531d820dc45ed8cc712de021e0f78272804f18d4029808715f61f144e18f73004e129c14c82a10af206f20fac26103e909ce08d82af0e1611420fac0531d822f6c68a8cc71a0207d468942618c6a014c1b28afb138610940138299054201bc16985010d75078e08d8def052a39a472783ec83872e94640416b83e6045202dc7e300b603a2092c409052a040441d8a5c81bb075c146407794863cb42ee4027957a129c24d8053004e01da03fc2df03c1014e56f805280ab120c710405395da015403f8c3301ba36cc0928cc7036a014c63741258c6a224c043893d19de120c145816b024a339c1b08cec80ff01540da863506ca01fc1818c3f183a09841398c3d03863ae462681e318a612b415c8f33066e149c5ac81f110621dac17c828283c70a540db81e3058206ac5ac874d07660cdc2418e4d0ccd)) (q (ReplayFast.packedGroup 6 0x12e205cc1ef160d02ae1f083d6810718442d780830bba3cbc796830f0381029664880ab1929025623889b680d3276441b405d818a06a202dc1e716dd00ee16f801a8073016c01c8065083e01a402e803b00b6349c00b80fa80d3339402ec05b0072017401d8ec1070a01a202ec03b00b600e434d8cef199a33a458d82cf05aa04047608723101236dc6ea8283070a09ac5e6864d079a2a6c22e845906da01742e2842302da04ec24584f7088d024e218811a8077016c01c803b0706284c02c806985e6042c60040598026003c5a5403b807200c402d80390c6624f414c8e3700762bdc55b806f044233bc67381a519d900ee549803980b600e47a4899101261b7c19b828b019201a401d8d4f1aaa0dec6a9403b80b61b7c6b2805b019218cc12986df1e920a2c4c88337054208a401d80d70a320c240d58059012a0b444d98269060a061204ac05b0192035c7a4828b13220cdc11480590b6215ac30a80950c05016664b837b193100ee67c8cf306f633da01cc0691a82016c04985b104ba01a401c81a3083e0b6a01cc069061a016c049841f0c660e0c01d805902ca00e41c780a501963042052c497109e004c5fe40399c6e287457b8913007200dc06880b903ed01661c1841f00ce016424b8d6480cf004c0078b4c80b3037c1c1805b0b62097457b8e1f007a0aec427876b071e061c1bb826900ce2b4c4a2403b870601a4186805b012601640b2803b07462eda01dce370c66263452882e1007501660a58363014a01620a5c383083e326c60881ef03150296009800f0149016602d814b0b62097464583831c6e01642d88633054e294414d8269153e061c50a82570ed2177440686bd0c82358a02cc059192d02561f7819e8127024c034829100b6035c67282d31916357c11489910a32016c06b8f4905420c240d5809503050c2600b801306562f820c1c1f10dbe060c182c7651b3e35946ae8af11a4d0b4e529805a8127024c148c0691a81024e034841f061a024c0d182db0706016c70f803d06b20e8c60641a380d2322c06b805a8317016c4c6817785ae05941e840fb85e6357a04ac99101f6016a034c0690666062c02d814b083e05dc6438d4b092605941d18d4917da0b9c1c1809482ef05941d18176831701a4199805b02ca0d646a241779c6e18cc4c68a5100b20b8400b800f0076062a049c33b00b501a620f805b0522035c4c881ab1e920a2c11485191c6e0ccc319809300d2094c06481770346107c00b8013001e0cfa0d1ce3705aa0b041648dc50e9a061413489b302ca0b44180830882ef3d24145848f02ed04c657b82d08193035c2d989911e92107c71b840f0c2203240fb86d1060a177207dcf4901ae107c71b8af70191024e4c881ab1e920a2c06b85b30452107c71b8131066e095c30183ef01260d0c19e818303e232740b288548127123c3348b03107900ee153841f16b6244c03781a3059a0a7c07d815b012600ea148c33300b601a420f85b104ba0a4406b82c90f7a1f6464a84910a3a3dbc1c78457143a0b4a148c165083e16c412e814b020220ec16486331316005c4fd83d5071e115c50e8415052101a6199805b00d20c5a1acc1f102360f4c3b6870b05ae079441c821304d2264c0c043178676040441d84050002005c009831708a634aa18bc41f07a60b5c71a828b062e0a4202cc11b0eda18cc4c68a5105ae0594134835b00b2061219dce370c66103c49e829915ee01ba12ec41f0c66103c12e893c80d3107c02d8e37066604c4110806906760d0c1798d728687107c00b8013001e2adc19fcb85161e2fa219ec7651b3e14f464a433b844218cc4c68a5112160b5c0b28269035635cc0f88767030101a602d86ab067601a400b8ab71a550cee09882211c6e0bcc09c82e9161e0e12179c1f10c660594179433983e2171a199c33319a9052e20f8131081e052a199c33300b50cde2d981310d9e18544d34333803e3d2415080d7132208a4637801f0b662bdc52b85c90c050c8e4c481e4852334bc69482911a610c5e1b18383022230141488c0686132e5c5ca8291171d0c06007898a85d3005c0078b7e8523123c4b64187830e07bc60588ab169909b60b283e480b7016c00d826d05d208a47a482a7132206ac28c82a106560a4402384bb18250ba66b3841f052236942c4893d05421b9a148c2df06362ff2136cce500b7016c1488ec1003609b418083088523016c20f829104523d244c8851900360a9c15081ab05d20cac18b8d4d03560b7c5028bec862f0c5c023832286570124587809f00de09dc57142e98982006c082892f19e233540b282e91b2636941958c7285d30da41c28a0f18dd0a46148830100350a4602d841f05d20a4218bc2df1b26281460342e9802e1fcc1464291803e33846508ce309f60a446368ddd054e2b9466f405b85d2107c3bd805a85d30ba418b801a8647302411f80130f190c5e0828317126234cc691841f0666369419143338b1210a42608c7f0657124447843179c3e0e0c01e8317060313ec16f83008647107c16f8d93180e0c6e1e781c2862f104460442e9820a107c49783131e920a9c2608ccd0036107c0488e1f070600f466a8f49054e08a428c8bcd062e292c34982e909222b3c6778ced0cfa339a18bccef16de00341494313803e3352186c01f19ad092e1258b6e857b0f3402082bc8613) (ReplayFast.packedGroup 6 0x154014804f186a009c618801f00ba36cc61d405d80aa013c20f8029186a009c6188df3184630e45828c1b092e18d461782df151630dc0eb835b1c722d5a027c055005233940278055004e3352027c055003e00a4027805d18e20ab415380e303520114109835b05ae097c7ca827700dd01765828c6e809f015420f804f15f60a2c00d8cef01ea1832027c05519ca00a620f802900aa30ca014c05519de015466680550052013c04a801b0086123c21e892f18de0a4c153850315161264673404f8b760c62014c43d00aa013c66680290a060184637402980aa10f402e804f18de006c02182ad054e06a44e282130052043c037827701d1013e02a801b00860204082892f0096037c2498149141a111c3e987d51bd225a43a780ef01d61e74096828b051e0bb407d81610352084c759808507de013c0358f65101e15bc5318ae505d5020602e804b00aa025c06b8c6f003616cc4e584930086332c281826f066a05bc66f404b80aa30cc02a8ce500aa33bc1b1805d00aa020439480c9003624bc6378043054e0ab40718ad51c3e06a4037804b042609dc0a0825f01b60b5c22b84451d261f52040c08100ba0324529810b00aa051c07b410b80aa0174064815518dd03de6368c671b2631d2064c05501ee006c02180c919e103ee65080c919c503de1b1872900b90206040805519c9020602a808119dd03a6225825e8103017402a8e1f0096020463780a59c12109a04ac0d718dd020624981330c6624f4145818a80bb01546198055003e017402a8cd480bb0154672805d00aa0184677801b18de07a43198e3715ee24f4040828b01ed0186153806080bb015467280550036017405282a7131e035c5728213005231f4119850912be120c0218094814b015402e801b19de0294145893d0c6624bc074850305f60abc11c40e98086283463740a5814a140c66640a5821631ba04ac09519a60b9c67e405d80aa0c4c509805c812b0b7c142405d80aa006c549813b00ba0a2c04a80e907163dec1d38088812b120c0a18c6e80ab00c40b2805506060a32026cc55009a3132047cc4d189e31546258c5103e2181c12a405380260252018c031112600c4029863506ce023c02a801b1d72011458280a5023a005c64280fb1905029658280a5023b011431a83b7191d02560f781750385023e0188053011e18d41b38055003636cc75c8635023a120c24b8eed09da025400b8d30823b052457d828b01de03d639f8644812b01141a083b705be361a02acaed0061014e01880f5023a023c00d80530256053436181210b3a015404a4053811e006c018811d02560114029812f002e22840e68c8e825f167404a84831e6611c463f40958026086c2b487b90f0a0cb463f8bb5012a323a090c121190904ae5828c90823b00c4449808f0bb2023c018801b0256120c24b8f33023a11c469f411d829201141f9821b1562184c08e8d73180e389c698412b811e006c095803115da34b2095c3f3043625cc2b440d180260eda067c6350379023e2e980310c6a009c1924031895600c2030c513131d00c60308d2700c230fc20f803100c2023c69880cb830a34ca064c2df0261023e18c8061011e029604b82e8811f018404780d718fd023e01880610036023c6964061806204d40308c49083e00c409a806102fe292c009800106fa029404b81470036046c16487550e161ef46b28d671916357459882df100205240698211025e04ac0f68397072a0fc427980ce814b05fc030837d028e05f4645406180c2107c09c8c5280c3107c1be817f00c2292c04b81470036024416482c101921f643a689091afe35c40688d7c80c3107c0bf837d00c2051c00d82c901921f644848aef1af501860bf837d046e004c1b180cb028e002c57b8e370982006c7038913059203243de8061029202920bfc00f171a107c0bf41859b26006a0bfc00f02722e5a029c21b07e6263416b82b700a61e6a0becd6505921ef46908d60826b0efc018408b85921f644128c651f0630b2018c1350062022c691413189261fc2045c41f1a82022c0078131170e31046a681470592321c65787fd0ea6341a098c097170d022e0458131028e1ff41648c870fb220bc2234131988204c4045823706c6051c0058af71c6e130400d8e071226321c0a4882f00c3285c52f817d02fe288c51b806104e20d444b58a2e8263004c5f6408b801e2e1a018c41f0062349c0188d31026a00c404582e9012e34cc167818500361e1459a898e812f18cc71b893d053204c2045c031026a022c04b82e88117107c09d8031026a0c0c693808b1a6206160808dd51262111c2498c7e811718cc1608d2d18fe086c00d8b75127900c609a800f14262d640188a13026a2a4c00780010116273c0c28ba117362e8c5b5809105be0ebc5cf4185952600c4007818516c605564c782a70446069c0ef8c7d1f2a0a7c59d815504bd06160078b971732124c706801a811704d45498031001e067c09d818500ba2d945ce828b0436022c00d419f826a2a4c018813b030a0174145800f172e2d8c0c5c49302021cf407781878292006a09ac319026a11ec6134185875610cc6e1418385920bdc5ac416d984a0a320a5c9b1040e0d3411a413b84e6263c153843f04661424574410b89260cd207dc2df07a503462478eb4819704e460340c98922123c64a40c5800e))) (q (q (ReplayFast.packedGroup 6 0x136c2a984be803300dc62584651751003e01680eb00320e0c007816502361c2c0178c5b18c201fc615402f873e37dc6c182df197d003e00c800b136e115c780838f005a0f7c075804d005e18bc1be81650c9e046c16084d71bde367c007837f01c2029c1fc8c20809b0594164804d001e0eac3fe8c45184e24cc623404d82ca01ec4c54019801626dc22b8f01071e00b41ef80eb06c6087c6d28019005f00bc0268c5718ba12c462f404d873e3572017c08b13f60e7c6b74019805a002c07583631e0226dc1ef83e10b5e236c6d2860506d200bc16a811b0fee1c2c0268019075609041cf8c42809b0e3c06185990036360c3c78c56805f26dc22b8f0100b20eac017400f80360a346e7800f0ebd00b602d800b01d6013402b802d1ac2131c5fe402d820237540168e1908ae006c7c184fd181100b60168b93098e2d2a02dc00b01d6013402b805b1e020e3c16a811b058208646f78d9f06fe0e0c780838f153a2e340d6800f0332128462d405b936e115c54e805982020b246ea801b02ca3e0c1808b9880af0f7c0ca80ab00ae01641c785210c2216bc03b404d81d6002c026805b077a2a7448180590a21016e00583df01d6016c5498b8906de2fba02dcf0101560ea423a8d50809b013470c8457120600ba02cc363043e0812026c00b009a016202bc057010501660b28059051901364db84571e020ea4017c7fd1b9d002e005817b01d200ba01bc045012d00b60d68003099d002e075800b005a0d8c6b48465073e30046d28c4c805b07c408d870b005a06bc07a8d70805b0b5400181b71b8a0f4c145818105ae0ff2005c09100ce1c5470c847d009a24ac0308435083214141de8251041600b40758363010a02ec0058037007a006c0d5805b1abe0f4c1d282df1825016e03c805a810b019c38a8e1908fa01344958061086a106428283bd04a203ac057820b00f2046c3858c4d017229da03cc715079600642c681f10952046c16a81150e1620640f285c5015202cc411890f12221f2429f83fa80cf0134075806702361c2c27f8b4f174e07bc07a406783e2046c3b6870b106203d45cc404d81d60d8c0268da50e2a0f2c16a881900ce357c254813d0671019e0808dd51c32115c38a83cb00ce03146ba406785aa2064254833918a21afc62a404d8706013202dc0671a89013602680ef012e3132026c2d51b8a07c4254883116b100b601680eb1526013403c805b140e00f41d5805f14760b5408a8dc51b0219ac607405f85aa11846e284b280b7030c02d8494809b00b454980eb009a281c01e83ab02361c2c1c38a3b00be131c5838dd280bf0b546e28d6b0cd6300a026c02d140e00f41648059131500b67608091152603ac0168a07009a02141d58e0900be0e22026c01b023612a4385804c805b3b040758a93012200b404780ef0306025e03d828c811f03ac549808f03e2046c254876d1bde143c418819b16aa0a545ae408f81d618bc25480be805b3b0470f803d005a0294042cd69073e023a016c1f1073a2e3c1cf8b58804b0204042827b032608040c881ab03d6009456c80d500c60d8c04b80df1c66073c0ff80f7001603fc01e8533028a044c0168a5901f2115c0ae8105191635940d08d60820b04146f085230f0a0fbc15f81e4820b324439c8bb481ef03dc50c8c57183e317c4f68c5c81ff14cc08986e301f103de50c80f70922312c629838118a103de50c8c1c81bf09ec012806301bd025e13d81910356064c10081eb004a018c04080f71c66073c0ff8533022603e437180fe804b0354012809700c6020413d8193145608040a240ff97da1ce46a340fb851603ce0408e330549035606a806306c609ec0c980f704f603ca07bc27b01bf065407b408588fe380c0cb8fad0e2e0a2408b81290109035604b827b032608040ff82a313c6097a062cf830035019e04c8c8e805f2b6413d8191032a0d8c01780df01aa3694033402f81f6395413d81910356064c0f58ad901c60d8c0058da5007a00bc12f828b1aea0314660819b1b1e2002062cd451ae62e44600800d018903ee13d806780ce3132077c045189901a67048a8d00d103ae07580ef19e2339400d803b02ca03ec1c684831c1903ee16f81e119d503ae07580e919d200ec54980fb0626020e04083630156087c10283b5077a0ee4041814b01f20894205815881f700ec549831300af02041b1821f1d72184410283b5077a0ee407c85530816056c02b80ff03b20422074c0c101d103de0c881fb05e903d6400801a818309ec0c981eb090e06ac060817704bd038e0ca8a9301c503be0ca800481d72adc01d40e9812200ec00d892f0706011c67882df0b6e09ac1f38cec81ab072c13d819305c600bc10680d504be0d14086824e81c7284c06fc27b03220bd41628347069a0a1a033c193032207ac50f405b80ce041a02cc05900b5035e2d887fa8193009c4e640af808a1e8a027c075009d00c60bd8030812f07441404039807200a2001c0010005025648187ce810b139c0e2407782b2054411680af00ed00ee619803b0052331a01dc4d9007502061ee89a0807733c4022821500760d6a027c029198e1364027406b86c61ca400f404f809e00a4317821c80c3160434680f8809f013c02eccef19ca061467840559c2e3382027c02904f2331a025c467060d00a6014804f083e012a027caed0053) (ReplayFast.packedGroup 6 0x10c002815f06ce01ac00180c1008631e40028c3d06ca012c26089eb030e229a002c0b7001201b4002832100750016021800480972b6400140098012000a021c00300120cc41518ae880771624133400983f226a40264005801202dc2ad809a8007000400d836700d60d8c001803b187a010c0024003809e0d9c035836306ca0024037834906a601cc025825b00f2173c539807709d2091c1128417021a0f2c0768c790562000c6808d051a321adc00b8cc680f30d4c1a480b70012027c12483551f1a043404d84170ab23ba432380d88097013c037834906c61624004826300f205cc04f8f8d03aa012c3a589bb1dd101e61a983490b9e012c592810d161d012e066804a80ef02dc00480f1161d01be2c4807704c601bc16382c50b9d01be18f84e500de0bfc0254077816e002417e807714622dec0374077859a0b2c2e7404f809e01ce1b3806b1a2101b6004806c809f006c2c4826504ce0d9c035836306ca331c6808d05009e014468d848f110a03f2027c36700d60d8c680801706ca3414161828b001231e42488335187a02dc027806d864e0ca404d404f86ce01ac1b18d01002e09a4587835102ca013c1cd406b87d600e2034c57d0d2a3ce2033c0b11cf5019609b802880c72a0c271869480c3000461e805f95be00a202ec31d0035016e24b81e280b32c1401c40339a32344c6808d1b02323412005c36b051900163758d0080070cbc117824d013e0392000c001000601f400180050066002c0b64033801601ec61f400580023b0400184fd00162f7a001c0c1007600040018ec101822f34675816b19d20194060828319e201fc00d40038006030401d800100b23b041b480c1007628ec1c78365070a2f340028153057a33a2002c1b519d9000e000802701823392000c00100be001401980030c52023426b81bd170e31045f6805b08ae2b9413f8885006b0c7c01a405b82361db414b850d07960e3c154403580ba036a001c061006a0b2417c80170dd6000c02d8d491a8206ac0d68e9f02ce2e1a01ac0610c6a0d9c26b803480c32f04375405f800a030466a405d82820b9202dc04518810016000800502ca1a02027c1ab009d015e442827f144e11cc52d404f802e29cc16e8416800b03040ca803b003e013c02b8629000a1844572827f110a11e418f805b00ba1e9c3678af703a6035c45481fd1286147a02ec0c1003e062402e405b910a09fc0e387d700b608943d8405b8c220564553808901cd015e02780c1003e00ec000819500b633940028ced059211743ec8f6f18de015c36f83c719de048c5b740578182015c672405b8182062400f404f818200ec0008369032a013c314824519ca0014674811b05921c2c3de8ae504fe221414582d7036e09840d58bcd00c211e45b78b41044e33ba027c0c1007600040ca82c90fb2013c672800519da194c637805b02ca0f1c125405b8182015e676845d018a33c2027c00106d20304167880905921c9400f85e5009e00ec0ca83670c6a075c0028ce90b1a36941c28bcd04d60f346c882428003000400580c10076348c61f804500f617f2000c057001601646918d27000234c401980ca800300cc3178001016a014417e83c900b634b4086837316fd016e05a862f00a20bf4019806300be016a031c05105ae0c6c5ef40019a4e31fc317806b00ce018c317806b00020b5c0348003058206ac6cf882d14e5019e317805a800318bc174800105ae018a000c2e90002019a035c1bd17bd017e024805e80d321542ea835680cf0d6c2ea85be80c7099c145806080bf02dc02f4061858206dc6cf8d8d035606745398213071e1a2a02cc00b00b1017e172822b16f5016e1188b7e80af18d41b3800b00b2369401b806100be3ae400d803300b6004c0de805680c32f7c0398dbd041d017e0de8be680b703045f28beb1bca0b7c1e840598182333202bc0c117920edc5f2404b809201b2012c27d05ea0d1c11d804b029d007603180250039012e172834d05ca09d4025404d80de07e44d7404b869e0bfc307403f822615dc025403780822f7a01acda5188100be0888c4a805b132c588402b85aa181c3fb88190b86165c35e867b0cad002e01680350056002c0198165032a339c31989cf19d6085c1ad81b105ae2dbc1328271012900b6015802d005d00d6015802d152600be005803319a900761f08203015a3d3c718801d03b9009601285e0805b002c019806b00572bfc005402587c200aa005caed0015003e2a984c28017003c00580e3004900660588598801f00b400580eb001e006401a8363023600bc026870b00ea11942248c1307ea303a01ac03707be01640d78465023604046f78dd5006a0fe402b8c170696306201ac11b0e1637bc232803f01020d8c317823d006a016c04c818d1b8e12dc07d8bba80b7016c5fa83f5003500d638886c10069016e5a98a1317f5016608d870b17fe131c0e18d8505be330a01bc03708ca0e7c5d44037806e318c2638bac8033003c01680eb003201342328bfc809b046c3858d83181607bc4008cbe805f017c0f78b45073e302a00cc00b001e00b4075801906c6087c16081011b3e3754017804d08ca015c1c78e41180d015e50e8457018a3022026c04d071e39046b7404d943a115c0628d70805f0d8c10f8081009a11940178bec809b350c1b1821f010200be1c68a3b00d2)) (q (ReplayFast.packedGroup 6 0xc00681bf0d8e002c0c740038c6a2b740008635001a009c0018009001e34246ab8cd9006600ec0688bf0801f0004002800d004e000c0048033146600ec00781ab02361c2c191400f8002003401380030012003c6858cdb00660e945f9400f8002009c0018009001e343417880330139003e00088cd004e0b5408d8dc50e16003c0028cdf0066014c5fb400f8c0e0b543fb859710323714013806700aa07c476b81808013001c02f8acb000e000c00680270c6a00246928d591ab62fd41e68041002a0edc04382f107d62e2a004c003004e348c0018009000600340138d45007a350a004c02717d9000e001800f00420182001c00700060024449825880132bac001c007001e002456f801f0022000c01b83850c6a00342574011912618d40068367017a00440b283b71a7a34dc5c0805b190500461b380bd001a18d41538a51024e09a416b8011001a011c2a28cad056a32aa008c6251a6e0fa45c0400f95da00240068d391a760b546e2800f0c6a2b7c00f8029133e2e0c0018be7002601041db400f8002340a004c001000a00241888adf003e006c1b3802e801318d41888009000200744498c07072213ac0eb81db176a2d2c7758698801300244fb801e80130024008811e80130024565839100c2386c1f58b92801b003401a8056801b00344498006801b00c4022801907d600a44508027007e003402c8f49001e3bb42a68f56801b011400c803107d6010c00f8aed001a0b5408d8dc50e16014c5ef403180320034576863500022f640de8adf006101160068aed003200dc56f80dc803318d44ce801880670e0c0144019801a006456580608033010c0c480211a590036019804300320b046cf863503ae0e442c68369008a30145a58c0701a60d740068bb4808b06240218635009900360d5800c8067001c00c858d008a010c31a82031cc2140c0194019809e062402186350032012c026c1bd00990066021863503ae001c582801916c6010c31a8b97092e0ec2025c04f008618d40eb8007160a2ed45a58c07092e012a027c001008618d400281d7171e013c0de83eb19cd013e0218367005e00840c48d6a809b2b7c00f404b82f2126201ac8a1110a09fc57284730069010e56f80070086011656580288087009c5f680cf15be335201ec1f3024900ee0138bc080670acc0b8403180023312016c0a1005724fc0b1402585420822011c4370c39002e00581bf0572220c0348e568017002c7ae88831e71002e0dd800a80130304004401b80ea00c200cc00300c9005e4428ae5167e00e41b380571b4a00a2006c02714dd002e7ae85a6800f0004002c0051a2218d40034009800a008a003c007000a344456f8cc6800f001c0058d00800f00144ce8d10800b00140048d00800b0014003801a800b001400b8d04800b344c0058005198d002e006800a800f00640038d00803300645498d0480332bb400c4007800e3464425800a800f001c011cadf1a21001e31b8017000e341200cc0191a21007656f801b8956331a00bc01b198e09ec00b8ada80370024680801b0dd500660048d010956331c0058e551a260016002831518f1005e00b86331a39005e34d843d124e18a40048d191bba3402006c6eb001a0062005c11b16ee004402e40079a32117400381f516ed001e1be8165094600545ed8003000e002c63c400d800625ba004c00915da3442004c01d1a3610f4011800d1a2a284c004400d8122346400e8d1b004a344c0068c7909260d8414580171a3a38d40b282d715fe0f4c663400d804a0014663801d1a3610f40118e1f007a024408d876d1a26005c0f8899f07a234745bb82d70c660eac09f82668013024468c801d1a36009416487d902361db46898b77001a31e40028cc7001206cc11f8bda801b2ddc7378457136e0032012c01d1a3610f45498022803b0074317899d1426009200ecad9003900960118d1b1a22341416487bd0fb200946ed8c78804b2b646638e1f05560144079803d05ae0f4c68a40239a2204e4682401b92de011400d401795da346434d8927002d00765bb826d198d006e7608c3c800b344c00e801b000a1b1c68c80c70046247c68d40239a0a344432f810305161d2c086827b1c2a27a47c4401d803a1b1c68c401d9a02344c00e8d11004e18d40118d051a36075c1c88b771b520d7200ec27b1a02117431b8d1303222b5c0d58d1b0066040416c835d10760b045bb838f0ffe2d7c1458e1480371b1c68c8635004600aa002cb77000a003200bc01b02ca0b7c1f381eb03e236bc663400b8016128c68d8017123e331a00cc0451879001e61e8d05008a001c00c84d116ed001e22e8d1908ae002c68d801d000e1efc35081571a25007600b86c7198d00662708bdb0032108435082ef1a26005c72a8cc680331eec3df8dd51cde346c2108d05140e071c01e80070036005c7c18cc71a3a09ec57b802c801b2f6c006896f0519002666386371a2606cc0048d151e020f841c7835d1a36046c00c876d0c0a265445581eb04d238c42f18983010211b2004c093198d0016689801d1a2a001468c80250012345a012c363004a1ca468e402b82d20a7468d4025859e1e146d781eb1002329a004c01d1a2a0b3c40482c10ffe181c57f8d1d0d7e0d7c52a85c2800b0d8c6898fad0c5209f401281ab03261ca40f5802b1a2d000e6d28003039e) (ReplayFast.packedGroup 3 0x8005000600e41f58b3d15a209ec0c8819314560c2c01281b8800700040028afb0542224c31a80031e1e1ba42a68454800736cc0018afb000d000e00388930006001c0068299001200a4207800f0392005c031800a801f001c00b8003000e0a640048029081e0a84582800d004e018c007800b03b2004c01580110192152c2064013800600341da882706ed003e00382990542000c0048029081e2c1400740118142028c02489b8801f018c001800d0016076400788290b4a10b421d802c801f009c03883c5085610e42b9890480170ae401185aa8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28455 : (runProg 6 (evenMask 217) (s28455,get4 s28455 0) p28455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h85 h89 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s28455 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1139,Z5183,Z1139,Z1139⟩,⟨Z2010,(R (R Z7011 u37 37) u101 101),Z2010,Z2010⟩,(R u127 Z2833 127)⟩,⟨⟨Z316,Z4060,Z316,Z316⟩,⟨(R u74 Z1347 74),Z5358,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2183,Z7356,Z2183,Z2183⟩,Z3056⟩,⟨⟨Z565,Z4751,Z565,Z565⟩,⟨(R u96 Z1548 96),Z6290,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,(R (R Z7589 u37 37) u101 101),Z2327,Z2327⟩,Z3323⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4985,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6843,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2485 112),Z7819,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3517⟩⟩,⟨⟨⟨Z155,Z3823,Z155,Z155⟩,⟨Z1180,Z5212,Z1180,Z1180⟩,⟨(R u48 Z2045 48),Z7064,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z351 u67 67),Z4216,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1397 89),Z5544,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2223,(R Z7402 u77 77),Z2223,Z2223⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z628,Z4911,Z628,Z628⟩,⟨(R u96 Z1600 96),Z6446,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z7619,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3373⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5029,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1843,Z6867,Z1843,Z1843⟩,Z2673,Z3616⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3859,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1216 32),Z5259,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2105 u9 9),(R (R Z7137 u37 37) u101 101),(R Z2105 u9 9),(R Z2105 u9 9)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z398,Z4295,Z398,Z398⟩,⟨(R u32 Z1432 32),Z5733,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2239,(R Z7469 u77 77),Z2239,Z2239⟩,Z3165⟩,⟨⟨(R u74 Z714 74),Z4934,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1640 32),Z6686,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2405 48),(R (R Z7769 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3430⟩,⟨⟨Z1021,Z5067,Z1021,Z1021⟩,⟨Z1864,(R Z6937 u77 77),Z1864,Z1864⟩,(R (R Z2755 u50 50) u53 53),Z3658⟩⟩,⟨⟨⟨Z276,Z3879,Z276,Z276⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5287,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2158 u10 10),Z7157,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3009⟩,⟨⟨Z518,Z4575,Z518,Z518⟩,⟨(R u89 Z1499 89),Z6018,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2279 112),Z7537,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z772 u77 77),Z4952,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6769,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2458 48),(R (R Z7799 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3465⟩,⟨⟨(R u21 Z1045 21),Z5127,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1969,Z6994,Z1969,Z1969⟩,(R Z2785 u114 114),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1143 u85 85),Z5194,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2022,(R (R Z7015 u37 37) u101 101),Z2022,Z2022⟩,Z2852⟩,⟨⟨(R Z323 u3 3),Z4123,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u74 Z1353 74),Z5368,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2198,Z7364,Z2198,Z2198⟩,Z3075⟩,⟨⟨Z590,Z4778,Z590,Z590⟩,⟨(R u96 Z1558 96),(R (R (R Z6317 u37 37) u77 77) u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2344 u77 77),Z7599,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3327⟩,⟨⟨Z920,Z4995,Z920,Z920⟩,⟨(R (R Z1814 u67 67) u115 115),Z6849,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u113 Z2518 113),Z3524⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3830,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1193,Z5224,Z1193,Z1193⟩,⟨(R u112 Z2058 112),(R (R (R Z7074 u37 37) u77 77) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨Z359,Z4235,Z359,Z359⟩,⟨(R u89 Z1401 89),Z5588,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2227,(R (R (R Z7445 u37 37) u77 77) u101 101),Z2227,Z2227⟩,(R u127 Z3135 127)⟩,⟨⟨Z638,Z4922,Z638,Z638⟩,⟨(R u96 Z1604 96),Z6542,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),(R (R Z7742 u37 37) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3384⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5036,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1847,(R (R Z6893 u37 37) u101 101),Z1847,Z1847⟩,(R (R Z2677 u114 114) u115 115),Z3620⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),Z5263,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,(R (R Z7145 u37 37) u101 101),Z2110,Z2110⟩,Z2978⟩,⟨⟨Z404,Z4359,Z404,Z404⟩,⟨(R u96 Z1446 96),Z5745,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z7497,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3181⟩,⟨⟨Z735,Z4939,Z735,Z735⟩,⟨(R u96 Z1645 96),Z6722,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R (R Z7773 u37 37) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3437⟩,⟨⟨Z1025,Z5071,Z1025,Z1025⟩,⟨Z1870,Z6949,Z1870,Z1870⟩,Z2763,Z3680⟩⟩,⟨⟨⟨Z283,Z3987,Z283,Z283⟩,⟨Z1307,Z5304,Z1307,Z1307⟩,⟨Z2167,(R (R (R Z7299 u37 37) u77 77) u101 101),Z2167,Z2167⟩,(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4615,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),(R (R Z6070 u37 37) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),(R (R Z7541 u37 37) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z777,Z4968,Z777,Z777⟩,⟨Z1712,(R (R (R Z6785 u37 37) u77 77) u101 101),Z1712,Z1712⟩,⟨(R u48 Z2466 48),(R (R Z7803 u37 37) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3493⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5140,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z1974 u101 101),Z6999,(R Z1974 u101 101),(R Z1974 u101 101)⟩,(R (R (R Z2809 u51 51) u53 53) u63 63),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3795,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1147,Z5198,Z1147,Z1147⟩,⟨(R Z2026 u101 101),Z7020,(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z2867⟩,⟨⟨Z330,Z4171,Z330,Z330⟩,⟨Z1378,Z5379,Z1378,Z1378⟩,⟨Z2204,(R (R Z7373 u37 37) u101 101),Z2204,Z2204⟩,(R Z3099 u128 128)⟩,⟨⟨(R u74 Z605 74),Z4808,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1572,(R Z6323 u77 77),Z1572,Z1572⟩,⟨Z2348,(R (R Z7605 u37 37) u101 101),Z2348,Z2348⟩,Z3335⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5000,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1821,(R (R Z6858 u37 37) u101 101),Z1821,Z1821⟩,Z2646,Z3536⟩⟩,⟨⟨⟨Z187,Z3847,Z187,Z187⟩,⟨(R Z1197 u85 85),Z5230,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2067 112),Z7086,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u113 Z2936 113)⟩,⟨⟨Z377,Z4247,Z377,Z377⟩,⟨Z1411,Z5653,Z1411,Z1411⟩,⟨Z2231,(R (R (R Z7461 u37 37) u77 77) u101 101),Z2231,Z2231⟩,Z3141⟩,⟨⟨Z671,Z4926,Z671,Z671⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R Z6603 u37 37) u101 101),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2386 112),(R (R Z7746 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3395⟩,⟨⟨Z999,Z5059,Z999,Z999⟩,⟨Z1852,Z6922,Z1852,Z1852⟩,(R u113 Z2712 113),Z3639⟩⟩,⟨⟨⟨Z259,Z3869,Z259,Z259⟩,⟨(R u96 Z1241 96),Z5268,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2133 u73 73),(R (R Z7149 u37 37) u101 101),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z2988⟩,⟨⟨(R u74 Z501 74),Z4415,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1456 96),Z5879,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z7528,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3193⟩,⟨⟨Z739,Z4943,Z739,Z739⟩,⟨(R u96 Z1650 96),Z6727,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z7778,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3446⟩,⟨⟨Z1030,Z5083,Z1030,Z1030⟩,⟨(R Z1946 u37 37),Z6954,(R Z1946 u37 37),(R Z1946 u37 37)⟩,Z2770,Z3697⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4027,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5337,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u74 Z2171 74),Z7313,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u127 Z3032 127)⟩,⟨⟨Z544,Z4676,Z544,Z544⟩,⟨(R u32 Z1530 32),Z6158,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2302,(R (R Z7545 u37 37) u101 101),Z2302,Z2302⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4972,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1737 u50 50),Z6799,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2473 112),(R (R Z7807 u37 37) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3500⟩,⟨⟨(R u21 Z1102 21),Z5144,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1995,Z7003,Z1995,Z1995⟩,Z2816,Z3756⟩⟩⟩,⟨⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨(R u21 Z1162 21),Z5203,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2030,Z7032,Z2030,Z2030⟩,(R Z2887 u128 128)⟩,⟨⟨Z341,Z4207,Z341,Z341⟩,⟨(R u89 Z1388 89),Z5405,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2212,Z7380,Z2212,Z2212⟩,(R Z3104 u128 128)⟩,⟨⟨Z621,Z4904,Z621,Z621⟩,⟨(R u32 Z1577 32),(R (R Z6370 u37 37) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R (R Z7609 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3352⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5007,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1828,(R (R Z6862 u37 37) u101 101),Z1828,Z1828⟩,(R (R Z2651 u50 50) u51 51),Z3572⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3854,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1203 32),Z5242,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2074 112),Z7093,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2958⟩,⟨⟨Z385,Z4276,Z385,Z385⟩,⟨(R u32 Z1425 32),Z5711,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2235,(R (R (R Z7465 u37 37) u77 77) u101 101),Z2235,Z2235⟩,Z3151⟩,⟨⟨(R Z693 u10 10),Z4930,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1631 32),(R (R Z6614 u37 37) u101 101),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2390 112),Z7755,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3424⟩,⟨⟨Z1016,Z5063,Z1016,Z1016⟩,⟨Z1858,Z6926,Z1858,Z1858⟩,Z2748,Z3645⟩⟩,⟨⟨⟨Z269,Z3875,Z269,Z269⟩,⟨(R u96 Z1247 96),Z5274,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2138,Z7153,Z2138,Z2138⟩,(R Z2996 u114 114)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4492,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1476,Z5951,Z1476,Z1476⟩,⟨(R u112 Z2269 112),Z7533,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3207 u128 128)⟩,⟨⟨Z749,Z4947,Z749,Z749⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6740 u37 37) u101 101),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2436 112),Z7783,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3454⟩,⟨⟨Z1036,Z5104,Z1036,Z1036⟩,⟨Z1962,Z6961,Z1962,Z1962⟩,Z2780,Z3704⟩⟩,⟨⟨⟨Z309,Z4039,Z309,Z309⟩,⟨(R u89 Z1340 89),Z5346,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u74 Z2178 74),(R (R Z7324 u37 37) u101 101),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R Z3049 u115 115)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4715,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),Z6270,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2311,Z7550,Z2311,Z2311⟩,Z3319⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4977,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6811,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2478 112),(R (R Z7813 u37 37) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3506⟩,⟨⟨Z1133,Z5160,Z1133,Z1133⟩,⟨(R Z1999 u37 37),Z7007,(R Z1999 u37 37),(R Z1999 u37 37)⟩,Z2823,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3767,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1140,Z5184,Z1140,Z1140⟩,⟨Z2013,(R (R Z7012 u37 37) u101 101),Z2013,Z2013⟩,(R Z2836 u115 115)⟩,⟨⟨Z320,Z4068,Z320,Z320⟩,⟨(R u74 Z1349 74),Z5360,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2189,Z7357,Z2189,Z2189⟩,Z3066⟩,⟨⟨Z574,Z4757,Z574,Z574⟩,⟨(R u96 Z1549 96),(R Z6294 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2333,Z7593,Z2333,Z2333⟩,Z3324⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4992,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6844,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R u112 Z2487 112) u128 128),Z7822,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3519⟩⟩,⟨⟨⟨Z158,Z3826,Z158,Z158⟩,⟨Z1181,Z5216,Z1181,Z1181⟩,⟨(R u48 Z2047 48),(R Z7068 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z352 u67 67),Z4223,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1398 89),Z5545,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2224,(R (R (R Z7403 u37 37) u77 77) u101 101),Z2224,Z2224⟩,(R (R (R Z3131 u53 53) u57 57) u63 63)⟩,⟨⟨Z632,Z4913,Z632,Z632⟩,⟨(R u96 Z1601 96),(R (R Z6537 u37 37) u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),(R (R Z7733 u37 37) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3375⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5030,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1844,Z6868,Z1844,Z1844⟩,Z2674,Z3617⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3860,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1218 32),Z5260,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z7138,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z400,Z4299,Z400,Z400⟩,⟨(R u96 Z1440 96),Z5738,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2240,(R Z7475 u77 77),Z2240,Z2240⟩,Z3167⟩,⟨⟨(R u74 Z715 74),Z4935,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1642 32),Z6715,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),(R (R Z7770 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3433⟩,⟨⟨Z1022,Z5068,Z1022,Z1022⟩,⟨Z1865,(R (R (R Z6938 u37 37) u77 77) u101 101),Z1865,Z1865⟩,(R (R Z2756 u50 50) u53 53),Z3672⟩⟩,⟨⟨⟨Z277,Z3881,Z277,Z277⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5293,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R Z2162 u10 10),Z7159,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R (R Z3020 u51 51) u57 57) u63 63)⟩,⟨⟨Z519,Z4579,Z519,Z519⟩,⟨(R u89 Z1505 89),Z6026,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2280 112),Z7538,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z773 u77 77),Z4958,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6771 u37 37) u101 101),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2461 48),(R (R Z7800 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3488⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5133,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1971 u101 101),Z6995,(R Z1971 u101 101),(R Z1971 u101 101)⟩,(R Z2786 u114 114),Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3774,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R Z1144 u85 85),Z5195,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2023,Z7016,Z2023,Z2023⟩,Z2864⟩,⟨⟨(R Z326 u3 3),Z4124,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1360,Z5375,Z1360,Z1360⟩,⟨Z2201,(R (R Z7370 u37 37) u101 101),Z2201,Z2201⟩,Z3077⟩,⟨⟨(R Z591 u10 10),Z4779,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1559 96),(R (R (R Z6318 u37 37) u77 77) u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2345 u77 77) u101 101),Z7600,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3328⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4996,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6852,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3525⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3831,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1194,Z5225,Z1194,Z1194⟩,⟨(R u112 Z2061 112),(R Z7075 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u113 Z2930 113)⟩,⟨⟨Z360,Z4236,Z360,Z360⟩,⟨(R u89 Z1402 89),Z5603,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2228,(R Z7447 u77 77),Z2228,Z2228⟩,Z3138⟩,⟨⟨(R Z639 u9 9),Z4923,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z6570 u37 37) u101 101),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2377 112),(R (R Z7743 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3385⟩,⟨⟨Z989,Z5044,Z989,Z989⟩,⟨Z1848,Z6894,Z1848,Z1848⟩,(R (R Z2678 u114 114) u115 115),Z3632⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z3864,(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨(R u96 Z1235 96),Z5264,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2112,(R (R Z7146 u37 37) u101 101),Z2112,Z2112⟩,Z2979⟩,⟨⟨Z405,Z4363,Z405,Z405⟩,⟨(R u96 Z1450 96),Z5771,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z7522,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3182⟩,⟨⟨Z736,Z4940,Z736,Z736⟩,⟨(R u96 Z1646 96),(R (R Z6723 u37 37) u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R (R Z7774 u37 37) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3439⟩,⟨⟨Z1027,Z5074,Z1027,Z1027⟩,⟨Z1924,Z6950,Z1924,Z1924⟩,Z2764,Z3682⟩⟩,⟨⟨⟨Z293,Z4015,Z293,Z293⟩,⟨Z1325,Z5305,Z1325,Z1325⟩,⟨Z2168,Z7310,Z2168,Z2168⟩,(R u127 Z3026 127)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4643,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z6090,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R (R Z7542 u37 37) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4969,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1727,(R Z6786 u77 77),Z1727,Z1727⟩,⟨(R u48 Z2468 48),(R (R Z7804 u37 37) u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3495⟩,⟨⟨Z1095,Z5141,Z1095,Z1095⟩,⟨(R Z1975 u101 101),Z7000,(R Z1975 u101 101),(R Z1975 u101 101)⟩,(R (R Z2810 u51 51) u53 53),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3797,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,Z5199,Z1148,Z1148⟩,⟨(R Z2027 u101 101),Z7021,(R Z2027 u101 101),(R Z2027 u101 101)⟩,Z2869⟩,⟨⟨Z334,Z4172,Z334,Z334⟩,⟨Z1379,Z5394,Z1379,Z1379⟩,⟨Z2205,(R (R Z7374 u37 37) u101 101),Z2205,Z2205⟩,(R Z3100 u128 128)⟩,⟨⟨(R u74 Z606 74),Z4814,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1573 32),(R Z6334 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),(R (R Z7606 u37 37) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3337⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5002,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1822,(R (R Z6859 u37 37) u101 101),Z1822,Z1822⟩,Z2647,Z3542⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3848,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1198 u85 85),Z5236,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2070 112),(R (R Z7087 u37 37) u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z378,Z4255,Z378,Z378⟩,⟨Z1413,Z5658,Z1413,Z1413⟩,⟨Z2232,(R (R (R Z7462 u37 37) u77 77) u101 101),Z2232,Z2232⟩,(R u127 Z3145 127)⟩,⟨⟨Z679,Z4927,Z679,Z679⟩,⟨(R u32 Z1627 32),(R (R Z6605 u37 37) u101 101),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2387 112),(R (R Z7747 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3397⟩,⟨⟨Z1005,Z5060,Z1005,Z1005⟩,⟨Z1854,Z6923,Z1854,Z1854⟩,(R u113 Z2718 113),Z3641⟩⟩,⟨⟨⟨Z261,Z3870,Z261,Z261⟩,⟨(R u96 Z1242 96),Z5270,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2134 u73 73),(R (R Z7150 u37 37) u101 101),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z2991⟩,⟨⟨(R u74 Z504 74),Z4455,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1457 96),Z5883,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z7530,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3201⟩,⟨⟨Z740,Z4944,Z740,Z740⟩,⟨(R u96 Z1652 96),Z6730,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7779,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3447⟩,⟨⟨Z1031,Z5091,Z1031,Z1031⟩,⟨(R Z1947 u37 37),Z6955,(R Z1947 u37 37),(R Z1947 u37 37)⟩,Z2774,Z3699⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4028,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1337 89),Z5340,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u74 Z2172 74),Z7318,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3035⟩,⟨⟨Z548,Z4680,Z548,Z548⟩,⟨(R u32 Z1531 32),Z6162,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,Z7546,Z2305,Z2305⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4973,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z6802,Z1749,Z1749⟩,⟨(R u112 Z2474 112),(R (R Z7810 u37 37) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3501⟩,⟨⟨(R u21 Z1105 21),Z5145,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1996,Z7004,Z1996,Z1996⟩,Z2817,Z3758⟩⟩⟩,⟨⟨⟨⟨Z152,Z3813,Z152,Z152⟩,⟨(R u21 Z1164 21),Z5205,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2032 48),Z7054,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z347 u67 67),Z4211,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1389 89),Z5459,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2217,Z7381,Z2217,Z2217⟩,Z3105⟩,⟨⟨Z622,Z4905,Z622,Z622⟩,⟨(R u32 Z1578 32),(R (R Z6371 u37 37) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R (R Z7610 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3353⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5013,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1831,Z6863,Z1831,Z1831⟩,(R (R Z2652 u50 50) u51 51),Z3613⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3855,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1209 32),Z5247,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),Z7094,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2959⟩,⟨⟨Z386,Z4279,Z386,Z386⟩,⟨(R u32 Z1426 32),Z5712,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2236,(R (R (R Z7466 u37 37) u77 77) u101 101),Z2236,Z2236⟩,Z3156⟩,⟨⟨(R Z694 u10 10),Z4931,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1632 32),(R (R Z6622 u37 37) u101 101),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2401,Z7759,Z2401,Z2401⟩,Z3425⟩,⟨⟨Z1017,Z5064,Z1017,Z1017⟩,⟨Z1859,Z6928,Z1859,Z1859⟩,Z2749,Z3647⟩⟩,⟨⟨⟨Z270,Z3876,Z270,Z270⟩,⟨(R u89 Z1281 89),Z5275,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2142,Z7154,Z2142,Z2142⟩,(R Z2997 u114 114)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4535,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u21 Z1480 21),Z5966,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2273 112),Z7534,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3208 u128 128)⟩,⟨⟨Z768,Z4948,Z768,Z768⟩,⟨Z1659,Z6742,Z1659,Z1659⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7787,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3455⟩,⟨⟨Z1037,Z5110,Z1037,Z1037⟩,⟨Z1963,(R (R Z6963 u37 37) u101 101),Z1963,Z1963⟩,(R Z2781 u114 114),Z3706⟩⟩,⟨⟨⟨Z310,Z4043,Z310,Z310⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5353,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2179,Z7325,Z2179,Z2179⟩,Z3052⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4723,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1535 32),Z6274,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z7551,Z2314,Z2314⟩,Z3320⟩,⟨⟨Z883,Z4979,Z883,Z883⟩,⟨(R (R Z1763 u66 66) u114 114),Z6814,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2480 112),(R (R Z7814 u37 37) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3510⟩,⟨⟨Z1134,Z5167,Z1134,Z1134⟩,⟨(R Z2001 u37 37),Z7008,(R Z2001 u37 37),(R Z2001 u37 37)⟩,(R u127 Z2827 127),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3769,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1141,Z5185,Z1141,Z1141⟩,⟨Z2020,(R (R Z7013 u37 37) u101 101),Z2020,Z2020⟩,Z2840⟩,⟨⟨(R Z321 u3 3),Z4072,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u74 Z1350 74),Z5363,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2192,Z7361,Z2192,Z2192⟩,Z3067⟩,⟨⟨(R Z586 u10 10),Z4763,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1556 96),(R Z6298 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2342 u101 101),(R (R Z7597 u37 37) u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3325⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4993,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1796,Z6846,Z1796,Z1796⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z7839,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3521⟩⟩,⟨⟨⟨Z159,Z3827,Z159,Z159⟩,⟨Z1184,Z5217,Z1184,Z1184⟩,⟨(R u48 Z2048 48),(R Z7072 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u113 Z2924 113)⟩,⟨⟨Z353,Z4227,Z353,Z353⟩,⟨(R u89 Z1399 89),Z5546,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2225,(R Z7407 u77 77),Z2225,Z2225⟩,(R u127 Z3132 127)⟩,⟨⟨Z633,Z4916,Z633,Z633⟩,⟨(R u127 (R u96 Z1602 96) 127),(R (R Z6538 u37 37) u101 101),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2364 48),Z7737,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3378⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5031,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1845,Z6870,Z1845,Z1845⟩,(R (R Z2675 u114 114) u115 115),Z3618⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3861,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1221 32),Z5261,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z7141,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z401,Z4303,Z401,Z401⟩,⟨(R u96 Z1444 96),Z5743,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2241,Z7491,Z2241,Z2241⟩,Z3176⟩,⟨⟨(R Z721 u77 77),Z4937,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1643 96),Z6717,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R (R Z7771 u37 37) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3434⟩,⟨⟨Z1023,Z5069,Z1023,Z1023⟩,⟨Z1866,(R Z6939 u77 77),Z1866,Z1866⟩,(R (R Z2757 u50 50) u53 53),Z3675⟩⟩,⟨⟨⟨Z281,Z3975,Z281,Z281⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5298,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2164,Z7172,Z2164,Z2164⟩,(R (R (R Z3021 u51 51) u57 57) u63 63)⟩,⟨⟨Z522,Z4583,Z522,Z522⟩,⟨(R (R Z1516 u77 77) u85 85),Z6030,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2281 112),(R (R Z7539 u37 37) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨(R Z774 u77 77),Z4966,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6772,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2462 48),(R (R Z7801 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3489⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5138,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z1972 u101 101),Z6996,(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z2787,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u85 85),Z5196,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2024 u101 101),Z7017,(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z2865⟩,⟨⟨Z328,Z4147,Z328,Z328⟩,⟨Z1369,Z5376,Z1369,Z1369⟩,⟨Z2202,(R (R Z7371 u37 37) u101 101),Z2202,Z2202⟩,Z3078⟩,⟨⟨(R u74 Z593 74),Z4787,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1560 96),(R (R (R Z6319 u37 37) u77 77) u101 101),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z7601,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3331⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4997,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6856 u37 37) u101 101),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2628,Z3531⟩⟩,⟨⟨⟨Z184,Z3832,Z184,Z184⟩,⟨(R Z1195 u85 85),Z5227,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2064 112),(R Z7080 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u113 Z2933 113)⟩,⟨⟨Z365,Z4239,Z365,Z365⟩,⟨Z1403,Z5610,Z1403,Z1403⟩,⟨Z2229,(R Z7448 u77 77),Z2229,Z2229⟩,Z3139⟩,⟨⟨(R Z640 u9 9),Z4924,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1606 96),(R (R Z6601 u37 37) u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),(R (R Z7744 u37 37) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3388⟩,⟨⟨Z992,Z5057,Z992,Z992⟩,⟨Z1850,Z6895,Z1850,Z1850⟩,(R Z2679 u115 115),Z3633⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u96 Z1236 96),Z5265,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2130,(R (R Z7147 u37 37) u101 101),Z2130,Z2130⟩,Z2984⟩,⟨⟨(R u74 Z497 74),Z4384,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1451 96),Z5776,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),(R (R Z7523 u37 37) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3184⟩,⟨⟨Z737,Z4941,Z737,Z737⟩,⟨(R u96 Z1648 96),Z6724,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7775 u37 37) u101 101),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3443⟩,⟨⟨Z1028,Z5077,Z1028,Z1028⟩,⟨Z1943,(R (R Z6951 u37 37) u101 101),Z1943,Z1943⟩,Z2768,Z3684⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4019,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1328 u10 10) u25 25),Z5327,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u74 Z2169 74),Z7311,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3029⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4659,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),(R (R Z6138 u37 37) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R (R Z7543 u37 37) u101 101),Z2295,Z2295⟩,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4970,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1735 u50 50),Z6796,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2471 48),(R (R Z7805 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3496⟩,⟨⟨(R u21 Z1100 21),Z5142,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1976,(R (R Z7001 u37 37) u101 101),Z1976,Z1976⟩,(R (R (R Z2813 u51 51) u53 53) u63 63),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1160 21),Z5201,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2028,Z7022,Z2028,Z2028⟩,Z2870⟩,⟨⟨Z335,Z4175,Z335,Z335⟩,⟨Z1380,Z5397,Z1380,Z1380⟩,⟨Z2208,(R (R Z7375 u37 37) u101 101),Z2208,Z2208⟩,(R Z3101 u128 128)⟩,⟨⟨Z616,Z4818,Z616,Z616⟩,⟨(R u32 Z1574 32),Z6362,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),(R (R Z7607 u37 37) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3339⟩,⟨⟨Z936,Z5004,Z936,Z936⟩,⟨Z1824,(R (R Z6860 u37 37) u101 101),Z1824,Z1824⟩,Z2648,Z3564⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3850,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1199,Z5237,Z1199,Z1199⟩,⟨(R u112 Z2071 112),Z7088,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z379,Z4259,Z379,Z379⟩,⟨(R u32 Z1414 32),Z5665,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2233,(R (R (R Z7463 u37 37) u77 77) u101 101),Z2233,Z2233⟩,(R u127 Z3146 127)⟩,⟨⟨Z680,Z4928,Z680,Z680⟩,⟨(R u32 Z1628 32),(R (R Z6606 u37 37) u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),Z7748,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3399⟩,⟨⟨Z1014,Z5061,Z1014,Z1014⟩,⟨Z1856,(R (R Z6924 u37 37) u101 101),Z1856,Z1856⟩,(R (R Z2731 u85 85) u101 101),Z3642⟩⟩,⟨⟨⟨Z262,Z3872,Z262,Z262⟩,⟨(R u96 Z1244 96),Z5271,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2135 u73 73),(R (R Z7151 u37 37) u101 101),(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R Z2993 u114 114)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4463,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),(R Z5895 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R (R Z7531 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3205 u128 128)⟩,⟨⟨Z741,Z4945,Z741,Z741⟩,⟨(R u96 Z1653 96),Z6732,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),Z7780,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3449⟩,⟨⟨Z1034,Z5097,Z1034,Z1034⟩,⟨(R Z1948 u37 37),Z6956,(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z2775,Z3701⟩⟩,⟨⟨⟨Z300,Z4031,Z300,Z300⟩,⟨(R u89 Z1338 89),Z5342,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2176,Z7319,Z2176,Z2176⟩,(R u127 Z3037 127)⟩,⟨⟨Z557,Z4703,Z557,Z557⟩,⟨(R u32 Z1532 32),Z6166,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2307,Z7547,Z2307,Z2307⟩,Z3317⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4974,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1759 u114 114),Z6805,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2476 112),(R (R Z7811 u37 37) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3503⟩,⟨⟨Z1114,Z5146,Z1114,Z1114⟩,⟨Z1997,Z7005,Z1997,Z1997⟩,(R u127 Z2821 127),Z3759⟩⟩⟩,⟨⟨⟨⟨Z153,Z3820,Z153,Z153⟩,⟨Z1167,Z5206,Z1167,Z1167⟩,⟨(R u48 Z2035 48),(R (R Z7060 u37 37) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z348 u67 67),Z4212,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1390 89),Z5524,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2218,Z7390,Z2218,Z2218⟩,Z3115⟩,⟨⟨Z626,Z4907,Z626,Z626⟩,⟨(R u32 Z1580 32),Z6390,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),(R (R Z7611 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3357⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5018,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1833,Z6865,Z1833,Z1833⟩,Z2671,Z3614⟩⟩,⟨⟨⟨Z194,Z3856,Z194,Z194⟩,⟨(R u32 Z1210 32),Z5253,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2083,(R (R Z7099 u37 37) u101 101),Z2083,Z2083⟩,Z2962⟩,⟨⟨Z391,Z4283,Z391,Z391⟩,⟨(R u32 Z1430 32),Z5720,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2237,(R (R (R Z7467 u37 37) u77 77) u101 101),Z2237,Z2237⟩,Z3158⟩,⟨⟨Z695,Z4932,Z695,Z695⟩,⟨(R u32 Z1633 32),(R (R Z6626 u37 37) u101 101),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2402 48),Z7761,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3427⟩,⟨⟨Z1018,Z5065,Z1018,Z1018⟩,⟨Z1860,(R Z6932 u77 77),Z1860,Z1860⟩,Z2750,Z3649⟩⟩,⟨⟨⟨Z272,Z3877,Z272,Z272⟩,⟨(R u89 Z1284 89),Z5280,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2144,Z7155,Z2144,Z2144⟩,(R Z2998 u114 114)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4536,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1482,(R (R Z5998 u37 37) u101 101),Z1482,Z1482⟩,⟨(R u112 Z2274 112),Z7535,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3210 u128 128)⟩,⟨⟨Z770,Z4949,Z770,Z770⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6746,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2456 48),(R (R Z7797 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3456⟩,⟨⟨Z1040,Z5116,Z1040,Z1040⟩,⟨Z1967,Z6967,Z1967,Z1967⟩,(R Z2782 u114 114),Z3708⟩⟩,⟨⟨⟨Z314,Z4055,Z314,Z314⟩,⟨(R u89 Z1342 89),Z5355,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u74 Z2180 74),Z7330,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3054⟩,⟨⟨(R Z563 u67 67),Z4739,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1546 96),Z6278,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2316 u37 37),Z7565,(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3321⟩,⟨⟨Z895,Z4981,Z895,Z895⟩,⟨Z1765,Z6839,Z1765,Z1765⟩,⟨(R u112 Z2481 112),(R (R Z7816 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3512⟩,⟨⟨Z1137,Z5173,Z1137,Z1137⟩,⟨Z2002,(R (R Z7009 u37 37) u101 101),Z2002,Z2002⟩,(R u127 Z2828 127),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3771,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R Z1142 u85 85),Z5193,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2021,(R (R Z7014 u37 37) u101 101),Z2021,Z2021⟩,Z2841⟩,⟨⟨(R Z322 u3 3),Z4092,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u74 Z1352 74),Z5365,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2193,(R (R Z7362 u37 37) u101 101),Z2193,Z2193⟩,Z3073⟩,⟨⟨(R Z588 u10 10),Z4773,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1557 96),(R Z6310 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2343 u77 77) u101 101),Z7598,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3326⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4994,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1812 u115 115),(R (R Z6848 u37 37) u101 101),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2515 113),Z7848,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3522⟩⟩,⟨⟨⟨Z160,Z3829,Z160,Z160⟩,⟨Z1192,Z5223,Z1192,Z1192⟩,⟨(R u48 Z2050 48),(R Z7073 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u113 Z2927 113)⟩,⟨⟨Z354,Z4232,Z354,Z354⟩,⟨(R u89 Z1400 89),Z5548,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2226,(R (R (R Z7415 u37 37) u77 77) u101 101),Z2226,Z2226⟩,(R u127 Z3133 127)⟩,⟨⟨Z634,Z4921,Z634,Z634⟩,⟨(R u96 Z1603 96),(R (R Z6539 u37 37) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),(R (R Z7741 u37 37) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3382⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5033,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1846,Z6877,Z1846,Z1846⟩,(R (R Z2676 u114 114) u115 115),Z3619⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3862,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1229 96),Z5262,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z7144,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z2973⟩,⟨⟨Z403,Z4307,Z403,Z403⟩,⟨(R u96 Z1445 96),Z5744,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,(R (R Z7493 u37 37) u101 101),Z2242,Z2242⟩,Z3180⟩,⟨⟨Z724,Z4938,Z724,Z724⟩,⟨(R u96 Z1644 96),Z6721,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R (R Z7772 u37 37) u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3436⟩,⟨⟨Z1024,Z5070,Z1024,Z1024⟩,⟨Z1869,Z6946,Z1869,Z1869⟩,(R (R Z2759 u50 50) u53 53),Z3677⟩⟩,⟨⟨⟨Z282,Z3983,Z282,Z282⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5303,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u74 Z2166 74),(R Z7293 u77 77),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z531,Z4611,Z531,Z531⟩,⟨Z1519,Z6046,Z1519,Z1519⟩,⟨(R u112 Z2285 112),(R (R Z7540 u37 37) u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z775,Z4967,Z775,Z775⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6783 u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2463 48),(R (R Z7802 u37 37) u101 101),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3491⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5139,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R Z1973 u101 101),Z6997,(R Z1973 u101 101),(R Z1973 u101 101)⟩,(R (R (R Z2808 u51 51) u53 53) u63 63),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1146 u85 85),Z5197,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2025 u101 101),Z7018,(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z2866⟩,⟨⟨Z329,Z4148,Z329,Z329⟩,⟨Z1370,Z5377,Z1370,Z1370⟩,⟨Z2203,(R (R Z7372 u37 37) u101 101),Z2203,Z2203⟩,Z3080⟩,⟨⟨(R u74 Z594 74),Z4805,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1561 96),(R Z6322 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z7603,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3333⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4999,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1818,(R (R Z6857 u37 37) u101 101),Z1818,Z1818⟩,Z2645,Z3533⟩⟩,⟨⟨⟨Z186,Z3842,Z186,Z186⟩,⟨(R Z1196 u85 85),Z5229,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2065 112),Z7085,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z372,Z4243,Z372,Z372⟩,⟨Z1406,Z5611,Z1406,Z1406⟩,⟨Z2230,(R (R (R Z7453 u37 37) u77 77) u101 101),Z2230,Z2230⟩,Z3140⟩,⟨⟨(R Z644 u9 9),Z4925,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R Z6602 u37 37) u101 101),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2385 112),(R (R Z7745 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3394⟩,⟨⟨Z993,Z5058,Z993,Z993⟩,⟨Z1851,Z6918,Z1851,Z1851⟩,(R u113 Z2708 113),Z3637⟩⟩,⟨⟨⟨Z258,Z3868,Z258,Z258⟩,⟨(R u96 Z1238 96),Z5266,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2131 u73 73),(R (R Z7148 u37 37) u101 101),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z2985⟩,⟨⟨(R u74 Z498 74),Z4411,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1452 96),Z5854,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),Z7527,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3189⟩,⟨⟨Z738,Z4942,Z738,Z738⟩,⟨(R u96 Z1649 96),Z6726,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),Z7776,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3445⟩,⟨⟨Z1029,Z5078,Z1029,Z1029⟩,⟨Z1944,Z6952,Z1944,Z1944⟩,Z2769,Z3688⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4023,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1333 u10 10),Z5332,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2170,(R (R Z7312 u37 37) u101 101),Z2170,Z2170⟩,(R u127 Z3031 127)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4667,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z6150,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2301,(R (R Z7544 u37 37) u101 101),Z2301,Z2301⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4971,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1736 u50 50),(R (R Z6798 u37 37) u101 101),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2472 112),(R (R Z7806 u37 37) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3498⟩,⟨⟨(R u21 Z1101 21),Z5143,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1977,Z7002,Z1977,Z1977⟩,(R u127 Z2815 127),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1161 21),Z5202,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2029 u101 101),Z7031,(R Z2029 u101 101),(R Z2029 u101 101)⟩,Z2872⟩,⟨⟨Z336,Z4199,Z336,Z336⟩,⟨(R Z1383 u25 25),Z5403,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2209,Z7377,Z2209,Z2209⟩,(R Z3103 u128 128)⟩,⟨⟨Z620,Z4854,Z620,Z620⟩,⟨(R u32 Z1575 32),(R (R Z6369 u37 37) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),(R (R Z7608 u37 37) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3351⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5006,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1826,(R (R Z6861 u37 37) u101 101),Z1826,Z1826⟩,(R (R Z2650 u50 50) u51 51),Z3566⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3852,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1200 u85 85),Z5241,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2073 112),Z7089,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2946⟩,⟨⟨Z380,Z4275,Z380,Z380⟩,⟨(R u32 Z1419 32),Z5669,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2234,(R (R (R Z7464 u37 37) u77 77) u101 101),Z2234,Z2234⟩,(R u127 Z3147 127)⟩,⟨⟨(R Z692 u10 10),Z4929,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1629 32),(R (R Z6607 u37 37) u101 101),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),Z7754,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3422⟩,⟨⟨Z1015,Z5062,Z1015,Z1015⟩,⟨Z1857,Z6925,Z1857,Z1857⟩,Z2734,Z3644⟩⟩,⟨⟨⟨Z263,Z3874,Z263,Z263⟩,⟨(R u96 Z1245 96),Z5272,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,Z7152,Z2136,Z2136⟩,(R Z2994 u114 114)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4471,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1466,Z5943,Z1466,Z1466⟩,⟨(R u48 Z2261 48),Z7532,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3206 u128 128)⟩,⟨⟨Z742,Z4946,Z742,Z742⟩,⟨(R u96 Z1655 96),Z6734,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7782,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3452⟩,⟨⟨Z1035,Z5100,Z1035,Z1035⟩,⟨Z1950,Z6958,Z1950,Z1950⟩,Z2776,Z3703⟩⟩,⟨⟨⟨Z308,Z4035,Z308,Z308⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5344,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u74 Z2177 74),Z7323,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u127 Z3044 127)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4711,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),(R (R Z6262 u37 37) u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2308,Z7549,Z2308,Z2308⟩,Z3318⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4976,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6810 u37 37) u101 101),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2477 112),(R (R Z7812 u37 37) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3505⟩,⟨⟨Z1121,Z5152,Z1121,Z1121⟩,⟨(R Z1998 u37 37),Z7006,(R Z1998 u37 37),(R Z1998 u37 37)⟩,(R u127 Z2822 127),Z3760⟩⟩⟩,⟨⟨⟨⟨Z154,Z3821,Z154,Z154⟩,⟨Z1173,Z5211,Z1173,Z1173⟩,⟨(R u48 Z2039 48),Z7061,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2891 u128 128)⟩,⟨⟨(R Z349 u67 67),Z4215,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1394,Z5537,Z1394,Z1394⟩,⟨Z2219,(R Z7401 u77 77),Z2219,Z2219⟩,(R (R (R Z3127 u53 53) u57 57) u63 63)⟩,⟨⟨Z627,Z4910,Z627,Z627⟩,⟨(R u96 Z1599 96),(R (R Z6418 u37 37) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z7616,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3359⟩,⟨⟨Z967,Z5019,Z967,Z967⟩,⟨Z1834,Z6866,Z1834,Z1834⟩,Z2672,Z3615⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3857,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1215 32),Z5258,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,(R (R Z7129 u37 37) u101 101),Z2084,Z2084⟩,Z2965⟩,⟨⟨Z392,Z4291,Z392,Z392⟩,⟨(R u32 Z1431 32),Z5727,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2238,(R Z7468 u77 77),Z2238,Z2238⟩,Z3163⟩,⟨⟨(R Z697 u10 10),Z4933,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1636 32),Z6646,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),Z7764,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3428⟩,⟨⟨Z1019,Z5066,Z1019,Z1019⟩,⟨Z1863,(R Z6936 u77 77),Z1863,Z1863⟩,Z2754,Z3651⟩⟩,⟨⟨⟨Z275,Z3878,Z275,Z275⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5286,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2157,Z7156,Z2157,Z2157⟩,Z2999⟩,⟨⟨Z512,Z4563,Z512,Z512⟩,⟨(R u21 Z1486 21),Z6014,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2275 112),Z7536,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z771 u77 77),Z4950,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6765,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2457 48),(R (R Z7798 u37 37) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3460⟩,⟨⟨Z1041,Z5122,Z1041,Z1041⟩,⟨Z1968,(R (R Z6993 u37 37) u101 101),Z1968,Z1968⟩,(R Z2783 u114 114),Z3710⟩⟩,⟨⟨⟨Z315,Z4056,Z315,Z315⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5356,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u74 Z2182 74),(R (R Z7354 u37 37) u101 101),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3055⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4745,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1547 96),Z6282,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2317 u37 37),Z7566,(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3322⟩,⟨⟨Z897,Z4983,Z897,Z897⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6840 u37 37) u101 101),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2483 112),(R (R Z7817 u37 37) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3514⟩,⟨⟨Z1138,Z5178,Z1138,Z1138⟩,⟨Z2009,(R (R Z7010 u37 37) u101 101),Z2009,Z2009⟩,Z2829,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28455 ok28455)
