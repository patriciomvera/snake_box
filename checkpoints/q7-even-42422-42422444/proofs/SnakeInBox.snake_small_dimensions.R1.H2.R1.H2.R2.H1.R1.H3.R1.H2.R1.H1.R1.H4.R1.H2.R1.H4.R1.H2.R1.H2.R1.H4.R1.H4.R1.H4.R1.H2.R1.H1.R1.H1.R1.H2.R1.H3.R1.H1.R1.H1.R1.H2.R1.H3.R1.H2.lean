import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s23842 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7379454317788934766616) (lf 90117) (lf 90117)) (node (lf 12416622757) (lf 9298239979323086733370) (lf 12416622757) (lf 12416622757)) (node (lf 135804250415303) (lf 882782497342177292) (lf 135804250415303) (lf 135804250415303)) (lf 3547567)) (node (node (lf 1187857) (lf 9372080980121890029592) (lf 1187857) (lf 1187857)) (node (lf 12685058205) (lf 88519813726216) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 7305793436785970806798) (lf 16980353181) (lf 16980353181)) (lf 3359031)) (node (node (lf 52228882915343) (lf 8043591150937750011934) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468220762757857351) (lf 1157552658589745188) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136904835670185) (lf 7453232293481722200100) (lf 136904835670185) (lf 136904835670185)) (lf 3178861)) (node (node (lf 128105521160357) (lf 9298077839840896450600) (lf 128105521160357) (lf 128105521160357)) (node (lf 121509793800333) (lf 1157559260223012968) (lf 121509793800333) (lf 121509793800333)) (node (lf 113643749955257345633878072) (lf 884786) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1144026463994478627))) (node (node (node (lf 40133852274697) (lf 6862972505321892069400) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802102669479) (lf 9372081006510169096264) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 91268860657676) (lf 5973286937) (lf 5973286937)) (lf 3277079)) (node (node (lf 1482909) (lf 8043537106642709839900) (lf 1482909) (lf 1482909)) (node (lf 12819325111) (lf 891801246301208588) (lf 12819325111) (lf 12819325111)) (node (lf 14966972575) (lf 1107963581578444814) (lf 14966972575) (lf 14966972575)) (lf 3293509)) (node (node (lf 1319069) (lf 7896107270340352737310) (lf 1319069) (lf 1319069)) (node (lf 57729259970569) (lf 91270270517286) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429734148749316948012) (lf 1044925280752042020) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3408249)) (node (node (lf 90673421238059478307602444) (lf 9371765739143089799212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858267791) (lf 78074452492296) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144052860663316666) (lf 1098986069003436100) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 6862891436130552741904))) (node (node (node (lf 1812062219) (lf 7379517368183718068248) (lf 1812062219) (lf 1812062219)) (node (lf 16711622839) (lf 9372081009808703979598) (lf 16711622839) (lf 16711622839)) (node (lf 6376087579) (lf 909804097791148044) (lf 6376087579) (lf 6376087579)) (lf 3440925)) (node (node (lf 1253401) (lf 8043699236229295472668) (lf 1253401) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 1044923633766301710) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810641) (lf 1044926379994693658) (lf 1810641) (lf 1810641)) (lf 3457357)) (node (node (lf 12148121765) (lf 7600833269868454576168) (lf 12148121765) (lf 12148121765)) (node (lf 8560262142083443753096) (lf 2105394) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1675407239156768820) (lf 9002893904764476096550) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3383707)) (node (node (lf 11745419407) (lf 9372080992216517935150) (lf 11745419407) (lf 11745419407)) (node (lf 14027448521) (lf 9127215112) (lf 14027448521) (lf 14027448521)) (node (lf 115457138711704186634616894) (lf 137452242026566) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 9150566924451595370512))) (node (node (node (lf 918828892453732493) (lf 9150485864056349065240) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 137451705696443) (lf 9372081028500401651824) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 738668407570071566) (lf 8389369947) (lf 8389369947)) (lf 3424553)) (node (node (lf 10404369013426501148682) (lf 7527028273677414498334) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9445588753034933305504) (lf 270362) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 134155989450916) (lf 1107993268392067098) (lf 134155989450916) (lf 134155989450916)) (lf 3375457)) (node (node (lf 22542605918217) (lf 9150404808059149271080) (lf 22542605918217) (lf 22542605918217)) (node (lf 14631420107) (lf 108862456561734) (lf 14631420107) (lf 14631420107)) (node (lf 1684412239320891446) (lf 1107976775717978150) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1134993975837745182)) (node (node (lf 11879686313) (lf 9150548930943806783542) (lf 11879686313) (lf 11879686313)) (node (lf 7852499029) (lf 9003056017858387312648) (lf 7852499029) (lf 7852499029)) (node (lf 3162371) (lf 16778215532) (lf 3162371) (lf 3162371)) (lf 6862900447727854010392)))) (node (node (node (node (lf 2483101701) (lf 7895963151853741735960) (lf 2483101701) (lf 2483101701)) (node (lf 1098981675520925860) (lf 9372080998813587701818) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135254830153943) (lf 6125057699778824273932) (lf 135254830153943) (lf 135254830153943)) (lf 3211535)) (node (node (lf 82209907429036952849072140) (lf 6862900449926877265948) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091037) (lf 1098966828892192776) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 7453376396575170412558) (lf 8523604059) (lf 8523604059)) (lf 3506491)) (node (node (lf 86441664369572614550798350) (lf 9371765731446508404766) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179226167328839) (lf 11006910500) (lf 179226167328839) (lf 179226167328839)) (node (lf 8255266891) (lf 882795691481907236) (lf 8255266891) (lf 8255266891)) (lf 3457393)) (node (node (lf 8560118009301034123400) (lf 7896161319033439420456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 990906280989769868) (lf 141303753916524) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9445854496202495295672) (lf 7453376426261984362564) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1117024657037197347))) (node (node (node (lf 92919001391241) (lf 7822203197156533583896) (lf 92919001391241) (lf 92919001391241)) (node (lf 1515577) (lf 9298140910026889052236) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 76973062111244) (lf 16711885015) (lf 16711885015)) (lf 3408153)) (node (node (lf 14295474329) (lf 8043591149838238384156) (lf 14295474329) (lf 14295474329)) (node (lf 12819292335) (lf 10805673996) (lf 12819292335) (lf 12819292335)) (node (lf 761937) (lf 747687700647411738) (lf 761937) (lf 761937)) (lf 3227975)) (node (node (lf 319523) (lf 8043699237328807100446) (lf 319523) (lf 319523)) (node (lf 119310502125765) (lf 1098969579348983846) (lf 119310502125765) (lf 119310502125765)) (node (lf 13577380161132188794928) (lf 134151425392676) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3506553)) (node (node (lf 11611185293) (lf 8043699245025388494892) (lf 11611185293) (lf 11611185293)) (node (lf 122609439662223) (lf 74774038659080) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727732084845) (lf 9076897070334237114436) (lf 68727732084845) (lf 68727732084845)) (lf 7379409277394614468624))) (node (node (node (lf 15944059559941) (lf 7896026202248525037592) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416524441) (lf 9372081013107238862932) (lf 12416524441) (lf 12416524441)) (node (lf 67626072629275) (lf 9003056020057410568204) (lf 67626072629275) (lf 67626072629275)) (lf 3178789)) (node (node (lf 972878685320454280) (lf 9150566931048665137180) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564833) (lf 1098966829294845966) (lf 1564833) (lf 1564833)) (node (lf 2105561) (lf 107756703334426) (lf 2105561) (lf 2105561)) (lf 3162451)) (node (node (lf 10846928735012546469922) (lf 7895990182247599030312) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 50032947060747) (lf 1044942876494856260) (lf 50032947060747) (lf 50032947060747)) (node (lf 139104933028021) (lf 891803992932794406) (lf 139104933028021) (lf 139104933028021)) (lf 711647908310794256)) (node (node (lf 3288719377) (lf 8855355988668131672116) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 882780301003620360) (lf 14027432081) (lf 14027432081)) (node (lf 9445881521099733975230) (lf 13556875338) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 5829873772398985314328))) (node (node (node (lf 43432789811215) (lf 7822347312344609701912) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107771) (lf 141303619682337) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 90169483231246) (lf 6241820701) (lf 6241820701)) (lf 3440941)) (node (node (lf 10478020867438799962124) (lf 8043537107742221467678) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 46734143692805) (lf 134151224066074) (lf 46734143692805) (lf 46734143692805)) (node (lf 62129453998121) (lf 1044946171204288538) (lf 62129453998121) (lf 62129453998121)) (lf 3490145)) (node (node (lf 89462576903014139050622984) (lf 8043618178033072422952) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 59928551710733) (lf 1098987171535028294) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905775308983) (lf 107759387836466) (lf 136905775308983) (lf 136905775308983)) (lf 927836086473162787)) (node (node (lf 32439284441139) (lf 9372062982216054931510) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832804037) (lf 134149546344456) (lf 14832804037) (lf 14832804037)) (lf 3227907) (lf 7822131139562495524888)))) (node (node (node (node (lf 4630814725) (lf 9297915701458217795608) (lf 4630814725) (lf 4630814725)) (node (lf 4228309043) (lf 8855401035659521736776) (lf 4228309043) (lf 4228309043)) (node (lf 1777753) (lf 738667311950757900) (lf 1777753) (lf 1777753)) (lf 3326223)) (node (node (lf 114908697043081) (lf 8043492070646436053020) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341791) (lf 88520081489932) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 9224263827654508593166) (lf 8523604047) (lf 8523604047)) (lf 3440961)) (node (node (lf 999903581619609742) (lf 7896044219945569435678) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14362984647) (lf 141298384650278) (lf 14362984647) (lf 14362984647)) (node (lf 68726792478797) (lf 11006263332) (lf 68726792478797) (lf 68726792478797)) (lf 3178869)) (node (node (lf 1425580) (lf 9150548923247225389096) (lf 1425580) (lf 1425580)) (node (lf 44535523139655) (lf 17248977012) (lf 44535523139655) (lf 44535523139655)) (node (lf 69827377979451) (lf 9076689904751377694788) (lf 69827377979451) (lf 69827377979451)) (lf 5829855753602429288464))) (node (node (node (lf 92369178460297) (lf 9297942723055982067736) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825639449) (lf 9372026965513663807564) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 8560172032700990390284) (lf 16711885001) (lf 16711885001)) (lf 3522841)) (node (node (lf 3691241497) (lf 7822257242551085383708) (lf 3691241497) (lf 3691241497)) (node (lf 17114325167) (lf 88520215707662) (lf 17114325167) (lf 17114325167)) (node (lf 729121) (lf 909817289648668698) (lf 729121) (lf 729121)) (lf 3424585)) (node (node (lf 29139809902597) (lf 8043744273325080887326) (lf 29139809902597) (lf 29139809902597)) (node (lf 119310502125705) (lf 141300398063666) (lf 119310502125705) (lf 119310502125705)) (node (lf 140753663295664) (lf 91266713272358) (lf 140753663295664) (lf 140753663295664)) (lf 3244411)) (node (node (lf 1433647) (lf 9298140892434703007788) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 90169080578056) (lf 5436465225) (lf 5436465225)) (node (lf 114852675792886373586534460) (lf 9076707920249398837318) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 7895963147455695224848))) (node (node (node (lf 95118293082253) (lf 9371765728147973521432) (lf 95118293082253) (lf 95118293082253)) (node (lf 33539064487963) (lf 9372081014206750490710) (lf 33539064487963) (lf 33539064487963)) (node (lf 1126021967399051466) (lf 738668406630465550) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3309861)) (node (node (lf 32437539397643) (lf 9372062967922403770396) (lf 32437539397643) (lf 32437539397643)) (node (lf 1548449) (lf 17247387674) (lf 1548449) (lf 1548449)) (node (lf 9445732885817342951584) (lf 7248166938) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293523)) (node (node (lf 1324087980348203042) (lf 7896017203845363302440) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829979607051) (lf 13154656324) (lf 58829979607051) (lf 58829979607051)) (node (lf 16980549813) (lf 111061815083046) (lf 16980549813) (lf 16980549813)) (lf 1080943082922598416)) (node (node (lf 7583703085) (lf 9372080995515052818484) (lf 7583703085) (lf 7583703085)) (node (lf 185823505596500) (lf 8560181037701221892104) (lf 185823505596500) (lf 185823505596500)) (node (lf 1056895) (lf 135253487173706) (lf 1056895) (lf 1056895)) (lf 7379400274593406222360))) (node (node (node (lf 9961593097067841052682) (lf 9298086838244058185752) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094009373) (lf 88519813054472) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 8560036925811680657422) (lf 14832853205) (lf 14832853205)) (lf 3440943)) (node (node (lf 10478164998020239958028) (lf 7379472335485979164702) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1459212463588810756) (lf 747687708901818404) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1621357445551554600) (lf 127550597431322) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195235)) (node (node (lf 101716168335525) (lf 7600959370658021179432) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 13557047370) (lf 59928551661581) (lf 59928551661581)) (node (lf 136356019486902) (lf 13288128562) (lf 136356019486902) (lf 136356019486902)) (lf 1144008871808172067)) (node (node (lf 1482805) (lf 9371864826031473524794) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7231763265011608305676) (lf 1761367) (lf 1761367)) (lf 3293443) (lf 9150296712871999160344)))) (node (node (node (node (lf 40133315338245) (lf 7600833261072361553944) (lf 40133315338245) (lf 40133315338245)) (node (lf 4228309031) (lf 9298239987019668127816) (lf 4228309031) (lf 4228309031)) (node (lf 5973385289) (lf 7231871351402665394188) (lf 5973385289) (lf 5973385289)) (lf 3490065)) (node (node (lf 7674638256168252833928) (lf 9371657643955939688476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 747686058225090572) (lf 8523341879) (lf 8523341879)) (node (lf 14967070879) (lf 1044913186124136462) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 270365) (lf 9297996769550045495326) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 891803996489564198) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 891802893421166628) (lf 68727060930605) (lf 68727060930605)) (lf 3211639)) (node (node (lf 59927477723173) (lf 9372026945722454507560) (lf 59927477723173) (lf 59927477723173)) (node (lf 12322848423588720623686) (lf 6124949611188743929864) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 13946297033705294348346) (lf 1044942872938086468) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 7895891089861657165840))) (node (node (node (lf 900812294652559497) (lf 7600869289869380583448) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639513) (lf 8043744299713359953998) (lf 8120639513) (lf 8120639513)) (node (lf 6241869899) (lf 8560181039900245147660) (lf 6241869899) (lf 6241869899)) (lf 3293467)) (node (node (lf 152835740385304) (lf 9297996768450533867548) (lf 152835740385304) (lf 152835740385304)) (node (lf 499769) (lf 141296774037518) (lf 499769) (lf 499769)) (node (lf 1827025) (lf 1098968476816801818) (lf 1827025) (lf 1827025)) (lf 3244363)) (node (node (lf 10773132750418740527108) (lf 9371927861033094037534) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107668906121) (lf 127554154201138) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727597867093) (lf 7305793449980110340134) (lf 68727597867093) (lf 68727597867093)) (lf 3473789)) (node (node (lf 1360121175547961382) (lf 9372062976718496792620) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 7583965257) (lf 747672312182259720) (lf 7583965257) (lf 7583965257)) (node (lf 9445872513900345000124) (lf 13288439878) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 9371765723749927010320))) (node (node (node (lf 94568470151309) (lf 8043618169236979400728) (lf 94568470151309) (lf 94568470151309)) (node (lf 94905178124558541550665754) (lf 9372063002007264231514) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 137453719216330) (lf 78072573542414) (lf 137453719216330) (lf 137453719216330)) (lf 3227943)) (node (node (lf 50031738740763) (lf 6641584558137745408030) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105529) (lf 108862456250394) (lf 2105529) (lf 2105529)) (node (lf 1908901) (lf 909834881834975258) (lf 1908901) (lf 1908901)) (lf 3473749)) (node (node (lf 11678318759) (lf 7600878305864728363048) (lf 11678318759) (lf 11678318759)) (node (lf 12175328519692063694858) (lf 1157562556342026308) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 69827109511255) (lf 9003056034351061729318) (lf 69827109511255) (lf 69827109511255)) (lf 1080949679992365084)) (node (node (lf 11879702701) (lf 9371864823832450269238) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 111059801817096) (lf 1744981) (lf 1744981)) (node (lf 2105599) (lf 134155988795496) (lf 2105599) (lf 2105599)) (lf 6346391613663047041048))) (node (node (node (lf 95668115996815) (lf 9371909843336049639448) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107373) (lf 882794046778015752) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 909805195020877838) (lf 14832804045) (lf 14832804045)) (lf 3309875)) (node (node (lf 1302559) (lf 8043564129339985739806) (lf 1302559) (lf 1302559)) (node (lf 14295867589) (lf 882795697723179044) (lf 14295867589) (lf 14295867589)) (node (lf 15638012073) (lf 134148204101658) (lf 15638012073) (lf 15638012073)) (lf 3342691)) (node (node (lf 101716168335497) (lf 9150485872852442087464) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082829) (lf 127554154233960) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528440393833) (lf 1098989367538040882) (lf 66528440393833) (lf 66528440393833)) (lf 1135007169977434147)) (node (node (lf 11363464596172608782372) (lf 8855419042361449857082) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 712775) (lf 9002650696090946486284) (lf 712775) (lf 712775)) (lf 3416479) (lf 6420223625954293252120))))) (node (node (node (node (node (lf 286725) (lf 7527028270378879615000) (lf 286725) (lf 286725)) (node (lf 16443187381) (lf 9372026955618059157562) (lf 16443187381) (lf 16443187381)) (node (lf 135804653068487) (lf 76973061914636) (lf 135804653068487) (lf 135804653068487)) (lf 3383707)) (node (node (lf 9346855575561) (lf 6198817663272125448220) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091061) (lf 141296371859464) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 882783599538503694) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 4228112399) (lf 6863008537417445982238) (lf 4228112399) (lf 4228112399)) (node (lf 1468220762757857351) (lf 90170758889508) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1117024664621220008) (lf 747687705345048612) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3244397)) (node (node (lf 128104447385737) (lf 9371864816135868874792) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989769924) (lf 1126027460996972648) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905775554777) (lf 134148204101682) (lf 136905775554777) (lf 136905775554777)) (lf 1080977167783411747))) (node (node (node (lf 40134926016521) (lf 7379481339386699038744) (lf 40134926016521) (lf 40134926016521)) (node (lf 104465954168998) (lf 9371900864724097204300) (lf 104465954168998) (lf 104465954168998)) (node (lf 8120901657) (lf 9002758782482003574796) (lf 8120901657) (lf 8120901657)) (lf 3293463)) (node (node (lf 1745053) (lf 9371702679952213475356) (lf 1745053) (lf 1745053)) (node (lf 12819325103) (lf 1044923633632083980) (lf 12819325103) (lf 12819325103)) (node (lf 778333) (lf 134149948997646) (lf 778333) (lf 778333)) (lf 3342661)) (node (node (lf 1319065) (lf 8043681222930297585694) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877768) (lf 141298385125414) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429788191944845393964) (lf 127554355527716) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3424633)) (node (node (lf 11879686309) (lf 8043618180232095678508) (lf 11879686309) (lf 11879686309)) (node (lf 122609439695047) (lf 738665108095582216) (lf 122609439695047) (lf 122609439695047)) (node (lf 138555311210682) (lf 134153572876356) (lf 138555311210682) (lf 138555311210682)) (lf 8043483056850111528976))) (node (node (node (lf 5033287691) (lf 7527091320773662916632) (lf 5033287691) (lf 5033287691)) (node (lf 12416622761) (lf 9298239993616737894484) (lf 12416622761) (lf 12416622761)) (node (lf 8255135819) (lf 111060070252556) (lf 8255135819) (lf 8255135819)) (lf 3473693)) (node (node (lf 10330573028833030774792) (lf 9371864809538799108124) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564861) (lf 1157552657113350158) (lf 1564861) (lf 1564861)) (node (lf 2105565) (lf 91266713174042) (lf 2105565) (lf 2105565)) (lf 3490125)) (node (node (lf 98967590600869) (lf 6715398561528040243240) (lf 98967590600869) (lf 98967590600869)) (node (lf 1663051) (lf 141303619682354) (lf 1663051) (lf 1663051)) (node (lf 1675405039931916340) (lf 9076680881059448520742) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3408255)) (node (node (lf 12819226767) (lf 9371765743541136310324) (lf 12819226767) (lf 12819226767)) (node (lf 16174948559) (lf 1098953083654127624) (lf 16174948559) (lf 16174948559)) (node (lf 14093889002893577273406) (lf 1044946171472969802) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 9298140877041540218896))) (node (node (node (lf 1171471) (lf 9298059816646293913624) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 9372081032898448162936) (lf 1548349) (lf 1548349)) (node (lf 6241869853) (lf 7305649321597894688782) (lf 6241869853) (lf 6241869853)) (lf 3457321)) (node (node (lf 1286173) (lf 7600815249972386922526) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1318938) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 909835981346619418) (lf 1908841) (lf 1908841)) (lf 3408225)) (node (node (lf 57727112241189) (lf 9371765736944066543656) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 141300532609094) (lf 1679437) (lf 1679437)) (node (lf 1684415537855774774) (lf 1125991174495895590) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 810742494416699427)) (node (node (lf 11879686289) (lf 9298122883533751631926) (lf 11879686289) (lf 11879686289)) (node (lf 7852433477) (lf 9127690248) (lf 7852433477) (lf 7852433477)) (lf 3187075) (lf 7379409281792660979736)))) (node (node (node (node (lf 4630585349) (lf 8043537104443686584344) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 8855355999663247949896) (lf 1499191) (lf 1499191)) (node (lf 135254427492550) (lf 738667308058443788) (lf 135254427492550) (lf 135254427492550)) (lf 3244303)) (node (node (lf 82209907429036952849072136) (lf 7379409283991684235292) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564735) (lf 1157559253780561928) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 891790798793261070) (lf 6376087583) (lf 6376087583)) (lf 3350935)) (node (node (lf 104464343359630) (lf 7379535385880762466334) (lf 104464343359630) (lf 104464343359630)) (node (lf 118211393167559) (lf 17248321572) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930667) (lf 909817289648783396) (lf 68727060930667) (lf 68727060930667)) (lf 3482023)) (node (node (lf 8560118009301034107016) (lf 9298113868637915480104) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 990904631520952460) (lf 137449758998636) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056315) (lf 891820485607211076) (lf 2056315) (lf 2056315)) (lf 1135039055815114787))) (node (node (node (lf 110511187435657) (lf 7895990173451506008088) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825655861) (lf 9371927886321861476428) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 9395650572) (lf 14564384921) (lf 14564384921)) (lf 3424537)) (node (node (lf 14295670937) (lf 6863008536317934354460) (lf 14295670937) (lf 14295670937)) (node (lf 12819292319) (lf 17248124940) (lf 12819292319) (lf 12819292319)) (node (lf 1056861) (lf 90163309215770) (lf 1056861) (lf 1056861)) (lf 3260743)) (node (node (lf 417827) (lf 9371864810638310735902) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 1157559255793827878) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380161131920359472) (lf 135250937036836) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3539321)) (node (node (lf 12684992653) (lf 9150503889449974857772) (lf 12684992653) (lf 12684992653)) (node (lf 8191291231262545068174) (lf 9127018504) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329366109) (lf 9224471022924181962820) (lf 68727329366109) (lf 68727329366109)) (lf 7895918111459421437968))) (node (node (node (lf 24740957921293) (lf 8043600154838469885976) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622825) (lf 9150666042126304673878) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 9396125708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195173)) (node (node (lf 17044376608779) (lf 9298140883638609985564) (lf 17044376608779) (lf 17044376608779)) (node (lf 2105535) (lf 1157559254183215118) (lf 2105535) (lf 2105535)) (node (lf 1777825) (lf 108856349179930) (lf 1777825) (lf 1777825)) (lf 3195219)) (node (node (lf 10846928735012546469922) (lf 6715425583125804515368) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 58829040082955) (lf 1157552660737228868) (lf 58829040082955) (lf 58829040082955)) (node (lf 16712114357) (lf 108862791794726) (lf 16712114357) (lf 16712114357)) (lf 774698303698001936)) (node (node (lf 7583703087) (lf 9150503893848021368884) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 107761266884616) (lf 16174948553) (lf 16174948553)) (node (lf 1153061709118423230) (lf 1098989367538319434) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 6198808653873847435288))) (node (node (node (lf 43433863553039) (lf 7896134288639582126104) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074925) (lf 725156514947497992) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 9002749776382260445198) (lf 8389369933) (lf 8389369933)) (lf 3457325)) (node (node (lf 10478164982626875817996) (lf 9150341752166807830558) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 46734412128261) (lf 141303619682330) (lf 46734412128261) (lf 46734412128261)) (node (lf 66527500509225) (lf 111057922768922) (lf 66527500509225) (lf 66527500509225)) (lf 3514795)) (node (node (lf 89464347826477860678582280) (lf 9297996775047603634216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928820162629) (lf 1044946175029739594) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654621749462) (lf 13153894450) (lf 139654621749462) (lf 139654621749462)) (lf 981879282806915107)) (node (node (lf 1378131176279400482) (lf 9372080996614564446262) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16443482325) (lf 135249057988616) (lf 16443482325) (lf 16443482325)) (lf 3252619) (lf 7895918115857467949080)))) (node (node (node (node (lf 1122313) (lf 9371702677753190219800) (lf 1122313) (lf 1122313)) (node (lf 3691405351) (lf 9371909869724328706120) (lf 3691405351) (lf 3691405351)) (node (lf 5973401685) (lf 90169349013516) (lf 5973401685) (lf 5973401685)) (lf 3408145)) (node (node (lf 6493974569610265067656) (lf 8855148809891132719132) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8523341883) (lf 738678858970333196) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 909805197302775822) (lf 8523603999) (lf 8523603999)) (lf 3473729)) (node (node (lf 999903581619609742) (lf 8043618172535514284062) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1646665) (lf 882796790993436705) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 1098968476816916516) (lf 68726792478765) (lf 68726792478765)) (lf 3277173)) (node (node (lf 1523884) (lf 9298140890235679752232) (lf 1523884) (lf 1523884)) (node (lf 43435743043599) (lf 17248993398) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727731871803) (lf 8560199085085080240196) (lf 68727731871803) (lf 68727731871803)) (lf 6198790635077291409424))) (node (node (node (lf 109961364504713) (lf 9371729699350954491928) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639541) (lf 9298276018015710412876) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 107761535320076) (lf 14564270233) (lf 14564270233)) (lf 3195163)) (node (node (lf 5838725145) (lf 8043618171436002656284) (lf 5838725145) (lf 5838725145)) (node (lf 17114325151) (lf 738678859104550926) (lf 17114325151) (lf 17114325151)) (node (lf 106390194915959185433296928) (lf 1044925280483049498) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457353)) (node (node (lf 10773132750418941878306) (lf 8855419026968287068190) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 128106595147913) (lf 108862456250418) (lf 128106595147913) (lf 128106595147913)) (node (lf 1153054011328954544) (lf 11140481062) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3391869)) (node (node (lf 26941189316623) (lf 9371927868729675431980) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965263) (lf 9002749773083725561864) (lf 7583965263) (lf 7583965263)) (node (lf 139105067245789) (lf 9224281872839343685702) (lf 139105067245789) (lf 139105067245789)) (lf 8043591143241168617488))) (node (node (node (lf 112710479126669) (lf 7379535382582227583000) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638576115739) (lf 9298239996915272777818) (lf 34638576115739) (lf 34638576115739)) (node (lf 122060556427466) (lf 78068681228302) (lf 122060556427466) (lf 122060556427466)) (lf 3326245)) (node (node (lf 50029725442059) (lf 9372080982320913285148) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105533) (lf 107762944606234) (lf 2105533) (lf 2105533)) (node (lf 23757406242) (lf 409626) (lf 23757406242) (lf 23757406242)) (lf 3342675)) (node (node (lf 100617059377319) (lf 8855247895680004816936) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519692063703115) (lf 17248583748) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 139104664330421) (lf 9076707902657212792870) (lf 139104664330421) (lf 139104664330421)) (lf 1134986279256350736)) (node (node (lf 3288670225) (lf 8043618185729653817398) (lf 3288670225) (lf 3288670225)) (node (lf 22683500628) (lf 891787500258377736) (lf 22683500628) (lf 22683500628)) (node (lf 1056893) (lf 9224471026222716846154) (lf 1056893) (lf 1056893)) (lf 7600761203478323494936))) (node (node (node (lf 9961593105863934074890) (lf 9371873814539030609944) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8389107757) (lf 738678858701897736) (lf 8389107757) (lf 8389107757)) (node (lf 14832853197) (lf 747675610717143054) (lf 14832853197) (lf 14832853197)) (lf 3162419)) (node (node (lf 12684861581) (lf 8043555122140730982430) (lf 12684861581) (lf 12684861581)) (node (lf 1459212463857246212) (lf 90170758414372) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1621361843598065704) (lf 15570108442) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3228003)) (node (node (lf 92919941079177) (lf 7822320299542938452008) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344237589254090412032012) (lf 17248632906) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144050661371592886) (lf 1044946171204288562) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 1080962874132037667)) (node (node (lf 31339638579237) (lf 8043708259921224646714) (lf 31339638579237) (lf 31339638579237)) (node (lf 729175) (lf 8559928838321111941132) (lf 729175) (lf 729175)) (lf 3318163) (lf 9297870665461944008728)))) (node (node (node (node (lf 22541666164741) (lf 7895981166252251250712) (lf 22541666164741) (lf 22541666164741)) (node (lf 7986470967) (lf 9372026963314640552008) (lf 7986470967) (lf 7986470967)) (node (lf 8120901717) (lf 7453232280287582666764) (lf 8120901717) (lf 8120901717)) (lf 3522833)) (node (node (lf 1286297) (lf 6715371533333206204444) (lf 1286297) (lf 1286297)) (node (lf 4228243487) (lf 88520081686540) (lf 4228243487) (lf 4228243487)) (node (lf 14967038159) (lf 127552879132686) (lf 14967038159) (lf 14967038159)) (lf 3178821)) (node (node (lf 270361) (lf 9371783745845017919518) (lf 270361) (lf 270361)) (node (lf 57729796874311) (lf 1157533967026012198) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722466349) (lf 108862657576996) (lf 62129722466349) (lf 62129722466349)) (lf 3252619)) (node (node (lf 59926403915789) (lf 9298275998224501112872) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322848423588720623630) (lf 7231754255613330292744) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 140204713140443) (lf 127556503011396) (lf 140204713140443) (lf 140204713140443)) (lf 8855121781696298680336))) (node (node (node (lf 1006739467) (lf 7896017195049270280216) (lf 1006739467) (lf 1006739467)) (node (lf 12416639157) (lf 9298122896727891165262) (lf 12416639157) (lf 12416639157)) (node (lf 6241869851) (lf 891789699281633292) (lf 6241869851) (lf 6241869851)) (lf 3326235)) (node (node (lf 152837887868952) (lf 9371783744745506291740) (lf 152837887868952) (lf 152837887868952)) (node (lf 1056829) (lf 882794047180668942) (lf 1056829) (lf 1056829)) (node (lf 2105567) (lf 1125990074983677978) (lf 2105567) (lf 2105567)) (lf 3260747)) (node (node (lf 99517413531813) (lf 9372026940224896368670) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 141302814277682) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727597867061) (lf 7453367402570055188518) (lf 68727597867061) (lf 68727597867061)) (lf 3506557)) (node (node (lf 11879702695) (lf 9372080991117006307372) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 91268592222216) (lf 5436416017) (lf 5436416017)) (node (lf 1153060609606779068) (lf 1098987168515063878) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 8043618164838932889616))) (node (node (node (lf 112160656195725) (lf 7600959361861928157208) (lf 112160656195725) (lf 112160656195725)) (node (lf 11585104751533025091610) (lf 9372081016405773746266) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 137453853434058) (lf 9529671694) (lf 137453853434058) (lf 137453853434058)) (lf 3260711)) (node (node (lf 50031738707979) (lf 6715371534432717832222) (lf 50031738707979) (lf 50031738707979)) (node (lf 1450145) (lf 127554154201114) (lf 1450145) (lf 1450145)) (node (lf 2007237) (lf 107759387836442) (lf 2007237) (lf 2007237)) (lf 3539285)) (node (node (lf 12215189671) (lf 7822239234749645635624) (lf 12215189671) (lf 12215189671)) (node (lf 120410416455883) (lf 909835987185123398) (lf 120410416455883) (lf 120410416455883)) (node (lf 69827109511223) (lf 9076843010646034153510) (lf 69827109511223) (lf 69827109511223)) (lf 1134992876326117404)) (node (node (lf 11879702697) (lf 9371873831031705026614) (lf 11879702697) (lf 11879702697)) (node (lf 5973385285) (lf 9002920909869565952008) (lf 5973385285) (lf 5973385285)) (node (lf 2105597) (lf 137454523727976) (lf 2105597) (lf 2105597)) (lf 6420178589958019465240))) (node (node (node (lf 113260302041231) (lf 9150566928849641881624) (lf 113260302041231) (lf 113260302041231)) (node (lf 12685107357) (lf 1157532865501102088) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 78072573739022) (lf 14832803997) (lf 14832803997)) (lf 3326259)) (node (node (lf 2080595983) (lf 6862999530218191224862) (lf 2080595983) (lf 2080595983)) (node (lf 116561924391109) (lf 891802896977936420) (lf 116561924391109) (lf 116561924391109)) (node (lf 136905372803273) (lf 16375513114) (lf 136905372803273) (lf 136905372803273)) (lf 3178857)) (node (node (lf 128105521160359) (lf 9298059825442386935848) (lf 128105521160359) (lf 128105521160359)) (node (lf 121509793849541) (lf 141302814310504) (lf 121509793849541) (lf 121509793849541)) (node (lf 113643749955258445950943288) (lf 127550597431346) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1080976068271767587)) (node (node (lf 93091568025198314593337380) (lf 9150566947541339553850) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 974935) (lf 738667307118837772) (lf 974935) (lf 974935)) (lf 3449251) (lf 6641584554839210524696))))) (node (node (node (node (node (lf 141839281766404) (lf 7600815246673852039192) (lf 141839281766404) (lf 141839281766404)) (node (lf 12685058213) (lf 9298276008120105762874) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568621101254) (lf 9395453964) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3293449)) (node (node (lf 26939175854089) (lf 6346391615862070296604) (lf 26939175854089) (lf 26939175854089)) (node (lf 12684992669) (lf 10805641224) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 107761669537806) (lf 6376087639) (lf 6376087639)) (lf 3506487)) (node (node (lf 6375596047) (lf 7379517371482252951582) (lf 6375596047) (lf 6375596047)) (node (lf 179225630408775) (lf 141298250907684) (lf 179225630408775) (lf 179225630408775)) (node (lf 8255283307) (lf 91270471270436) (lf 8255283307) (lf 8255283307)) (lf 3285391)) (node (node (lf 6789194545579406164104) (lf 7822347321140702724136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8117504253868195217548) (lf 2105452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445854497302812229816) (lf 16375513138) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1135020364117164067))) (node (node (node (lf 40134926082057) (lf 7527055291976643887128) (lf 40134926082057) (lf 40134926082057)) (node (lf 1107989974287311014) (lf 9371909871923351961676) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384981) (lf 909804095509250060) (lf 14564384981) (lf 14564384981)) (lf 3326231)) (node (node (lf 1745077) (lf 8043555121041219354652) (lf 1745077) (lf 1745077)) (node (lf 12819325087) (lf 88520082161676) (lf 12819325087) (lf 12819325087)) (node (lf 778329) (lf 135249460641806) (lf 778329) (lf 778329)) (lf 3162439)) (node (node (lf 1319057) (lf 9150485867354883948574) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485861384) (lf 11141390374) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722695761) (lf 11006738468) (lf 62129722695761) (lf 62129722695761)) (lf 3449251)) (node (node (lf 11879686285) (lf 9371783753541599313964) (lf 11879686285) (lf 11879686285)) (node (lf 113813078204559) (lf 74770146344968) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654822838458) (lf 135253084520516) (lf 139654822838458) (lf 139654822838458)) (lf 6198817656675055681552))) (node (node (node (lf 5033385995) (lf 7600878297068635340824) (lf 5033385995) (lf 5033385995)) (node (lf 12416622745) (lf 9372026969911710318676) (lf 12416622745) (lf 12416622745)) (node (lf 6107521051) (lf 9002920912068589207564) (lf 6107521051) (lf 6107521051)) (lf 3490077)) (node (node (lf 12416393353) (lf 8043735265026314502172) (lf 12416393353) (lf 12416393353)) (node (lf 1564857) (lf 10805690382) (lf 1564857) (lf 1564857)) (node (lf 1810593) (lf 11140382746) (lf 1810593) (lf 1810593)) (lf 3359055)) (node (node (lf 1368103) (lf 7379481348182792060968) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 141303753916466) (lf 50033081294923) (lf 50033081294923)) (node (lf 1675407238955171892) (lf 7453376409769309945894) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3506559)) (node (node (lf 855780697969049742) (lf 8043618184630142189620) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 7305793433487435923464) (lf 14027448465) (lf 14027448465)) (node (lf 14093889002893308837950) (lf 127556905664586) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 9372026932528314974224))) (node (node (node (lf 17043571204107) (lf 9371846792941266337816) (lf 17043571204107) (lf 17043571204107)) (node (lf 4094124085) (lf 141302814277665) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 7453223274187839537166) (lf 6241820749) (lf 6241820749)) (lf 3375405)) (node (node (lf 51129237069837) (lf 7822176178857304195102) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734412161093) (lf 1056794) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 108858899480602) (lf 66528037642313) (lf 66528037642313)) (lf 3440993)) (node (node (lf 57727112241161) (lf 7379535391378320605224) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162635) (lf 13288874054) (lf 59928820162635) (lf 59928820162635)) (node (lf 140204444672215) (lf 134151559610406) (lf 140204444672215) (lf 140204444672215)) (lf 819749693805658147)) (node (node (lf 16174686381) (lf 9371909859828724056118) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262711230532) (lf 1098953083654602760) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3195139) (lf 7526983234382605828120)))) (node (node (node (node (lf 2483134469) (lf 8855193843688383250456) (lf 2483134469) (lf 2483134469)) (node (lf 3825655859) (lf 9298077857433082495048) (lf 3825655859) (lf 3825655859)) (node (lf 1108007568621101254) (lf 7231862344203410636812) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3260687)) (node (node (lf 82209907429036952849055752) (lf 7822131141761518780444) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341815) (lf 1125988426656464904) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 108861181181966) (lf 6376054863) (lf 6376054863)) (lf 3375425)) (node (node (lf 122056529404046) (lf 7527109338470707314718) (lf 122056529404046) (lf 122056529404046)) (node (lf 13826064583) (lf 1157559255659610148) (lf 13826064583) (lf 13826064583)) (node (lf 62129722712141) (lf 1044925280483164196) (lf 62129722712141) (lf 62129722712141)) (lf 3506545)) (node (node (lf 12550791341) (lf 8043744278822639026216) (lf 12550791341) (lf 12550791341)) (node (lf 990906280989720716) (lf 141304022384748) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69827377979499) (lf 108864805060676) (lf 69827377979499) (lf 69827377979499)) (lf 1144046255204073507))) (node (node (node (lf 110512261177481) (lf 8043564126041450856472) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655833) (lf 9150666036628746534988) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 1098955282677383180) (lf 14564368585) (lf 14564368585)) (lf 3473689)) (node (node (lf 14295670941) (lf 8043600157037493141532) (lf 14295670941) (lf 14295670941)) (node (lf 17114325175) (lf 1098966829160628236) (lf 17114325175) (lf 17114325175)) (node (lf 729169) (lf 882795691481792538) (lf 729169) (lf 729169)) (lf 3293511)) (node (node (lf 1351717) (lf 8043735266125826129950) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1157560355305472038) (lf 110514274869385) (lf 110514274869385)) (node (lf 111225898279994892218925104) (lf 137449960325156) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3187075)) (node (node (lf 103915460010125) (lf 9371864818334892130348) (lf 103915460010125) (lf 103915460010125)) (node (lf 999913480378728590) (lf 738665109035188232) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 114852675792889672658288700) (lf 909835983628353606) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8043492064049366286352))) (node (node (node (lf 42333143965709) (lf 9150404799263056248856) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622809) (lf 9372026971011221946454) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139083) (lf 1098955282677858316) (lf 138003542139083) (lf 138003542139083)) (lf 3227941)) (node (node (lf 32437673631771) (lf 9371927859933582409756) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548473) (lf 90170758299674) (lf 1548473) (lf 1548473)) (node (lf 2105553) (lf 111055640870938) (lf 2105553) (lf 2105553)) (lf 3227987)) (node (node (lf 1324083581899038754) (lf 7379508369780556333096) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829979639883) (lf 107762944933956) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905641074869) (lf 8560199068592405823526) (lf 136905641074869) (lf 136905641074869)) (lf 810727101253836816)) (node (node (lf 3288703017) (lf 9371864822732938641460) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 9002893888271801679880) (lf 14027399313) (lf 14027399313)) (node (lf 1153061708849987774) (lf 1107996566927278154) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 6420169582758764707864))) (node (node (node (lf 43433863667727) (lf 8043708241229526974488) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074909) (lf 1157502079175065608) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 9224110705267177717774) (lf 6241755165) (lf 6241755165)) (lf 3506477)) (node (node (lf 10478164998020239958042) (lf 6641602572536254922782) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1459212463857270853) (lf 141303753916442) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621361844068098120) (lf 13556596762) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3539297)) (node (node (lf 89464347826477860678565896) (lf 9371783751342576058408) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535388872717) (lf 141300801044554) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654621749430) (lf 1098986069003108402) (lf 139654621749430) (lf 139654621749430)) (lf 1080958476085461027)) (node (node (lf 1378133375302656034) (lf 8043681238323460374586) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16443416773) (lf 6051171644292049518604) (lf 16443416773) (lf 16443416773)) (lf 3260675) (lf 8043492068447412797464)))) (node (node (node (node (lf 13745036271621) (lf 6420241640352802766872) (lf 13745036271621) (lf 13745036271621)) (node (lf 65424633258023) (lf 9150566955237920948296) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 9224110704167666089996) (lf 8120901719) (lf 8120901719)) (lf 3440913)) (node (node (lf 7674638256168252850316) (lf 9150296715071022415900) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309039) (lf 738667313360044044) (lf 4228309039) (lf 4228309039)) (node (lf 14967070935) (lf 111060204470286) (lf 14967070935) (lf 14967070935)) (lf 3506497)) (node (node (lf 1318945) (lf 8855274911780210950174) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 882796797234806822) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564993069) (lf 107763145932836) (lf 59930564993069) (lf 59930564993069)) (lf 3309941)) (node (node (lf 1523886) (lf 9371927866530652176424) (lf 1523886) (lf 1523886)) (node (lf 52232104534031) (lf 16778535034) (lf 52232104534031) (lf 52232104534031)) (node (lf 69827243499579) (lf 111063828348996) (lf 69827243499579) (lf 69827243499579)) (lf 6715299469142098378768))) (node (node (node (lf 109962438246537) (lf 6715425574329711493144) (lf 109962438246537) (lf 109962438246537)) (node (lf 3825541145) (lf 9372062994310682837068) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 9002893890470824935436) (lf 16711884953) (lf 16711884953)) (lf 3244315)) (node (node (lf 5838921753) (lf 8855274910680699322396) (lf 5838921753) (lf 5838921753)) (node (lf 9371806279240076607646) (lf 747686058359308302) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827037) (lf 90167201529882) (lf 1827037) (lf 1827037)) (lf 3162443)) (node (node (lf 10773096719422698307588) (lf 9150566932148176764958) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119310502109321) (lf 111061479538738) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153054011328954544) (lf 1098969576328544294) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3416479)) (node (node (lf 34637770711055) (lf 9150666019036560490540) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465169) (lf 7231871349203642138632) (lf 5436465169) (lf 5436465169)) (node (lf 139105067049149) (lf 1044943972449714246) (lf 139105067049149) (lf 139105067049149)) (lf 7379517363785671557136))) (node (node (node (lf 112711552868493) (lf 7600896311467144855576) (lf 112711552868493) (lf 112711552868493)) (node (lf 67623924949019) (lf 9372026973210245202010) (lf 67623924949019) (lf 67623924949019)) (node (lf 137453853442267) (lf 882783596853805070) (lf 137453853442267) (lf 137453853442267)) (lf 3162407)) (node (node (lf 50031738724379) (lf 6346436652957855711262) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515697) (lf 107760797122586) (lf 1515697) (lf 1515697)) (node (lf 2007273) (lf 134148203626522) (lf 2007273) (lf 2007273)) (lf 3391829)) (node (node (lf 100067236446375) (lf 9150395800859894513704) (lf 100067236446375) (lf 100067236446375)) (node (lf 12175328513094859710474) (lf 1157559257807093828) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1135043461982617780) (lf 1044926380263669798) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 774704900767768604)) (node (node (lf 7583703081) (lf 7896107283534492270646) (lf 7583703081) (lf 7583703081)) (node (lf 22683533396) (lf 108860778528776) (lf 22683533396) (lf 22683533396)) (node (lf 1056889) (lf 15570141288) (lf 1056889) (lf 1056889)) (lf 8043483061248158040088))) (node (node (node (lf 9961593105864873598986) (lf 7896161310237346398232) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389107741) (lf 747686057956655112) (lf 8389107741) (lf 8389107741)) (node (lf 16980353243) (lf 91268994875406) (lf 16980353243) (lf 16980353243)) (lf 3195187)) (node (node (lf 14832345229) (lf 9371720695450234617886) (lf 14832345229) (lf 14832345229)) (node (lf 117111747322053) (lf 90168610930724) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175145129) (lf 1099005860212703258) (lf 16175145129) (lf 16175145129)) (lf 3260771)) (node (node (lf 128104447402149) (lf 7896107275837910876200) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114897932) (lf 1098989370558283850) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654554370230) (lf 111057922768946) (lf 139654554370230) (lf 139654554370230)) (lf 1135006070465789987)) (node (node (lf 33538661834789) (lf 8043735281518988918842) (lf 33538661834789) (lf 33538661834789)) (node (lf 778327) (lf 639588120148426764) (lf 778327) (lf 778327)) (lf 3326211) (lf 9371657641756916432920)))) (node (node (node (node (lf 40133852209157) (lf 6641611576436974796824) (lf 40133852209157) (lf 40133852209157)) (node (lf 7986405415) (lf 9298276015816687157320) (lf 7986405415) (lf 7986405415)) (node (lf 5973385241) (lf 8560036924712169029644) (lf 5973385241) (lf 5973385241)) (lf 3211543)) (node (node (lf 1482905) (lf 7379454319987958022172) (lf 1482905) (lf 1482905)) (node (lf 8523341871) (lf 882794047046451212) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 9530343438) (lf 17114587351) (lf 17114587351)) (lf 3195205)) (node (node (lf 270353) (lf 7527172388865490616350) (lf 270353) (lf 270353)) (node (lf 57730333745223) (lf 1044926383820439590) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792233005) (lf 909817291930681380) (lf 68726792233005) (lf 68726792233005)) (lf 3342711)) (node (node (lf 11068316686594672459788) (lf 9372080988917983051816) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300615) (lf 76974940848136) (lf 114912858300615) (lf 114912858300615)) (node (lf 139654890217690) (lf 9003056050843736145988) (lf 139654890217690) (lf 139654890217690)) (lf 9297843639466133225488))) (node (node (node (lf 1812045835) (lf 8043591147639215128600) (lf 1812045835) (lf 1812045835)) (node (lf 12416639145) (lf 9371909873022863589454) (lf 12416639145) (lf 12416639145)) (node (lf 6376087627) (lf 108861046964236) (lf 6376087627) (lf 6376087627)) (lf 3375389)) (node (node (lf 152837888065560) (lf 8043681221830785957916) (lf 152837888065560) (lf 152837888065560)) (node (lf 1056825) (lf 1157532865903755278) (lf 1056825) (lf 1056825)) (node (lf 1826977) (lf 882796790993436698) (lf 1826977) (lf 1826977)) (lf 3293515)) (node (node (lf 11611218085) (lf 9372080983420424912926) (lf 11611218085) (lf 11611218085)) (node (lf 7969930299079227113608) (lf 17247862834) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528305913909) (lf 882796793678037030) (lf 66528305913909) (lf 66528305913909)) (lf 3539325)) (node (node (lf 11879702671) (lf 9371864819434403758126) (lf 11879702671) (lf 11879702671)) (node (lf 7583965201) (lf 1044909887320375304) (lf 7583965201) (lf 7583965201)) (node (lf 1153060609204125884) (lf 134153707094086) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 8043681215233716191248))) (node (node (node (lf 112161729937549) (lf 7822320290746845429784) (lf 112161729937549) (lf 112161729937549)) (node (lf 16845873339) (lf 9298276037806919712880) (lf 16845873339) (lf 16845873339)) (node (lf 1810525) (lf 1098956382188814350) (lf 1810525) (lf 1810525)) (lf 3309863)) (node (node (lf 10404224882845128286218) (lf 6862945487022662680606) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105521) (lf 141302814277658) (lf 2105521) (lf 2105521)) (node (lf 2007205) (lf 13153894426) (lf 2007205) (lf 2007205)) (lf 3359067)) (node (node (lf 12215238823) (lf 7896026211044618059816) (lf 12215238823) (lf 12215238823)) (node (lf 13826097355) (lf 1044943976006484038) (lf 13826097355) (lf 13826097355)) (node (lf 66528440148023) (lf 11140956198) (lf 66528440148023) (lf 66528440148023)) (lf 810734797835231262)) (node (node (lf 11879702673) (lf 9371900852629469298742) (lf 11879702673) (lf 11879702673)) (node (lf 7852466261) (lf 1044909887589253128) (lf 7852466261) (lf 7852466261)) (node (lf 2105593) (lf 16375513196) (lf 2105593) (lf 2105593)) (lf 6641539518842936737816))) (node (node (node (lf 113261375783055) (lf 9298140881439586730008) (lf 113261375783055) (lf 113261375783055)) (node (lf 16980091067) (lf 1044923633363648520) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 9529868302) (lf 16980353229) (lf 16980353229)) (lf 3391797)) (node (node (lf 4228112411) (lf 7379508364282998194206) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 909817295487451172) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 16509747226) (lf 136905372803241) (lf 136905372803241)) (lf 3211625)) (node (node (lf 128104447402121) (lf 9371846801737359360040) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 15570575464) (lf 112713566560397) (lf 112713566560397)) (node (lf 113643749955258445950812216) (lf 15570108466) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1117004865827602467)) (node (node (lf 11363716799950966136882) (lf 9298140900131284402234) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7986733143) (lf 747674506507796492) (lf 7986733143) (lf 7986733143)) (lf 3482023) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 872488965) (lf 7822176175558769311768) (lf 872488965) (lf 872488965)) (node (lf 16443154597) (lf 9372062984415078187066) (lf 16443154597) (lf 16443154597)) (node (lf 122060287959238) (lf 1098955282677186572) (lf 122060287959238) (lf 122060287959238)) (lf 3244301)) (node (node (lf 44531361898505) (lf 6641539521041959993372) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091053) (lf 17248092168) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 9002893891570336563214) (lf 6376087631) (lf 6376087631)) (lf 3359035)) (node (node (lf 6375858207) (lf 8043600158137004769310) (lf 6375858207) (lf 6375858207)) (node (lf 179226167279687) (lf 11007172644) (lf 179226167279687) (lf 179226167279687)) (node (lf 7315742795) (lf 9002758795676143108132) (lf 7315742795) (lf 7315742795)) (lf 3441009)) (node (node (lf 8560118009301034123428) (lf 9150512894450206359592) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 936861435992506508) (lf 141303619682412) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9445854497302006923448) (lf 16778215474) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1080981565829988387))) (node (node (node (lf 9740205152083120300036) (lf 7600842268271616311320) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 135252682408119) (lf 8855419052257054507084) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564384969) (lf 1044912086343630860) (lf 14564384969) (lf 14564384969)) (lf 3375385)) (node (node (lf 12147990681) (lf 9371720694350722990108) (lf 12147990681) (lf 12147990681)) (node (lf 17114325179) (lf 141296640294924) (lf 17114325179) (lf 17114325179)) (node (lf 761945) (lf 137448483930126) (lf 761945) (lf 761945)) (lf 3211591)) (node (node (lf 303139) (lf 9298059819944828796958) (lf 303139) (lf 303139)) (node (lf 114912455614661) (lf 17248337958) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722695729) (lf 1098968476817391652) (lf 62129722695729) (lf 62129722695729)) (lf 3473785)) (node (node (lf 12684992677) (lf 7527172396562072010796) (lf 12684992677) (lf 12684992677)) (node (lf 122609439694991) (lf 882780298318921736) (lf 122609439694991) (lf 122609439694991)) (node (lf 2072701) (lf 137452107808836) (lf 2072701) (lf 2072701)) (lf 6862900443329807499280))) (node (node (node (lf 1155085) (lf 7822239225953552613400) (lf 1155085) (lf 1155085)) (node (lf 16711622837) (lf 9298276022413756923988) (lf 16711622837) (lf 16711622837)) (node (lf 8255135771) (lf 127552744914956) (lf 8255135771) (lf 8255135771)) (lf 3490079)) (node (node (lf 14563877001) (lf 8855419025868775440412) (lf 14563877001) (lf 14563877001)) (node (lf 1564849) (lf 17248141326) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 1098969576328445978) (lf 1777873) (lf 1777873)) (lf 3440975)) (node (node (lf 30239724216359) (lf 7600842277067709333544) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979623499) (lf 891820489163980868) (lf 58829979623499) (lf 58829979623499)) (node (lf 139104933028053) (lf 8560181054193896308774) (lf 139104933028053) (lf 139104933028053)) (lf 3539327)) (node (node (lf 3288719405) (lf 8043681235024925491252) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 7453367386077380771848) (lf 14027432137) (lf 14027432137)) (node (lf 1153061709118619838) (lf 9003056054142271029322) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 9372080975723843518480))) (node (node (node (lf 25840603766799) (lf 9371864807339775852568) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124061) (lf 17247862817) (lf 4094124061) (lf 4094124061)) (node (lf 8389369941) (lf 738668411462385678) (lf 8389369941) (lf 8389369941)) (lf 3391789)) (node (node (lf 51131384569883) (lf 7895963155152276619294) (lf 51131384569883) (lf 51131384569883)) (node (lf 42336097181701) (lf 2105370) (lf 42336097181701) (lf 42336097181701)) (node (lf 66528037642281) (lf 13288128538) (lf 66528037642281) (lf 66528037642281)) (lf 3473761)) (node (node (lf 57727112224777) (lf 7600896320263237877800) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 17248600134) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204444672183) (lf 909834881834975282) (lf 140204444672183) (lf 140204444672183)) (lf 918828887084204067)) (node (node (lf 16174686377) (lf 9372026953419035902006) (lf 16174686377) (lf 16174686377)) (node (lf 14564368581) (lf 1107960283043561480) (lf 14564368581) (lf 14564368581)) (lf 3219847) (lf 7600770210677578252312)))) (node (node (node (node (lf 4630618117) (lf 9150341748868272947224) (lf 4630618117) (lf 4630618117)) (node (lf 3825655847) (lf 9371864833728054919240) (lf 3825655847) (lf 3825655847)) (node (lf 135254830145734) (lf 8560027917512914272268) (lf 135254830145734) (lf 135254830145734)) (lf 3293455)) (node (node (lf 79724190736521) (lf 7895918118056491204636) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341807) (lf 725157614727577612) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 9002902898769591320590) (lf 8523604055) (lf 8523604055)) (lf 3408193)) (node (node (lf 122058542678175) (lf 7822257243650597011486) (lf 122058542678175) (lf 122058542678175)) (node (lf 14362935495) (lf 91270270042150) (lf 14362935495) (lf 14362935495)) (node (lf 62129722712109) (lf 90167201644580) (lf 62129722712109) (lf 62129722712109)) (lf 3539313)) (node (node (lf 12483674284) (lf 8855401018067335692328) (lf 12483674284) (lf 12483674284)) (node (lf 1695823) (lf 16375881844) (lf 1695823) (lf 1695823)) (node (lf 69827377979483) (lf 9002902928456405270596) (lf 69827377979483) (lf 69827377979483)) (lf 1144052852273938467))) (node (node (node (lf 110512261243017) (lf 9150368770466037219352) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639543) (lf 9298239989218691383372) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 7305793435686459179020) (lf 14564368537) (lf 14564368537)) (lf 3490073)) (node (node (lf 116560313417880) (lf 9371765730346996776988) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819226783) (lf 1157559254048997388) (lf 12819226783) (lf 12819226783)) (node (lf 1056857) (lf 891802890870751258) (lf 1056857) (lf 1056857)) (lf 3342663)) (node (node (lf 24741763391493) (lf 8855392005370522796062) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107668906183) (lf 1157562554328760358) (lf 128107668906183) (lf 128107668906183)) (node (lf 140753663492272) (lf 882796790993535014) (lf 140753663492272) (lf 140753663492272)) (lf 3219847)) (node (node (lf 846773498580074636) (lf 9150566939844758159404) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999913480378695822) (lf 8560027915313891016712) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 114852675792889672121417788) (lf 111063962566726) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 6715371526736136437776))) (node (node (node (lf 81000834017446539126980612) (lf 9297978751853001097240) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1531963) (lf 9298276023513268551766) (lf 1531963) (lf 1531963)) (node (lf 138003676356811) (lf 134149814779916) (lf 138003676356811) (lf 138003676356811)) (lf 3260709)) (node (node (lf 50029859676187) (lf 9372026939125384740892) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548465) (lf 10804936730) (lf 1548465) (lf 1548465)) (node (lf 1712289) (lf 127550328553498) (lf 1712289) (lf 1712289)) (lf 3277139)) (node (node (lf 1324087979945549858) (lf 7600869298665473605672) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 50033081278475) (lf 141300398391364) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980549845) (lf 909818391442309158) (lf 16980549845) (lf 16980549845)) (lf 819734300642795536)) (node (node (lf 3288702993) (lf 9372026952319524274228) (lf 3288702993) (lf 3288702993)) (node (lf 6107619413) (lf 9076680864566774104072) (lf 6107619413) (lf 6107619413)) (node (lf 2105473) (lf 134153975529546) (lf 2105473) (lf 2105473)) (lf 6862891440528599253016))) (node (node (node (lf 9961448981879765196810) (lf 9150512885654113337368) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8389107765) (lf 725157614459142152) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 7231871352502177021966) (lf 8389369885) (lf 8389369885)) (lf 3359023)) (node (node (lf 85837127663781805736280076) (lf 6862963501421172195358) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459208065542299652) (lf 141304022384666) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1621361844068098088) (lf 1098989367538040858) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162467)) (node (node (lf 97318121824421) (lf 7527172394363048755240) (lf 97318121824421) (lf 97318121824421)) (node (lf 59929625468997) (lf 13557309514) (lf 59929625468997) (lf 59929625468997)) (node (lf 1144050661371592886) (lf 108858899480626) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 1135001672419213347)) (node (node (lf 1378133375436873762) (lf 8043699252721969889338) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1098999269854716100) (lf 639588116256112652) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3285391) (lf 8855148807692109463576)))) (node (node (node (node (lf 22541129293829) (lf 7379472332187444281368) (lf 22541129293829) (lf 22541129293829)) (node (lf 7986405427) (lf 9298140907827865796680) (lf 7986405427) (lf 7986405427)) (node (lf 5973401625) (lf 747674507313201164) (lf 5973401625) (lf 5973401625)) (lf 3457297)) (node (node (lf 7674638256168252850312) (lf 9297870667660967264284) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 1157515273583230988) (lf 4228309023) (lf 4228309023)) (node (lf 14967070927) (lf 9002920913168100835342) (lf 14967070927) (lf 14967070927)) (lf 3522881)) (node (node (lf 270367) (lf 9150422816960100646942) (lf 270367) (lf 270367)) (node (lf 57729259987013) (lf 882796795087323174) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 9002893903664964468772) (lf 68727060930637) (lf 68727060930637)) (lf 3342709)) (node (node (lf 1417261) (lf 9298239969427482083368) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 17249026170) (lf 52232104501263) (lf 52232104501263)) (node (lf 13946306041455445885018) (lf 9002920942854914785348) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 7526956208386795044880))) (node (node (node (lf 109962438312073) (lf 7379508360984463310872) (lf 109962438312073) (lf 109962438312073)) (node (lf 8120639529) (lf 9372081008709192351820) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 7453376395475658784780) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 5838921759) (lf 9150422815860589019164) (lf 5838921759) (lf 5838921759)) (node (lf 516153) (lf 88520215904270) (lf 516153) (lf 516153)) (node (lf 1827033) (lf 11006148634) (lf 1827033) (lf 1827033)) (lf 3195211)) (node (node (lf 10773132748219717271556) (lf 9298140884738121613342) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595131529) (lf 141300800766002) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007157) (lf 1125991174495420454) (lf 2007157) (lf 2007157)) (lf 3441021)) (node (node (lf 11142112670088899641358) (lf 9372026947921477763116) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965261) (lf 8560036922513145774088) (lf 7583965261) (lf 7583965261)) (node (lf 1153060609606975676) (lf 127556637229126) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 7527091316375616405520))) (node (node (node (lf 112711552966797) (lf 7896044216647034552344) (lf 112711552966797) (lf 112711552966797)) (node (lf 11585104751533025091634) (lf 9298276025712291807322) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1126021967399051466) (lf 891790796242763790) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3211559)) (node (node (lf 50029859659787) (lf 6420223629252828135454) (lf 50029859659787) (lf 50029859659787)) (node (lf 1515681) (lf 141300398063642) (lf 1515681) (lf 1515681)) (node (lf 1908933) (lf 891820483057057818) (lf 1908933) (lf 1908933)) (lf 3424597)) (node (node (lf 100067236446375) (lf 7379517376979811090472) (lf 100067236446375) (lf 100067236446375)) (node (lf 12175328519691929477130) (lf 1157560357318737988) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 2023543) (lf 127554489745446) (lf 2023543) (lf 2023543)) (lf 819740897712562204)) (node (node (lf 7583703057) (lf 9371846809433940754486) (lf 7583703057) (lf 7583703057)) (node (lf 22683533398) (lf 909801898767892488) (lf 22683533398) (lf 22683533398)) (node (lf 1056881) (lf 1099005860212736104) (lf 1056881) (lf 1056881)) (lf 6198817661073102192664))) (node (node (node (lf 113811198713999) (lf 9150548914451132366872) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107381) (lf 88519813251080) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 891790796242960398) (lf 14832853149) (lf 14832853149)) (lf 3277107)) (node (node (lf 990895282853224588) (lf 7379481342685233922078) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13758963909) (lf 141298250432548) (lf 13758963909) (lf 13758963909)) (node (lf 16712016041) (lf 884762) (lf 16712016041) (lf 16712016041)) (lf 3309923)) (node (node (lf 128104984289447) (lf 8043681228427855724584) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724082885) (lf 1157560357721391178) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039929) (lf 13556596786) (lf 2039929) (lf 2039929)) (lf 1080963973643681827)) (node (node (lf 64324987412517) (lf 8043744288718243676218) (lf 64324987412517) (lf 64324987412517)) (node (lf 7986667591) (lf 78074720927756) (lf 7986667591) (lf 7986667591)) (lf 3350935) (lf 6346436649659320827928)))) (node (node (node (node (lf 22541666230281) (lf 6715398552731947221016) (lf 22541666230281) (lf 22541666230281)) (node (lf 93696104730989123407855654) (lf 9372062992111659581512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901705) (lf 747674511205515276) (lf 8120901705) (lf 8120901705)) (lf 3227927)) (node (node (lf 1745049) (lf 7600815248872875294748) (lf 1745049) (lf 1745049)) (node (lf 8523341855) (lf 1157532865769537548) (lf 8523341855) (lf 8523341855)) (node (lf 17114587343) (lf 1098956382189486094) (lf 17114587343) (lf 17114587343)) (lf 3260741)) (node (node (lf 1319071) (lf 7822320294045380313118) (lf 1319071) (lf 1319071)) (node (lf 57729259986953) (lf 1157552658723962918) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408012) (lf 111061680865316) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3375481)) (node (node (lf 11068532865974057410596) (lf 8043591158634331406380) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 114912858300559) (lf 7231763262812585050120) (lf 114912858300559) (lf 114912858300559)) (node (lf 139654890217658) (lf 13154222148) (lf 139654890217658) (lf 139654890217658)) (lf 5829873768000938803216))) (node (node (node (lf 5033271307) (lf 6863008534118911098904) (lf 5033271307) (lf 5033271307)) (node (lf 12416639129) (lf 9372026966613175435342) (lf 12416639129) (lf 12416639129)) (node (lf 8255168603) (lf 8560199054298754662412) (lf 8255168603) (lf 8255168603)) (lf 3391773)) (node (node (lf 152837888065566) (lf 9371846795140289593372) (lf 152837888065566) (lf 152837888065566)) (node (lf 1056817) (lf 891801246435426318) (lf 1056817) (lf 1056817)) (node (lf 1810649) (lf 891803990382395418) (lf 1810649) (lf 1810649)) (lf 3342667)) (node (node (lf 12148088997) (lf 7379472340983537303592) (lf 12148088997) (lf 12148088997)) (node (lf 8560262142083443769480) (lf 1318962) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727329169461) (lf 107763280150566) (lf 68727329169461) (lf 68727329169461)) (lf 3359103)) (node (node (lf 12819226791) (lf 9372026949020989390894) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 74774038855688) (lf 14027448525) (lf 14027448525)) (node (lf 14093889002893577470014) (lf 135253218738246) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 9371864802941729341456))) (node (node (node (lf 112161730035853) (lf 7896107267041817853976) (lf 112161730035853) (lf 112161730035853)) (node (lf 16845889723) (lf 9372063014101892137072) (lf 16845889723) (lf 16845889723)) (node (lf 6241869909) (lf 6125057700878335901710) (lf 6241869909) (lf 6241869909)) (lf 3326247)) (node (node (lf 10404368998033204142090) (lf 7379454321087469649950) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105505) (lf 17247862810) (lf 2105505) (lf 2105505)) (node (lf 1613989) (lf 1098986069003108378) (lf 1613989) (lf 1613989)) (lf 3318163)) (node (node (lf 1384489) (lf 8043600163634562908200) (lf 1384489) (lf 1384489)) (node (lf 14631403723) (lf 1157552660871446598) (lf 14631403723) (lf 14631403723)) (node (lf 69826975031351) (lf 1098969576329019430) (lf 69826975031351) (lf 69826975031351)) (lf 1116979577059827742)) (node (node (lf 16174686383) (lf 8855401025763917086774) (lf 16174686383) (lf 16174686383)) (node (lf 6241820741) (lf 127552476479496) (lf 6241820741) (lf 6241820741)) (node (lf 2105585) (lf 16509747308) (lf 2105585) (lf 2105585)) (lf 6715326495137909162008))) (node (node (node (lf 113261375897743) (lf 9372026936926361485336) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685058221) (lf 1157552656710696968) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1098956382189010958) (lf 14832738461) (lf 14832738461)) (lf 3424565)) (node (node (lf 6375596059) (lf 7896017198347805163550) (lf 6375596059) (lf 6375596059)) (node (lf 47834058006599) (lf 1044925284308811812) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789159081) (lf 16778215450) (lf 132506789159081) (lf 132506789159081)) (lf 3309929)) (node (node (lf 101716168319113) (lf 9150503887250951602216) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793849485) (lf 17248878696) (lf 121509793849485) (lf 121509793849485)) (node (lf 113643749955258445145505848) (lf 1099005860212703282) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1135019264605519907)) (node (node (lf 11363716799950966136868) (lf 9371927876426256826426) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7986667591) (lf 76969169600524) (lf 7986667591) (lf 7986667591)) (lf 3514795) (lf 6862945483724127797272))))))
set_option maxRecDepth 524288 in
private def p23842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30220abca9902ae302254cc4df1832055e0c681568c8712ac07380e301f6006400a8017010a021c08e800b000e0024009886d15320b0c1638e670fae1f8c32187d91822305613880a50fd211a407886410bf61b5c09f818b0412140429b87f108360f92321c643027630547398c088c8703ec73386430fc539ce12f81bf0329190e3ee826d05960b1c16180e3015e0f2c09e8c0c87970fa417a83ed0fca11b407886430bfa1b041ba85bd0fe6145c3f783cb1ce313fc29a4e6f827606ba54cc0e301f6399c3eb87e315321f6413885c5059e304414187f308de03c432185fd0cd60672608c7d9153e30340c580af05ea13fc6084a9f89be136426e80af085a0d0426083ee8b8b09c43f1819d0cd617f432180f108d211b423787e90fca1fcc17a85db181a2a742e28c189533399c3f180e3152e1f741368a9f15320a1c3f985d308de03c432285ff0e7616b429b853f0a761fa43f8842d155b14042c44a99952e2a7c3ee81e105c213142658a9915262a740ba80af07da16f455685890fe614ec3f84a9f8fba176c2ee8a9f0fe61fc4057853b07da2aba608c7e50fde146c6084a9783c209fc09d8659952e2a4c17044ab81c603ec00c8015002e021408e808100c6001c004801300b2016c32c8229058a0b3416c8e431cde1f5c121823d0fba1f7c1368e5912f606343ed8295092212ac3f981ff0a6e1c0272cc26d1cb139be1148245049208fc1268e5f11ba23ac46d88d9031a09b446b8295013e12ac472853d03fd196604080e300b20474031886d0cb20b1c73387d7035206140df815d1cdb0a840ca4e6b89f20d02733c4a31cce0274219826d11f919660d281ab035219640c58e6909f21f8a734c123094613241704e678946027404f8433086a23f448f8925046611a429e8e6581e207fc3208e638e4a19fa436c063023e042c70280d510d9398609d827f0411397e1338229048a092411f88d911b639660f4828d095607e272bc4df070521b61648063021a0abc25b84990942128c416806b10d9390e08f810a9c0b0b24031810d054a0abc25b84a109462bd642a806b104125ee46e82490fc123de32282c10bfe1a52380c47d0b791b16408859712f5196632c810b05c21f5c26484a28cb3047c09187d68c4323dc2cb87da8bdf390c30e45c582de0b822cbc12308660322251c1230191083e35c86cc81cf039c00b801501f6083c0038c2a841f000c107449184ea06d2246c71b0c150e662e884910b89095e2e885c4836b174c23782c101e21a3c0a4c7350c7d039e07d8015002e02140018e5f01ce06d40358149041f084c107414981c6005400b811d0102052413a80090016020424682570a0e000402d836306aa395c35a425780b2016c0d48d0906fa342a0a4c00901c6123457a80030292083e05c86210bde196c0a74149800e0874107868d0d1e180c2fc86870e7e18fc07884a308c611a423785c50002052412b821981c2396431a41498a0a0f542cb86cd0e361cc2073c0fb1cbe038c00a801701020024000814904262bd410c826704ea039c70280e10732123602c81a91a1d0e6600b80150292084c001814d0012020457a8015010e047400086550cb2196c2f185eb0bde1c04305862100ea02ec2468e61069a0fe41cc86c50c061b841f984b29cc3398402d4e05802e000c70286329cc30d8c2914af595ea195e0d480588433005c00a80fb029208641098e5f01c6021408e80070006083c346868f0c0617e4343863f01e2118c236846f0cae053272cc5eb0d9a0f5232bc0810016000432a86570bc6179c38086330d6e038412b8e611cb235d428483569cc314142914e5f81c6020472ec19700b1083e10782190581396e36885450be61c5272cc05b06fa35a272bc5e30e02148a715ce2b02991bc637884d2895719f433f85f90bf61a3c32082c1095603c20a4c003029202e432d8e558e0a18824dec5df0bb617644e089bf0a2e26f2729c6df0d5917a62f480049ca3385c32a4e4f9c1a18d2525c5df0bba292a32fc0050be317cc2f845f78bee197a726c6a70611392e07d80e100ea18cc304c72f0c11387e0948e1f02a1292e27484eb149539261848e4787ae39163538e438e5e1b2a35cc71b0d7138962ed85d91c4a1672720c2f31c7f1a6c2f185e18bc2001271ec10f1211194e2fb86529c7737fc3644e259c4a2d026fdc0051bf604e271cc3f107ad38de5c98e3587ee2d9a719c4e516fd389e71383d49c631b7c36846f58dea134a717c4d307aa1bd637a8e2d8e0a1b3a715c4d30cae1cbc3784e25886e176c2ec859f049e3892714c3d703de389e36886df0cf138960a281290bba176416c82cb044615b410981ef0cf217cc36883d707f62e4a711c72f0ce938862838b849c23134c70881ee9c3f195c2f3867503dd38766f686749c371bd42694e198ce6385e39686489c2b384c70884d29c2707dc0f64def9bde1ae2708c6f50cef1c1433b4e0f86ae001435c8e0d8e3617a2705c08f00f9382600881349c07380c1ac46bd8dbe1af2703ce0306ad38162f386570299380e6f986b89c031ad46ffc72d0d3537f60028dfb8c921cb42f04df98de237de39786a69beb2b9c2228b729be717ac379c6f309a537c6203856a9bdf1c6c3794ded8e5e195a6f5c31716a537a609481509bcf04ac0f54de585ba0b640a981869bc71334264830b0675) (ReplayFast.packedGroup 6 0x6843eb824b0fe2000400482430fba08f43ef85d50576037431985e70c3a02ec20a87c905b20b34114821b02ae14dc29e853b0fd21fcc23d85bc85770a341fe421b823a021c0428017002a03ec073810b00c60b1472181a10fae092c3f882430fba1f2416682290016000413582650fb2037414e86330fca179c30e80bb082a028c3f4853d08ca0ae20d0c2cd0452002c0048001048a092411f824d1106236c46c88eb0152239429e841b02ae09ac13288d501ba0a7431988e10bce119430e82b90175055e2ea81ff0cfa17e434787210582086c2be410b81f600540098009000e002c08e8087010a005c00c80e702ae042c3e480a103410ad624f83ae853b048423f805701ed06860098009000e002c08e8087010a005c00a801901f6039c0ab810b0fc606843ee86430c4201ac3f383c105960b1c16187c902421f5c04082b50fb209ac73887ef053a120c07b847b08fe1fa41ba87e4856b068416180fb002a004c0048007001604740438085002e0064073815702161f24090866d0fd20ad407b845d08ee11fc24087ed0fca1fcc15d85d30a7e1ba42c985ad0e7217f4360844506e50ad607d80150216004c0048007001604740438085002e006407381570cda1fa43f181a10c86188403587e707820b2c3e48121000203d402b87e508ca0aec374824f0e7e0ad410580b90c3a179c31980df079e1fac213849b09a1249e37186d58e6a1b5239fc3c105960a2c156849f0fbe13441fe84310baa1fc2374c28b00021f8406e82a1054e18cc3ef87f50bce08ac2e8861d058202ec34a8413091e1b0e2ff86e90965190e15186430fc10aee23281a10516042c0098009000e002c08e8087010a005c00a801901f6039c0ab8001057609943f080dd05420a9c31987df0fea179c30e80bb0826123c2af84b30dc2180c39f82568cdb03ec00a80130012001c005811d010e021400b801901ce055c08580a30f91190e14582a905621f7c3fa81e78ba20ff20d0c0fb002a004c0048007001604740438085002e0064073815702161f240f387e30fae02b43f486430fb20684336437588ca146c1ba466d8026005400c80170fae1f24140812105c2076c3f18643032106862ed85dd0bbe1fcc3f887ef08ce09cc29c841b0a320f940d086d70e4a19a2321c1e10276190a0f3c0fb002a004c0048007001604740438085002e0064073815702161f743f187d70f92079c131828505121f643f986650fca0f1c33582f71cd519ae2088427086210b43f587f10fd208cc29e846705711996235851d06eb06841ba866d0dd61b0a0f3c11d010a005407d80e700260024003800b010e005c00c815702161f7449387c902421f8c3eb808105c207840f381db0fb21fbc310826b0bae01ac3f3829d090603dc22e847b08fe12043f487e50fe614fc28e81a10b6219ac38587388907048407a8a94853b175c1358007001200042418497093e126c3f687f50fd60a7460680b90c3a179c31980dd0b2a06742e18a970cc93036115855f153f0b0412b8a998d1a2a5e3a0873e952b0f043ee84d10822109c218842d0fd61fc43f482330a7a0ae402e845f0fda0d6c2294927801200042e785d90bb617743fa87f30fe209bc29d823303fe19f42fc868f05820a4c14c80dd01722496319891d8e5e187247ec5cf0bb2176c2ee87f50fe61fc414e84ab84de08cc0c7c53b0955042e0098009000e002c08e8087010a005c00a801901f6039c0ab8063023e042c08682a505560abc1598e05051612843e9886d0ba20ff43e6818f0ff201ac40248f1904601ac42d418f858e004c0c7815d0309063e09d818e87fb099411581e905820ff40fc488b8e6a19f2436c83300d621ca3e9c81f00d621123e6c81d00d620e22dcc7cd00d61f4a0abc0630246128c20884b7097e13242178433086a10ac08688df1242247c492888b0baa029c47e853d0466055c15c846508ce2474493828905c203dc145805711e209ac255c1ff05820ff633e87350d1d0ae62ea83e50daa17e4371872109660ff42be415783c223c413581ff0cfe17ec334819c81cf03ec00a8017010a047403180070012055c2c580e704520b141668e4305721f5c121823d0fba1f7c72c826112f50f2e0c687d885730b3416282491cbe098446e4175831a2352073c15701ce03ec00c8015002e0214043811d000e0024009886d1cce1f5c25587e30b16002c0038009002616e416182c702ea2a5c54a8c0d03160f2c27185010fd21fc415c853704112a5e0ba82c7058604ec60a87d882eb0b2c16382c30b16038c0578c11085a0f2c6068175088e0d043f684b9098211522dcc00b000e002454c85b904ee08143f08255181516e654b85b895331f8c07180070012004c00080af07b22a7c6058255088e086231ac0e10d9a171638d86348b7317143ec44ab8026005443680fb00320024003811d1cce12aa15cc41b08d20f9436a86d70bf217ec39086410b020ae407843cb85960b1c16183e907da0f2c2dc82750fe512ae009801510da00643f180170fae020425580e30c86078402c464389f2062a255c0e30cad055e07380e301f6006400a8017010a021c08e80630016001c00484ab0c860b1416682d505b2390c0ab87d70fc6090c3ee826d182205c454c8c0c98231f7413680e318322a661e580ae82af0914124823f1cbe23740ab814302b6)) (q (ReplayFast.packedGroup 6 0x2a420884b7098e10d421588df129a25cc4bc897500d214f411983cf12e20ae44bb84650f9a25ba0c7c0e9021a006400a8085023a002404d818f0fc6019c08188230142076c09088370cda120c17085cf0bb6177443184ab10c1120e13d82850325063e07480a1031d10be42380b710e90eae05b8847079e212a12cc4b3124e0f9210dc4b30b822a5c37041ad82421ba20c7c0130012002c0438085002a006408680e90136039c08e80630436040c0828069035a063c20884c9084e10c4216864304b218840ed81210756212443b88750456175429e82bb02ae215c1318826875702dc4268847046614f41e782b9109611943e9884284b321ac31083aa831f076c335818f078210bc2f586210242096442488770baa0aec42b827b05460b842ec856f10f2156c5764259816e213424182590bb221442b7855915d9096609082e105620a8c428883f0ab2096442586e988ee2042241c2330baa098c14482c1109e1a3c29d85f903cf19f40ff418f83b6048431088450456079c241886f0baa0aec42a827b05c2176c0c7887083cf0ac4151887303ce2152335c8390bd6190e41d80b7106a188615486208bd7126c1858406885f076c24141ad80ce048408e80630e7e20741e081ad082212dc25f84c9084e10c4216882b105e20a4119853d079e0ae44168465104a0ff61ad8373070506b61e08067020a040c08e8063035a20bc2ea8233073220ac05b82c7085e0ff42ed8831031f09bc0c743fd82420ff4268442f88ee11ec41683cf10510ff611985d5092e127c41688330ab20964410842f03c20ff440a42598466175412c43998782126c18583ae835b0f042ee81ac8437004c004800b010e021400a8019021a03a404d811d00c61f7410d81b103b6190c31087df07321fc42188482873303a4090810d002a021408e80090002175411982bb07321f8403a827b0c160b842f585db0c3e1fcc05d826f0a7610540ab462183b6054c0e243998466175409082bb0fc209ec17085d90bb61fd43f982990ab609bc1178398890717742808aad051713740c5421b823a020439f86210fba23f4090821b0fe208cc1458411096e12fc213842d0cd61fac3f487f30a7a0a2407b82b9090614ce232829d0fc90a2e162828a84b309942ca8258885f048413d82a105c10ff61358a9e858b0f0418584f9067d0a2e3ee812111fa086c3f8823307821fac20a80a30fd214f415c83cf08ba20443f6421b878210c40d6c501155a136c1a041818fd60f3c3f640e9821a039c00c8015002e021408e8007035a08a407481811002237c44e8245049a040c4a682c512f1060611482430492092c41b87e30fa20ff443040e9835a08a408680e7002a005c042811d0016001c0048013030203a43eb87cb00ce040c03487f9100a0a2c10d826704e21ffc0c687f685170f0416c82d50baa175c407880d09f614ca074c229023a02042198245047e0934074810300d210bc145805b07820bdc65684d9068110be4a78987058a227a074c88311b223ac46d826d0baa03a431f86410bf217ec347867f058208440fc43fd82060b1613685d504350ace03580690fb506060d68249047a090c16a82c5021a039c00a808100c6002c0038009002602bc0c0805b17f62ffc37481710389060621683c705ea32b40c08340835b04340738019002a005c043811d000e004c15981ad1002237c44e84a3020a1044217843512e625e423485d507f906b6159810d01ce005400b808100c6002c00380090026165c3eb806700d21fe40d68804904f0a8c17041ad8b2e1f5c1458597035a0f0415487fd016e2024213881f86160aae19f84d7067906b61e085970556016402d81d9035a09fc1be87e707590aae05782ab00b6076417a81ac9023125c268473f8e7e1a1a3f3c4bb097a0b823e9c49707821f361ad83ac8a6b177c29a473f80d601a4310466d85620a8c154866c8dd30b1c109815d17f91a1e3f38067104d187634782c0835b2b5c6568c0115a606b22dcc3f906050eae05b884486e70f041d584d0858f1f7c033881e835b06b417042b38026039c00580070012020415581e1027a062c26b8cac85570164145cbfb09be3002086c0630c3a043212cc5c1045f2a64160410d823e018c086822f0dd20acc15782ab054a0dcc00a8085023a00243e9886d15ea174415d80a10f9908be37482b3055e0aac15282cb05160dcc08f80e70032005400b8085023a001c16388010f96204c3ff87fd0ff21744133806b01d2201431e863f09420f0430185f90d0e1a3c160822f041a203c12c84310b2a1644268880b08ea2042163c6e906e6047c0738019002a0214031800700261cfc163810d89420432163c2b3055e0aac15282cb058e0a2c08e87d311e221b457a85b90ba2099c074863f0bf21a3c160822f10a614040c58431040e2ab2429c86f00d620ba39fc6e9055e0aac1528373002a0214031800700121cfc25087ee8cdb19b443247ef823e04321d5c32907551cfe08e87d315ea16e43e6822b1cb11ba60318e428d831804376466d8ba218ca333c153044518ce42088370576214a1b9c06300260dcc30ec2c51c85179e711861c88ff17ec39143fd81d60dd6259863f0e6a1b8a1b9c11f094612dc086421b91ee03a20d0c2c1033a1a3c085c7350ccd039e08e8087010a005c00a80fb01ce042c03182c51c86) (q (ReplayFast.packedGroup 6 0x4061cc8013099a1324261810107ff0bd41a084d507dd04062ec85df13ce04044b183990026176c4f584c905b20ffc28c89a1058e1ee400f842e87ff176c2ec89eb0bba27a44ee85390bbe279c080896309ce2dec26a8b8682030e6400984cd0992040427182f70681040608084f916f50ff600582ee82030e6400985d90bba27a42ef89e70bb627ac26684c90986146421889a1058e1ee417b838d0682011c02b84e3115e03bc4ee8101010a0f2e29d80a5138504062ec85dd13d2108c04f8850810b176c2ec89eb04ea11bc2ef89e7077a075c08e85dd13d2173c16f808481df176c2ec89eb04ea11bc2ef89e7077a075c08e85dd13d2173c16f8539083602162c087210e4617e42fd863f0c2a1b94077808909660404031808512110e662ec85dd13d2177c4f384cd09920b7416c839909c6139c4b183cb0682137c0c543cb8bb2177c4f385dd13d20e6427389630bb627ac2e783fd005e00b442887b902360ef41e589d90a2e0ffc023808d0c3217fc386852887ff17642ef89e70bb627ac28b8aa7009a10ca1e5c5d90bbe279c2ee89e90732139c4b1802d0f7200bc42883ff07fa13342618411079510ce0c788ae882317642ef89e7077a17744f484230236011c1d9c08d075718542fd862b0185041e2ed85d913d6173c25d82df059611bc13a84b30582041c71e43998bb2177c4f385db13d6133426183b30a32145c4d089d9086210441d5838d008e015402b87b9115e04740eb846f04ea0e6430985f90c7e03c2218c5d90bba27a426482d904720ffc217c4a310a110462ec85dd13d227742ed89eb0a72104453f84d5151510462ec85dd13d2277420d85db13d614e42e785810e4617ec30a85df13ce0ecc28b89d90a32268426684c307fa0e641e5c2f707190e6602380550f7204741cc43b38bb217744f485df13ce176c4f585cf15062dec199833707fa0ecc38385fb0e460ffc1e589dd0a72106c2c043cb8bb217744f48a8307fe2dec19983370bbe279c1fe83b30e0e17ec3308b4f16c60c4c1ec83cb082a108c428802f12c605b4008830705e210366ff86a487ff08dc11c8963005e21421e5ca8316f60ccc19b85d90bbe279c1fe83b30e0e17ec39185dd13d2173c1e5857e876717642ef89e70b9e133426184bb0a5a0edc1d983bd13b2276c3dc838d011e0eba1fec1d503ae258c01687b88797155c2ec84c909762dec1998b63081a0ffc4f243ab8bb2177c4f385db13d60bd44ec851715060cdc5bd4399877a02321bac27508de16042d8872106e71cd439942c7899a0b7c16e805501310b1632882bb8dbe1a8215cc6010c610ace2c98aee851311bc078426b89a61a6c122c72d0ddd063e26182df05a603da0c0c2d305963894130417580860d520abc3d7021b001436787050bd903a61098e1e81cf11fc348408786ea03c2042c2cb0976044200cc019002a005c0428087023a018c00580090026039c08680e90242063c11482d902ea055c3eb880100d220141e080a3100e15bc20884b7097e109c2188809101e02dc1e787fd101608ec3fd853d05721194401835b06e60e1402b81431959055e0ba82cd045204740408063048608f41258181051201a4159884110b620dc43080b70baa217c31982bb10ba106c29e815704d609bc40b8863053a120412242bb89360b64090847b084a09141df84d0848b0b34090824501ed0ace125823d04860b6411480a305660aec162842f109220ec43b841b0a7a055c135881b04ca063442b42c5884e17aa15dc24b047a090c1148839108a21bc43485d5083614f415d815710aa09ac0c68818856704841f880b7085e211441a884d083614f415c83c108ba11941d58843092e0ff2144c24b047a090c114811d0fba1f7c3f885d5057625ec05187e9083614f40ab826b079509160c6805c830308f40ba806305660b1c343818100ce02dc4118399105506060ba82b30d0e08f4163824b04860b641668229023a1f8c3ee87f101461fa420d853d02ae09ac3ec8181084e1fac29982b883030f0416281ad030105d616c8229023a0914124823f049a0a240ba810500d210cc4a6895712f2175415d8965015225cc20d853d02ae09ac0c6893e8867093411f8249048a0b6411484330152120c1e081ad0956131c4a88991131226342ea841b0a7a117c12c44ab816e257c4a5895b12c2117c20d853d0571120e1148987129e25644c285d5083614f415d815712ce09ac0c6894082eb093411f8249048a08a446c88db11d6175415d80a912f6239420d853d02ae09ac0ba42898512237c033894485130a2421980a90906019c4a180b7098e2522241c3c1035a239447484c7079e239a144c28900ce01a44a3428991ae01ac471418f81d204340738019002a005c0428087023a018c00580070012004c0c784830fae019c081810500d21fe440280a10ff60a242e785db0bba1b14255880e85131fec40083c102420a24403856f082212dc25f84270862202440783cf046614f440582b908ca0ff4401456f900e0f040d684c710160f3c4044289900210b414444c78782207a144c7fb10020f04090847b09a2127c24d88131012174405b87fd05520a2417081d902861fdc13584c7101e08cc2ac8a9e898f32b41f6858907f20cac65742899002098c142828902861fdc362866510060bd46564483823a018c2518597014e) (ReplayFast.packedGroup 6 0x17742ed85d914c61574528447b8a3626ea098c5df0bb204c221fc5df0bba140c2ec8a5f10fe266450d84eb082b009453f4289968a084c59641318a2e14744db40ad826202b429b8061008e0a2427185dd0bb228d42ed8a370b9e132425d82df0596043c49581170822230c237827501e218fc2fc87210b0215ec20a855708122892208c5dd0bb6028c0508554826317642ee8a35047208cc433809d139902b62ee85d9146a176c51b80ad05b20b4c10489cd0a7608cc137828909c6173c26484c3097604c451284150b021c842fc873309ae0fbc5118467079e16b4515858b08a904c614483f109ae17742ec8a350bb628dc05682d905a608244e6853b0262057c5348b0d046609bc2ef8a310822146414484e30f02173c26484c316aa0fbc0088a23026a106c23386490ca216042f185f30e421c8c36486a10bf217ec1eb82ef0e661b941dc85ad087e12ca098c5d9015a0b641698209139a177451a85db146e14ec58689830262177c1448503062628c420884d716aa0bbc34d85e30dde142c3c084d2882302b42ee85d9146a176c51b82d905a611ec1048411170d11ee26a828880c302b42ec85db146e177c51884c305be0b7416981af135a11ec3df806101ee230a240c213010911ee05685df0bb228c42ed8a3705a60b740d789ad0a320a2426684bb05be0b2c04c8095031e230c56f810f125603344f88181164605f41bac1c102b10b96300861a851317742ec8a350bbe28c4144898309ce29940ea823705a60b740568375035e011c2ed8a3709760b7c1658add021e24ac07e84911186014404d87bf0062219c00f8a7e851317742ec8a350bbe28c41ba80ad05ba0b640c5847b141e139453283b9083e0b4c0d780470bb628dc2e784bb05be0b2c144809d014a02840198a231186043c047846904ea021c495810515850a2605682d305ba0dd40d7804705b2062c00982e50bba176451a85df146211ec50784e51702299420f85db146e173c4e6855504de08cc2c08721014617e4461863f051111ee16982dd015a06bc2ec80470026177451a85df146200b401787bf10ce04740eb83bd011a108c22ec23907550dd605685d90bba28d42ed8a370bbe28c416e82d9135a14645bd84e509ce283c4c1818b005a1efc03088c300ba063a056c5d90bba28d42ed8a370bbe28c4056898309ce0dd44d6851909b22dea180c301085f37e4269437583520dd2056c3750bb2177451a85db146e10bc29d8539139a288c09d80ad00bd10be1ba8047025a17742ec8a350bb628dc21787bf08ba230c02f846f04ea04ec4e6823302323992232c7250c8111761ba85d90bb628dc2ef8a3100a21172217c5d90bb628dc2ef8a31085e04ec4d68519040e2e1a217c5d9139a17742ec8a350466176c51b826f0bbe28c41de81d7023a0dd4023812d0b9e12ec16f82cb03fe19f42fc86130d1e022416080630206044c49543758bba176451a85df146210bc2738983027a0dd42ec85df1462176c51b845d935a146426e8b8686eb17642ee8a350bbe28c421784e5141e139c4c184330f7e176c51b853b0a722734511813b135a01841ba4433899a0b7c16e802d013110be26c842e88632c8c1128215010910be2ee85d9146a176c51b85df14622dec28c89ad09ba05045c084118a7627321e5c6ef09a50e662698def06a90dd605688c285cb17742ec8a350bb628dc29d8539139a288c05680ab1186219c08c846f04ea03c4211823901860b1e31f87350c51041e2fe870880c3038c0cb85190096018455341018bbe17745c08b0d0306140a077c5df0bba176c2ec8a6314be26e428b8055146902a638586b2810b17642ef89e70202275c1dc85dd13d213942ed89eb0152268428c85cf03a214b438485fd0dce1a4c1728b870a76270c04288510472046c077841f015a041c45740a98bb203bc2ee89e90bb627ac1e580a883cf023c0e240a98bb217744f4808510a208e417285df13ce04044eb84e5083e0ee42ed89eb0b9e13342618b870b02145c39389d90bfa1acc054832506ea0b8c1c640a98bb20214428810113ae004c01082c70f71021607785d90bbe279c2ee89e90202275c272841f0bb627ac2e782dd05a610441cc80ab0152270c457826f046616040428721035e17e409681e6873303bc2ec85dd13d2176c1cc89ea88230b9407785d90bbe279c2ee89e90bb627ac4d08519170e0e6629d839885cb13541724375808e17642ef89e70bba27a408089d709ca107c1dc85cf0472160439185fb010a046c30a88af00a21ee40eb808c810b011c2ec85df13ce17744f4810113ae139420f85db13d6173c1ba80850a2e1ee402a89d885cb14dc07785d90bbe279c2ee89e90202275c272841f0bb627ac26684c316f6146428b89a113b20b941c6804700aa015c3dc88af010a08e41198851073302ac4e142e587da03be2ec85df13ce17744f4810113ae13942ed89eb13ba14e407784d709b62e02077c5db0bb227ac2ee89e913ba14e42ef89e70202275c27284cd09860b6417289d9071a011c1cc84d5170e14644d0805500ae1ee445780ef046e08cc4b18e6113850e6626184cd0bb2176c4f585df13ce04044eb82e513b20e3402385dd13d213945bd85191342015402b87b9115e03bc11c823310a202744e142e58a2e0b945a741018bb2177c4f385db13d604044ec85171709)))) (q (q (ReplayFast.packedGroup 6 0x24ec067845314a90db62ec85dd0bbe297c20d85db14c214e4030827508de04640d085cf099a130c07686410c8a17ec2ff86d70e760f942d882e3070a02b40778371155d0b1e08c823901860b1c07640618686177c2ec806114aa17642ef82cb09760b7c087893b0916033c2ed8a6104ea11bc08c82d301da18f430186dd0896162c2c9862680c3176c2ec85df14c209d4237811900c20db443f861701da2bac32285ff0e76178a1b6c5d90976176c261836d0b3e11521b6c5d90bbe0b2c25d82df021e24ec05880b300c210dc3c6824f1c522b42030c5d90bbe0b2c25d82df021e24ec0668a0301fe176c530827508de177452f85cf09920b4c130858b00c22914052809f139e21fc29d8233084602cc2d68a4d0e6610242fc85570e4215f2030c5db0bb2177c530827508de04640d085dd14be173c26682df05ba14e420d85ad0e661cdc39d85f90bf617fc31486e30dae191425983e508d60db4030835b147e0ed41d887c514360264219802b0026266443f82370185178e13a846f0b9e130c25d85370bd510fe1c48131015907fe29d823303fd07f6237811901e106862ed85d90bbe29842ee8a5f0342273c29d8631127617cc43f82390846011c2e782d9059602c404282270aae15f439085f90c7e10fc0fe88ce887f046c237846a83fb17642ee85df14be17cc43f82390846173c2ed8a610342273c29d8631127602c404282d90596089c2ab857d0e4217e4399867d04de0b4c0fe841101462bac52284670b5a162c12a86268567033c15941a185b20b4c0d084d909aa08220d0c2d905a6068421f84df041110fe26d81a0839b18b40e3c70b0cc506860d081c70c42133426483410026056c0e68537087d12ae08d85e2887f17642ee85df14be17cc43f84230236173c16c82cb0956155c11341cd8bb2177c0d089990c4205142ee8a5f0be621fc11c842302360b641698209025a030c31681a90bfa26dc33181cd02d1071e2f98037087d06862ec85df05b2071c73089b705a608240968631127617cc43f81a10c35071e2ec85df0c6224ec2ee8a5f0be621fc211811b0b9e0b7416c82cb0a6e081c0588085044e155c255801309aa062a0d0c5db0bb2177c53082730c6224ec31085dd14be17cc43f82390236011c2e78153137e0a6c0e381a08c871c9431546338d220b02318c4bb05be0b2c087462784c2280a310c5d90bbe17cc43f85df0bb212ec16f82d90596043c111893b0c3702c404240e781ce0b021d9c11b0765040e08d87230bf61854348808902060b0230bc5db0bb2177c53085dd14be14e429d8a450156273a309c7410d0117ce02382df0bb617642ef8a610bba297c2e784c309760b2c04f809d0136043c52289cf0aaa233c49d84670a7209bc534846b15d6191406785ff14aa1cec2f5c4550b1616b22bdc18b0c26004c04644ab847215f4061872909031bac317446b84ea03c220acb4316560b64165841488cb17fc08d862f018510561118480851717f430b41eb899212ec20340ef83d610542ed85dd0aaa081c26d828b002602b42ec84bb05be0b7416982cb0262065c0d78411013a011c02d810f01de12ac08b846b0a2e15ec44088d31492107411c80c308da18ac23280ea88d7177c2ed85d914c22914467887f08d6106c13a82390bc7030c16380f08af7045c05681310bb6176428b888111a6292420e8239018603343138a090c0606040c6866f137a072c14d81b88957177c2ed85d9127a145c49d41eb882a176c2ee8555040e165c0f885d9167a11ec2b5856d07e2082c0f586790be61b441eb84370b3a12ac5c6456f8cea10c63978718882b10c420a83d909b60a2c05685dd0bb6176416e82d30ade04c426e81af0822027c02d808f09aa15ec2b5856d07e2082c2cb85e302b200dc0c68de30b3e0d742f58b730a0e0d9c5ac8ad70c03095470845eb96620d9c59b45e38b2e082c0568131032e133425d82d90596057c0168667061a06541d6824f06be10dc1e88e290d922bdc2f186491c122cc22cbc12702562bda2bdc4c909760b6416582270812056c016830e8adf2cf409583d90bba176c2ec8adf08f615ac2b683f104160f4c36885f30cf207bc12782550b3e2e322aec5ed000911ee59e82d90596089c23d8b88882b14b404280ad099212ec2998409082914ce2ee85d90ad914b616c82cb044510c626d84cd099210c426a833a898f0b74169848380b606ba20ac28909061052218c4dd0861120e2ef85dd0bb2120a218c0ad09b617742ec84c9097613542188131169e2d8c5bd83171be2131a218c4db051602b426a85dd0bb6176426484bb05ba0b64165809f080e00dc2b58187098e089c042815d031a167c218852d06ce2d8c18b8b7a8a5b2cc410b8b568863130c25d845506be10c459b44c78976132420285d9098e284c5b183f71711131e2ef85db0bb2288428b8a1a85171354145447b842e0212098c5df0bb61764098847b14c112ae221835f16d910c626184bb05b20b2c22a822706be021410b8b76882b2cf45c482d9059610c2145c0ad05ba0b6416982cb1cd20b7416c828b099a13241a085dd0bb6176421f84ab0a2e298c5108881133a139420a44ab899a13241a085dd0bb22dec5a78a830642287c273897c8923176c2ec85dd14c6177c53084cd09920d0451084e5004229fa241c4830a2e297c2ae8a4c8907) (q (ReplayFast.packedGroup 6 0xbc51b87c711020edc08e823908460eac045406b80c2176c2ec85dd14c601ac51084e50157137c05540a783820652052c30b00fd01ae19684df0bb617642ee8a6300c20b7416c818b133a139c05540678bb617642ee8a6300c20b7416c80ed00d6019c05284d7158613942738a21133a0cb40c540a580ce2af402b818f1595019e07680a700ce0cac03580570992130c16c82d307de08242ec85db13a20b7c02b85dd14c612ec1658a490a7a044c49e80fb15d5019e053806b01da176c2ec85dd14c6018416f84bb05ba0b64165810309ce26740c5802d005e1f1c4408113127a019c03489c11482379418580a48157015c5c08b010bb6176416c82d304122cec0fb89d0814f03b417e85db0bb21774531806114420ee4272841f02020c8c359870b0c5a04ec53280a7110208e406140a78bb2176c0e689d100c217745318a2109ca040409d8a650772107c07682fd06461ac439286e50b9e0b7c25d82cb0156029c0898a4911a624f408284690965073608080610bb617642ee8a631442139409d8a6500ae2e041dc841f01da0bf419186b30e1618b4119853d0186292404f8880827717742ef80ed09ae0c3c28184c909760b641658409034214cc0be82228203176c2ec8a2105be133426482dd05b2004c04b87c700420324440406b827617642ed84cd05ba0b7c08080970f8e03b426484bb05b20b2c0648113110224f4010801f144226740e6830b00d602c433389ea839b176c2ec80b314a104ee08085db0bb2177453182df09920b640648881084608e409d41a194f6015c545818f8bb6176426484c3040d04ee03085d90bb6133416e82df0202025c3e383bd03ae177453180c10766063c27184e509ce1244510813b1339063e08084d914fd040609685db0bb217745318061002604040ea818f005a00ac4ce888109ce08dc138811b08460734061418f820203b419681ff03aa004c2ed85d90bba298c03087c70342139c4ce802f110208e421183b3008e176c2ec84cd0986063c1c688d3009a28da138c23702d90686076810106660682081c5db0bb20b7c25d82cb0226040c49e4101825a015c2ed85d90bba298c0308a2109ca040426c85db0bb2288426f80610bb617642ee8a6309ca015c26484c31696081e1f783e3149104461be805a81db176c2ec82df09760b2c0768111127903b60f580ed087d04ee0238061077a176c2ec85dd14c6220421182390236173c061862f0dd61c34294818f11a610cc02689bb146e04ec17a818f015d07fe00985db0bb21774531806105be133416e84ad09520ef41db87c7146e0254016802b00aa014c023899d110226ec469823704e212aa0eac0610bb617640ea81d7133a00b43e341a18bb6176425d82cb05be044c49e8ac3020703ec56e406b8bb6176452089c100d62b1a077c6eb0c3102260eb83bd011103b62ee85d90ad5015e02b80ec81d70fe452840a5876227aa02bc1a101de14dc2ed85d90bba298c03082df09760b2c023805500ae1f1c46981d7077a03ac1be810f127a13540528a490aaa106c04e88810472124400983b2814b10fc2ab8061077a075c2ed85d90bba298c2e780a5013e2744440823304da108c081857c81d717642ed80ef00aa1f1c02b88d3008e081c07581fe840f17742ed84cd0986081c1c183ed0aa903ae2ed85d904e6296c16f84bb0596138c075810f127909ce26184bb08a503ae03083bd03ae04742e78463019e03ac32286eb0e1a14aa0ffc061077a075c08e85db0bb2177453182df098612ec16e82d90596114c0878a5b127a118c06780eb15ba18fc27387350af62672076c53703fe011c2ed85d90b9e130c25d82df05a60b2c2088059021e09cc4dd88a704ea046423780f10c8a17fc39d85ad0b16098422a80ec84e70b2c25d82df021e07fc02380610bb61764139851911a624f41b6843f8bb6176426484bb05b20b2c204822714a202dc042436d8bb6176416584bb05be043c0308519127a17743c780ef0ada15ac105852d07e20db42ed85d9059612ec16f810f00c2146449e84c315a2033c07d8a5b1572114c1ad807f838201fa1b6c36d15cd09ce16584bb05be043c2ee85db0bb211ec56f8b3d0ada15ac095820b07e209cc469893d06db033c0668e2884e709cc29b85cf14ce13741b684d50bba1764468806105ba0b645bd84e709ca228c45f802d03150db6237846b06da16c2219c0610bb6176428c804b11a50ec62ed85d9016a29421b6c73b058f1bac32242b3865a00da0ffc0ef099a130c26d838c8133026446688bb01b2226204cc0991236033c4ff41a185ba0b4c26e81ae82630bd41c640ed8bb617644dd88f513660acc4d240ad80c217742ec8a0709ce25b204cc0d5019a24e2030c5df0bb20684030818f119d01860d085db0bb2177c53085dd14be133416f82dd05b20b4c16580ed013239a43e2887f00c202b40268a6d003e26640778aaf0a76273c0ff8131154d07fe16e82d31cdd018626681a100c2130c1c440ed8bb617642ef8a6104ea11bc2ee8a5f00260db452283b101da21fc21182c681db0ec403085db0bb2177c530827508de04640d085dd14be173c26684c305ba0b4c30b80ab139e03b432086450bf617fc33f873b03fe16c409681af087d0ec603085df0bb2130c25d82df05960ec21b6c0610bb2177c26184bb05be0b2c1b683b1821e) (ReplayFast.packedGroup 6 0x2409a460784160572302c3f1071e0c42301c445061a0c3c1c783f1041f0d6410785c28c030a1c22845ff86260e3c18645fd86c60f6417d45fb8106001c2f48533009d17e60fb85f59bce17ce70c81388be31b0c3a245ed871e0d522f5ce3107a5179637a85c28bc7083c1ab45cf87a638ec17945cd865a00ca2e5c36906a917261aa8e0105d9171e27485208b8711141eb45c187260c22294c529020e14aa1d5c1270755021e08c808682030eec08041b5823206d2081c41d020501ae2e9806a8b7f08f433345bd8bba2ab22c0c5d50b0115fe2ea857e8b7717442e045b78ba2170a2d8c5d10b7d15f62ea857c826b049c09a4139824e04e209bc127026d04ce0938132811b047404640c38236030a2d6c5d30b5914a62eb85288b5f1bac32340058d1600122cbc68b0cf5164e345863a8b131a2c31245878dbe18e22c2c6df0c4515ee36f86048ae71c14389453d8e0a18da29cc71b0e0514ce38d86068a631cbc37e452f8e5a1c42296c72d0df5134e37b84d289671bb4259452b8dce12ca256c6e5096512a637184b285831a5416040058bea0012248c5e50009042608b810888f704ac70941ed825607b20a7c129029d052e094814a829b04a40a640f1824a03c2064c1250191022608e808888db176c380446b84863982049c1250125025e0928096812b049404a40f7824203da087c11f021d11762ef853088af177c29744518bb616f2225c5dd0b1111262ec85cc887f17742c3441f8bba1612202c5d90b950ee62ec85c8853b17642e342898bb616ea142c5db0b6d0896142829c82d705ac160869103ff1c9433041ef8b4e168a0e6c2c109661b0434b41b78d1a0b020c0c2c10d321a5a0a2c08f00b9044e0208112815706c40ca40858bba176426484bb1be22d9c0558145010a13642cb85df0bba133425d8b411c6e2c2c0c083af158e0d8421b83d715ce1b2c36780410e5e1c1435385ed060e001418980090a0605f4543418182a2029c105824f1c5207bc21b867506c21cbc1c78e4c81570604042c1cd16ce07fc04280ab172e051426c84bb099a0ebc1b08437087e165c71b82368157130c25d8451099210145c981b7158d021605584c9097602120a2c14516cd081e1278197032505160a281ff8bba176426484bb1be106860958e28828b081c0a2822506c20d7421b8289099212ec2028b7f168238dc5738ac702560f5c02086cb0d9e1cbc38286a70bda0c1c002831303fe37ac18f837d03422aac0068b0a851302ac0a28b26844b12ec26683af071e02ac0a28b1f05122c42103c145164e06065c98e3501562b1c1dc8df51c9102ae16c82cb015505460e0815c828b051420f8181032a06c45b38129028a081c0a8865d0dbe1ab416582d9044a132425d84050bba38dc4f085df13be38cc183443f8a0a2e12219c12b0865107e2ee85d9099212ec16c82cb0446107a144cb2d02562c6c2ed85d9099212ec202828906121a9c39786750d960f5c1e98437087e07b412780290b422cba21fc3d90bba176c0f88555165615e429f8a4e886707dc099441f880e15ca20ac68b0c210fde36f860e87db15e42b043cd9726085c5a043c785a60b2c130428985122cb21dcc3b916cd0a261fb8b1a836f12ec2668063075e2e5c5b38b731c6a0e4c0db41ff8bba0a2452581fe87730e4c5b943b7825607ba1d8c72f0d4e0c121d5c139048b134c122864880c317742ec806114b2139c4ca436d8bbe176c0308a530b2227e20e6ce25164d06de2ed85d9147628f42c78a388277130c25d84570bbe176c5c28b73036e073409d433f9be61cc219ec12b1c210cae1c78360864700142f8865c842b04ac3004085880a0b2c16c82250bb62e5c5938b93168204a410a83f7010a278c2c8858f1c510bd626980050be21bda16fc1b11c3d0a262ef82de840f081c1448217162107562ef85dd0bb6075216fc98f1496284214dc30904e70014353872f0bc908de37a83d6840f087414441ff89ca26420f5c6f909a5075652e899709d62862014c5950b2600a20e6caab06d22e120e5c9a30b2226c20dbcae708922e5a0d0cb2702e62a1a0c7c1291c5504ee5148a270a3226a2089c0fb00ea0014706860a8207046411a80c2820300840e7804b076503c60f1809481db0f1c23984d081d7175c29540c9879a0252045c5db048e15242c2406b84ea16ba033c11d009a11b40784057800a393c06e40298bb2176c045888100ce01ac02b85dd14c60b7c25d82cb013a274404f8a49021e14f420a81c102b200a403c408b80ce01ac00980630bb617642ee8a6300c2173c16f84bb0596046c11c8423018618bc31586eb0e4a1ca430a810f127a10fc2ab857f09ca139c510899d03aa00b43e383bd011502ae0e080a5844e0572035c06700d6176c2ec82df099a132425d82d90596032408781a1110224f421f85570156288419e80b1016627ac52880a5044502ae2ed85d90bba298c211823900ce018c03085cf05b20b2c27280250afe267438f87410cde02c44f58667044627040a281cb053606da035c4d700ce018c2ed85d90bba298c03084cd099201ac0758a49083602ac27284e71442267419f802d005e004c0ea87c7110204741de845d011503ae03580ed16be176c2ec81eb01d503b6035806700c6176c2ec85dd14c6018426684c909ca139c510899d067e0bd4016801303aa))) (q (ReplayFast.packedGroup 6 0x29416c806105ba13e40c58085065a09140c380290bba176426484bb03221b8c0a983110ada1022122c061014a13e427082d905ba062c01682cb0822131a052c02916e600a426684bb010a0c341d680a5032206c40e080611c42057c0c78b26814b029426c8061010a0c341c7824509ae1354710815f0bb617640cb8b9116162d4c35383670ca2193435e853906a6148c21b85a90d2d091605284d909ae3884030815f160a2d3c09383c7032e09121e3c061099a00a4710815f0976021418683ad032206c40e0818f16450b4e70b8136814b00a403084cd09860b7416c80a509b613741c18187078e018401484cd09760b4c04283ad06190b4e16982dd0d2206ba052cb7f00c20f3409f84cd0052130c72b813d09be2e445c28b5306ce13bc29784e5014914be2ee85db146614644d544ef8bbe17742ed8a2f145a14ec4e443cd80c20b7416c81870052021418686e30d810f1e0148085061a1b8c0c843ab888a0f52165c029099a130c17b8382856701141ac423780220bba0eace1b00ff19dc6f340618052176c2ec84cd09862dcc5c2807f16fe018426f84dd1cae2d4c5c8836703aa16a43598b9683ab177c2ee85db145e26042738a3280c32c2c0308b93015a2e5c09385dd0bb215ac1f88b8500522dcc2838236815b176401485db0d65018603f8b7f170a00a45b985070bbe17742ed85d9015a137c26d8b0b1722049c2bc83cb0a5a01840ea851d0b52145c5cb89b509de167c0c6869483ab02b40148b7300fe2e142838b7f09be2c2c09383cb0a5e136c5c8854103ee2d02030c07f16fe00a45b98b850a0e02b426f8b0b024e1bcc35c84db172215e42ee85db00c20bdc1598b970b52075450e42b3970a00a45b985070bb617642ce843706ae0114573406180fe2dfc05684db172215e426f8b0b170a177c2ee85db0bb228cc4bf8a2d0b52018434a40ad80fe2dfc5c2802916e6141c2ef85dd0bb613342618b5307060d9c05684dd172215e43be8a3312fe28b41e5851909d237fc4d582ed028214fc4e540ad80522dcc5c28b5306ce1334261838300fe2dfc28385df0bba176c58584e1024e00441e58e171bfe198c17783d903aa15540f883ab026e14642758a2c814b1b9c4d3407f89ae2d4c2ef85dd0a060c4c26c8b0b002200a45b98b8506ce0bbc15d81270a0e134a030c519172e01844d5402985962c2c09380a500fe2e5c5c285050bbe177401484d709aa140c5a98b91062602b2014c2cb010a2c2c09382d305ba0f1c0d780a500fe2e5c5c28505032e2dfc1e58e1b1c2e38b43078a8700520df419682b3013e0bea014cb7f05962c2c052807f172e0f1c0cb85dd0bb62d4c27080110d4e04e434a81f1031a155433680288597029403f8b97170a132426184df09ba13641f783cc814b02141e3813d1616049c16982dd035e057c03f8197098612ec22a8ae706c20d7c1d2837d158e2d4c02080111bfa1a9a03fc3c70bb6176416c82cb0b3e389403f818d014a2c9a1e6c5df0bba176c5a98b9116fe0f8c2d48a43148e139c4c543c7879a0f1c0c943cd8326093c0c885db0bb21674712807f086e2c9c57381c1158e2e4c1e683fb0dd901fe2ed85d900fe167237ace1702711bbe0d8819080ff17742ec856d0ad60fc421b85db099212ec2cf824f080e12ec165810f04160b64111807f03422b443768ab880ff0e9403f46ed81f601040708925017d1bae0208e4a8dd30df41ae43b1806213e401943998a0e0e620bac393076205d2373c5df0bb6282c28c8a0c8603156418046e5808a141c30145b7853e16da371c4cd097607041d646e182e600da36fc01105e51ac60b1814c83ab0c4c2ee85db03aa13a4272899a858b00441624245848a1a9a1b6ce2703d902b600883e30d6101860c6859e80530db4056802900c10db62ef85dd0bb60db4014858f14022814273896a86db176c1b686df09ce264c2c889688dbf17742ed8a570b2227ea36ec36305dd186e30d83088daf1a9c0af80348da318bc1b046cf8082197a362ce3105760f8c362866505e11b161f183d08d831b040ca46b3898612ec35946c18bb6176426184bb05a60b2c13086b388a61672358c26b05e11ab61b984a8846f110c11b46a7802204d22fdc03b0bf50c8e191814e87630ec435b46a182e6056234dc64301851a6623282c08d2f16745cb469582c6057c0ac8b268d271034182469185ba0b640c5808f00661a3e04d805a8d1b077c22e468b95762af426846078362181a343c5ad06e61872340c20b02b519fe10b83b68cfb09fc0ec82e08cf70f8c2a245418af215020f2c1e508b908761fd821c845f08bc2db466f8c0a170a336c3d90cd710dc1ea466787a6199618983f1061d198e1b382f28bdb17a432086b90bd919862d2859d04fa1142141c28308a11926120841e858b0bbc16281348c8f05940a745ed862617b2322cdff05dd17fe1e986cd0d921ae46ff83550bfe0bb2320ce3f05dd18fe00585e88c7b0f0c22e417782ee0562107c445041d18ee10b862a843b087405f460b82c2182a31cc0090cbd16be2d786888c6f38c41e9865f05d20c1a217c42f060d18c61b383988c5f10dc1eb462b83ee379a313c08f006918960b981428c4717ac2694621860e186e72283d28c33002c32f46178cf2379a30ac3c9012d18460f8814287fb0d9c1fe45ed8bda0c32307c1670c17) (q (ReplayFast.packedGroup 6 0x444342468b8b3e0d741b184cb097a049409084cf098a048c32b86ed0d162acc37b86f9058a057c0b3803114dd1be626284cf097a132c345831306421b9c53746f7824a048472e46ed80822b8a373c125024600ca2cfc59f0d0b00ec0208a908b3f2a3c01e8ab084f70d741b184d509ae1a142cf827b15920104574427b898a132c25e84cf086e09ec345804115a51ace10480ae84f7000413d46ad849e03a2342c4cf098a135c1c64683824a047c03d4669824a048c0184637824a047c1d2807a8c27394409a459f824a047c090859f00b5177e092812100b1167e1ad807a8abf09d42d6455b87b202ba28dc11f0246237c0588800853b049409189571082007c3da423f82f208fc01c4243878a0a7211dc2430476056a260c44707ad11ce199830c881f075c1de80ea8817103c25b840a88af08e42be442d9ca618da212c2e907a50f0e2168425061d0a8625a84c107590a161e98e3b05e10906050805e840b0e941ae41b7840a0b82085c3f907a5024e0db84730376070437c82a1032606a40858605071611d404981a7037e04ac26e81410dda056c1108241050a390c1e18cd301f61d7c22b875c88eb11d411fc23f02b512e60d4819288eb00c406486e0850b0a1422884b508ea11242d2449586820c3a085c1b708e606fc0dd86f90c0a05c40a9810b05c111ce0ca82a1836e1be430282a1037606fc0c6847305c2042c13b8153028511ce37c81b702e20806100814285431be40db86e70322181437c81a703460b84150815d036d115e29d8760878704ac5e18c2d18fe1acc66a40f781ee02ba1c5c193032a0e1e0d381a3054f06fc17042a38786177c3608534853b077403b809484fb0c5c177427b87c61a1a131c2ff07ad08ae15882a70329087e1548e6c83cf0ac438241d186ba067e1b080ed861a0c4424a80ec833b1ab42d641198326064415181db05c1042e37c81e702b604fc26c82cf08ae069c10f815104c604ac0c9827b0232024c0858c7b177e30a4041874b0e9a06743a8410b8df2069c0f38151059e056c09f819304f6046412e827d09b2115c26f810b071e067c0e8836108e60e3425c845483cf1be40d384df09b21374085838f059a0b3c09581291a6a064c0f382770312050a0f3c6f9025204ac6978d31034e0b3c1618279032609ec13e825d1a6e16a43b7875b03ce305c1b8804b0efe1d4c0e883c906c211cc1c641e78df2079c32b410b8df20b3c08584d908ad042e0858278843f05cc0ad41fb877e0eb20e8c38b09820e1a0cfc1fb0ef61d9c28c877e82171be40d3812b0326042c6c0419d824e04ac0e8819f0cd2398c383822b03f1046632b805f02860f240b980968217097413e827704f61be40d382cd0586046414e81fb02161ddc3b6878d036e07040ce855f0ab61e1c26c859e82171be40d3827d03f60974161829d04ee09ec095810b0a321da43b38771077e06dc0e08d870b1e1dac24b87cc821707ec167875b0ede1e1408586f7009601dc3a941fb83f6146c28b876e83f7087c3b641b7825604a4699411984ba09f413b827b0df2069c2ab81fb023206dc28d821f8a3a1e2a0fdc4d90df106de12e827d04ee09ec37c81a7025604a408c819d038234ca08cc2630586049c09581290ed21db43b1876f0eaa1d9430f85d7045604643b88299043e1a0c309888b036e07ec29385a91bb5067613182cf058604ac09486f702161ddc3c187590ee61e2c30f822b0f1a0a6410f8685058e07f2085c2630586049c2eb81d10a3206743ad87750f0a1de408581190456187c30e82990f1d1bde02386f70a321dfc3ad878500960efc04a87528def011c3c1877b0dee0efc04a87508e0f1d5c025874e8e0b127c224455b8eee1e342ad878884f3065413c81908c3f127c202442781f602fc03a848d0c3d03b621380ec8e0709740c9470186f60ca426346fd83220a8411e81e08df7056411e8195054206540c881e183c209e417046f98256049c68846718c8619c237bc75900961db2376c12b18f91b9e0b8815882ab39b40aa46c18346064234bc12502461b9a302c605024a048c09581290d2e2c3c56786e3156e1b0453b86e782e600c2371c125023e1a52360c125023e1ace07d80830e911a5e09281210256195c54d46878d0e0bca34ac1c100f11a4626e83ee8d0f38ec1ea467d87f23922336c1250242016a326c6a51bfe08da302c12b024e2bca2efc3c303be14d22eec31709e20c1472986fe8bb702fc18485890d5d0c8e0948213064517660ee81908b7b15a4324459f885210fa258c4a7095e12c42c882930d0d092e12585bc846708cc29d857c8a8314d429fc4d508a110d621a844a8a5f031c19a80328a470644151819289df017c02d81e3012d1346304891d00ea181405f44cd82f61326110815a805300a433e40ed805203b20d6c0290359131e01484d085c300a4170432b886e0caa261c36309770e3c1ae4411849e06521e6c02d126d0f1e06788b886b300ec32f43499c2e04d216ec54507aa38c438a421b89260a7c10d40ad815a0bca16cc8c1125203344f742cb910a23cc06a88ee848b023c019413b86920bd2056c12704d5018637986b91c3638b40308352814b06c4074408586b201861c78e39062101761098de6805b27f406688ca805302b405282cb00c2021426484f9099a137c1a0802d027a0174014813a810b) (ReplayFast.packedGroup 6 0x4943dd811f1226132c08a82c10c3a0dcc0c089ed049603344fa8469083a03fc0e641818902108414840cd8a6e151c016846f0b59022e09287bb03a6075c4b484fd13f1012e0e58125023e04540908257039e033413387ad0096129425784a7083a105c2108423125a24c44918935011608cc04c826504e206040e981d711d20b6449942718996047c11a823111d224042a6824a84cb132c16b811f0e8e1cf42dd8557083e14dc2a382c6846712f416480d18aca1122045c11f02420a34149890702a60262025c11f039e033409287ad04ce095c08a8121011623a400f81d3046a034404c81e51266175c1de8233051a241c0a9893509ce0ecc11a81d3003e047c09082d105b6011c02582cb018606bc316812d038e09c2119c2350465034612b8235024a047c06687ad04ce04542e882930465022e08f81cf019a04943d682570396045409082d1098a099406882b7045a08e41188907126a240427e8933077a054c04c808b0aae15a4498848f0b761d143618301020f1524228408b823e033409287ad04ce132c16b808b087e1924180893709c614dc2d68739020e103a0a9c4bd0592159c22440d1839e033408f812101a20a3c146829311f2241c04c8153045f12f4164822e82a7054c16b82d1098a0b6c22884d509ba061a117c5a3080903460e780cd024a047c3d684cf05b603440eb845d126503460e780cd04ca049408f87ad04ce095c0e584cb022a0604319873d0c860a44491822f1202034449a824b0a6e152418082c78b5a24da068c1cf019a047c117890104ae04943d6811504ca099c319864305820a4449182d912660b1c0c086db0e7a034430282d1098a0ee422885370aa624b42348066845f04540e780cd04ca099c319864304ae08bc06140678186019c1f280150c810ee60e78267019a072c08f8121060224dc03585ad0a76146429b890108d60b2a16cc4cf05b613fc29a42918042030a132c11f0bae175449984fd126908be08f81cf019a0b4426784c505b608bc2eb85d31266150449b422f839e047c0668257024a1eb40108923002607c413384cb022a048426784c505820b1c03382d9045e0ffc496422f8242048c2ad41cf82420b442628123039e232c228822f0a92151c0574233803e074c34c422f898a0b4409081cf1196114408f88910522095c26782db119208cc29a88c7077208bc1328551115108be09081250f46075c21182390baa14dc25e811505920604395822e877304840e788cb098a0b44144c5a5051108ce26282d10a7d073e08f812111220a4412b826908ce232411c842303de073a117c4570aae11220e7c5d3024204943d1811f1122072c25e8115099e0b6c1648b8b039e0ee404c84930466138c29a88c703ae08ba119c11f0242224424985d3024a1e8c08a81e5118e075c1de8181039a1cac2d5858083cb133c16d845c839f174c09081250f46045426785570466138c2bf872b0302073c0eb88a503ca231a119c55703962e2c2e98121024a1e8c08a84cf05b614d45c188c703ae139c28c818111422294395857d046614dc23588a888cf09a42e985a7023e04844488291024a1e8c12b81cb09960b5c08a84cf05b6162c2d080990b1a14d421f844b118e155c29b81d70b621d0c3a38373030216b4118846711521534462458d8396048409287a30b1a2a34010801f117a1404450458d824a048c37385010061162e2d384bd0592162c2d183b88b17047c090889104ae159c05888ac839712f4164858b080a072a2acc125023e1e9c0eb89148827047c0908917019e22da1e3c11f02420f1a1e6c11f0242048c3e780cf0fc10c06066846f126d095e08f812102461fb406687d483971314168858b0512049408f8121099e02641e6858f0f76095c0e781d7039607944fc4257824222cc26282d10b160a244fe846f04ea047c4898493053e048c42c81250f76174408a84cf05b6104c16081810e8e1cac12b85570b2227e429a84e3060227ec27d89ed077610840e64301824222cc26282d10b160a244fe846f0b1a047c48984930246216409287bb0ba2181408a8559084627dc361858107760ed42d489ed060227cc1858b608b2304540c0870f0246216409287bb09960b5c1de840f039a138c211843f13f5104e08f891309260a7c0918859024a1eec2e884cb05ae045411a822d047208c44b489d313f6271427e89f9077a164421f82470aae15a44fa825713ee104c2f8459189c6140407589ed0e1a108436144fd899e0b6c27e8534879b047c09085950b220f322c7c11f0242163c1e3c3c71231120e092812105a20b6c24147278786131a392c2ed0d3a1a7c6fb8e2d060a0cac1ea472383b206ba142c30d06220c4c1f88284892b1c6c24a47218236045c1fc80ba885f0c5c2174247848e1534225471f80820012107c045041d1c6e18783c10621144e28985448c6b03ec05c44c18982111c31a471986be0efc1b04713865a0c3a388c1c3037a0b82385c1390e13081c0f647078386023c17085af818a00c2115c25f04561692084c29104b616bc084427b84f6131425e84528e0b165c37c4683861239141e8427b8d0609ec342c38f086e19f2341c68304f60d6c102866d0b3d1a0e13d835b0cda2a8401e8ad884f71a0c13d86851582010456d46858d0a2b1237ccde90ddb0edc345c1b108211a1634581250242))))) (q (q (q (ReplayFast.packedGroup 6 0x379a0e5c3610e320ad40e5435387f2322a001c3f907a61b246ff8c6702a6000c331434b84de0ccc239817d073a05640ad868d01aa140a1a3c17d006d0b6616c830187c6328a094c12904610b6616c8c69192a04ec2838c9c85ff04ec31183f919110b6663a8c69194604a40da8c9d05b2141465381fd19460d7c1b1846d0dbe168c351824f0b2e11ec63e42d9886e0f54369859700ba31f2169c47108f20d7a165c26f050a0c3c38d83a3065e131c1bf835f035a13ba163c04500090b066448263191508e6008812706ce141c11c84d31ca6197c1a78308857310dc72442b79ca60aa6718829e854f386c2698e2d1ca60a7e1848299871e1b4214bc69305e10a4e0d8814c8523004409383d3049a1b246ff86de851f1b7c34e869f1bee38b4184832b07a10a361af835d086e0e3c3414289832e1bba09dc011024e02b409d8e2e84eb11147034271992e098c64f426f86660c3a136c445008a383a02ec1f700b909a66f3816105a619ca132c2130df1098e28383670159095e12b824b04c30bcc351869f0ca615cc28981388497145428881390496151212bc011024e386c0f580ad0ae6194c2a2851d027109361a3834b0219092e2b9864e848f317c632812918ce054e283836709a60aec17982ed0002054c17f842c8473134c35e82bb1c3638b41a98263046d08d663c836718f508ce6488505191508c60f582130bee0cf43458de8845f048c09080ae8437064c29182608397072c1af41ff802206020fec1ab0e05079612a8447034107561bf84c6839f064c0d582e10fce131422a801e839b0954223836c83970dfc33041b59c5e02b40cec43706c60d7a0b9c01107c605ca0c0c3f902e70f4c36586c91bee37fc17984c30611043608683d482df04ac0ea416d808a180a016c11d0059055e095815682ab049c70a41538a0e18c20a4c12b0e3d04c60b98474815b00440564115864e1c02083c1270c7104062108100820706fc0aa40ff8df6057207ec1bb0d8103be211845681d70aa42df40e5849a10d206ac4290b79034e005832105e1033e0ad815d02e205bc15340cd862e08da04cc45b096a1162045c0c307ca1b54314406b83ee396c1e94067867600ca025c38f1c0500b60eb83bd0a51007e57181cb05a2131400f8451011613141688451045d007e0338121005a007c06c8125023e03543cf81e511260ef40eb85d702461f240e581150a6e012c44b846104d216b439d86c3083a105c211888d111e22542a68233110e026411884b08097154409081230a9e02ba00fc125023e133c16d804b0f4e007c1de845d1229007e00f81cb05a21314144808a803f00b41e6801f0826108c11c80cd023e0484025888901a6118c09287a70396181425e811505a2133c26282db0592019c36184b30e521cec22e8449122a155c067857d002a14dc22883c700d6142c17a40cf8572030a033c4410059007e066811f009600b409080cf003e019c2428489122208cc04c40cd823e012c16884cf098a0b6c2eb85d3122a150448c401f823e012c0908889005a0f3426582d7083a105c210890f1222242c1198099019a1564072801f087e112c12385690a8e23ec48183c704de08c414c81b4803f03342ac811f122a033c09287a709c6140446e801f011a03bc38680ea81cb047c09287a70242222426784c5008e0134098890c819b133c16d80cc819f047c09287a7099e0b6c1de83bb122a242c066c4fb0a69019e016811f0242012c4448463024a1e9c1e68115099e0b6c36184a909661cec0a486d50572019c48a853509fa13ec46e890b046a0a42033c02d023e0484025888901a6118c1e681cb09960b5c16884c500ce14dc228844b078e01ac28c82cb023e04844448275019a011c0fe40cd85a20b6c26c81ae80cf047c09287a70242222430282d1098a157c48c84510a8e152448788fb046209b414880668097012c26282d10512012c0e5808b8b422e52025c121005a033c26782db0096117445a404b805a033c25e82c9089210142ab808b0826012c01683cd084608e40928121019e1e841de85d70916045416884c50d861ca42be853708a2168a045c121019e0f340a980b11155012e09082d1098a118422f88b91162153c228402d8096133c16d802d0199022624985b6805b048c0258859011627ec21182390206048445981250f76047c489811505a21314083802d08a20394044826d0aa22712072c11f01fa244a044c0ff077a075c0e682c101ca03bc07d8088820f03fc13a846f077a075c211823901fa0732045c1030096048c42c8121116604943dd811f1226072c26582d7022a0b442628107011608d4116823112d2274c4e284fd02a627e404c83bd092605b4228841f049600b42ab89ed08de108410d416d8246216409088b3023e244c08a85370a9a15244fa802d08d210740ce41038096133c16d85d7019b11744fc408b8096095c083808b0246216409088b3024a1eec08f89130396132c16b811505a2131416d82c10c3a18cc077848103020dcc0ff89ed039e25a400f810313ea0334228844b005a138c27d846f00d605b44fc812d077a146404689a3008e06ba0e7c04b04ae041c04581250f76072c27e81cf077a27e212bc11f1226048414f82970132054c4e941078242012c459811f12260b44262826d04ea2714083802c839f048c42c81211166) (q (ReplayFast.packedGroup 6 0x1b2c366831506c224742e28437017602fc07080df045a099c06184ab0c5211bc44581f98cf607a40fc42e981f60fe4689830300162ecc0dc83d30e4a1b2c189891d017602fc0608213068e341a0dcc3f90606002c02083db05d209fc14986a90d5610dc2468e5506c20e3c0dc440d87f20bf40a8822b05ba0a3c049836319720f8c0c08623059e0f4c0058725071e1b2c18983611bda32ac65a8acd1746141465d844f03aa031c1a380371952057c1e6c213029d0a3e008836307f20a3c1f183f901260cec67d43cb85360dd61958156852b182448e829486070524181433b80820ce600283038d5e1b4c14f429985320c0a14ac0750c0e02fa0dcc0fb0bb601d403880bb052a083410981c9018619c40dc42c5841602fa115c4d505fa054411583cd09aa0bf40a8822b06f2018c17183f9052610dc1b083af096e126c250833b124203ec65b429387f2391c13f422b86c60ffc18b8d7d06c60ffc18b801101260a4c1c783f904560a6a149c361086e0fe40ab822b808233ca0a8c3c9013608ac14984d502a20d84162830906e90b161b183fe855308dc34e853106720b120a8c4d506c60e3c0a882a906eb0c6418b8bde82a30e3c1b1815105510a5e37180a682a30e9c18982450dce031c0ea40a7838205441ba86fd014d0a4e115801107920d8c001829705260f2c1ffc281046d0f2e18c8be8852f0d8c1c7829706320aa63268304852f004414b82a917ca0f8c0fb86df0d460f0632985970e150aa65f4825787c607dc12b40ad87c602b2149c3e3055108ae1e4836301360f2c26a822b05260f04157c00b17610a4e18c8317175d08ae047822b055e0d82115c4d5079a0e3c04983050d5e394c2fb84d307760d6c1d3808f160e075411580c7021e00c434a807902be0a4c68243cd862e348a1e5c3c906c6000c5d8831900160f0614082ee847b05640ae823d03150eee69285051a59078627081e11a7d0e7e5e5837389ae2f7a1a9cd1509ae348a14bc0111782361418c83e3052d01ae1f1806a819b134c37983cb057614e470b82370a4213a4353409b991a103426d8c85081a31a41e4836301360c5c14080cc84d70bec18983ba846709ac066409b89aa326a048c0910d1e0f02001c003011e026c04782dd06e60ec41b08123018e0d4a04dc35f06ba016c1cf809b035a0ec429784e0800710346318c8f157e315c63b800319021ba41be8335079a0d7c1e08497098e1134648823307fd10361e4837d000632121ffc25502a90f3604d809f022200ac17d433587ce0cd21e0c091078200ca1e4c35d07731a141af437386b60c2219ac33505f50d4e1d381d48673143c278410d888a0114086420f8a0e083a184c08f055f0abc24c807a86030fe418442dd86fa138216cc6e909c10b3e1fc861a859707f417042c187c606020f0c6e303c10ae671f80d2855f023c705807b055e043a154c36106ba10dc1b1868685230fe4374837d071e0ae41af428d87f20a320f0c1c103c10a0e1fc85e48503103413fc3f9060d08be32586511bee0aa20efce49061210dc352835f1bfe0d8c066417d85c21f9c06ac4cb080d025e1178003012e0b6204ec47302fa05640ad80d503bd025e17184e10582027404b817d027509c614882c0848f0284277424183aa131c1ce835c83ff141c13540f581ea131a0dac3a303a9016602c861500bd04ee1998036800708bc00181b4812f0a0413f82cb059e0a0413f809700b1000e18081ff048e07fc0f88003002204ec64b8c9f0772198a001c00318c907fe0ff8c6b191e042c12086c883ff07c40ff8c6304ae322a0ffc1ff04e109de04e80a105820b3c13f827700be0164141837906fe113c04b84c706720d1a160c23b04110a4613f8277032509c617184e118ce2acc0f8823b04e231b40bbc1e1037e05da138c5a905ba111c62842618b521662123c2c118c506d6180822f036a091c13881f10277095c09d41b5845e06d463442578022095a0dac12703e206d40ff8c8f191600441b982608277324c09d83530521091e1238c6285070d7c2d1837f0505090600881f11c2e37fc09c86df032e0d8c120422f860208ba1e3c0f3035601621ddc35f06ba10dc1c783d71c8a0c0a17fc3e318fd069626681770a46065c0d581a50bea0b8410581bf02b90b2e02f83c900b107561bc81d4858705f40ad422785860b3c16682270316056a131c2e1044205e40ad423589321fba0efc30b03be08d2125c1dd012d08d6185863d0a0501fe09b807f0c9d05de0fe82e1037605da10fc2b10809077e0ef850283c306540c8815902ba05ec10f81e0845f0b6417f8ca318d20b8c270822f04c607dc16580110dbe08d41258c9c845f004411786c91bfe0eec0fb8c7c85971a8c34f85971c5a0f541e983f1061e13e40ad820b0c5631e42228c52846b004436f82f1046a0c4c187830d07e20e3c0358c93041e3162117c2e307aa0f4c21b83f106be0c3c165837f065e0fbc11743bb80221b7c178836306260d7c1ae8437073a1b143288715026e150c0af857702b21a3428142ff98d20eec16083bb024e0fe417f829119290eee0ff8c8c84c731e41318c7a833b06741ea4357888a0d5a15ac6510cf20ad409b43b98d3e38b4085437386c60d7c21b83d505ba1b2428e86f480d707dc00883d300d61b2470b8dff0272147436f436d8bde02f215ac15f0d02) (ReplayFast.packedGroup 6 0x63c60584dd185a0f8c085418f8006024c0088047031e077a146c04f03aa04d20efcc17052e2fba0e3c27f1c8a042a036c1df00da138c26c84d7038e0a340078d14851b000c14c41c780da136416c41b9862e029e1fc83e30c4101b603680a7038e137c00181b9001e001c5e58d3f16a21a8414b80fd04d706fc09881b7034e0b820dcc4df09ba000c6238c3307f2000c18b83070d5638b408583e3180e06e413b41c7814e09ac03681df025632dc1fc82a70776071c0038d05160e2ec414b8c6901f60b14000815d02b606c40dd81bf02f20b84381828704ba168c21b83d70d961b3430485c500de012406f42618256111c12a8505067e0982064c031019200da135c1df0006304a053c26b05b2137c181806d051a00f40534315997a0a5c62a4303800630041fc806d0606306414b8bf085b3077c16c806d051a00f401d828e85b3000c5fd83f900da0c0c16c406d80da0c2610983058cba19e437c428f99520a5c628426b83be09ac0b4828e85fb0dc401e8640851f0bf426e82c1051e33d217ec28f19650ba601d82b685bb00f415b426b83be05a413542d997da0a5c604426b800609ac1608c48856f04ac7208005053f0d8c369866b06bd0a6662384d9182509ae26e84d5181d077e0ef8011001a09ac036800305310a566f3824f04160a5214cc6790ca2313c0fb847b00ba379c127820b18420a560c9815b032e0a460af843284d7000c26d8c3283bf09ac0ef84db00da197433c826503020a420efc06d0cba19e40c0826503bd0a46147800304ee0fe418141df83be0a3e01e828d82560fe41e541df8256000c14681df18320fe414b833b17e10a3662784d5188d09de611829717f109ae13584db04ed09ae13584d504ef01b40c08cfa84d704ac00183f900da0f2c679804703be3004053cad3197a00ec0538c5483bf0fe418b81df06560a4a11ac05d1c3a0542117c60900e108561bc809106b908061b081e183620e3c089417183c2010407d838f0bd237ec1b085c5032e10dc0c9824f01c1050e0d485df028e023c1e3871081e7028402c81c4814306a40ee81db0cae02840a140598352177c07e81b700b20284079814302e20b820dbc147036e18920c0c1f70301078602081e083df160c2b541e19bf60a2408941d582be020401a418f862e010438f86410d5e0d8c25d83048303194433c870a82ff141410a405f86fe0d7c23b805e823310dc0f78544819f368426a8d98808f058c328865d026a0a2435840038006033c023806d0cf2137c0d484b90bbe093c6b58c85076e029c1098d3e819f000c036867907f2137c02381a90972177c1278cdd1ad6010407d83b702fe082c1098da71a7e07f4067409b83d6063c2cb815f0c2207b2001c2910006011c17e806d0232026c6b5865d1a2a2d440a880a71a7d04660238d6b008e34540238cdd00820fe407d817f0606018c036865d02a2002402382fd179634fc6d3811906be0d74048844f075d04660fe804716a20fe41bc818106c210dc227829303aa0c4c0638033006e01540bc811883030bf41c783af0bb6126c24f820b042e15d46d24177832e04ca0a8c163079901b61fc82b68007011c0a8806d008e0bf404d83c906fa05dc29b80031ad60fe411785371a2a0e7c0fb8009026e05840f0417787920df40238d9b09aa368a036c04700da054626c84df1b3501b60a8818109ae011c6b5804709ae337407d804107f214dc0bf835303ee05dc0368d3e82ef018c17e84d7008e369c0e5823516a20fe466e80fb02ee155c13b840b11fd05de26b8b511b4e05dc6d2406d87f2017410986751bee24746f68301017e01b46f4418182a214dc16c82dd077105de266817682ff09542604151808e054426c84dd09be36720a8c04702a20f640bf83f90522042c68b8d9d1ada337c365830301f6247400480bf03022f320fcc0fb05290546023817f07f20a440a88d171ada337c18180fb00122f340c080bf038f395448e86ab0d960a7a0c0c20b04260b0c6a0417f808e135426d8d9a82a3367416e826a828f05fc100404787f2051c18b827f0d5638b436881810016051c18b827f0d5638b402383f902a2137414983d3086e0f8c1af81c7074e07e2133cd5f03621ab20fccbe9171e023c0ea83c7018e06a4018817f0231071e26e8ca28303051c0b4c31704fe1aac71686a51bfe0fe417783630c5e0d7a0a3c04702a2137426c8181001605a40a3836082d30e3c0b482ce8303054426c84dd030205a61f18dd8828f2f7c1848c9a808f0a64005800107f205440968047051e10542c481f9062e09fc14986ab086e38b41b083d3071e0f8c1ed826701f6176c05d807500e208b40e480c3076618b41de81c70bba051c0b4426789ba33ea0fcc09307f20a64000842d0e2a0a3c2c985890016054426e84d9025a011c174828d059e0d8c1c7872506c20c4c18a8437068e03ec05f80bb01be0384060822d04ce030c255862908de222c0fc8be11afe1b841098d58868f136467942e987c60ba214cc09302a2137426c818107c60a641c78361086e0a4c18b82e99afe06e467a429983020f8c1fc8301053619f43528041086e37fc67a835f062e1b72147c3f90d5e1b4c212829882a305441e4422b87c639020a8c3f905fa054411582dd051e024c1b18047081a010407d82e907c610b40c082cf07a61c9438a800b071e))) (q (ReplayFast.packedGroup 6 0xa3a06bc0a909be00b40018cb0815304ac05482570187141c14140a987f202a42838129013604ac2698e530b820c52054c09b00063362046c08d032e077c219408d8326064412781b108f63874358402d87f2030c054802d02160234661804501ae111436486d302ae392470b8597001a00241c9847b049e064c0ca819703b210cc0af8b21183e2ee40848c72821700b41fc80c304b2394c71880d70b82033e14b8c5a805b030c04d802d011a34fc26d8d64811b0fe4109812904fa1abc3698301069a0f5a016c09b07f2030c01680d70d9637dc2e0808c8117033c26d84d71bad00b606180a9013601b4016820b0116023614b808c81170fe409580430726170414d82cf1c921aac004845f1caa19dc05e8de7083a07cc045402d852e0fe406180a9013604ac0ae815b02be00b472985c1011900b60d8808d008600b2046cca309b63212016c6ff07f20e4c2e0829b059e392435486ab001a002422f843d091a39540398721011a13c427985d7083600b2046c31d06360f9436d86d505ca12a415f808c818702a40018dc88153030c283812b1c3638b406b80a8821306ac38340d787f2170a054c1c7018602a428381f702de0834108812b0de237dc37985391c3638b40f586530b1205541fc827f07ae0c042e0831d063e110c21e834501ae066412d81090d12119405d40d78b8e10ca054c0c30a0e04ac1fc85e50186141c094809b0152330426b8cbc81530fe406181c701360a5c12c8e3102160f5c1ec83e107ba10f40548c8509ae326a054c5850e421af4729850700860e4c08385b906aa0c4c1b1836505f60c940548ad50a55030e0e38233046a000c6a880d70012071c119828d00060a5c12c8e530b0a38c413f830102160c7418d83e1192a1c841fc800301f602fc05d8397041a030c3218b71095909660fb86510cf20a5423d40d7851a08cc0e3812b0302394c2c28e310cbe1b3c1fc827f06020f5c18e831b063e121c06b839b017e02ec363820d0d3508ce12b84d7053106ce07d807500e206cc04641c78136071c12c850702560fe41198e1b0de61bc42eb85d31c5a14e46fb851f07ae0d1418042598006095c26d8dce84af026c0018d94849b084c0a8827d060a196c36985850cee0f5c05f80d9076d08ce1fc81eb1c361bc431185891c5a37dc39083d704fe0c04243845f063a0c6c12c41c7813604ac00181c70a0e0fe470d86f109a6188c7168df707ae09fc1808439069e10641c8810707ca0c9405486d8838f071c6e384d71b2d071e26a84db1b2503be68e84dd1b95026e1198011013603bc1f18d2509b2375418b81c681df026c1198011049a0c5c12b8293088a000c0778d1c84af08cc008809b04ae32d426c81b919e1095e67c84dd1969093612684d909ba375a126cd2709aa3482119c09b025608cc126831707f20a4c1398351085d093604d823304ae0f8c09583f90216173c718824d09a5095e0368045088a0fe40ab423384ae0c5c095800319d608cc13980410503353c14b8c9284e709cc13f425781de000c05083e3021638c40c08d1c81df000c26c84dd1b8606e46e540a19b8613546e5409b814203bc04d422b808a11142f180e881df01141b38507025609d2074c3e307550286077800f0142000c11584d901d206e461f422b8022000c68f40ef81d2000c621809b007a0dc4050812b045503a607784d90142000c0d484b90322093c0d8825701d206e46a642578352148c14b805881df000c68f82570143026c001828109b213746e38b75062e03bc007800b188a2f6c0d481470322148c050829305c2111c0fe8dd281df000c26e84d901de371a140c281000613546e7428180060a6414080111a3d0a0604d80ef82560b0418b82a70dfe19e418b828105e20bbc1ed83df06d6143427685d502560fe413f82930d561abc2208e55000a1c8406b80db095a02ec33f847f01dd0b0618b84d3054f394c13f429980063712119c3f90256084c13e83050da6161432f817587ae054e06b80be813704ac11984d909ba026c146836702a633d414c8c06813708cc09582a702a608cc15383670a0e136426e812b19ea0c5c0d484b902ea06441278c5d03620a5c04d8cc6854f136426e800319de06e46744299807e003c18b86408473003c17a42338256000c1198cb10a0e0d9c11c84d51972000c658815387c6054a11cc003196232cc18b817502520a3a119c257047204ac119828d800633b211cc003051a0fe411c42338a0e0d9c119428d99de1354674427d8bee1c12100c0fb0aba015c29e824f01be065421b820083bf192c3278ded0cee1ac4345847a83ab1284087418f852e2fda0b9c1731862136c624417389aa135c61a416998b20a5c661406d99e2135467c404f9a1e137c6b440038006013c036816909be35aa0b4c06d1a21000e0018093001a05a40368cd282d30fe40b4400380da000c6154169807a0ce209ac1630c261ac2027c06d012605cc007804f09b213541608d831a2633541b8819b007a0ffc2f4865f06260c642998651051a2f0a027c00f009e05a41608d7e809f003c04984dd009e0c5c13f86a50d5e37fc002827d007a0dc4668404f801e024c6868ccf1af6066c01e83710bd2197c1ff85330ca20c4c18c804f026a07545de417387f2000c5ff818f184e136426a8c0b02e630b20c7c003062e09fc3558e531c5a) (q (ReplayFast.packedGroup 6 0xac029802b05c614dc2708057009e347a015c02b00b213746e7405989ba02a402c80f50186003c0a9cc4f01e706a429180f3032103d61d2863703a1030e0958d651946071c67d40598152137409582970186003c5c78c4f01fe06fc02c40c3852e030a066c1d103c203fa061cb8f1946074407f838f0362044c67d40a9800613746de40898352148c02c406b8da61a8c33382f0809f0b8c29b84e107c601ac061804f001634145d8821304de0c141f885ea809f030c1f1805f009d01ae171853709c20f8c14b80c306960abc634805f80820ada02bc3e30006004403581f707e20fec0e681810576014436f82f106e20c4c1878b5b1b6230dc6d983c1034a1c5c6a2867b042614742fc4053996e0f8c001801100d60fc40c082bb00a20bc4189830f19c5014615d8e31033a1b7a015c09300a602240158d1f048e00dc6a88297002232545b78b71008203ec07f865f092217a40d882b50c121714089806f09a207d41c783b503d20c34142805701c20c4c1ed83df0882081201bc0031b5d00ae04980530112014404980c3006e00ac027cc69160e013a015c0fb0082018c17184e309c22c1c68281d10426071c1c7839d074608c4182800f0016029c1dd83f70b0a304c5d8807500e2087431a80bf0362020469580c107e20654019825f066206d40154037852e31a427182e309c2010407d805f001e002c5838c131762074407f8215071e0e8c0d881bf0376029c03a848d0de60eec0fe82e1040605e40628037015e0cc407a405f81f6010415b84910bd202a42e28b0900be0f3c12880e08187000c68d405180a20222054c04106ea07e202fc5e90b8a0f7c1ed83f5079e030c06f837106d6021a028c171048e02a40288c75164a013a028c4e3052e05c400882e309c22b140e880ff073a0e8c0df81bb014e03342828ca700be00f45fb81ef03fa329417083fb042e080c0a980510b0a38c40ba4153852e2b1401e8bf703de329410b83fb032e08840c98675049e24740a981a080bf0a5c2718ac501fe06ec0df81d107460e7400882e309c2017c0e7818f04860dc413986510576041c11b8ba106260c3c019823f0402031c170843704b6131a139cac50c1e1a9c5d0815f0062031c06284c705c2113412dc5b304ba168a0e7c297158a07441ce83a3014e03fc0dd81bf00220b8c0f781fd194a0b841fd820300a238c408383d7174210dc062817906be00dc19881b480a3194433c860f0d4e19fc5d0815f049e03140c980af00a200c202fc297158a03fc0dd81bf03a20e8c00882e3032e066c110870317ee19e4170805f020e09045d080c7066205e401b40cd82e20a5c562801109c60b8c26981eb1c62165c11080cd06c60dc41af8bf7086e073c1eb83fb1949088614b8ac5032e066c0c98bf7049e07bc33f8ca48153091c0018d4b00060a5c6464089811202a2102c2fd010d071e109804101f6197c24886790dda1342044c0891a4613546944089800605c4044810509aa071c651420187e20c2c1eb80350d92057c1a441ef81fe06ec0df81d109aa073c1af81b50802160c0f785710c3e088416541718022010410080fb02e20adc24885e901c607c41ec891d0b8a02bc06080bb01720f3c0f480e0838f2e3c027410599362df402740899b6e13546de4053838e33b465b82e309c61384049825715c22b94029843704b60d8c1b8836f06d608146028c5b011233f4571801109c60b8c12381cf198902261fd821707ae1b2c716891d0862386c05e80bf0ac2158c2828105084617c4044425b80a610dc2718ae300220b8c0e88247074a331462d80c3007630140e78cfd07f6085c1eb81a10d961b2412784311c2e37fc0c98561046e065c27586a680a72b8c171836106be1c641d183a506c6029c62d8247198a03fc139830f04b633f420481e7042e12fc215838d04fa141467f859d0b4a154412780af0cfe014c33c803305762eac190823684fb0334103833c84e70d8c571801106260bbc32082bb0076134c60282a9036a059c1988baa84b70d8c5718011061610040da8c050486066c01d81450bc22eac70b86d6839f03b41ae839d0746029c02780ff037e06ec015835d07460e7421b83f108020f5c26381ad0da60fac226805f09de0f040c681f1039e031405742578006339a123c1630426054432a865b1c2e19dc3538207076d08ce2b882ad0c3d071e67984d519f503b61ad80ec83730cbc0cfc401061d05160cd85fa814f0b4c393402b861e0d741d1839d06be029c1208495035a113402d8405005615ac2a580ae814f0c3c1988247014d030e320866502ad029e25f858303de11542cd8554809f08141d2819e805b141c0a2400387f2030c26f84dd09b204b401680030126029c0278d670a0e386c71685c31991029e0538d7b0372360a053c1c7062e09fc35486b9014e077e6bc850706ce33540ecc04506ad071e6bf8d730a0e0d9c1158cce8187030c0168d808187000c061802d1a1632ac1fc8507012617920ccc50709aa135c6898d09028b0d9c115410f811e382c03c81950942042e152810e8187042c09380c3000600b46bb410b805a334a084ccd509aa333a054cdcf09aa371204dc363028900b601680a90136035e26f8d24813702a404d8d9e815304ac06b80c3005a02a400184df1a3d035e05484df07f200b409580d70a0e04a42698e530b82) (ReplayFast.packedGroup 6 0x13c0218093000a17a436985c5015a111407d85c301c20fc41278311071e02ac08940518056000c6dc404f80560144030804f001e002c6208bd700c6043c649406380c635d40d484b90112064412780a51a9d013e015805100c233ac6ba8093025a000c6d680ef07c6013c035859705020c2410980050d8a036c1db404f80a204b4015806101de0f8c0018dad0126013c67540618056018400780a101ea03cc62540a180c2002c007802b000630ec5e980a1021e322a050c063000635bc0d484b90112064412780a51a91018603080f50056026c0508c7b0056018407a8c5901e60b745fa40a180c2026c035809301ea00ac0278005007603cc601409b89ba00ac1f18ddc80c3000c01584dd1b76018464584d91b6a33946b783e3052e352410982b7060a00f415d8c3b01a60bcc0d4809b17a501860158003012613746dd83e301523392028c06100a1014e0dd805280c300440158d2480a300ac0288061019a028463280ef07c601ac2cb85f71a160a5c1328d008143014403080cd005635d4140824701420f8c03580fd83ee0f02067c1790b5d033601580f51939021e09182d102420b5c359406180c200ac6e4406180a201840158cb5160607440498d0f071e071c08980871a0502b60158cf6810f06c407f406180563604093802b02e233da028c02b0006021c0308dad018600ac0018d6f0056000c68c80510159030e01580031ade0f8c01580ad8006322c68c8dbb052e13546a482471b690186015800300c236b2043c00300223462030c0930056000c68c8d6f02e23392028c0510301014e0df8262805b19740a7402b818600ac01685071aed013e38f806a805b018401584dd0186014c027808719a600b46bb40879af2033466a404f809e030c049806109ba00ac1f182ff1af233540ef8367008a1ae4136863f001e2f0c0878c2c809f018401580c30126014c031804f010e333402080f304723092027c0c30126014c03084dd005635e466a81df06ce011422280fb0d76013c29e800f01c202b461640c380a603d4049806109ba00ac0798cd318fa361461583e3018503361b3844503b21ad435d8dff1c5a0bb433283d08187003c05440ad849e12e2043c3e306ce021a054c0410e3e0a7c7204061805602a403083670a0e024c0618caa8153004403083670a0e02a407e80ac81230efc04840ad8056334a054c011024e01841b385070056000c1368cca80c300ac688802b1aee0044029809300c200ac07a80a9008e197c669804118f902a60158d3300a600440158cd301ea024c59f80cd18f9027602f844f089a0902030c02b00c2141c1b380a900220272054ccab0332343204ec09304da32ac0568108812f0274137406180560b8c029806109c202a404b801100160b9c1758cab1a162bcc5d681d1073a0e8c1d280a706661fbc63080fb123d025e049802b00a6018405483711b0a0f8c035828519a61c7c098809717dd02a601580a900223442054c09305c600ac029806109c236141f182f30b9e0a1434f83f11c5a09bc18783d506260cbc21b80cf01520474098c3a51aed04760498c79156e017c17e8bee819f024c6668cab174a2b3c1d2805f18a605145ff40a980821902030c4d51af9014e0018d71005700ac1b3850700a6137409480a900c2033c02284450456076407e86bb001e14f433b8e2d04ee170c25c824f01c202dc1db4061815200ac283836700a6137409580630086013c030800f07c6054a054c02b0a0e0d9c02980a90456095a087c143021d021e02180618bfe0fc4187831106260e3c2e4405380560d9c283812b0252014c08e8011010e01846544087825600ac1b38507023a00440298297010e3144030c44500c1021e01583670a0e0474008800f0002014c5848b07196e03fc22281d902da03ec0d886b70d6a1aec18986091bfe14f4037807505da038406f83b5072a0f6c1ef8251010d0476029802b0a0e04a41b3812b009e03f4067c0cf198903f60ec816d0d6a0c4c32240538056141c09483670256000c08e80fd0086014c0088275195d04761b3850700060a5c0618cbe81fb0d9c2838c570187011413a40538056141c095804305e9013e02185ec8057013c029802b001e002c6218bd9035203cc0a18190806f064412782de8057030c01583e300a600dc0358597025635441098005076e0c1467680db0d89030e01583e300a600dc035829719da052464a405f86c206d41af405788020cc41874053809e136401583e300a603d407e805f001e002c0798c47180a03d426c8bf71552308407d81d104260e3c151839d07460c143f780a707ee1614718892f017e0f5429283f307ea10ec02b405f809e014c07a802b07c603cc061805f05ba2fda07ec04f00a603d408e800f0016022407e8aa9173a09ac07f411d809e03f402980f500560f8c09580890186017c08e8ac517ee03fc01e81bf05722e840db8131070d047601583e300be013c26c82dd17e5030e01583e318b60ba46024053809e00ac1f185370006014c12b80c3001e002c02c8213060a09847188dc107aa2d9461e8bd503fa10dc0d4814703961c440c840c380560f8c02c8213060a0aec718819d05e501660018d4a80af000407d80710c6a06cc03a811d03920ecc14582bd0a55014e0278003052e095c029800f011230f2029c02b07c6000c02f8c8c809f)))) (q (q (ReplayFast.packedGroup 6 0x6e006803b032e054a00ac00d02a5004600d82c9002200542658125099e0b6c09184df038a0d040c8813d0061006e164801105b600540e28191009e0bdc24140118022005e26a801a80230c3400a84bd099e0eb4008801f0416005409281210dce002c00b8a6f156e2aec26f84db02222acc564859f020e096200bc30f07e2002c186838f024a048400b805115a60444010859f0055005e16d8001003a005c53c81b109be08f200ec0090032007407d8ad309be2b3200ec125023e048c3d4801d0f21008655b8051159d007e00882d7024a0b6c091815b003e00cc0c5401f8d2e137c16b82db0316132c09084c5024604fc34880ae802f29bc2138a708023005416b8125023e0b2409180170072007c111802114ee29d45378a7d14e6084c0b1823511b61ebc544806509b60c8c0088a788043007c00b8027002e02d416b82c90446008428d8b3f05ae0b2411180b509960b4426782db004a2c745788321162a136c2258b29041214d40fb895309ca2552010c12502460082012c125023e084c01288db0f5e01a44ac4027816a005416b81250592048c55a8223156e084c010c29d0f5e00843fe401f802a137c0928123002e00e4016803f009a019c013801e80cf002c53c402782ca009a026c00b157500fe0058b48804f005c013402d824a048432b800b1539009e092811f0246001c04187a50f2602c4016401785ae049416d81230066062200ac125002a048c00b85cd0047002c5a8401f80162c5200bc017002a049408f869509960b5c26782db024619a40c384df00cd005e00a8017024a048c19b8032802f135400a84cb024a131409183ef010e060c0184015824a047c34a8a85002a18dc03d80790362005c26b82d70592088c5928125099e131416d8123167e084c00f84d9030a0e0c012816115f22c0c1b380fd108600843db401f842613545ba8de90cb619dc02e84d915f9005e092811f0d2a2c94092811f0d2a2a1400a863700f201ec1c78023016a0b5c16d81890362005c0128af300122ce400f8af2804b0b5c092811f0592048c10982230ffa236c3d780b300422574185829c803f1bdc09a4017816a06c400b8b6b003e2a8a00bc2d7023e04841648017152600241118a9b04260c8c54888db0196226a00bc1b1000e005c57e8135032e03bc59a4017800e06c400b4023899e0b6c16b8189024a0484262865707122c9401384df00462de41908b4c8047137c0928123016e2dac551803f000e0da40268023004a1e5a05bc32116a1009e0d8802716f901361918b38804f0494090865702ca053432e857b0d7a009c5b78aa9007e141c2e54027824a048432b84cb099e131426f8341070a22744b78aa5000e0134013401f800e005e01f80b6802b00545428125023e1a5416b82db002e0c6400f84d7162a13640c28af902c20b5c16882db059205f4061401f950a005400b8125023e1a5426584bd05ae0b6c0c4801f080e030e1fc812502461ec40108808803f132c25e8023004a101c092812307f21e6200bc01f0186005c25e80d48187049408f869505ae0b24111401f8996133c1554015824a047c34a8b191666084c00a801f049e05b470f4015824a047c34a8b19150a2ccc10982d70592088c16d827b0186197408d8b4709ae062400a811c8187049408f869516322ccc109864701862d720b6c1b100f1030e10984d902da030c57d416d89b2135457d805d16d105a62838062822f2a840068afa816f05346f68130816b02d408b8b1c816b05840b28afe8127047430b402b82ae047421b86790056007a00dc4d909ae013a00bc11f0246005c42087e3016e217a00bc01713aa02cc4824017816a02c44904015824a048c00b87af002a1ff200bc1250246006c00b8794805b024c01640fd812603f2025c09300950146049805082a7024c6fd414f81261c7a0a4c093058d051e0498e02828b024c1cc41438126188a098c093092104ae04981ea824f024c378411d8126197a002c0930009044e04981128237024c30c411782ce059457840859c621af4042410f87ce0fa4263410d89361022084c15b03b60572016c359005901b6020806c819b0fec06680be80fb01e40ea807c81fb07fc1fe40f3824e0512077c213006d03a60208c7481c310dc06f40d380823252066c91d0d960f5a061c1610cea19cc6f68e1702960a2430540ad8ade1582055c117023602e2054c4450565029622286d30d7e19bc1594037806e064a050c0fb09a1012e2698e310b861114022804a8137057c044c0c1027501ae0fb806a80db03ec070406b8256041c6fd86790e11018e6e485091bc1012e1f8804b0621014602080fb00a21572030c2330ad5014672a80be805308ec014404f82461314168812105ae132c1f786b28057093c1db400f87520e84263400b8056013c02880610016003c031806b011203a4718806c81133164601810f175101ae015804f00a201ac030800f000233dc22280fb0432093c25c8c4a80d70f8c031c02b00a2003c005806109ba2f946268d83021e06a425c808904ce0642030c02b00a20044692405180a2013c0158093021a33da028c09b00c201441f1806b0126013c015810d196a03f4668405180a2013c0158063008a024c32f806d993a0a5c6c083091ab9018e65a8cd102d2091c03640618126013c015800319ca0434061805180a2) (q (ReplayFast.packedGroup 6 0x6c4011401980560c4401283f1005a002c66e802300660454021800b01f6111400983d702ae1b2c36686090b8a01bc06f801900922f2c01d8c32809719d432581ed040e04ca01dc1b1037606fc0378081078e033c00f4033852e00ec0058cbd0076002c0198d3d0a0e000c0258d38807700ec0058d9e807700cc2838129002500ce01580f5005b002c6ca402b8016000c6c6401b81da041c3284013801635aa007c00b001e043c26c8d14801f003c10b821304220834105810f09aa002c001801b00260b0c69c8d3d1a822c5c5898d4308e60ccc13781f703720e3c1f8802b0d961b2436986091c2e165c1e081ed000200341278c19032a064c65e81b1032e0944219815f02d6189c0e9807318dd00ae00580031a720f5c21b8cbd0b8634ec07a803318de306402080158336005200dc00f042e084c105810f0016000c015808b0036362a015c00f042e084c105810f0016000c015801b178a364469c84cd02b605740848297006a13dc0df8c81007615b406a801f185e07f410f401b83ee002c0168bb5179e056c0ae8109052e133427b81bf173e15b406a801f043e07f4381801b173500b60fb800b005a32f401a80450082045a01ac00900d500b600483c10da6002c0ad815d0212057c27b84f902f606fc09b830d061e007c328864f07e2041c33b83d703da10dc06d824f03260a1c2d18ce10c3e15b2015c20b021e135400580031b1e2f346a08da902b6057408482970372133427b84f909ea06fc64384a30ada0c3400f861f00ca0e3c0fe870302e60a1c034808301e602c43cd85170f39003e07f810f016e00ac26a800b001e00b40d88191032a065c12783b70cea19cc48e8e17006a01541f8826f1795015605f805501f62e7a02ac0bd017e030407d813b0522321a01accdf174e10cc137815f07e2022405e402d89aa002c016809704de0fc401a8cdf197a18ac33a891d1bda015201ac26f07e2135404b800b03ca00d448e8ded014231bc02ac14b013602f201ac4d5001619d436583b70c560f5c1278dab086e00d40c985a3014e0d7a016c00b179a2e9c5cf810d0c55003e015800b01ea01540078ba717922f1c014c5070095003e0e18473066609bc03b83f1076200a406080c7018a13dc075800f013a00b42b6861f04ba16d42d1843706da0f5a02ac4d9001606440ca8279179611cc02a83a9035e042c0f1807880ab023c03e82a500f100ae26a800b0006362c66b8d8f178a18ac33a86790c1224742c3802b001a30bc02a8c81011e0ec41e380c1018a02e401680f900f10156000800b000603ec31a80c107620204038806f071e06c40c8819500aa093c1ae806d088a3622015c00b000607dc2fc807f032e066c0af8191185e00ac6408041012500ae015808f078d02de07f810f09aa002c0018009016e335c6c781f70bf2024c03f8197008205840c88c81038234e205bc0ff0012043c00580b70116336c0fb85f90126065c02080450322320c0e0811a816f002426a80b70a0e03f40a480a481fb00240058cdf03ee17e4049807f032e010c0b0819118aa070465e40b78012135400580fd016e337c65e81f704d102de26a80fd023607dc05b411b8012002c049807f0082058408bcc6f01ea34ea07ec00900160a5c01181b1022a03f466e41158016321207ec04101f903fe08784d901fd03f6050813081c302bc07e80e301c20d7a087c00b1b35043605086748063064c018813d099103fe0058d1481fb089405740f185aa0b340d7821a81df07dc076c167001204da015c1bd0055014e096805280d3001c0344065893e0192072c34302d103562b8849d0ad903360058cdc8197006403740c3978631fc0418c2c816f002c6d140b5892e11341ce8020816707dc0cd847b001a17ca050c041014101f6047807c814f11f43004053814e014c5dd40a782c2058c5ef401d873a0072013c37b06ee0e8c013819f00410276187810d061900be187802f02b5019e1e28066812b03ec1f680bf0b121c72043c4db09ae039203dc217019901a601d8083045e04c2032c3c50486019c0ee82b100c9019e03b824a80cb101422481c500bf07f402640539aae059c68240058012001201acd97088a337a014c33300690046008802880a30044087404f802203b2026c01100a5003e008800e807f0044053403980220272019c01100bd00c6008838a805b0044388402b80221c1a013c0110229009600881d08047004407f40218022131a00fc01105c100761bb835c802f025407885d88023004401184d709be0494091801d02b600c4105801f002e2cfa00fc02309b62e3a00bcb07002e07dc2fc807f032e177c00f81671546066c5bc401f94d6066c540401d8006008c26b84df05ae049416d8123031617345b240118046135c26d800300222d9200bc01d002e008c33684db05f2021a00ec121024a195c00bc017003a137c011401d8046132c25e8125023e048c00f800d00122a8c53585cd0dce101c08b831307f209fc35286ab0a5a395400e87ab017e1fac116802102be00c2010c4f109e60ef40eb842307650076092801f001a002453582d705b6047c33481870d2a0074547401f8046132c25e82d7024a0b4416d82c9024619640038a730b9a101c08b83f9003e0b5c16d866900421b8c0c34021956603ec566401f824a047c09087ab0092223a00ec0fb1521) (ReplayFast.packedGroup 6 0x4043e040199362232c43e81010f85005e003830d061e126c150845309b6004c50b87bd138e285429d80c2802711146bb400d99a6002e00384db001a33ec009800b004606c414b800f001a001c26d8017002a0e3c18883f11b9e2fa401c84450012055a00bc00b004606c414b800f000e136c0068025071e0056651803b17d100460138006801b003400384d719e6004401a800b052e003400384d70082326a008c00b052e004c007800d06e6001a007c017000e0cb4389830d09360062006c037001607dc009800d052e001c26f84db04e200c40178039004606fc721801b007a03ec00a802d001e2f64621804d0056004201ecba1192a0cb43724039808a034a018c00b052e004c01181b1006e003c01c8025002e0e3c0188ca517d600ee0048112807300c46e8400f801607dc0068507001d009e00e80250746009c01f835f05f60ca405a4037802607dc005800709b6137c14b8271006233f40178c5b000e33b4021801b17560cb4389830d080600660fd83ad05f60f1404f85cc801b33dc00981f70016001c26d84df00320a5c1388023037e390c0178037008a111464e801b01f62f8c0168901009a003404c81fd189500de00580130032001c26f84db03ee0a5c138802f0046324c020800f005a00d4031800d17ae017c620402f800e007401283a3004e00fc1af82fb06520c2c05a81ad00c2021c057401980160a5c0188013003200bc6508041002e00d45f340318af20fec10b80ad0c7500be009800b1b9a324c01182170c7606c40864019888a377c00c8c9c8027002c14b8012801700c40058163011a00ba005c05900163312010c507000e050c2fe8144801700bc01880210c5619cc70b80ef006e00bc010862b0cf2002c6a880338a0e01142228084804300bc005803103ee001c10b8021002a0fc418783110e361c4c17b8329007600c401780f506be00cc0d684ef17310086018802f03ee002c01c8015004200ee6a8804500362eea010c007065a1c4c186838f0936083c6a9805718360244028802107020bea00ac03d002900e6017803101ea00cc01bc017177500ce0fb80e90035005e003801d004a0e8c01f80f5065a0bec1be837b002e14bc0104031805e002c00384d7000600c46a38cc1006600dc10b8d5b006a2edc1968713061a0fc4201838f041e353400e803f004e0bea01bc031000e135c66080330006351c01781f70c5619d433c891d020e2edc196871307e2024c0068c1d017e02f407d80c1048a31c2019c00709ae000c6a380450082353407a8c70806300bc02e8597001600c401980390a0e029401b4039800e135c6e24033805e017433a86090cf2084c018800709ae000c01983f10072010407d803b023a041c0068bd118721ba4048837d071e0cd41af8071035a0204088403b805e07dc00384d70e26014c5ef800900fd00e600384d7020a00de00384d7000636da019c031005e017433a891d042602fc33c8e310016001c26b83d7086e03641af80b306fa311a018c00709ae33ca017c02f000e136c26b8dd8805f001c26d8d65005e001c26d8cfa805f058c005800709b6000c0a88213049a197432a865b07e20fec1f985850a5a19dc0558de7076e07cc0fa8253005e0c4c1878dbc805f13cc27885d50afa149c073400b8016001c26d8ddc8017001c00181f7001608d46a48cc3006218ec23d8d61049e09546b18193032e00cc328864f1c6215cc01783d9006e2ee400d80450082353c07a8c72806f0cb438982fb061a0fc401385c31a9d00ce00380031a9203b409c8133177200340af832d0e26015c60f830d093600e43138091075900c60058235000e330c0018d4903ee19d433c8673123a38c470b80ed17720cb4389830d07e20f5c2e184371a9e03d41af8c73004e03ec02a8d60805f04641ea400b800e135c6aa800709ae000c6da805d042619d433c891d1c6233c4017810717ba1c4c1f880bf0b8603ec005402f800e135c02280410017002c6e14013800e136c0018ce71b7a323407d81f7008200b40098dbf0c76179c02a40138006001c26d8dbd19ce3234020803517aa07dc07d800d187a00ac009864b0c9e182433b803b082211ea016c11d056900ae0cb812f0322012c304803a8027001c26f84db04e204cc0af8159020601347218011835623b2007c12b02de0554329820b049e056c0c9815f02ed002e00384d7000636d407a8c98800f001c0078012800f004c00580110016000c6c68007001634540b18033022a002c66e821302a203ec0208d9f0cba37b4191817f0b0a041c093800d1b4e01545e585071866369402b80391b29006607d807a800f001c0058011802234fa003c4e3019a001c019811501f6084c18480370b0a05040d181a9034e04f431a80bf01820fc40648495097e0f0c07b40078066045402082130016000c18480370b0a04740d181a9027a18d461780c1000e03245e240118026002c6cf800b005600640248cdd0016008c0d881bf037600cc08a804101f6044c03a860d0c12395429e86770d6e01546d28069005a0e741d1803f0022093c37581ed076e037422381f10416038c6d3815b015e0974124801e80230e74019811501f6010401181bf0016064c018801100ca345406080090c6a02ec5e5820b07e200ba034c507015101961d1803f01c101561fd8217017d01261c780198032))) (q (ReplayFast.packedGroup 4 0x3ec68f8507014a1054065814e801b001c26f8001196d0026003800109be32dc00480fb00170014000800709be31a401480f51a3d0026003800109be001426d8d051a52084c01482611a3e34b418280110b0a087469540058002035c00340018002000c0058d708003000400680050026002c6c08047023a00cc0208d7701ea31f2000c00b0002002400a800f178100560038d81002a0cb45e0401581ea0c3c18683f1071e00846bb4005800a002c69940138016001c26b8d7c800b003414b800b000e003c00982f7064e0ca400a8d811aee00e45e08507000a029200ac297001e008c0df81bb000e137c26d827109ae0094017835f044e02d40d6801f09de03c2009c297001e008c0df81bb000e137c26d827109ae0c3c186849b00260074017803f044e02740f382fb003e12fc1be804f0cc203c2009c023052e003c1868067071e0c3c24d800d0016001c26f82a103f6114c17d80a300b6004c00a818d0e460a1c2d180191aed005614b8023036200341878007061a126c0fd82fb001e019c051805b0026027c1508453071e06fc0dd84df09b609c40058193049e006c00c87030cc2007c068822908a2005400b401b8dd631e200cc04501ca051a009c00b0025005600c801b002a22a441e87b30202267a00ac53b0029006e4d7887b1192) (q (ReplayFast.packedGroup 1 0x16000800709b6135c26f8d291a4600340028d2b042e002c1fd8094800b003400384df09b600040048005052e008c007827118d206c45d8802f0082) (ReplayFast.packedGroup 0 0x1c26f800300023442001c003000a001c26f80011a35))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23842 : (runProg 6 (evenMask 217) (s23842,get4 s23842 0) p23842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h41 h50 h51 h55 h57 h69 h73 h74 h75 h85 h114 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s23842 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4942,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u74 Z1347 74),Z5748,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2223,(R Z6936 u77 77),Z2223,Z2223⟩,Z3339⟩,⟨⟨Z353,Z5056,Z353,Z353⟩,⟨(R u96 Z1557 96),(R Z6010 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2390 112),Z7128,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3572⟩,⟨⟨Z739,Z5242,Z739,Z739⟩,⟨(R (R Z1786 u33 33) u51 51),Z6380,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2674,Z7493,Z2674,Z2674⟩,Z3810⟩,⟨⟨Z1030,Z5388,Z1030,Z1030⟩,⟨Z1968,Z6664,Z1968,Z1968⟩,⟨Z3078,(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),Z3078,Z3078⟩,Z4617⟩⟩,⟨⟨⟨Z159,Z4968,Z159,Z159⟩,⟨Z1395,Z5788,Z1395,Z1395⟩,⟨(R u48 Z2260 48),(R (R Z6967 u55 55) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3427⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5083,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u96 Z1599 96),Z6066,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2436 112),(R Z7165 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3639⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5271,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1834,(R Z6430 u118 118),Z1834,Z1834⟩,⟨(R Z2757 u50 50),(R Z7552 u118 118),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3859⟩,⟨⟨Z1121,Z5453,Z1121,Z1121⟩,⟨Z2010,(R (R Z6744 u55 55) u119 119),Z2010,Z2010⟩,⟨(R Z3155 u117 117),(R Z7760 u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4757⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4992,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1446 96),Z5837,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u41 Z2308 41),(R Z7011 u118 118),(R u41 Z2308 41),(R u41 Z2308 41)⟩,Z3454⟩,⟨⟨Z565,Z5160,Z565,Z565⟩,⟨(R u32 Z1642 32),Z6146,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2478 112),(R Z7417 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3675⟩,⟨⟨(R u114 Z927 114),Z5319,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1870,(R (R (R Z6520 u55 55) u89 89) u119 119),Z1870,Z1870⟩,⟨(R (R Z2968 u50 50) u57 57),Z7594,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3881⟩,⟨⟨(R u85 Z1186 85),Z5586,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2061 112),(R (R (R Z6835 u55 55) u89 89) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3234,(R (R Z7793 u55 55) u119 119),Z3234,Z3234⟩,Z4895⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5018,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5871,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2351 48),(R Z7084 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3510⟩,⟨⟨(R Z644 u9 9),Z5199,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1658 96),(R (R (R Z6333 u55 55) u77 77) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R u114 Z2574 114) u118 118),(R Z7451 u77 77),(R (R u114 Z2574 114) u118 118),(R (R u114 Z2574 114) u118 118)⟩,Z3758⟩,⟨⟨Z992,Z5360,Z992,Z992⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6582 u118 118),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7625 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4245⟩,⟨⟨(R u96 Z1238 96),Z5695,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u41 Z2142 41),Z6871,(R u41 Z2142 41),(R u41 Z2142 41)⟩,⟨Z3317,(R (R (R Z7845 u55 55) u118 118) u119 119),Z3317,Z3317⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4946,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1355 u89 89),Z5752,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6946,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3384⟩,⟨⟨Z377,Z5062,Z377,Z377⟩,⟨(R u96 Z1561 96),Z6018,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),Z7137,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3595⟩,⟨⟨Z748,Z5257,Z748,Z748⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6387 u55 55) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2698 49),(R Z7512 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3829⟩,⟨⟨Z1040,Z5397,Z1040,Z1040⟩,⟨(R Z1974 u118 118),(R Z6684 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3104,Z7733,Z3104,Z3104⟩,Z4709⟩⟩,⟨⟨⟨Z184,Z4972,Z184,Z184⟩,⟨Z1413,Z5809,Z1413,Z1413⟩,⟨(R u112 Z2274 112),(R (R Z6987 u89 89) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3433⟩,⟨⟨(R u74 Z498 74),Z5122,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1603 96),(R (R Z6086 u55 55) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2462 48),(R Z7398 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5280,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1846,Z6438,Z1846,Z1846⟩,⟨(R Z2864 u55 55),(R (R Z7561 u55 55) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3863⟩,⟨⟨(R u85 Z1127 85),Z5476,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2021,(R (R Z6788 u77 77) u118 118),Z2021,Z2021⟩,⟨Z3163,Z7766,Z3163,Z3163⟩,Z4774⟩⟩,⟨⟨⟨Z258,Z4996,Z258,Z258⟩,⟨(R u96 Z1456 96),Z5852,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2315,Z7024,Z2315,Z2315⟩,Z3488⟩,⟨⟨(R Z616 u75 75),Z5184,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1646 96),Z6158,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2482 112),(R (R Z7434 u77 77) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3697⟩,⟨⟨(R Z957 u3 3),Z5334,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1880,Z6546,Z1880,Z1880⟩,⟨Z2985,(R Z7600 u118 118),Z2985,Z2985⟩,Z3981⟩,⟨⟨(R u32 Z1209 32),Z5621,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),(R Z6843 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3260,(R (R (R Z7808 u55 55) u118 118) u119 119),Z3260,Z3260⟩,Z4904⟩⟩,⟨⟨⟨Z309,Z5029,Z309,Z309⟩,⟨(R u32 Z1523 32),Z5942,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2361 48),(R (R Z7091 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3530⟩,⟨⟨(R Z692 u10 10),Z5203,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1727,(R Z6338 u77 77),Z1727,Z1727⟩,⟨Z2647,(R Z7462 u77 77),Z2647,Z2647⟩,Z3762⟩,⟨⟨Z1010,Z5368,Z1010,Z1010⟩,⟨Z1934,Z6590,Z1934,Z1934⟩,⟨Z3035,(R (R Z7692 u89 89) u118 118),Z3035,Z3035⟩,Z4337⟩,⟨⟨Z1255,Z5706,Z1255,Z1255⟩,⟨(R u74 Z2180 74),(R (R Z6878 u55 55) u119 119),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3321,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4950,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u11 Z1372 11),Z5775,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨Z2242,(R Z6954 u118 118),Z2242,Z2242⟩,Z3390⟩,⟨⟨Z392,Z5068,Z392,Z392⟩,⟨(R u32 Z1575 32),(R Z6042 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),Z7144,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3616⟩,⟨⟨(R Z774 u77 77),Z5262,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6408 u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2742,(R (R (R Z7518 u55 55) u89 89) u119 119),Z2742,Z2742⟩,Z3842⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5405,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1978,(R (R Z6692 u55 55) u119 119),Z1978,Z1978⟩,⟨Z3109,Z7739,Z3109,Z3109⟩,Z4734⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4977,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),Z5813,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2285 112),Z6995,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3439⟩,⟨⟨(R u11 Z518 11),Z5141,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1607 96),(R Z6110 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2467 48),(R Z7403 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3654⟩,⟨⟨Z897,Z5298,Z897,Z897⟩,⟨Z1853,(R Z6496 u89 89),Z1853,Z1853⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7583 u89 89) u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3869⟩,⟨⟨Z1148,Z5501,Z1148,Z1148⟩,⟨(R u48 Z2035 48),(R (R Z6802 u55 55) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3184,Z7774,Z3184,Z3184⟩,Z4793⟩⟩,⟨⟨⟨Z287,Z5001,Z287,Z287⟩,⟨Z1472,Z5862,Z1472,Z1472⟩,⟨(R Z2342 u105 105),(R Z7068 u77 77),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3495⟩,⟨⟨Z626,Z5191,Z626,Z626⟩,⟨(R u96 Z1650 96),(R (R Z6308 u77 77) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z7439 u77 77) u89 89) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3704⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5346,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1891,(R (R Z6554 u55 55) u119 119),Z1891,Z1891⟩,⟨(R u114 Z2990 114),(R (R Z7608 u55 55) u119 119),(R u114 Z2990 114),(R u114 Z2990 114)⟩,Z4033⟩,⟨⟨(R u32 Z1216 32),Z5652,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),Z6850,(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7813 u55 55) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4911⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5034,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1533 32),(R Z5970 u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2375 112),Z7101,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3539⟩,⟨⟨(R Z697 u10 10),Z5212,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6350,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7474 u77 77) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3767⟩,⟨⟨Z1017,Z5374,Z1017,Z1017⟩,⟨Z1943,(R (R Z6615 u55 55) u119 119),Z1943,Z1943⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R (R Z7701 u55 55) u89 89) u119 119),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4365⟩,⟨⟨Z1307,Z5724,Z1307,Z1307⟩,⟨Z2189,Z6891,Z2189,Z2189⟩,Z3325,Z4934⟩⟩⟩,⟨⟨⟨⟨Z154,Z4958,Z154,Z154⟩,⟨(R u11 Z1377 11),Z5784,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨(R u48 Z2253 48),Z6961,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3397⟩,⟨⟨Z405,Z5072,Z405,Z405⟩,⟨(R u32 Z1579 32),Z6050,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2431 112),(R Z7158 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5266,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,Z6414,Z1822,Z1822⟩,⟨Z2749,(R Z7534 u118 118),Z2749,Z2749⟩,Z3852⟩,⟨⟨Z1113,Z5414,Z1113,Z1113⟩,⟨(R Z1998 u55 55),Z6718,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z3130 u57 57),(R Z7754 u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4745⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4983,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1432 32),Z5823,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u41 Z2300 41),Z7003,(R u41 Z2300 41),(R u41 Z2300 41)⟩,Z3447⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z5146,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u32 Z1632 32),(R Z6128 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2474 112),(R Z7408 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3665⟩,⟨⟨(R Z908 u50 50),Z5306,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1864,(R Z6510 u89 89),Z1864,Z1864⟩,⟨Z2958,Z7588,Z2958,Z2958⟩,Z3877⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5507,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u48 Z2047 48),(R Z6813 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3207,(R (R (R Z7787 u55 55) u118 118) u119 119),Z3207,Z3207⟩,Z4848⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5007,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1489,Z5867,Z1489,Z1489⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z7077 u77 77) u118 118),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3501⟩,⟨⟨Z634,Z5195,Z634,Z634⟩,⟨(R u96 Z1654 96),(R Z6314 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u114 (R u113 Z2552 113) 114),(R Z7445 u77 77),(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,Z3712⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5355,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1897 u33 33),Z6568,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z3005,Z7620,Z3005,Z3005⟩,Z4173⟩,⟨⟨(R u96 Z1229 96),Z5679,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R (R Z6859 u55 55) u119 119),Z2136,Z2136⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7837 u55 55) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4922⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5046,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1547 96),Z5990,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2385 112),(R Z7120 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3560⟩,⟨⟨Z724,Z5230,Z724,Z724⟩,⟨(R u114 Z1755 114),Z6362,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2670 114),(R (R Z7480 u77 77) u118 118),(R u114 Z2670 114),(R u114 Z2670 114)⟩,Z3774⟩,⟨⟨Z1023,Z5379,Z1023,Z1023⟩,⟨Z1954,(R Z6654 u118 118),Z1954,Z1954⟩,⟨Z3054,(R Z7709 u89 89),Z3054,Z3054⟩,Z4505⟩,⟨⟨(R Z1328 u10 10),Z5743,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u41 (R u11 Z2204 11) 41),Z6898,(R u41 (R u11 Z2204 11) 41),(R u41 (R u11 Z2204 11) 41)⟩,Z3331,Z4938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4943,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u74 Z1349 74),Z5749,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2232,(R (R Z6941 u77 77) u118 118),Z2232,Z2232⟩,Z3341⟩,⟨⟨Z354,Z5057,Z354,Z354⟩,⟨(R u96 Z1558 96),(R Z6012 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2401,(R Z7132 u118 118),Z2401,Z2401⟩,Z3574⟩,⟨⟨(R u11 Z741 11),Z5247,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6382 u118 118),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R Z2679 u115 115),(R Z7496 u118 118),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3813⟩,⟨⟨Z1031,Z5389,Z1031,Z1031⟩,⟨(R Z1971 u118 118),Z6670,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3081,(R (R Z7724 u89 89) u118 118),Z3081,Z3081⟩,Z4633⟩⟩,⟨⟨⟨Z160,Z4969,Z160,Z160⟩,⟨(R (R Z1407 u75 75) u89 89),Z5801,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2261 48),Z6968,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3428⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5087,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u96 Z1600 96),Z6078,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2456 48),(R (R Z7167 u55 55) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3641⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5272,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1843,(R Z6432 u118 118),Z1843,Z1843⟩,⟨(R Z2759 u50 50),(R (R Z7553 u55 55) u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3860⟩,⟨⟨(R u85 Z1122 85),Z5459,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2014,(R Z6779 u77 77),Z2014,Z2014⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7763 u55 55) u119 119),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z4763⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4993,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1450 96),Z5848,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u41 Z2312 41),(R (R Z7012 u55 55) u119 119),(R u41 Z2312 41),(R u41 Z2312 41)⟩,Z3455⟩,⟨⟨(R Z591 u10 10),Z5164,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1643 96),Z6148,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2479 112),(R (R Z7418 u77 77) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3677⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5328,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1871,(R Z6524 u89 89),Z1871,Z1871⟩,⟨(R (R Z2970 u50 50) u57 57),Z7595,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3882⟩,⟨⟨(R u85 Z1188 85),Z5597,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2064 112),(R Z6836 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3235 u55 55),(R Z7803 u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z4896⟩⟩,⟨⟨⟨Z300,Z5019,Z300,Z300⟩,⟨Z1519,Z5872,Z1519,Z1519⟩,⟨(R u48 Z2352 48),Z7086,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3512⟩,⟨⟨Z671,Z5200,Z671,Z671⟩,⟨Z1712,(R (R (R Z6334 u55 55) u77 77) u119 119),Z1712,Z1712⟩,⟨Z2628,(R Z7453 u77 77),Z2628,Z2628⟩,Z3759⟩,⟨⟨Z993,Z5362,Z993,Z993⟩,⟨Z1924,(R Z6584 u118 118),Z1924,Z1924⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7626 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4317⟩,⟨⟨(R u96 Z1241 96),Z5696,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u41 Z2144 41),(R (R (R Z6874 u55 55) u118 118) u119 119),(R u41 Z2144 41),(R u41 Z2144 41)⟩,Z3318,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,Z5757,Z1360,Z1360⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z6948 u89 89),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3385⟩,⟨⟨Z378,Z5063,Z378,Z378⟩,⟨Z1572,Z6020,Z1572,Z1572⟩,⟨(R u48 Z2405 48),(R Z7140 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3613⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5258,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1796,(R (R Z6388 u55 55) u119 119),Z1796,Z1796⟩,⟨Z2736,(R Z7514 u89 89),Z2736,Z2736⟩,Z3830⟩,⟨⟨Z1041,Z5401,Z1041,Z1041⟩,⟨(R Z1975 u118 118),(R Z6686 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3105,(R Z7736 u118 118),Z3105,Z3105⟩,Z4713⟩⟩,⟨⟨⟨Z185,Z4973,Z185,Z185⟩,⟨(R u32 Z1414 32),Z5810,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3434⟩,⟨⟨(R u74 Z501 74),Z5127,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1604 96),(R (R Z6088 u55 55) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2463 48),(R (R Z7400 u77 77) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5284,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1847,Z6440,Z1847,Z1847⟩,⟨(R Z2865 u55 55),(R (R Z7562 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3864⟩,⟨⟨(R u85 Z1129 85),Z5478,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2025,(R (R (R Z6789 u55 55) u77 77) u119 119),Z2025,Z2025⟩,⟨Z3175,Z7767,Z3175,Z3175⟩,Z4778⟩⟩,⟨⟨⟨Z261,Z4997,Z261,Z261⟩,⟨(R u96 Z1457 96),Z5857,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2319,(R (R (R Z7027 u55 55) u118 118) u119 119),Z2319,Z2319⟩,Z3489⟩,⟨⟨Z620,Z5185,Z620,Z620⟩,⟨(R u96 Z1647 96),Z6160,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2483 112),(R (R Z7435 u77 77) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3699⟩,⟨⟨(R Z958 u51 51),Z5340,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1881,Z6548,Z1881,Z1881⟩,⟨(R u114 Z2987 114),(R (R Z7601 u55 55) u119 119),(R u114 Z2987 114),(R u114 Z2987 114)⟩,Z3989⟩,⟨⟨(R u32 Z1210 32),Z5622,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),(R (R Z6844 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3261 u119 119),(R Z7809 u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩,Z4905⟩⟩,⟨⟨⟨Z310,Z5030,Z310,Z310⟩,⟨(R u32 Z1530 32),Z5954,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2362 48),Z7092,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3531⟩,⟨⟨(R Z693 u10 10),Z5205,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1730,(R Z6340 u77 77),Z1730,Z1730⟩,⟨Z2648,(R (R Z7463 u77 77) u118 118),Z2648,Z2648⟩,Z3763⟩,⟨⟨Z1014,Z5371,Z1014,Z1014⟩,⟨Z1936,Z6606,Z1936,Z1936⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R (R Z7693 u55 55) u89 89) u119 119),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4349⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5707,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u74 Z2181 74),(R (R Z6879 u55 55) u119 119),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3322,Z4931⟩⟩⟩,⟨⟨⟨⟨Z141,Z4951,Z141,Z141⟩,⟨(R u11 Z1374 11),Z5778,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R u48 Z2243 48),(R (R Z6955 u55 55) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3393⟩,⟨⟨Z400,Z5069,Z400,Z400⟩,⟨(R u32 Z1576 32),Z6046,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R Z7147 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3617⟩,⟨⟨(R Z775 u75 75),Z5263,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1818,Z6409,Z1818,Z1818⟩,⟨Z2743,(R Z7519 u89 89),Z2743,Z2743⟩,Z3847⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5410,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1990,(R (R Z6696 u55 55) u119 119),Z1990,Z1990⟩,⟨Z3115,Z7742,Z3115,Z3115⟩,Z4735⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4978,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1426 32),Z5814,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),(R (R Z6997 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3443⟩,⟨⟨(R u11 Z519 11),Z5143,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1608 96),Z6114,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2471 48),(R Z7405 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3656⟩,⟨⟨(R Z905 u50 50),Z5303,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1854,(R Z6498 u89 89),Z1854,Z1854⟩,⟨(R Z2891 u119 119),(R (R (R Z7584 u55 55) u89 89) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3874⟩,⟨⟨Z1154,Z5502,Z1154,Z1154⟩,⟨(R u48 Z2038 48),Z6803,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3190,Z7775,Z3190,Z3190⟩,Z4833⟩⟩,⟨⟨⟨Z288,Z5002,Z288,Z288⟩,⟨Z1478,Z5864,Z1478,Z1478⟩,⟨(R (R Z2343 u77 77) u105 105),(R (R Z7071 u77 77) u89 89),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3496⟩,⟨⟨Z627,Z5192,Z627,Z627⟩,⟨(R u96 Z1651 96),(R Z6310 u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3706⟩,⟨⟨Z967,Z5348,Z967,Z967⟩,⟨(R Z1892 u33 33),(R (R Z6556 u55 55) u119 119),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2991,Z7610,Z2991,Z2991⟩,Z4041⟩,⟨⟨(R u32 Z1218 32),Z5658,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R Z6851 u118 118),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7816,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4913⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5035,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1534 32),Z5974,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2376 112),(R Z7102 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3553⟩,⟨⟨(R u74 Z714 74),Z5217,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6358 u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7475 u55 55) u77 77) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3769⟩,⟨⟨Z1018,Z5375,Z1018,Z1018⟩,⟨Z1946,(R (R Z6616 u55 55) u119 119),Z1946,Z1946⟩,⟨(R Z3050 u115 115),(R Z7706 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4453⟩,⟨⟨Z1309,Z5727,Z1309,Z1309⟩,⟨(R u41 (R u11 Z2193 11) 41),Z6895,(R u41 (R u11 Z2193 11) 41),(R u41 (R u11 Z2193 11) 41)⟩,Z3326,Z4935⟩⟩⟩,⟨⟨⟨⟨Z155,Z4960,Z155,Z155⟩,⟨(R u11 Z1379 11),Z5785,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u48 Z2254 48),Z6963,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3399⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5076,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u32 Z1580 32),(R Z6058 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2432 112),(R (R Z7159 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5267,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1824,Z6416,Z1824,Z1824⟩,⟨Z2750,(R (R Z7535 u55 55) u119 119),Z2750,Z2750⟩,Z3854⟩,⟨⟨Z1114,Z5415,Z1114,Z1114⟩,⟨(R Z2001 u55 55),Z6721,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3134,(R (R Z7755 u55 55) u119 119),Z3134,Z3134⟩,Z4747⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4985,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1440 96),Z5826,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u41 Z2302 41),(R Z7004 u118 118),(R u41 Z2302 41),(R u41 Z2302 41)⟩,Z3449⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z5147,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u32 Z1635 32),Z6130,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2475 112),(R Z7410 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3666⟩,⟨⟨Z920,Z5309,Z920,Z920⟩,⟨Z1865,(R Z6512 u89 89),Z1865,Z1865⟩,⟨Z2959,Z7589,Z2959,Z2959⟩,Z3878⟩,⟨⟨(R u85 Z1175 85),Z5508,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2048 48),(R (R Z6814 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3208 u118 118),(R Z7788 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z4854⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5013,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1490 u21 21),Z5868,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2347 u77 77) u105 105),(R (R (R Z7078 u55 55) u77 77) u119 119),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3503⟩,⟨⟨Z638,Z5196,Z638,Z638⟩,⟨(R u96 Z1655 96),(R Z6326 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u114 (R u113 Z2556 113) 114),(R (R Z7448 u77 77) u118 118),(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,Z3715⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5356,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1899,Z6570,Z1899,Z1899⟩,⟨Z3006,Z7621,Z3006,Z3006⟩,Z4181⟩,⟨⟨(R u96 Z1232 96),Z5686,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u41 Z2138 41),Z6860,(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7839 u55 55) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4923⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5048,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),Z5992,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2387 112),(R (R Z7123 u89 89) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3561⟩,⟨⟨(R u11 Z735 11),Z5236,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6366,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2671,(R (R (R Z7483 u55 55) u77 77) u119 119),Z2671,Z2671⟩,Z3793⟩,⟨⟨Z1024,Z5380,Z1024,Z1024⟩,⟨Z1955,(R Z6656 u118 118),Z1955,Z1955⟩,⟨Z3074,(R (R Z7718 u89 89) u118 118),Z3074,Z3074⟩,Z4605⟩,⟨⟨Z1329,Z5744,Z1329,Z1329⟩,⟨(R u41 (R u11 Z2205 11) 41),(R Z6932 u77 77),(R u41 (R u11 Z2205 11) 41),(R u41 (R u11 Z2205 11) 41)⟩,Z3333,Z4939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z4944,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u74 Z1350 74),Z5750,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2236 u105 105),(R (R (R Z6942 u55 55) u77 77) u119 119),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3357⟩,⟨⟨Z359,Z5058,Z359,Z359⟩,⟨(R u96 Z1559 96),(R (R Z6014 u55 55) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),(R (R Z7133 u55 55) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3578⟩,⟨⟨(R u11 Z742 11),Z5248,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6384 u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2686 49),(R (R Z7497 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3823⟩,⟨⟨Z1036,Z5390,Z1036,Z1036⟩,⟨Z1972,(R (R (R Z6676 u55 55) u118 118) u119 119),Z1972,Z1972⟩,⟨Z3101,(R (R (R Z7727 u55 55) u89 89) u119 119),Z3101,Z3101⟩,Z4641⟩⟩,⟨⟨⟨Z161,Z4970,Z161,Z161⟩,⟨(R Z1408 u89 89),Z5806,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2269 112),(R Z6984 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3430⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5097,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u96 Z1601 96),(R Z6082 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2457 48),(R (R Z7168 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3642⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5274,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1844,(R (R Z6434 u55 55) u119 119),Z1844,Z1844⟩,⟨Z2852,(R (R (R Z7557 u55 55) u118 118) u119 119),Z2852,Z2852⟩,Z3861⟩,⟨⟨(R u85 Z1124 85),Z5463,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2016,(R (R Z6782 u77 77) u89 89),Z2016,Z2016⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7764 u55 55) u119 119),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z4768⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4994,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1451 96),Z5849,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u41 Z2313 41),Z7013,(R u41 Z2313 41),(R u41 Z2313 41)⟩,Z3456⟩,⟨⟨(R u74 Z605 74),Z5173,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1644 96),(R (R Z6154 u55 55) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7419 u55 55) u77 77) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3680⟩,⟨⟨Z936,Z5330,Z936,Z936⟩,⟨Z1873,(R Z6528 u89 89),Z1873,Z1873⟩,⟨(R (R Z2971 u50 50) u57 57),Z7597,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3885⟩,⟨⟨(R Z1199 u119 119),Z5603,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2065 112),Z6839,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3236 u55 55),(R (R Z7804 u55 55) u119 119),(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z4900⟩⟩,⟨⟨⟨Z302,Z5020,Z302,Z302⟩,⟨(R u32 Z1520 32),Z5930,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2359 48),Z7087,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3527⟩,⟨⟨Z680,Z5201,Z680,Z680⟩,⟨Z1723,(R (R (R Z6335 u55 55) u77 77) u119 119),Z1723,Z1723⟩,⟨Z2645,(R (R Z7456 u77 77) u118 118),Z2645,Z2645⟩,Z3760⟩,⟨⟨Z999,Z5363,Z999,Z999⟩,⟨Z1927,(R (R Z6586 u55 55) u119 119),Z1927,Z1927⟩,⟨Z3031,(R (R Z7627 u55 55) u119 119),Z3031,Z3031⟩,Z4321⟩,⟨⟨(R u96 Z1242 96),Z5697,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2162 u10 10),(R Z6875 u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3319,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4948,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u11 Z1363 11),Z5759,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R Z2240 u75 75),Z6949,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3386⟩,⟨⟨Z379,Z5066,Z379,Z379⟩,⟨(R u32 Z1573 32),Z6026,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),(R (R Z7141 u55 55) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3614⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5259,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6392,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2737,(R Z7516 u89 89),Z2737,Z2737⟩,Z3831⟩,⟨⟨(R u85 Z1070 85),Z5403,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1976 u118 118),(R Z6688 u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3107,(R (R Z7737 u55 55) u119 119),Z3107,Z3107⟩,Z4717⟩⟩,⟨⟨⟨Z186,Z4974,Z186,Z186⟩,⟨(R u32 Z1419 32),Z5811,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2279 112),(R Z6989 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3436⟩,⟨⟨(R u74 Z504 74),Z5133,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1605 96),Z6090,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2465 48),(R Z7401 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3649⟩,⟨⟨Z883,Z5293,Z883,Z883⟩,⟨Z1848,Z6444,Z1848,Z1848⟩,⟨Z2866,(R (R Z7563 u55 55) u119 119),Z2866,Z2866⟩,Z3866⟩,⟨⟨Z1138,Z5480,Z1138,Z1138⟩,⟨(R Z2027 u119 119),(R Z6795 u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3181,(R Z7771 u118 118),Z3181,Z3181⟩,Z4779⟩⟩,⟨⟨⟨Z262,Z4999,Z262,Z262⟩,⟨(R u96 Z1458 96),Z5859,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2329,(R Z7028 u118 118),Z2329,Z2329⟩,Z3491⟩,⟨⟨Z621,Z5186,Z621,Z621⟩,⟨(R u96 Z1648 96),(R Z6294 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2484 112),(R (R Z7436 u77 77) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3701⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5342,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1885,(R Z6550 u118 118),Z1885,Z1885⟩,⟨Z2988,Z7606,Z2988,Z2988⟩,Z3997⟩,⟨⟨(R u32 Z1212 32),Z5624,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),Z6845,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3262 u119 119),(R Z7810 u118 118),(R Z3262 u119 119),(R Z3262 u119 119)⟩,Z4907⟩⟩,⟨⟨⟨Z320,Z5031,Z320,Z320⟩,⟨(R u32 Z1531 32),Z5956,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2363 48),Z7094,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3533⟩,⟨⟨(R Z694 u10 10),Z5209,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6344 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7464 u55 55) u77 77) u119 119),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3764⟩,⟨⟨Z1015,Z5372,Z1015,Z1015⟩,⟨Z1937,(R Z6612 u118 118),Z1937,Z1937⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7694 u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4353⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5712,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u74 Z2182 74),Z6887,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3323,Z4932⟩⟩⟩,⟨⟨⟨⟨Z152,Z4952,Z152,Z152⟩,⟨Z1375,Z5780,Z1375,Z1375⟩,⟨(R u48 Z2248 48),Z6958,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3394⟩,⟨⟨Z403,Z5070,Z403,Z403⟩,⟨(R u32 Z1577 32),Z6047,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2428 112),(R (R Z7148 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3618⟩,⟨⟨Z777,Z5264,Z777,Z777⟩,⟨Z1820,Z6410,Z1820,Z1820⟩,⟨Z2744,(R (R Z7527 u55 55) u119 119),Z2744,Z2744⟩,Z3848⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5411,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1992,(R (R Z6698 u55 55) u119 119),Z1992,Z1992⟩,⟨Z3121,(R (R Z7744 u55 55) u119 119),Z3121,Z3121⟩,Z4739⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4979,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1430 32),Z5815,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),Z6998,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3445⟩,⟨⟨(R u11 Z522 11),Z5144,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨Z1624,Z6118,Z1624,Z1624⟩,⟨(R u112 Z2472 112),(R (R Z7406 u77 77) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3661⟩,⟨⟨(R Z906 u50 50),Z5304,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1859,(R Z6502 u89 89),Z1859,Z1859⟩,⟨(R Z2892 u118 118),(R Z7585 u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3875⟩,⟨⟨Z1165,Z5503,Z1165,Z1165⟩,⟨(R u48 Z2039 48),Z6808,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3194,(R Z7782 u118 118),Z3194,Z3194⟩,Z4839⟩⟩,⟨⟨⟨Z289,Z5004,Z289,Z289⟩,⟨Z1485,Z5865,Z1485,Z1485⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z7072 u77 77),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3498⟩,⟨⟨Z628,Z5193,Z628,Z628⟩,⟨(R u96 Z1652 96),(R Z6311 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u114 (R u113 Z2550 113) 114),(R (R Z7441 u77 77) u89 89),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,Z3708⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5349,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1894 u33 33),Z6560,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R Z2995 u121 121),(R Z7618 u118 118),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z4129⟩,⟨⟨(R u32 Z1219 32),Z5666,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R Z6852 u55 55) u119 119),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7833 u55 55) u118 118) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4916⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5036,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1535 32),Z5978,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2377 112),(R (R Z7103 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3555⟩,⟨⟨(R u74 Z715 74),Z5221,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1749,(R Z6359 u89 89),Z1749,Z1749⟩,⟨(R u114 Z2667 114),(R Z7476 u77 77),(R u114 Z2667 114),(R u114 Z2667 114)⟩,Z3771⟩,⟨⟨Z1019,Z5376,Z1019,Z1019⟩,⟨Z1950,Z6618,Z1950,Z1950⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7707 u89 89) u118 118),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4461⟩,⟨⟨Z1312,Z5733,Z1312,Z1312⟩,⟨(R u41 (R u11 Z2202 11) 41),(R Z6896 u118 118),(R u41 (R u11 Z2202 11) 41),(R u41 (R u11 Z2202 11) 41)⟩,Z3327,Z4936⟩⟩⟩,⟨⟨⟨⟨Z156,Z4966,Z156,Z156⟩,⟨(R u11 Z1380 11),Z5786,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u48 Z2255 48),Z6965,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3424⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5078,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u32 Z1581 32),Z6062,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z7163 u55 55) u118 118) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3633⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5268,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1826,Z6426,Z1826,Z1826⟩,⟨Z2754,(R Z7541 u118 118),Z2754,Z2754⟩,Z3857⟩,⟨⟨(R Z1116 u21 21),Z5417,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2004,(R (R Z6727 u55 55) u119 119),Z2004,Z2004⟩,⟨(R (R Z3152 u117 117) u121 121),Z7756,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z4749⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4986,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1444 96),Z5827,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u41 Z2306 41),(R (R Z7005 u55 55) u119 119),(R u41 Z2306 41),(R u41 Z2306 41)⟩,Z3451⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z5152,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u32 Z1638 32),Z6132,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2476 112),(R Z7413 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3668⟩,⟨⟨(R u114 Z922 114),Z5312,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1866,(R (R Z6516 u89 89) u118 118),Z1866,Z1866⟩,⟨Z2962,(R Z7592 u118 118),Z2962,Z2962⟩,Z3879⟩,⟨⟨(R u85 Z1177 85),Z5558,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2050 48),(R Z6833 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3210 u118 118),(R (R Z7791 u55 55) u119 119),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z4863⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5014,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u85 Z1501 85),Z5869,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2348,(R Z7079 u77 77),Z2348,Z2348⟩,Z3505⟩,⟨⟨(R Z639 u9 9),Z5197,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1656 96),(R Z6328 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u114 (R u113 Z2557 113) 114),(R (R (R Z7449 u55 55) u77 77) u119 119),(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,Z3733⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5357,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6578,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z3009,(R (R (R Z7623 u55 55) u118 118) u119 119),Z3009,Z3009⟩,Z4201⟩,⟨⟨(R u96 Z1235 96),Z5692,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u41 Z2139 41),(R Z6869 u118 118),(R u41 Z2139 41),(R u41 Z2139 41)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7843 u55 55) u118 118) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4924⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5049,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1549 96),Z6006,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3564⟩,⟨⟨(R u11 Z736 11),Z5237,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨Z1765,Z6370,Z1765,Z1765⟩,⟨Z2672,(R (R (R Z7484 u55 55) u77 77) u119 119),Z2672,Z2672⟩,Z3794⟩,⟨⟨Z1025,Z5381,Z1025,Z1025⟩,⟨Z1957,(R (R Z6658 u55 55) u119 119),Z1957,Z1957⟩,⟨Z3075,(R (R (R Z7719 u55 55) u89 89) u119 119),Z3075,Z3075⟩,Z4609⟩,⟨⟨(R Z1330 u10 10),Z5745,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u11 Z2208 11),(R Z6933 u77 77),(R u11 Z2208 11),(R u11 Z2208 11)⟩,Z3335,Z4940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4945,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u74 Z1353 74),Z5751,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z6943 u77 77),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3375⟩,⟨⟨Z360,Z5060,Z360,Z360⟩,⟨(R u96 Z1560 96),(R (R Z6016 u55 55) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),Z7134,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3589⟩,⟨⟨(R u11 Z743 11),Z5253,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6386 u55 55) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2687 49),Z7498,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3828⟩,⟨⟨Z1037,Z5394,Z1037,Z1037⟩,⟨(R Z1973 u118 118),(R Z6680 u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3103,(R (R (R Z7729 u55 55) u89 89) u119 119),Z3103,Z3103⟩,Z4677⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4971,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5807,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6986 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3432⟩,⟨⟨(R u74 Z497 74),Z5101,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1602 96),(R Z6084 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2461 48),(R (R Z7169 u55 55) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5275,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1845,(R (R Z6436 u55 55) u119 119),Z1845,Z1845⟩,⟨Z2853,(R Z7558 u118 118),Z2853,Z2853⟩,Z3862⟩,⟨⟨(R u85 Z1126 85),Z5464,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2018,(R Z6783 u77 77),Z2018,Z2018⟩,⟨Z3158,(R (R Z7765 u55 55) u119 119),Z3158,Z3158⟩,Z4773⟩⟩,⟨⟨⟨Z247,Z4995,Z247,Z247⟩,⟨(R u96 Z1452 96),Z5850,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u41 Z2314 41),(R (R Z7023 u55 55) u119 119),(R u41 Z2314 41),(R u41 Z2314 41)⟩,Z3465⟩,⟨⟨(R u74 Z606 74),Z5183,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1645 96),(R (R Z6156 u55 55) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),(R Z7420 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3683⟩,⟨⟨Z941,Z5332,Z941,Z941⟩,⟨Z1879,Z6534,Z1879,Z1879⟩,⟨Z2984,Z7599,Z2984,Z2984⟩,Z3886⟩,⟨⟨(R u32 Z1203 32),Z5612,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),Z6840,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3259 u119 119),Z7805,(R Z3259 u119 119),(R Z3259 u119 119)⟩,Z4903⟩⟩,⟨⟨⟨Z308,Z5028,Z308,Z308⟩,⟨(R u32 Z1522 32),(R Z5934 u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2360 48),(R Z7090 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3528⟩,⟨⟨Z681,Z5202,Z681,Z681⟩,⟨Z1725,(R (R (R Z6336 u55 55) u77 77) u119 119),Z1725,Z1725⟩,⟨Z2646,(R (R (R Z7457 u55 55) u77 77) u119 119),Z2646,Z2646⟩,Z3761⟩,⟨⟨Z1005,Z5365,Z1005,Z1005⟩,⟨Z1930,(R (R Z6588 u55 55) u119 119),Z1930,Z1930⟩,⟨Z3032,(R Z7689 u89 89),Z3032,Z3032⟩,Z4333⟩,⟨⟨(R u96 Z1245 96),Z5704,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2177 74),(R Z6876 u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3320,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4949,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u11 Z1368 11),Z5760,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R (R Z2241 u75 75) u105 105),Z6953,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3388⟩,⟨⟨Z380,Z5067,Z380,Z380⟩,⟨(R u32 Z1574 32),Z6030,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),Z7142,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3615⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5261,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6406 u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2738,(R (R Z7517 u89 89) u118 118),Z2738,Z2738⟩,Z3832⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5404,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1977,(R (R Z6690 u55 55) u119 119),Z1977,Z1977⟩,⟨Z3108,Z7738,Z3108,Z3108⟩,Z4729⟩⟩,⟨⟨⟨Z187,Z4976,Z187,Z187⟩,⟨(R u32 Z1420 32),Z5812,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),Z6992,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3437⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5137,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1606 96),Z6092,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2466 48),(R Z7402 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3651⟩,⟨⟨Z895,Z5294,Z895,Z895⟩,⟨Z1852,Z6448,Z1852,Z1852⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z7578 u89 89),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3868⟩,⟨⟨(R Z1147 u118 118),Z5500,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2028 u119 119),Z6800,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3182,(R (R Z7772 u55 55) u119 119),Z3182,Z3182⟩,Z4787⟩⟩,⟨⟨⟨Z270,Z5000,Z270,Z270⟩,⟨Z1466,Z5860,Z1466,Z1466⟩,⟨Z2335,(R (R Z7031 u55 55) u119 119),Z2335,Z2335⟩,Z3493⟩,⟨⟨Z622,Z5189,Z622,Z622⟩,⟨(R u96 Z1649 96),(R (R Z6306 u77 77) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2485 112),(R (R Z7438 u77 77) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3703⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5344,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1886,(R Z6552 u118 118),Z1886,Z1886⟩,⟨(R u114 Z2989 114),(R Z7607 u118 118),(R u114 Z2989 114),(R u114 Z2989 114)⟩,Z4001⟩,⟨⟨(R u32 Z1215 32),Z5649,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u41 Z2084 41),Z6846,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3264,(R (R Z7812 u55 55) u119 119),Z3264,Z3264⟩,Z4910⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5033,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1532 32),Z5958,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2364 48),Z7097,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3536⟩,⟨⟨Z695,Z5211,Z695,Z695⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6348 u77 77),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7465 u77 77),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3765⟩,⟨⟨Z1016,Z5373,Z1016,Z1016⟩,⟨Z1941,(R (R Z6614 u55 55) u119 119),Z1941,Z1941⟩,⟨(R Z3048 u121 121),(R (R Z7700 u89 89) u118 118),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z4361⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5720,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2183 u105 105),(R Z6890 u89 89),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3324,Z4933⟩⟩⟩,⟨⟨⟨⟨Z153,Z4956,Z153,Z153⟩,⟨(R u11 Z1376 11),Z5781,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R u48 Z2249 48),(R Z6960 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3395⟩,⟨⟨Z404,Z5071,Z404,Z404⟩,⟨(R u32 Z1578 32),Z6048,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2429 112),Z7149,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5265,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1821,Z6411,Z1821,Z1821⟩,⟨Z2748,Z7528,Z2748,Z2748⟩,Z3849⟩,⟨⟨Z1095,Z5413,Z1095,Z1095⟩,⟨Z1995,(R (R Z6700 u55 55) u119 119),Z1995,Z1995⟩,⟨(R Z3126 u57 57),Z7745,(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4742⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4981,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),Z5816,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,Z7001,Z2295,Z2295⟩,Z3446⟩,⟨⟨(R u11 Z531 11),Z5145,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1628 32),(R Z6126 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z7407 u55 55) u77 77) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3663⟩,⟨⟨(R Z907 u50 50),Z5305,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1860,(R Z6504 u89 89),Z1860,Z1860⟩,⟨Z2946,(R Z7587 u89 89),Z2946,Z2946⟩,Z3876⟩,⟨⟨(R Z1169 u21 21),Z5505,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2044 48),Z6812,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3206 u118 118),(R (R Z7783 u55 55) u119 119),(R Z3206 u118 118),(R Z3206 u118 118)⟩,Z4840⟩⟩,⟨⟨⟨Z293,Z5006,Z293,Z293⟩,⟨(R Z1488 u21 21),Z5866,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R Z2345 u77 77),(R Z7073 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3500⟩,⟨⟨Z633,Z5194,Z633,Z633⟩,⟨(R u96 Z1653 96),(R Z6312 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u114 (R u113 Z2551 113) 114),(R Z7444 u77 77),(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,Z3710⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5353,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1896 u33 33),Z6564,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2999,(R (R Z7619 u55 55) u119 119),Z2999,Z2999⟩,Z4141⟩,⟨⟨(R u32 Z1221 32),Z5671,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R Z6858 u118 118),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7834 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4921⟩⟩,⟨⟨⟨Z336,Z5044,Z336,Z336⟩,⟨(R u96 Z1546 96),(R Z5986 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2378 112),(R Z7119 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3559⟩,⟨⟨(R Z721 u77 77),Z5225,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u114 Z1750 114),(R Z6360 u89 89),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2669 114),(R (R (R (R Z7479 u55 55) u77 77) u118 118) u119 119),(R u114 Z2669 114),(R u114 Z2669 114)⟩,Z3773⟩,⟨⟨Z1022,Z5377,Z1022,Z1022⟩,⟨Z1951,Z6624,Z1951,Z1951⟩,⟨Z3052,(R (R (R Z7708 u55 55) u89 89) u119 119),Z3052,Z3052⟩,Z4497⟩,⟨⟨Z1316,Z5738,Z1316,Z1316⟩,⟨(R u41 Z2203 41),(R (R Z6897 u55 55) u119 119),(R u41 Z2203 41),(R u41 Z2203 41)⟩,Z3328,Z4937⟩⟩⟩,⟨⟨⟨⟨Z158,Z4967,Z158,Z158⟩,⟨Z1382,Z5787,Z1382,Z1382⟩,⟨(R u48 Z2259 48),(R Z6966 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3425⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5080,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u32 Z1582 32),Z6064,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2435 112),(R Z7164 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3637⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5270,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1828,Z6428,Z1828,Z1828⟩,⟨(R Z2755 u50 50),(R (R Z7542 u55 55) u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3858⟩,⟨⟨(R Z1117 u21 21),Z5438,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z2007,Z6738,Z2007,Z2007⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z7759 u55 55) u118 118) u119 119),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z4751⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4991,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1445 96),Z5834,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u41 Z2307 41),Z7010,(R u41 Z2307 41),(R u41 Z2307 41)⟩,Z3452⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z5156,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u32 Z1640 32),Z6134,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2477 112),(R Z7414 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3670⟩,⟨⟨(R u114 Z924 114),Z5317,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1869,(R (R (R Z6518 u55 55) u89 89) u119 119),Z1869,Z1869⟩,⟨Z2965,(R (R Z7593 u55 55) u119 119),Z2965,Z2965⟩,Z3880⟩,⟨⟨(R u85 Z1185 85),Z5583,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2058 112),(R (R Z6834 u89 89) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3233 u55 55),(R (R Z7792 u55 55) u119 119),(R Z3233 u55 55),(R Z3233 u55 55)⟩,Z4875⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5015,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1507 85),Z5870,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2349 48),Z7082,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3506⟩,⟨⟨(R Z640 u9 9),Z5198,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1657 96),(R (R Z6332 u77 77) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u114 (R u113 Z2558 113) 114),(R Z7450 u77 77),(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,Z3756⟩,⟨⟨Z989,Z5358,Z989,Z989⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6580,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z3018,(R Z7624 u118 118),Z3018,Z3018⟩,Z4241⟩,⟨⟨(R u96 Z1236 96),Z5694,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u41 Z2141 41),(R (R Z6870 u55 55) u119 119),(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7844 u55 55) u118 118) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4925⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5053,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1556 96),Z6008,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2389 112),(R Z7125 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3566⟩,⟨⟨(R u11 Z737 11),Z5241,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨Z1770,Z6378,Z1770,Z1770⟩,⟨Z2673,(R (R (R Z7485 u55 55) u77 77) u119 119),Z2673,Z2673⟩,Z3799⟩,⟨⟨Z1029,Z5387,Z1029,Z1029⟩,⟨Z1959,(R (R Z6660 u55 55) u119 119),Z1959,Z1959⟩,⟨Z3077,(R Z7720 u89 89),Z3077,Z3077⟩,Z4613⟩,⟨⟨(R Z1333 u10 10),Z5746,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u11 Z2209 11),(R (R Z6935 u77 77) u89 89),(R u11 Z2209 11),(R u11 Z2209 11)⟩,Z3337,Z4941⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23842 ok23842)
