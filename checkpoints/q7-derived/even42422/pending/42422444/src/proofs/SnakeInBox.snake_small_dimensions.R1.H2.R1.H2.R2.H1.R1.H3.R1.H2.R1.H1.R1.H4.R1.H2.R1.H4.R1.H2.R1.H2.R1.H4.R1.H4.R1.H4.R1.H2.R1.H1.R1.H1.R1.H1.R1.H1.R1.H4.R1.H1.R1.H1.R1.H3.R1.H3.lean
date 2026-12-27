import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s17829 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9372062982216054931510) (lf 548875) (lf 548875)) (lf 4094124061) (lf 2105565) (lf 3547567)) (node (node (lf 29139004497941) (lf 141296773808142) (lf 29139004497941) (lf 29139004497941)) (lf 117111747322053) (lf 1135039063197843628) (lf 3277175)) (node (node (lf 1351717) (lf 9127477256) (lf 1351717) (lf 1351717)) (lf 7583965263) (lf 113643749955258445145505848) (lf 8043483056850111528976)) (node (node (lf 131404458745999) (lf 127550328815638) (lf 131404458745999) (lf 131404458745999)) (lf 16711885013) (lf 3514795) (lf 9371927859933582409756))) (node (node (node (lf 900812294652559497) (lf 9371873843126332932172) (lf 900812294652559497) (lf 900812294652559497)) (lf 16980091037) (lf 2007269) (lf 3490125)) (node (node (lf 84628054252200188107210772) (lf 141298250317846) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1646665) (lf 140203773485231) (lf 3539325)) (node (node (lf 11678318759) (lf 107761669537806) (lf 11678318759) (lf 11678318759)) (lf 1522266157712302146) (lf 140204713140411) (lf 9372026936926361485336)) (node (node (lf 11879702673) (lf 15972810778) (lf 11879702673) (lf 11879702673)) (lf 6241869909) (lf 3457297) (lf 7527109338470707314718))) (node (node (node (lf 94568470151309) (lf 9372081032898448162936) (lf 94568470151309) (lf 94568470151309)) (lf 17114325167) (lf 136905372803241) (lf 3318163)) (node (node (lf 1286173) (lf 1157562554194542628) (lf 1286173) (lf 1286173)) (lf 128106595131529) (lf 1675405039931916340) (lf 927825091357073432)) (node (node (lf 128104447385737) (lf 1098968476816801812) (lf 128104447385737) (lf 128104447385737)) (lf 120960776315076) (lf 9445872513900345000124) (lf 9371657643955939688476)) (node (node (lf 1499191) (lf 891820483862380612) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3391773) (lf 9371927861033094037534))) (node (node (node (lf 113261375783055) (lf 1071945231127920648) (lf 113261375783055) (lf 113261375783055)) (lf 1548449) (lf 16175161517) (lf 3228009)) (node (node (lf 52228882915343) (lf 17248993398) (lf 52228882915343) (lf 52228882915343)) (lf 1695823) (lf 1684412239320891446) (lf 963862685005930536)) (node (node (lf 11879686309) (lf 134148203429910) (lf 11879686309) (lf 11879686309)) (lf 122060287959238) (lf 2105597) (lf 7600896313666168111132)) (node (node (lf 12416639129) (lf 16778215506) (lf 12416639129) (lf 12416639129)) (lf 778333) (lf 3506473) (lf 9371783754641110941742)))) (node (node (node (node (lf 40133852274697) (lf 9371864826031473524794) (lf 40133852274697) (lf 40133852274697)) (lf 4094009373) (lf 1777825) (lf 3342661)) (node (node (lf 1243039680132481045) (lf 1157559254183215118) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 125358017413317) (lf 69826572574827) (lf 3449251)) (node (node (lf 160532187676709) (lf 107761535320076) (lf 160532187676709) (lf 160532187676709)) (lf 7583965257) (lf 136905641238745) (lf 8043681215233716191248)) (node (node (lf 1071961176731410574) (lf 882795691481792538) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1794139) (lf 3227913) (lf 8043537107742221467678))) (node (node (node (lf 122891) (lf 9372062994310682837068) (lf 122891) (lf 122891)) (lf 8523341879) (lf 16443547813) (lf 3162451)) (node (node (lf 118757994471560) (lf 141303216979990) (lf 118757994471560) (lf 118757994471560)) (lf 57729259970569) (lf 1144046262788145326) (lf 3539327)) (node (node (lf 22542605918217) (lf 9530130446) (lf 22542605918217) (lf 22542605918217)) (lf 51132995625029) (lf 1144052860663316666) (lf 6420178592157042720796)) (node (node (lf 11879653521) (lf 107763145932836) (lf 11879653521) (lf 11879653521)) (lf 8389369941) (lf 3277077) (lf 8855274911780210950174))) (node (node (node (lf 918828892453732493) (lf 141303619682337) (lf 918828892453732493) (lf 918828892453732493)) (lf 499769) (lf 1117024664621449384) (lf 3473761)) (node (node (lf 33537051025421) (lf 141300398178372) (lf 33537051025421) (lf 33537051025421)) (lf 8560262142083443753096) (lf 136905641205941) (lf 1134990677303123992)) (node (node (lf 8560118009301034107016) (lf 1098987168514752532) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1098999269854716100) (lf 115457138711704186097745982) (lf 8043555121041219354652)) (node (node (lf 16577405111) (lf 130855037943876) (lf 16577405111) (lf 16577405111)) (lf 6376087583) (lf 3522847) (lf 8043618178033072422952))) (node (node (node (lf 44531361898505) (lf 1125988426656464904) (lf 44531361898505) (lf 44531361898505)) (lf 2105529) (lf 16980517093) (lf 3285391)) (node (node (lf 86441664369572614550765582) (lf 141303619682386) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12322848423588720590862) (lf 140204310192311) (lf 1117004865827602499)) (node (node (lf 11611185293) (lf 11140382742) (lf 11611185293) (lf 11611185293)) (lf 5973401625) (lf 3187075) (lf 9150422815860589019164)) (node (lf 12416524441) (lf 761937) (lf 3244331) (lf 9372080992216517935150)))) (node (node (node (node (lf 1188989886728962057) (lf 9371909862027747311674) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 12685107373) (lf 876611) (lf 3342663)) (node (node (lf 47832447000599) (lf 1318932) (lf 47832447000599) (lf 47832447000599)) (lf 12027664488512367419458) (lf 62129856700463) (lf 3187075)) (node (node (lf 125355869667493) (lf 882783596853755918) (lf 125355869667493) (lf 125355869667493)) (lf 14027448521) (lf 9445854496202495295672) (lf 5829873772398985314328)) (node (node (lf 7583703087) (lf 11140382746) (lf 7583703087) (lf 7583703087)) (lf 67626072694811) (lf 3244301) (lf 8043564129339985739806))) (node (node (node (lf 42333143965709) (lf 9372081013107238862932) (lf 42333143965709) (lf 42333143965709)) (lf 12819325111) (lf 66528037642281) (lf 3342675)) (node (node (lf 32437673631771) (lf 2105370) (lf 32437673631771) (lf 32437673631771)) (lf 119310502125765) (lf 111225898279995991730552880) (lf 963849490866397200)) (node (node (lf 89464347826477860678582280) (lf 9224416950041839468558) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 51132995510293) (lf 2072701) (lf 7526983236581629083676)) (node (node (lf 12483739828) (lf 11006525476) (lf 12483739828) (lf 12483739828)) (lf 8389369885) (lf 3211543) (lf 8043681222930297585694))) (node (node (node (lf 43433863553039) (lf 1157502079175065608) (lf 43433863553039) (lf 43433863553039)) (lf 96718788214909369626001440) (lf 1925227) (lf 3162467)) (node (node (lf 85837127663781805736230924) (lf 141300532396102) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1495239061920055308) (lf 1135043461982748884) (lf 981870486714081308)) (node (node (lf 7181033483) (lf 16375513108) (lf 7181033483) (lf 7181033483)) (lf 65426781003847) (lf 9445881521099197104318) (lf 8043564128240474112028)) (node (node (lf 3825655833) (lf 13288226886) (lf 3825655833) (lf 3825655833)) (lf 8523603999) (lf 3309861) (lf 9372080988917983051816))) (node (node (node (lf 82209907429036952849072140) (lf 1157515273583230988) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 9445588753034933305504) (lf 16174915757) (lf 3482023)) (node (node (lf 270367) (lf 1157562559563251828) (lf 270367) (lf 270367)) (lf 122609439662223) (lf 139654554370230) (lf 1144030862041055299)) (node (node (lf 3154436111) (lf 107757643005974) (lf 3154436111) (lf 3154436111)) (lf 5973286937) (lf 3260675) (lf 8043699236229295472668)) (node (lf 67624059232283) (lf 106390194915959185433296928) (lf 3359031) (lf 8855392017465150701620)))) (node (node (node (node (lf 92369178460297) (lf 9371927876426256826426) (lf 92369178460297) (lf 92369178460297)) (lf 12685058205) (lf 1908965) (lf 3539273)) (node (node (lf 1253401) (lf 141303619682324) (lf 1253401) (lf 1253401)) (lf 118211393167559) (lf 140203907735759) (lf 3416479)) (node (node (lf 161631296618535) (lf 882783596853805070) (lf 161631296618535) (lf 161631296618535)) (lf 16174948553) (lf 68727732002907) (lf 8043492068447412797464)) (node (node (lf 7583703081) (lf 1098986069003108378) (lf 7583703081) (lf 7583703081)) (lf 137453853442267) (lf 3293455) (lf 6863008537417445982238))) (node (node (node (lf 9887797121271134789642) (lf 9372081014206750490710) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12819292335) (lf 1621361843598065704) (lf 3359067)) (node (node (lf 32437673615371) (lf 141304022384666) (lf 32437673615371) (lf 32437673615371)) (lf 128106595147913) (lf 2007157) (lf 1143993478645571600)) (node (node (lf 92919941079177) (lf 882795691481792532) (lf 92919941079177) (lf 92919941079177)) (lf 102762974726248130400518164) (lf 114852675792889672658288700) (lf 8043492070646436053020)) (node (node (lf 16443187381) (lf 1098968476817178660) (lf 16443187381) (lf 16443187381)) (lf 16980353237) (lf 3424537) (lf 8043744273325080887326))) (node (node (node (lf 9961593105864873598986) (lf 1157532865501102088) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1564833) (lf 1958123) (lf 3309923)) (node (node (lf 17044242358287) (lf 1056850) (lf 17044242358287) (lf 17044242358287)) (lf 14832738501) (lf 69827109511255) (lf 1144001175226966046)) (node (node (lf 1417261) (lf 107756703137814) (lf 1417261) (lf 1417261)) (lf 65426780905495) (lf 1056893) (lf 8043600157037493141532)) (node (node (lf 8120639529) (lf 15570108498) (lf 8120639529) (lf 8120639529)) (lf 17114587351) (lf 3260711) (lf 9371927868729675431980))) (node (node (node (lf 7674566190327676371080) (lf 1157559254048997388) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1613893) (lf 16980222125) (lf 3277173)) (node (node (lf 1319071) (lf 9127018504) (lf 1319071) (lf 1319071)) (lf 1071978771065200782) (lf 66528306077785) (lf 1135043453861691459)) (node (node (lf 61026049777679) (lf 15972810774) (lf 61026049777679) (lf 61026049777679)) (lf 14564384969) (lf 3350935) (lf 8043744272225569259548)) (node (lf 16845873339) (lf 2105567) (lf 3440961) (lf 9371846809433940754486))))) (node (node (node (node (node (lf 17314627594) (lf 9372080996614564446262) (lf 17314627594) (lf 17314627594)) (lf 8389107771) (lf 1810593) (lf 3178821)) (node (node (lf 46731190542357) (lf 1157515273717448718) (lf 46731190542357) (lf 46731190542357)) (lf 125907840344261) (lf 1135035764260307116) (lf 3309943)) (node (node (lf 29140078370853) (lf 127552476479496) (lf 29140078370853) (lf 29140078370853)) (lf 5436465169) (lf 113643749955257345633878072) (lf 6862900443329807499280)) (node (node (lf 855780697969049742) (lf 134148203888662) (lf 855780697969049742) (lf 855780697969049742)) (lf 14564368537) (lf 3547567) (lf 9372026939125384740892))) (node (node (node (lf 1812045835) (lf 9371900864724097204300) (lf 1812045835) (lf 1812045835)) (lf 4228341791) (lf 1876165) (lf 3539277)) (node (node (lf 84628054252200188107210760) (lf 141298384551958) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 57729259987013) (lf 140203773255855) (lf 3359103)) (node (node (lf 12215189671) (lf 882783597793673230) (lf 12215189671) (lf 12215189671)) (lf 1522266157846519874) (lf 140204578791611) (lf 9372080980121890029592)) (node (node (lf 16174686383) (lf 16375513114) (lf 16174686383) (lf 16174686383)) (lf 6241869901) (lf 3490065) (lf 7600896314765679738910))) (node (node (node (lf 112160656195725) (lf 88519813898248) (lf 112160656195725) (lf 112160656195725)) (lf 516153) (lf 132506789159081) (lf 3375457)) (node (node (lf 15944730714125) (lf 17248337958) (lf 15944730714125) (lf 15944730714125)) (lf 8560262142083443769540) (lf 1675407238955171892) (lf 981868287690825752)) (node (node (lf 6789194545579406164104) (lf 11140382740) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 134155184308437) (lf 69827243729007) (lf 6862945485923151052828)) (node (node (lf 65424633159703) (lf 9076689904751377694788) (lf 65424633159703) (lf 65424633159703)) (lf 6376087639) (lf 3440925) (lf 9372026940224896368670))) (node (node (node (lf 113261375897743) (lf 1098966828892192776) (lf 113261375897743) (lf 113261375897743)) (lf 2105533) (lf 16980467917) (lf 3309929)) (node (node (lf 52231030431771) (lf 16778535034) (lf 52231030431771) (lf 52231030431771)) (lf 61028197523471) (lf 140204444672215) (lf 981877083783847976)) (node (node (lf 11879686285) (lf 135247849275414) (lf 11879686285) (lf 11879686285)) (lf 135254830153943) (lf 2105593) (lf 7822257242551085383708)) (node (node (lf 16711622839) (lf 134155988795496) (lf 16711622839) (lf 16711622839)) (lf 778329) (lf 3522857) (lf 9371864819434403758126)))) (node (node (node (node (lf 40134926016521) (lf 8043735281518988918842) (lf 40134926016521) (lf 40134926016521)) (lf 8389107757) (lf 2105553) (lf 3162439)) (node (node (lf 1243039680132513813) (lf 17247158292) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 125358554284229) (lf 62129856929839) (lf 3473785)) (node (node (lf 99517413531813) (lf 108861046964236) (lf 99517413531813) (lf 99517413531813)) (lf 5436416017) (lf 9445854497302812360920) (lf 9371864802941729341456)) (node (node (lf 8781505959783715618958) (lf 11006148634) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 67626206978075) (lf 3293449) (lf 6862963501421172195358))) (node (node (node (lf 221195) (lf 9372081008709192351820) (lf 221195) (lf 221195)) (lf 4228243487) (lf 15369543845) (lf 3195219)) (node (node (lf 118759605141657) (lf 141303753916438) (lf 118759605141657) (lf 118759605141657)) (lf 99135754527527676485877768) (lf 1144045712696787118) (lf 684626312694005776)) (node (node (lf 57727112241189) (lf 127552879132686) (lf 57727112241189) (lf 57727112241189)) (lf 64327135158341) (lf 9372081034554964132026) (lf 6641539521041959993372)) (node (node (lf 16174686377) (lf 882795692421578788) (lf 16174686377) (lf 16174686377)) (lf 6241820701) (lf 3293461) (lf 9150422816960100646942))) (node (node (node (lf 1171471) (lf 134151224172660) (lf 1171471) (lf 1171471)) (lf 499761) (lf 1080992018976014504) (lf 3490145)) (node (node (lf 51129237069837) (lf 1157552660737228868) (lf 51129237069837) (lf 51129237069837)) (lf 1679437) (lf 136905641074869) (lf 1143997876692082712)) (node (node (lf 3154485259) (lf 671764) (lf 3154485259) (lf 3154485259)) (lf 1761367) (lf 140204578889967) (lf 9297933718055750565916)) (node (node (lf 12819292327) (lf 134153572876356) (lf 12819292327) (lf 12819292327)) (lf 6376054863) (lf 3178789) (lf 9371864816135868874792))) (node (node (node (lf 44531361882121) (lf 141296639574028) (lf 44531361882121) (lf 44531361882121)) (lf 1450145) (lf 16175112365) (lf 3375473)) (node (node (lf 122058542678175) (lf 1157555961688080488) (lf 122058542678175) (lf 122058542678175)) (lf 100949364644900102929432590) (lf 139654621749462) (lf 1117005965339246659)) (node (node (lf 12684992653) (lf 91264968343574) (lf 12684992653) (lf 12684992653)) (lf 8120901717) (lf 3195139) (lf 9297996768450533867548)) (node (lf 16711622825) (lf 729169) (lf 3309867) (lf 9371765743541136310324)))) (node (node (node (node (lf 110511187435657) (lf 8855419042361449857082) (lf 110511187435657) (lf 110511187435657)) (lf 12685107357) (lf 23757406274) (lf 3424585)) (node (node (lf 1252047977422454807) (lf 2105364) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 1468216364308684866) (lf 69826438324303) (lf 3219847)) (node (node (lf 125356406538405) (lf 9529622542) (lf 125356406538405) (lf 125356406538405)) (lf 16174948559) (lf 2056315) (lf 6862891440528599253016)) (node (node (lf 3288702993) (lf 891820483057057818) (lf 3288702993) (lf 3288702993)) (lf 12765696389844770185298) (lf 3162383) (lf 6862999530218191224862))) (node (node (node (lf 42334217707533) (lf 9298140915524447191126) (lf 42334217707533) (lf 42334217707533)) (lf 12819325103) (lf 62129453998121) (lf 3391829)) (node (node (lf 50029859676187) (lf 17247649818) (lf 50029859676187) (lf 50029859676187)) (lf 128106595147973) (lf 13577380161131920359472) (lf 981863889644314640)) (node (node (lf 89464347826477860678565896) (lf 180244) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 64327672045589) (lf 68727732084797) (lf 7600770212876601507868)) (node (node (lf 1482805) (lf 130852890460196) (lf 1482805) (lf 1482805)) (lf 14832853205) (lf 3277079) (lf 8043699237328807100446))) (node (node (node (lf 43432789794827) (lf 141296371138568) (lf 43432789794827) (lf 43432789794827)) (lf 1564861) (lf 8255299691) (lf 3195235)) (node (node (lf 120958896832669) (lf 1157552660871446598) (lf 120958896832669) (lf 120958896832669)) (lf 1495245659191222284) (lf 1135043461982748852) (lf 837756396606275614)) (node (node (lf 1342130966160048138) (lf 16509747220) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 47834326425623) (lf 9445881518900173848766) (lf 6862999529118679597084)) (node (node (lf 3825639449) (lf 127556637229126) (lf 3825639449) (lf 3825639449)) (lf 14967070935) (lf 3326245) (lf 9371765739143089799212))) (node (node (node (lf 82209907429036952849072136) (lf 141296640081932) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 565315) (lf 16980418765) (lf 3506545)) (node (node (lf 270365) (lf 1126035157578367094) (lf 270365) (lf 270365)) (lf 131405532684431) (lf 2039929) (lf 1117012562409111619)) (node (node (lf 7449468967) (lf 13288128534) (lf 7449468967) (lf 7449468967)) (lf 8120901657) (lf 3293443) (lf 9371864809538799108124)) (node (lf 4228341787) (lf 1827037) (lf 3350935) (lf 9372026952319524274228)))) (node (node (node (node (lf 109961364504713) (lf 9371864833728054919240) (lf 109961364504713) (lf 109961364504713)) (lf 16980091061) (lf 16443580645) (lf 3375437)) (node (node (lf 13745439023113) (lf 141303753916436) (lf 13745439023113) (lf 13745439023113)) (lf 13826064583) (lf 140203907735727) (lf 3441021)) (node (node (lf 161631833489447) (lf 90169483231246) (lf 161631833489447) (lf 161631833489447)) (lf 14027399313) (lf 68727731871803) (lf 7822230218754297856024)) (node (node (lf 7583703057) (lf 13288128538) (lf 7583703057) (lf 7583703057)) (lf 14899970267) (lf 3375377) (lf 7822239229252087496734))) (node (node (node (lf 95118293082253) (lf 9372026973210245202010) (lf 95118293082253) (lf 95118293082253)) (lf 12819292319) (lf 136904835899561) (lf 3440987)) (node (node (lf 50029859659787) (lf 1157552658589745188) (lf 50029859659787) (lf 50029859659787)) (lf 128107132035269) (lf 68727597867093) (lf 702645109250031640)) (node (node (lf 128104447402149) (lf 11006148628) (lf 128104447402149) (lf 128104447402149)) (lf 134704738771141) (lf 14020102025499227422780) (lf 8855148809891132719132)) (node (node (lf 12685058213) (lf 107763280150566) (lf 12685058213) (lf 12685058213)) (lf 14832803997) (lf 3473689) (lf 8855419026968287068190))) (node (node (node (lf 113811198713999) (lf 1157533965012746248) (lf 113811198713999) (lf 113811198713999)) (lf 2105535) (lf 2056427) (lf 3342691)) (node (node (lf 34636696870935) (lf 2105426) (lf 34636696870935) (lf 34636696870935)) (lf 13758931085) (lf 69827109511223) (lf 783718698635870248)) (node (node (lf 3020201997) (lf 213014) (lf 3020201997) (lf 3020201997)) (lf 135804250415303) (lf 1056889) (lf 9371765730346996776988)) (node (node (lf 8120639513) (lf 15972810834) (lf 8120639513) (lf 8120639513)) (lf 14967038111) (lf 3309863) (lf 9372026947921477763116))) (node (node (node (lf 7674638256168252850316) (lf 1125988426924900364) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1459208065542299714) (lf 1135039063198040268) (lf 3309941)) (node (node (lf 1319069) (lf 90169080578056) (lf 1319069) (lf 1319069)) (lf 8781650092566125265038) (lf 66528306077753) (lf 1144050653250650179)) (node (node (lf 131403519221927) (lf 16375513110) (lf 131403519221927) (lf 131403519221927)) (lf 16711885015) (lf 3416479) (lf 8855419025868775440412)) (node (lf 137451705696443) (lf 1826977) (lf 3473729) (lf 9371864823832450269238))))) (node (node (node (node (node (lf 1122313) (lf 8043681238323460374586) (lf 1122313) (lf 1122313)) (lf 4094074909) (lf 1777873) (lf 3260741)) (node (node (lf 46732801155093) (lf 1157552657113350158) (lf 46732801155093) (lf 46732801155093)) (lf 1026937276964864197) (lf 1135039062795190444) (lf 3408249)) (node (node (lf 160531650773029) (lf 134149546344456) (lf 160531650773029) (lf 160531650773029)) (lf 7583965261) (lf 136905775554793) (lf 8043492064049366286352)) (node (node (lf 1071961176731410598) (lf 135247849734166) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 16711885001) (lf 3178761) (lf 9372080982320913285148))) (node (node (node (lf 106507) (lf 9371927886321861476428) (lf 106507) (lf 106507)) (lf 8523341883) (lf 1876133) (lf 3359055)) (node (node (lf 84628054252200188107194376) (lf 141300532297750) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 40136939708425) (lf 1144046262788374734) (lf 3383707)) (node (node (lf 12215238823) (lf 9002893891570336563214) (lf 12215238823) (lf 12215238823)) (lf 1744981) (lf 1144052860663447770) (lf 6198817663272125448220)) (node (node (lf 11879686313) (lf 16509747226) (lf 11879686313) (lf 11879686313)) (lf 8389369947) (lf 3522833) (lf 7822257243650597011486))) (node (node (node (lf 112161729937549) (lf 88520082333708) (lf 112161729937549) (lf 112161729937549)) (lf 516145) (lf 136904835670185) (lf 3408225)) (node (node (lf 33537051025429) (lf 1157533969039278148) (lf 33537051025429) (lf 33537051025429)) (lf 7969930299079227113608) (lf 139104933028053) (lf 1080947480969371672)) (node (node (lf 8560118009301034123428) (lf 13153894420) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 134154915848388) (lf 69826975227999) (lf 8043537106642709839900)) (node (node (lf 11437260579666835849238) (lf 13154009156) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6376087631) (lf 3490077) (lf 9372080983420424912926))) (node (node (node (lf 1187857) (lf 1157559253780561928) (lf 1187857) (lf 1187857)) (lf 1515697) (lf 16980467885) (lf 3342697)) (node (node (lf 52228882882575) (lf 17249026170) (lf 52228882882575) (lf 52228882882575)) (lf 61029271330831) (lf 140204444672183) (lf 1080956277062393896)) (node (node (lf 103915460010125) (lf 882795691481792534) (lf 103915460010125) (lf 103915460010125)) (lf 1108007568621101254) (lf 2105585) (lf 8043618171436002656284)) (node (node (lf 12416622761) (lf 134156391448686) (lf 12416622761) (lf 12416622761)) (lf 778321) (lf 3162411) (lf 9371927869829187059758)))) (node (node (node (node (lf 40134926082057) (lf 8043744288718243676218) (lf 40134926082057) (lf 40134926082057)) (lf 8389107741) (lf 1712289) (lf 3211591)) (node (node (lf 30238650343447) (lf 141300398063636) (lf 30238650343447) (lf 30238650343447)) (lf 125358554316997) (lf 69826572574799) (lf 3506553)) (node (node (lf 125906229502117) (lf 9395912716) (lf 125906229502117) (lf 125906229502117)) (lf 7583965201) (lf 9445854497302812229816) (lf 9372026932528314974224)) (node (node (lf 1071961176664227982) (lf 90165456699418) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 52232909905947) (lf 3326217) (lf 8043555122140730982430))) (node (node (node (lf 1155085) (lf 9372081009808703979598) (lf 1155085) (lf 1155085)) (lf 8523341871) (lf 1908841) (lf 3277139)) (node (node (lf 972878685320454280) (lf 141298250317850) (lf 972878685320454280) (lf 972878685320454280)) (lf 99135754527527676485861384) (lf 1974385) (lf 756683906732064784)) (node (node (lf 57727112241161) (lf 134149948997646) (lf 57727112241161) (lf 57727112241161)) (lf 46734814781461) (lf 1135045110511911098) (lf 6862900449926877265948)) (node (node (lf 16174686353) (lf 9002893903664964468772) (lf 16174686353) (lf 16174686353)) (lf 8389369933) (lf 3326229) (lf 9297996769550045495326))) (node (node (node (lf 25840603766799) (lf 137449759055994) (lf 25840603766799) (lf 25840603766799)) (lf 466993) (lf 1117020815994978472) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 1157559257807093828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1495245659191222340) (lf 139104664461525) (lf 711654507528044572)) (node (node (lf 7181033517) (lf 15570108436) (lf 7181033517) (lf 7181033517)) (lf 48934106587159) (lf 9445881521099734106302) (lf 9371720694350722990108)) (node (node (lf 16577388711) (lf 135253084520516) (lf 16577388711) (lf 16577388711)) (lf 8523604055) (lf 3195173) (lf 9371873823335123632168))) (node (node (node (lf 44533509398537) (lf 141296639623180) (lf 44533509398537) (lf 44533509398537)) (lf 2105521) (lf 16980517069) (lf 3441009)) (node (node (lf 999903581619609742) (lf 1157559260223012968) (lf 999903581619609742) (lf 999903581619609742)) (lf 114912858267791) (lf 139654621749430) (lf 1144027563506122819)) (node (node (lf 846773498580074636) (lf 891820483057057814) (lf 846773498580074636) (lf 846773498580074636)) (lf 5973385241) (lf 3219847) (lf 9371783744745506291740)) (node (lf 1531963) (lf 1056857) (lf 3457325) (lf 8043618184630142189620)))) (node (node (node (node (lf 110512261177481) (lf 9150566947541339553850) (lf 110512261177481) (lf 110512261177481)) (lf 16980091067) (lf 1925349) (lf 3457353)) (node (node (lf 1252047979033067543) (lf 17247649812) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1468220762355195970) (lf 69826438094895) (lf 3375485)) (node (node (lf 125356406571173) (lf 882783596853772302) (lf 125356406571173) (lf 125356406571173)) (lf 14027432137) (lf 69827377979483) (lf 8043483061248158040088)) (node (node (lf 7583703085) (lf 13153894426) (lf 7583703085) (lf 7583703085)) (lf 12765570287955625000986) (lf 3211535) (lf 7822230222052832739358))) (node (node (node (lf 9887797112474236461066) (lf 9371927891819419615318) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 12819325087) (lf 66527500509225) (lf 3424597)) (node (node (lf 50029725442059) (lf 141303619682330) (lf 50029725442059) (lf 50029725442059)) (lf 110514274869385) (lf 16175194345) (lf 1080943082922860560)) (node (node (lf 97318121824421) (lf 5503107092) (lf 97318121824421) (lf 97318121824421)) (lf 64327135043605) (lf 14020102025499227619420) (lf 7822131141761518780444)) (node (node (lf 33538661720085) (lf 134151425392676) (lf 33538661720085) (lf 33538661720085)) (lf 14832853197) (lf 3375385) (lf 8043708244528061857822))) (node (node (node (lf 9961593097067841052682) (lf 88519813021704) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 1564857) (lf 909419) (lf 3228003)) (node (node (lf 990895282853224588) (lf 671777) (lf 990895282853224588) (lf 990895282853224588)) (lf 12249052440094493409292) (lf 1117027413064843444) (lf 1080950779504255006)) (node (node (lf 1342130966965354506) (lf 16778215444) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 65426781003799) (lf 2105473) (lf 8043591149838238384156)) (node (node (lf 8120639541) (lf 134153707094086) (lf 8120639541) (lf 8120639541)) (lf 14967070927) (lf 3162407) (lf 8043618180232095678508))) (node (node (node (lf 82209907429036952849055752) (lf 1157552656979132428) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 581699) (lf 16980418733) (lf 3539313)) (node (node (lf 270361) (lf 9126969352) (lf 270361) (lf 270361)) (lf 1071978771065200838) (lf 66528440393833) (lf 1144034160575987779)) (node (node (lf 7449600047) (lf 671766) (lf 7449600047) (lf 7449600047)) (lf 103972048106303450790821912) (lf 3318163) (lf 8043708243428550230044)) (node (lf 67624193450011) (lf 1827033) (lf 3375425) (lf 9372080995515052818484)))) (node (node (node (node (lf 109962438246537) (lf 9372026963314640552008) (lf 109962438246537) (lf 109962438246537)) (lf 12684992669) (lf 15638241477) (lf 3391821)) (node (node (lf 48929945329673) (lf 137449758998548) (lf 48929945329673) (lf 48929945329673)) (lf 14362935495) (lf 132507191861423) (lf 3473789)) (node (node (lf 161631833538599) (lf 91268994875406) (lf 161631833538599) (lf 161631833538599)) (lf 16174948497) (lf 69827243630651) (lf 8043618169236979400728)) (node (node (lf 11879702701) (lf 671770) (lf 11879702701) (lf 11879702701)) (lf 137453853442267) (lf 3408145) (lf 8043600158137004769310))) (node (node (node (lf 112710479126669) (lf 9372063014101892137072) (lf 112710479126669) (lf 112710479126669)) (lf 17114325175) (lf 128108474212521) (lf 3473755)) (node (node (lf 50031738740763) (lf 1157559255659610148) (lf 50031738740763) (lf 50031738740763)) (lf 114912455598217) (lf 68727597867061) (lf 783709902542848024)) (node (node (lf 128104447402121) (lf 90165456699412) (lf 128104447402121) (lf 128104447402121)) (lf 134705007206597) (lf 14020102025498824769596) (lf 9150296715071022415900)) (node (node (lf 16443154597) (lf 11140743206) (lf 16443154597) (lf 16443154597)) (lf 14832738461) (lf 3490073) (lf 9150566932148176764958))) (node (node (node (lf 95668115996815) (lf 141296371646472) (lf 95668115996815) (lf 95668115996815)) (lf 1548473) (lf 16846282987) (lf 3178857)) (node (node (lf 52228882915351) (lf 17248878696) (lf 52228882915351) (lf 52228882915351)) (lf 14832738445) (lf 66528440148023) (lf 918826688061136936)) (node (node (lf 11068316686594672459788) (lf 5503139862) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 135804653068487) (lf 1056881) (lf 7379535384781250838556)) (node (node (lf 12416639157) (lf 16375513170) (lf 12416639157) (lf 12416639157)) (lf 17114587343) (lf 3326247) (lf 9372080991117006307372))) (node (node (node (lf 7674638256168252850312) (lf 1157562552583929868) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1459212463588810818) (lf 1135039063198040236) (lf 3211639)) (node (node (lf 1319065) (lf 107761266884616) (lf 1319065) (lf 1319065)) (lf 5436465229) (lf 113643749955258445950943288) (lf 5829873768000938803216)) (node (node (lf 131404458746023) (lf 16509747222) (lf 131404458746023) (lf 131404458746023)) (lf 14564384921) (lf 3449251) (lf 9150566931048665137180)) (node (lf 4094124085) (lf 1810649) (lf 3506497) (lf 9371900852629469298742))))) (node (node (node (node (node (lf 22541666230281) (lf 8043699252721969889338) (lf 22541666230281) (lf 22541666230281)) (lf 8389107765) (lf 2105561) (lf 3293509)) (node (node (lf 46732801187861) (lf 1157555955648282638) (lf 46732801187861) (lf 46732801187861)) (lf 116561924391109) (lf 1957999) (lf 3424633)) (node (node (lf 160532187643941) (lf 9395453964) (lf 160532187643941) (lf 160532187643941)) (lf 5436448785) (lf 136905775456473) (lf 8043618164838932889616)) (node (node (lf 1071953480082833550) (lf 1099005860212703254) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14564270233) (lf 3211529) (lf 6862945487022662680606))) (node (node (node (lf 1812062219) (lf 9372026965513663807564) (lf 1812062219) (lf 1812062219)) (lf 4228309023) (lf 16443547845) (lf 3457359)) (node (node (lf 101165808427144) (lf 141302814277654) (lf 101165808427144) (lf 101165808427144)) (lf 57729259986953) (lf 1144046262788374702) (lf 3473791)) (node (node (lf 1384489) (lf 108861181181966) (lf 1384489) (lf 1384489)) (lf 48933972369477) (lf 1144052860663447738) (lf 6346391615862070296604)) (node (node (lf 11879686289) (lf 16778215450) (lf 11879686289) (lf 11879686289)) (lf 6241869853) (lf 3178773) (lf 8043618172535514284062))) (node (node (node (lf 112161730035853) (lf 141302814277665) (lf 112161730035853) (lf 112161730035853)) (lf 1056831) (lf 1117024664621449416) (lf 3440993)) (node (node (lf 51129237069845) (lf 13154656324) (lf 51129237069845) (lf 51129237069845)) (lf 8560262142083443769480) (lf 139104933028021) (lf 1116976278525206552)) (node (node (lf 8560118009301034123400) (lf 13288128532) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 134155184283844) (lf 115457138711704186634616894) (lf 6862963500321660567580)) (node (node (lf 12416639143) (lf 127556503011396) (lf 12416639143) (lf 12416639143)) (lf 8523604059) (lf 3490079) (lf 9371765736944066543656))) (node (node (node (lf 9346855575561) (lf 1107974028146950152) (lf 9346855575561) (lf 9346855575561)) (lf 1515681) (lf 15772262573) (lf 3244399)) (node (node (lf 86441664369572614550798350) (lf 141302814277714) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12322920488879407095878) (lf 136905775308983) (lf 1116988373153112110)) (node (node (lf 12684992677) (lf 11006148630) (lf 12684992677) (lf 12684992677)) (lf 5973401685) (lf 3162371) (lf 8855274910680699322396)) (node (node (lf 16711622837) (lf 137454926381166) (lf 16711622837) (lf 16711622837)) (lf 761945) (lf 3195179) (lf 9372026949020989390894)))) (node (node (node (node (lf 1188989886728896521) (lf 9298122885732774887482) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12685107381) (lf 9445732885817342951584) (lf 3293511)) (node (node (lf 47830836387863) (lf 141300532297748) (lf 47830836387863) (lf 47830836387863)) (lf 1630279) (lf 69826572574767) (lf 3539321)) (node (node (lf 98967590600869) (lf 127552744914956) (lf 98967590600869) (lf 98967590600869)) (lf 14027448525) (lf 9445854497302006923448) (lf 9372080975723843518480)) (node (node (lf 3288719377) (lf 1044925280483049498) (lf 3288719377) (lf 3288719377)) (lf 67626341195803) (lf 3195149) (lf 6862972508620426952734))) (node (node (node (lf 24740957921293) (lf 9372026969911710318676) (lf 24740957921293) (lf 24740957921293)) (lf 8523341855) (lf 66528037642313) (lf 3293523)) (node (node (lf 972878685320454280) (lf 1318938) (lf 972878685320454280) (lf 972878685320454280)) (lf 114912455614661) (lf 13577380161132323012656) (lf 954842291477438480)) (node (node (lf 57727112224777) (lf 137448483930126) (lf 57727112224777) (lf 57727112224777)) (lf 64327135158293) (lf 1144052309766652090) (lf 7379409283991684235292)) (node (node (lf 1499317) (lf 108862657576996) (lf 1499317) (lf 1499317)) (lf 6241755165) (lf 3162391) (lf 9371783745845017919518))) (node (node (node (lf 43432789811215) (lf 725156514947497992) (lf 43432789811215) (lf 43432789811215)) (lf 1056825) (lf 1117024664621220008) (lf 3539297)) (node (node (lf 85837127663781805736280076) (lf 1126007669787672644) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12249052440094493409292) (lf 139104664330421) (lf 837755297094647836)) (node (node (lf 7181017099) (lf 15972810772) (lf 7181017099) (lf 7181017099)) (lf 52232641470487) (lf 9445881521099733975230) (lf 6862972507520915324956)) (node (node (lf 1107989974287311014) (lf 137452107808836) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6375989279) (lf 3260709) (lf 9372026945722454507560))) (node (node (node (lf 82209907356971112272592904) (lf 738678858970333196) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 2105505) (lf 16980517037) (lf 3457393)) (node (node (lf 1318945) (lf 1157562558757945448) (lf 1318945) (lf 1318945)) (lf 131406606491847) (lf 136356019486902) (lf 1117009263874179139)) (node (node (lf 1433647) (lf 13153894422) (lf 1433647) (lf 1433647)) (lf 8120901705) (lf 3227907) (lf 8043681221830785957916)) (node (lf 4094124059) (lf 1056849) (lf 3506477) (lf 9371864822732938641460)))) (node (node (node (node (lf 110512261243017) (lf 9298140900131284402234) (lf 110512261243017) (lf 110512261243017)) (lf 12685058221) (lf 1917156) (lf 3490121)) (node (node (lf 1252047979033116695) (lf 141302814277652) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1468220762757849154) (lf 13503584177088541573166) (lf 3391869)) (node (node (lf 1368103) (lf 9529638926) (lf 1368103) (lf 1368103)) (lf 14027432081) (lf 69827377979451) (lf 6862900447727854010392)) (node (node (lf 3288670225) (lf 1071964470836232218) (lf 3288670225) (lf 3288670225)) (lf 12765696389844770185242) (lf 3244303) (lf 8043591150937750011934))) (node (node (node (lf 9887797121270329483274) (lf 9372026971011221946454) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 17114325179) (lf 1621357445551554600) (lf 3293529)) (node (node (lf 50031738724379) (lf 141303753916442) (lf 50031738724379) (lf 50031738724379)) (lf 128107668906183) (lf 9445818464106941382832) (lf 1116971880478695440)) (node (node (lf 101716168335525) (lf 213012) (lf 101716168335525) (lf 101716168335525)) (lf 102762974726248130400632900) (lf 14020102025499227619388) (lf 7895918118056491204636)) (node (node (lf 64324987297813) (lf 1044925280483426340) (lf 64324987297813) (lf 64324987297813)) (lf 14832804045) (lf 3408153) (lf 8043735266125826129950))) (node (node (node (lf 9961593105863934074890) (lf 141296371154952) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 1564849) (lf 1007723) (lf 3260771)) (node (node (lf 990895282853224588) (lf 1318994) (lf 990895282853224588) (lf 990895282853224588)) (lf 14027432133) (lf 2023543) (lf 1116979577060089886)) (node (node (lf 1342130966965370890) (lf 91262015455254) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 65427317907479) (lf 1056895) (lf 6863008536317934354460)) (node (node (lf 3825541145) (lf 137452242026566) (lf 3825541145) (lf 3825541145)) (lf 14967038159) (lf 3211559) (lf 9371783753541599313964))) (node (node (node (lf 79724190736521) (lf 1098966829160628236) (lf 79724190736521) (lf 79724190736521)) (lf 680003) (lf 15369609389) (lf 3178869)) (node (node (lf 270353) (lf 9126985736) (lf 270353) (lf 270353)) (lf 999913480378695822) (lf 66528440295513) (lf 1144046255204073539)) (node (node (lf 7449468943) (lf 15570108438) (lf 7449468943) (lf 7449468943)) (lf 14564384981) (lf 3326211) (lf 8043735265026314502172)) (node (lf 8254873627) (lf 1827025) (lf 3408193) (lf 8043618185729653817398)))) (node (node (node (node (lf 109962438312073) (lf 9372081006510169096264) (lf 109962438312073) (lf 109962438312073)) (lf 16980091053) (lf 15638241445) (lf 3457357)) (node (node (lf 84626873552489231146975240) (lf 17247191062) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 14362984647) (lf 140203773485263) (lf 3506557)) (node (node (lf 100617059377319) (lf 7305793436785970806798) (lf 100617059377319) (lf 100617059377319)) (lf 1522263958689046594) (lf 69827243499579) (lf 9371864807339775852568)) (node (node (lf 11879702697) (lf 15570108442) (lf 11879702697) (lf 11879702697)) (lf 1810525) (lf 3440913) (lf 7379535385880762466334))) (node (node (node (lf 112711552868493) (lf 9372081028500401651824) (lf 112711552868493) (lf 112711552868493)) (lf 12819226783) (lf 136905372803273) (lf 3539291)) (node (node (lf 50031738707979) (lf 1125990077601628196) (lf 50031738707979) (lf 50031738707979)) (lf 119310502109321) (lf 66528305913909) (lf 918817891968114712)) (node (node (lf 101716168319113) (lf 1044925280483049492) (lf 101716168319113) (lf 101716168319113)) (lf 1098999269854716100) (lf 16980599029) (lf 9297870667660967264284)) (node (node (lf 1098981675520925860) (lf 108864805060676) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16980353181) (lf 3522841) (lf 9298140884738121613342))) (node (node (node (lf 113260302041231) (lf 1157552656710696968) (lf 113260302041231) (lf 113260302041231)) (lf 1548465) (lf 16175161549) (lf 3211625)) (node (node (lf 34636696870927) (lf 17248927854) (lf 34636696870927) (lf 34636696870927)) (lf 990906280989720716) (lf 1684415537923154006) (lf 927833887450095656)) (node (node (lf 97318390243469) (lf 127550328356886) (lf 97318390243469) (lf 97318390243469)) (lf 1108007568621101254) (lf 2105599) (lf 7527109337371195686940)) (node (node (lf 12416639145) (lf 16509747282) (lf 12416639145) (lf 12416639145)) (lf 14966972575) (lf 3424553) (lf 8043618181331607306286))) (node (node (node (lf 7674638256168252833928) (lf 141296773791758) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1459212463857246274) (lf 1080992568731861164) (lf 3252619)) (node (node (lf 1319057) (lf 108860778528776) (lf 1319057) (lf 1319057)) (lf 5436465225) (lf 113643749955258445950812216) (lf 6862891436130552741904)) (node (node (lf 131403384938639) (lf 16778215446) (lf 131403384938639) (lf 131403384938639)) (lf 14564368585) (lf 3482023) (lf 9298140883638609985564)) (node (lf 4094124077) (lf 1810641) (lf 3522881) (lf 9372026953419035902006))))))
set_option maxRecDepth 524288 in
private def p17829 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x157c2b18829104e081c085810d0f9610c422488ec890b00ec2b085650abe158c414882b0fde288c25e8207084a11ec22d848511e1081e2b0856514ba120201dc5610aca12042af8563105220ac4138555080209bc131802d02d216040028825007620243f78207144623b4424842f0862206c3e580150e16066c18680750b3a15ec34b853d07621dca404c02d0ac215942408169104a157c200826f04c6296c210847b08b620243b9c0d30ee5296e2b08565090205a452d48258ac6157c4148561105609a413184b9097a06fc3f745c18b821a642db45818ac6157c41485611056160425e8a5f0fdd16062b08565090205a42af826d04d200ec0a48a610f9500ee2b08565090200b42af88270aaa102c1fc826d04b610b420c847b0c5a116c404877300761c2c07b819b061a12cc33985810b4601c4025818905f21f8c02888209013157c2b0882b0aaa10041fc826304b603cc1d8820d0a7a1a7c2c085c5019e07ec1ce8809016e2092530c5610aca12042b1855f105220ac413855503b206642188a6100761dcc1d8820d0ff214f41f5869d0966298e2bf866e94c3158c2af88290aca209c218819903b21554203826f04d21c2c18684b30cda15f4343850306e61c7e057871e94bf15841348565090205a413184b9037d1216289855f0ac220ac20083f904c6096c0fd839d1012146c4124481890a10542404a5d84da098c0b64a5b84d2098c0df4a598aca158c2248017088d22f62b2856311da22f40a0844e90b7158c2af84ec90b3216c42c82a310bd295e28182ad0d1619c430a4a238ac6158421084d291d30ab413c834891bb160c2f14801880e09bc13480aa8ffb2804305433f83360c3403a420b8abe158c40085611006101c200833f0416108c20c842111da12ec1a487fc8fff066c18684b28ff7081c29e47f9841a0ec4281853d0d0a1fae34c86968f8f1744303c6410c0d082e1058416867f157c2b287ff0ac6200421787f9041615843fd833f08fa11ec3e382db050215842af88030ac620043fe84bb14ad1f1e2af85650ffe158c40084310f8e09a413187eb116b042c0df433f8ff6157c2b188010ac2200c203840108460cfc3fe84bb11d222d446645bf8b0616fa3f5c55f0ac620042b088030fd612f4474840708020cfc46687fd116b0cb444c47fb84160b7e210841684170b7c10584150ac6158422d8a5909a212e42af840708020d0416d8a230ff50b7e20a85630ac2116c1058a5909a2157c40085650ffe102c136826302da0b7c2428a4d0ff2226e21788dc8417157c2b188010ac2200c2038401041612e425d83430ff91f4e44d84f5112d1d6e20a85650ac615842058449088e042c52684848417082c3ad8a071131082e503820a8eb7281c2af8263080209bc43c80d70eb6030c45a420b88b61054016855f0ac620042b287ff0ac2200c2aa84070802296408081690fa612140ca820b02ba0b6c2f683490afe1ff434e84bb075214f252cc26904c6096c0df81fb0361288e2af85650ffe0c142b08803005a158c200826f04c6134451180d30eb5288e1d68555080e1004106853d0d3a15fc30f82d504f20d02301c4130c061a4432842df8abe158c400856110061594205840104da098c0b68485088e0b7c14084d10ffa12ec5114a5790f2157c52c8a570eb52966200826f04c6035a52bc8b501862262511c8790abe09b413188bd02da056c3e94a078852281a316c5650ac2116423d4571800618b433485708b0b1a442c2411d8bae04722eec5dd14460a5252ac1b70211294e2af83dd081d294622085108e97294410181ff0e9529463a3820b0ed5292e18a8a4a949f03ec0694a4194820fc2525c2810589291e1ea8a4b148d293614083b705bd292e1d983b5051917de2fb8250948f0c44523840e9493042c0a44a4785620bda522c5830c9d290e2be868694831914319c6990c65192e2c0864b07e128fe1058a3d875a057416a85ef0c43193431046a38d4a1a8a2d8c6930b6128ee1c2850e918310741454445888a1442438c45b08fd21be0d28217021621c44378270917f22fc4608270947303f4056840704e128de20c8416814f03f40534a3585020b22519c45b082d287650e85b0815b03f4056434f8cfe165a1a6c34f069a0fc2518c54b09e128be22e8416945b1a642e04a2b84a219bc33885fa8c4b1a943124a298bae0462329c6530825289e2ec85b38cd216ca512c6410c1d15e62bc85dc944715e430845958d261652510c2750aca158c22384490542049c14981190c1e19042ed4a1f8ae2000a306c60d143b1a4c3154a1b84fe15a630185690acf159c00145d38af2174a50cc423082d0c8613b8320942f172c2f249ed88aa27b250aca010c51169e34885a68c5f190431746578cae104a509c4130642195e32b8a118cd218b2507c2b3088d175e20985d70d26194a506c0c3011515b62b685d70235282e32b84128b971a442e5456f8cfe15ba504c07700c1281e2b18561037a134a502c5e70ada175c08c4a038ade000a500c6910c0527de4fb85d693ff104c32c85738aea15cc00149fd8006172c348856693f700ac0ab49f98c1a27de2b6856b8ad6000a4fac65313e71a4c30645e98cfe17a232ac655082527b64f684130bd219fc32a49f18bce27be34985d6915305cc45449ed805605cc0ab49eb839a13b24f4c11f0289) (ReplayFast.packedGroup 6 0x1c3c3e8819b061a10c447388d30e1a13f434384d10d120a042cf882b006201d2386c5610abe101c1fc84d706a21a5e1af88388b930c24217836f14ad11ee21081b308f5171644b88cb065a239a2e0c41b082d16de01d85610abe102c203826d04d2052416387d10017002c40f457d876220842be853c8b070ad414445278ac2157c3b98527107115f634f857b8c9a1712294c5650ac61122293c09111550356131825b01aa07ec0b6c45b05bd01be03787810eda02f43a0406f80de1ebc059881881ab10041fc80d5073a15842af852681ab1004131826f01aa157c1fc825b0a52281c2bd816d10321db405980eb0f5d05b61318a07080209bc06a855f02da1e04413806e82db098c136816d0ac2157c134825b016e1e143a6851b10fa056c45f457b84c609b40b685610abe21b445c88ad02b61f743ec851b0fad14a62b0855f0a51149e22d85268a57160c2e44207945612ca0c1c2b5003901be05b80b10f8100ee2b2855f080209bc131806f0076035c3c140cd88b614aa01dc06f0abe1594205826f04da09a4131825b0306033403f8a390e1a1c84103803b0062214404d886a840f157c2b18565107a09b412d826304d2033451c8721081609bc037807f0e1a158441f82070af612ec25e882f0fe6293440e871f0012214401788b50fb515ee103855f0aca09b412d826304d2060c0668a390afa1c82103c40b00de157c2b18565107a09b412d826304d2060c0668a390e42076c1b9826f00fe1c342b0883f041a0ec40798555080e0fe425c853d0d2e15ec322868509fe135c1b1883706aa0d5c439885d00d60fc2066c1830ac2157c2b2883f041a0ec40378563107a1554205840707f20014066882f10021c841b981db0b6e12e4103803b149a14f434b857b0d0a13fc26b8363106e0d541ac829d11a1081e03782cb0b6e281c10345b78abe159400280cd09ba20ba066c55f0aca10041fc826f04b6033407587c301660e6c41d40cd8abe158c2b2883d0ac220fc10683b1080e09bc13485b706d603cc0ed8083014a170406645b781561c820eac5650ac212020c1c1830af61a5c2b0855f0aca20fc10683b10ac620f42aa85b703aa20ba3e7c42b051516de0c1857b0d2e15842af8565107e08341d8855509ba12e429e44dd880e10041a141d5897614f20c1c5610abe159441f820d01e601bc2b1883d0aaa102c203840104de09b42db868503061fcc400872106e6076c05180a1000a020c03f882f0e1a001c00487cf103a1374080810b0fb600bc3f382c903aa0d223f3c19304f20a0401d8307147913762aa826d04d2098c0df814903ab12e42168502830709bc134855f0aca158c41e85b70306208c390418383aa03cc1b98081014101be2b0855f0aca20fc2b1883d005a200439080f506e6076c0c187f300de1f9c105c40104de098c069406f8aca157c4008721104e1f0c047883700de101c1fc885706c5060e2af856500de20043908857035e060c26e820a8fa71f4c44c48578ac6157c4f547cb81ea1f2a26ec55f0ac6159441e840707f222ac1b184dc8bf3094405185f90b731a242dc482787f209bc12d80ea8fcf1e0c1d8808110421704050460f8bf209422bec86501362262037c55f0aca2004390806f0ac220fc2b1883d080209bc13181830fe612f42be88990102034c3c1457d900201bc2af85650e42288c0c1c5650abe0fe4137825b035e082c075808d0f8501be0c1806e8aeb10742234183914615942af8183110215d43f388a905e612a22bac8a3030622042af856504da096c0c282f31189060e2b2855f04da096c025818280df228c2b2855f04da096c0378183110101be45188a5100221640b788270096157c2b18565107a200439081db06e603d401686f7000a01dc051870d0032006c2dc8127054215f408c859f0bb601bc2ba83030c1e0a4a413c25b04da06140b788a3114a15942af882710ae107c51082e1118b116425248599146157c2b287e71152129e22c84a690af215c45185650abe09b41348143114204a43e74183830605c43f3484981ea029403a88298b721a242cf48278816101c1368269028e0b1c38f4825883e111a2f8c6a50be1208e20380aa886719342de4191832212ca005c4330015208610680d08ff712f43fd481b83aa140a3adc75b10b2231415388ca901309b41348a488a6710c429947ef87e21f8e2dc86890c8d15fe2bf85a08f9702942e080d08cfb1a4c33e475b90b20aa43ad47c78852044a005c00b10bd137626e88368ee7158c2b0855f1082137441c475b854a234a38fc5650ac6113c2af883d0e421f3c40e8435001a217a385c5650ac6102c20382c5088d194616082888bbf1f1c08345818b061692299c00710bd12164fa841288f7158c2b084d282eb102c137826d002a01fa086c41f0aca158c09d844880b71944209403b8aca15841368263090200ec02d8a0702d9016e01d85610aca120413682630b0205b42af85631052158441584bb1046121401d85650902209c2aa826d04b60404085810d0f9611ec31681d9033210c422d875b108e23ac47785330e3e001409985df0afa17e43368251096605d4180830d0fc62084385805b03111c7e01d84850aca1584240810d08f61d6c2b1855f1052209c08587cb0862102c203826f04da09a403f885f0e16001c38f4581890a00ec2b085650902)) (q (ReplayFast.packedGroup 6 0x1584205826d04de004c03e870f0ac6210401d881f085e0d5c442885f00ce21d21abc2c50856073a162c55f0ac2102c136826f002601f438785650ac6101c1628357103e20943ad43578b6e106438542f790d6214c033887e81cb15842af826f07f2096c07280ed0f8903962b0855f04161e14016840b04da09bc009807d0e1e158c420803b080e0fe413480af0e46039413c8305103e0d5c00387d103b221fc02782f686af004c2af8561081609b4137807d0e1e082c3c280e5080e00ec2b18841005a09a4057872304f20c1440f82c7083a159442981d908910c161b9830d033603dc217800900ea0ab42d286010c3103962af856104de09a420380af0e4603542058401058a0d2440f88310012020c42940138ac2157c2b18841007609bc20383f904b60014009842f0862207c3e88199002e0054391870f01ea076c1b9830d01ca01d42d086710b76028c07687c5011e1c7a0ecc0d50ac2157c13482630f0a020c04088310fea0a040df810b009103962af85610076158c4208013085e207c21887d1002a1c3c00b872303320014137840104c600b4072813906c2121c0ec80d70f0a00bc04087dd02161fd20ecc03b061a15842af856310821c8c1b981db01ea155405285bd0c9a19cc25740e5805a00ec2af85610ac62104009842f103e10c43e880170e4610b41368269028a00fc03dc0d50ac2157c2b1884110ae1f4a01fc0d50ac2157c137840104d2098c06b81bf0f0a02043fa40138ac2157c2b1884101ca0d5c0728199089e0b04009855f0ac201ec33786710d16158c4208555007e1f4400b81410e460dcc199850280f700ec2aa84b2807f049c2b285630832112201ec08307561f2a009c00501aa15842af8563108200ec137840b080e100413683eb07d20c34182870f105601ec00a8013007e00f401687d10e461f743c281d904121f2c041847a889f03940cc803b0ac2157c2aa840b07f22214469844f092212c418082f785ee20b2248c0e501aa23b40cc80050ac2157c2b1884104d2098c33786750ce218042f184910e46005c3e881d902660404254c897037e06dc3fa44918b761a2c42388d30ac2157c2b188410aaa101c1fc81db06e6140405184d706b21a5a0ccc03b0ac2157c0cc819b0fa20054387444f8ac2157c20583f9090e0b8c17d882c86cb03542b0855f080e100413c833508f50d8620583f904da096c1b0433381aa15842af85631082101c200826904c606fc1a487f5097e20c2072c5610abe207c00280d504de0fe412d80ed0f8a2004391833311da221407288a68667157c2b088010e46207c00285650ac6113c0a083650ac2157c2b1884103b6035401d8555080e10041348263037e1fd419985c9113209e4042847a86cb157c2b088010e460fe412d826f01da1f1440f800501aa22f445080e511050cce2b0855f07f2096c13780ed0f8a06dc445887f01cb039407885610abe158c420836f007610bc18480d50aaa101c20083f903b6023c41c836509ae1404343868b0d1a1a24338864d0c8e18542de83f1055a0294199827908f70d24418436185f6062c2b0855f105a00ec3f484910ac2157c41685650fd212a40288886867f19342d1419183360c34038417581da03943e240d581aa10b421084b90ac2157c2b188410aca1554299833f03221c8c0ed83730a061a1c344866d06c205d42244361885a00ec2b0855f0aaa1ffc387419181aa06442108a588683193433987fe867f03540c884210ac2157c19f8a590e450cfe0168191000a035421684b90ac2157c2b188410076155407a81db06e6140c34386890b3e0d0419f870e8683158c0c880d50a6610842b280150891073e2b1847a832303540c885330566158420384210ac610041a084d0832314cc2b0855f0ac6210425c826f04d2101c057872303b60354216855506e6140c34386890cda108401d856508160fe412d82c506c21344140882b060a13ac2938803039e112408f81910fd113ae2b1855f09d514ce2b180d5084211ee2b2844681ab09bc200826301a60352167c3a3059d0d3629987d081ab157c2b08563108200ec2058407069a0354164881f085e11ea06ac34d0abe15843c28563108200ec2038401000a17140ed83730e1a10bc218881f0fa2005406a870f005a066c186884901060d04418470d869a11ea2e2c5610abe13f6137840704d202ac391447b8ac2157c203840106821714418434d8abe15841a6881f007615842af8563113621021a6c55f0ac211ec3fa87850ac6210401d826f080e09a41a680af0e46035427e804710121f44218889710be13fe04d88a689fb15842af82811062020c449434d8ac2157c2b18841069a0d5e0ec81db0fa2005c391434d856a001425c85610abe158c420803b0aaa101c1fc84fd0e460dcc1a684310fa20054387819b061a1c8427f84d706be20e41ab882b050220c404188950e1a223a1abc0f3075e00c403a85a50b421804338864f0b760fc41ab80a28e4300ec186819b0ac2157c2b1884106e603cc343868d0d1219342cf85bd00ea0294018808310560a04418434d8ac2157c2b1884109fa1c8c1b982b5000a03cc25c803b0aaa101c1fc889711ce140c04186870d1a20c4344864d0502191c2de882b01460c141d7834d0e3f0d8441c44fd856a00140798421097215842af8563108200ec2aa8013002e) (ReplayFast.packedGroup 6 0x28607a80a0813f03d404f40a381ea028a29cc5590a7114f62ac853c8a6b156429a453b8ab214ea257c55d095d15de32686168aeb19342e340038be6000a2b7c5f30b5915562f9858c86eb19041ba45538c8216aa2a8c6410b15153e33886268a9b19c430f45418ce217b2299c6890c6914a634486128a4f1a6430e45118d4a18e2287c6690cf1143633485a88a1719fc2c845018d26197a27fc6930b0d13f6348867689d71a4432e44138cb2104a1f8c64f07e1137632483f0899f19141f844cd8c860fc21bac63706e909462fe8250897f17ec12840038aee000a18fc277063d0c8e13b832281cf03c4073407381ee01ca14bc275052d03a607880e8828b15840a244b78ac628ea01dc0fd0075064607b8190896315743ff44ab86fe292a18ac315149901fe07f807e80f303fc03c407d81fe01f2076c0f901d903ae07c80ea8953159425b40a981fa02a2055c0fd015512462b1851088f7157c2a9444f8ac6143a224c5630a19102e2b1850a87d7157c2a843b98abe153a1bec55f0a990dbe2b08540833303fc0cc436b84a20fc452285fe86cb17d4128436184a218042ff425785e60a7a0c6c0770089061e0c3825703190d5e4f985cc869b114c46f43418c821662105c02704150cce27a84e0866319a4340429384ea0a4a162c8db072222c2005c5610abe0b1400588110a2a203a18ec67f0ccd0b162b0855f058a2032184c391060b195c19142f78bae046a162c8330a2e20d2137c65b0825002e28f851b001509b62af800b0fca146c3f04269809e01443c8420b81b20164001856f0b2d0766079808303ae02920eac009032600bc42441cf899a105a0ccc31d035a01f20bac55d0961051626783b90a8104362b081e7098e1432072c20d0a75035e20e865081ab108c14440d388460a32068c37907ae0c4420740af88b212aa043c0f3041200bc068407b83b60dcc1f887e3014100ee1be80aa801715842af820b0f0a002c06a85610abe101c2008349106200ec04184fc807715842af80d5080e002c200834901ca20c2009c5dd0235002e01d800b01aa15842af8563108209bc20382690026226416080af0e4601ec41884bf0fea06bc4138803111602343e2403b801615842af826f080e09a400982c1015e1c8c03d88310106082c3c24013801610740e7400b8016012c2b0855f0ac6210401d826f0816101c2008263002601ec418836b010e10bc218881f0fa20b1c00a8017000a0664387872301ee0c3403981db0b4219c42dd80a50106034c3c24087912e157c2b0807b10620354476832f11cd01ee06a84dc807f108c1454013807615842af85631082004c40f842f01aa101c20080d702e9004e2af85610ac6210401d801308621f4415a80d504de101c200826310020d0c08680d30e4620c4041878480270ad442f85610abe09bc2038269112e02bc27f8722801715842af8563108200ec13682690026002c01f807b010e22142178431103e1f4415a8148810f15942b182b30ae901ee06a803f1112002c199403f8016004c01f807b05720acc06a85610abe09bc203840104d2098c0df80af06660d243fa8723010e226203dc03f0016004c06a85610abe158c420803b080e1004136826904c606fc0ba87f508621f440a48145056a005c03d83490e46021e0428830807f002c2b0855f0ac6210401d881f085e00fc043817581aa23b445d85610abe09a413184a8810f00ec2b0855f103e0c242b1884106de004c147842f0556185c326868d001603542b2855504d2098c223841d037e0ccc40d87f4807f15842af881f04de102c136800500fa1c3c033803e8017040400980d50ac2157c2b18841007609bc2058407080209b4005870f00fa021c40f842f117a075406bc3430f9d021e06a85610abe158c420803b056a0ae400a81d50fa210c4476400b802603542b0855f0ac6210401d826f080e1004131800b02ea035c3c281d9056a0ae41a481d5106223b444c8879010e10c401787f50fa2042c3ee41d98ac2157c005800500760c34009828f0ac621042aa881f085e0dbc15583410c2d05d6002803b061a066c07b8013051e15842af8563108200b403a85a50b421804338864f0c3216ec0ba881f085e0dbc1554175800a004c06a85610abe158c420803b0aaa09bc203840107f2096c15a82b9069220c41b580e503aa222447688cd08620cc43e883f1002e1c8c0ed8175014507562b0855f01aa101c20083491062039419783651191039644c81d51119002e00980d50ac2157c1378407080209a40578723001600b401f881f01ca214c44c80070fa204341598349111a20c40eac32b1129043606a85610abe158c420826d04d21f4c42b814681cb15842af802d007e207c1378269080e02bc3918065002603542b18841007610041058785010620c41a482b303b20d3201fc55f0ac209bc1348407015e1c8c06a8563108200ec004830510ca0d94429400b8abe15841378269080e02bc391810101aa00ec200826301ae0bdc3c28083010220c43fa8349085600fc01780310fba20ac08582810fa214a4005403f84f215842af8563108200ec134825b10a20c14003881f0fa20a0443781d4802715842af826f0816101c200826d04d2098c009807d0e1e039416280af01ae1c8c3c282f7010600fc418842b06ae292c163810d0c5a0d821abc0e50abe))) (q (q (ReplayFast.packedGroup 6 0xdc43c245ff881203e40eb81d30f121e5c26584448abf102413380f90d521a842a384d7089212e4262878a89c710241fd826704b2138c227855f08911516272806e8a73075c0cb800704a21a6419f878082eb03e407d80b109ca01bc07f8705061a0804204826701de043422785ff0e321efc066842d097223cc29c869d0d3e298c325854502e9139620483fb04ce0964272844f0abe17fa3c5c5390f7d1e16004830b0f0702943c0c0c300e91a6600381970d3202923bfc4cb0eed1df607c80fb017a02dc28d873e8ee703fc07c870303361ea23b8c0f901f61eac059876888bb03e407d845c8edb03fc07c8703061a0c0c3d484990f451c4e07c80fb01fa1c4c059871683eb064406180a083e303fc07780fb01fa1d943bf877d0e021c543bd81f103ea15640ed819b061a0d8433a84ae8ed71df405887bc8e3302c41d887be8d1303e407d80fd0e3202c438a45f3811a07442f980e88c8f03e407d851f0a2e0cc22a5c0f901f6145422ec6470f5910ee0e6845d0a9613b4091841703d610840e6854b09da28c41bd849108ba10ec20b45ab86a217f22d4c29b053e0a841a5868887bf16ac2d4423587be03ac1298255047608d43adc1bf03611d360ad81048b9300a42e440f181ea03c41a980928abf0ee42af847a8e830f6c075472783ce132c24841a7834e01fa391c02700050cf619d833d081d1c8601580028a5f0a74188829e87f3116c297429187f20a4238fc45b0a7e14b2387c32b0b891c3622a84128b9f056c5068109039314342e741b9839206e40d8470b84ee284a353c2b3083a112a352c1bd0f8d1a662dc860e8c1703fc07e8127000e008442743f987f2182a34bc0830102177a0eec1e503ba048a349c16902291a4615c829a82eb066c18681748d17076c1b980a3105201ca1bfc1df033e047c0a3435b86fe0ddc14e416789e213b41ad849082cb0fcc1ff82f882c3059c0b0827082bf057c0b282708d130c7c343ca1504f9051610d814481a30a640688289076e1f3a341c1a306260c6414d468186a60c7a33fc33504fa02242b786088cf310ac0894381870a0e043e7462d848218b233bc23d0771034606883d70f9e0ddc207413f827e044a18cc3190951085e09c82168ce305fc092466f876e103a10bc111042e044a336c13b024519a627684f106f612421eec3dd07d5199e2aa86088b27003c2c285928cbf07ac21d81488c5b0f74316465d8136004200bc387002d196e151827c843f087c138465983c60b7c24840ed84760f7c07646578ade18c2329c0ff01fa04e400c46518c620c7a327c6310b1f00a4001401384ea004a189c313093a068c2544037806e003c27f858e843b06f40d8404380ee0634021821d149d19360f186190921168e27385fe8abf11742e0444583d61112067c3b10fd628b429d81f7019d11ae09684390abe046a21ec43d082d11862358461082d165616d828880b316542d880590b46025a30cc45b146d002e005861881a3002c06846498016291a207c00b081d09c6005827086630cc43df464781661daa2efc5df04f9191611785368c731dc43d980b1100d18d6393878d016e1e2a301c07700350d660fb815680270d640e180128663205c058877e84c70cc413145798052015a182c3550609137e28a87ae8803135c2a342638a86137a005c2630802115c32a85e9001607dc458400b801605bc4fd88b0823304ac08c4563827204422b0c1b7020d157e2bc866484c7239422d85610abe098a253c45b1431101e22c8416880309dc46d43f9940209f21cdc639095d0e6622a8634869b05e408c42c58c0609f2005c55f0ac2002c22d82638a4a10041fc839a8017002c472425b82e6046208ec425082d002e25388df094e0d34005811d10b5002e322851304c6096c0fd800a84db1fac267400b8ac6157c13684ed001509b6136800b8802144c1fc8399080e0d8c005855f058a20640fb88b711660d5444f426d8a2610041fc81cd073209b40b988c2823b07340e088df11b6230c13b817302390cc61988a0a8c8b150c47046438912104a2b6c56d0b99140632985010871190614986118aaa184231cca630d4d18de09c81208c6b00940a945658ffa0a4a253c5650abe129a316c4a308f5189e0f1844e830f061c0c4819f0245005e00b81e9015906860d0807e821f06bc087461f85420a7230ec7eb0bed165e0e1811a82ab165c0aa4619842e067413845d98662176230bc35101ed185618f82a106960a72309c2c1118118364fe81048c030e8413f45ff83c611222b4c2b5053909ee2b4827a8bfb0cbc18f4341868217aa2fdc1db06d517d6157829a8be715d412845ed8b221a0a2f1c2b3053917761bd84488baf0a84192828a8b9305c40a945c7854e03da2e2c4f5098116f62c884128b6f03dc306831e8b5b10ac08a45ab86560cbc49c45a9935a0cb44a045a5825e04122d1c34b0b430b8414f45998c5e17422cbc15902291646317831e8b1b12bc2beca6309b9075618581d480f703d403d40f381e615f22c5c5590ff100f61b6803c83b30db40ec40e58ab203922c3c55b0ff515262b18a50888b158c222427f84e609fa281c55b0a05033e07980ce8a8f155c2a345378aae152213ec27304f909ee139827a852b156429b429184ea0a4207bc275052901d607b807480e303dc03844b38aba12ca052c0f50149) (ReplayFast.packedGroup 6 0x3fc07c88af01621c141fd80fb04b2032c03883e1005e00c431a863908f211c419887090a7617ec28984df090e0faa050c0ff01f222bc03d80b10e0a080407d8307061a18e4384846d08e20cc431a802f019d01ee45780ff01f203bc07d840d04d603f43d3871d0e0e031405080f303aa1dac2ad837300f6108438f87c500de08bc0618813040a10b43cc40cb897e0dac2bf80cb00e101ee07e871d03aa1dac1b9855b01e6031407f870701f21e9c45780ef04c2100c126881300f6066c18680c3102e037c06d822b044e0dbc34587df0eae116c002800700121f24402843d06fd093607c87a7115e0fec07d840d04d60964126822f045601bc3ef849b0952093e30c83ea849b03f438e81d50ed60dcc2ad80f30142031407f870701de03ec206826b040a10b4254824d06c21c9c35087d5005e21dc024846d06620ec429e424d81fa1c740ea876b06e6156c05080c501fe1c1c07c87a7115e03bc07d8193031e1f543ef80c908e2126c198880700de0ec429e830707a209b2102c55b0b16140c40b868f08de0d840c987d483ab03cc05080c501fe1c1c07e871d115e102413380ef0f0207544258491085a081c4098549087e1f24010800710c50756457878101e6028406280ff0e0e03f438e80f90f4e03bc07d84210e3e1f14037855703aa204c0cd80c306c20f9c1b686a1101614f4262881683ab03e407d88af08421c7c3e287ad00dd03ce05080c501fe1c1c07e871d01f21e9c45780ef01f6093c0e881db03a61d5c3b587ed09ca01bc1e881d5098e132c198880b07620db4041853d01e61a7c01780310c961f5431c830d08e2204a0eac0fd0e3a076c3b581d10eae075c3e4824d0812099c13084030a921934409836f040a0cc2050c0fd0e3a10241308403097212ec40b836f014207440ed87570c9a1daa050c261080612e425d881706de116c07e871d08120284041880b14320d22050c0ff0e0e1f0c3ea8193018a03f438e88af01de02841f683e706e6021c3b5857b0f020942050c261080612e425d881706de116c07f87070f861f54017819301fa1c74457840901f203ec20681d5100a02841f483af0756212431c880b000a001c14087c9087a0b22050c0ff0e0e03f438e87c30faa0754402802f032612e406280f90f4e22bc20480ef010e1f2c2e1857b000e16e43e480a1088a036c3b5855b04a112ee3e8876b0976202c25e87ed01fa1c740ed860b01fe1c1c3e187d5005e064c25c80c5115e10241338261080606fc1a481010502057440286990bdd1f4625c80ff0e0e1f0c3ea8193040a204c2ac80c501fa1c74457840904ce03bc24887810a9210fc3e4880503ae1a64128460b897203fc38387c30faa064c1028813005e03f438e840904ce03ec40380490fa21dac2488549087e182c3e447d181fe1c1c18387c30faa00bc0c984b90812099c1308403097a12ec3f6880b037e0d240808279147d1f0e25c80ff0e0e1024133826101920cc4393819703361f2440985490ed612f445a87ec8e4f0324198820508c2204a102c3b10ab2031407f870701fa1c7407c87a7115e102413380ef01f601ec186876b09221e0421684b10ce619d4531833f06c21f0c0e887c90eae1114272880500de0dc41e884dc8193119423a8416818b22bc124824b0412032410280c5041a1f543f6881708de204c3e880ff0e0e0c3407e871d081201d4424833f06da0dcc339880b0ed612cc21687268fa31f5423287ed01fe1c1c07e871d04ce09ac002800700121f24402810b821610f40a447c78a7a0c1c136420783360c3410347c587f6096420383ea8f7b11b42a5457d861a15f425847bb860e00c4267852705a514d607c88af0f5e02140598713098a1e940418890810b22bc3d787130e3e12e407c80fb0f2201bc29a84c5098e1d8c3a98085112114d607c80fb0e5a08bc1e480ff0dfe1c4c204826701fa11742a583a50a6a1a5434e86a314c6151c29b84d7090e113c21684b10ece110421f87bd0e851ebe38f84b9115e102413380ff01f203ec07e80b7017a1bf4388879100de147c1e382250f5e1cfc10182950d2a1a743518a630a8e14dc26b8487089e10b4258873b088210fc3de87248f5f03e407e80fb0e22131426387350e561dee042889c8e1303e407d877b01621eea1dcc0f901f622bc1fd8259077201bc2048267089e1a2407f80fd096a110421f80210f821ebc003800d0e111f0607c80fb0e8a02c43c447ad8f5a1f023e1c00703ae01d406483608f831024133844f01fe1c1c07e871d096a110421f87c90f7b008400387af90d2219c2a188608f5b103413585050f33101c254479187f609641f5878d88b20b7a3b5c8af0ed62052198c8af01f203ec198478b844a151a3c1ca0d0b4e159a3b5c0f901f61daa3abc8af01f203ec3fb879901661d5a322c45b0a5a11ce22d8473082d17ee0cd84ae8b1b066c186858c8a370dcc2fd441b8836141422344df89be146c28b87c089bf137c3d341f581f603e407e871106d20dcc39b84e30e7906462df85810f05038e1e886448187030c186819b06d6094406380cb067e10cc0c880d90141030e0cd80c280f7066c1b981db041a01ec061c0e301c20374128833f086607d203dc20d07620c340cd837303b60dac1f880df01b616040c880c300f51e0607c87a701f608bc113806f09ca1fda34cc433067e)) (q (ReplayFast.packedGroup 6 0x1ee038840904ce03ec03d8769010a152203dc071115e102413380f901f602f439e87af0a9101c603d8071115e03ec3b280ff0e02066c384819308c21d22058c0d901c21fbc051407181f203ec03d873901fa1c5407f87010eca22bc133826b00e2031c02580d9009a013c3a88775019602c412481ff03fa1d243aa846501861dac1b980b90146001400380090e8a042c3b740b981f601ec03880c7009603e439c80ff0e0201343a8804f0eea032c3b280b103fa1d54061876b115e07fc3a4846f0e1201bc07480e1018a088c2da85bb0d46298c07984b308621f02058c0f901f622bc03d8071018e012c39c80ff0e0201343a8804f0eea032c037855701d2038406c8765044603f438a840904ce03bc05c80cf0ed602c41b2860f0d4616e42a380a309ae0db422484c50eed033e1b981db0bf1032e13582590946062205cc0e901f601ec07c873901fe1c0445780710eca02e411180fd0e2a1b4413380ef04d6001400380090e8a1dbc2b980cb0ed6156c0ed80ce81e703ec13582590a8e14dc26d84870eb2047c0c540e981f601ec07c8739115e01c43b280b90da2098420180e8818f01c407d807b0eca22bc07c873901721b441308403018e03a6289836f08421f14037851d13fd031e07d807b0eca22bc0f780fd01f601ec38a807101fe1c0406380070e8a00243b780cb0ed6076c2ad8765115e03e439c80b90da215cc002822304ce03bc13580cf86ca183c3518a43019e116c21e80dd823a0522067c0fd01f601ec38a87450ede032c3b581db06e6198c3b280f90e72088c36888af04c2100c1b784b908421f14281806f07a214dc3218436819703f407d807b0e2a1024222871f098e13143aa877b0eed031e03880c501f601ec3b280f90e72088c07f87010812099c0778073067e031c065876b089202c4086871f0eaa21340fe8250819703ec07f807b0e02031407c873901fa1c5420483fb0d16023c1b18778818f03ec07f807b0e020314039859b0d460cfc3b280f90e72088c07e8715115e135c063876b0d16023404780dd0eb21de42a384e900dd031e03880fb00f61d9407c8739044603bc05880c704a207fc0648748818f03ec03d8765115e1574426870908b611a420b40b181fa03ec03d871503a2074c3ac875509ca030a038c0c501f601ec3b288af01f21ce405c822301fe1c0419880b107c20eb41d486390eee031c038806f019a032c07480730b36033c351840081d303f407d871501fe1c0436880090ede09ec071c281119d033e06380fb00f61d9419882030ab203e439c822301fa1c54204826701de167419f87eb04a20a540ed84b908921daa065c0f901f601ec39c80ff0e020fec206804b009e1dd417c807b01f603e439c80ff0e02013c3ba804d0ea222bc038806f018e03143b28487093a038c1cd870880e303ec07c88af066202c41d6863900f61ce407f870107f609640388775019601343a884a30c8a0faa065c07b01f601c43ba833101620ea43bb80f9115e0eb431c83e10eca080c2ac80c50e72088c07e871501fe1c0407785f30eb213943b581db097e09442bf857500e603a40028009011e1dbc3bc8299095501c607d807b066202c41d4877701f222bc1d6863907c21d941018559018a1ce411180fd0e2a03fc38080ef009e17cc3ac84e50ed6076c25f857f00e601c4004802d062a1dba063c0fb00f61d940fb88ae816303ec03d87650662080c2ac80c501f21ce411180fd0e2a03fc38088af01de031c28b806f01621dd402783cf0be6146c3ac84e50ed502c628983fb04b203e407d88af066201ec3b2851700de0fac243840904ce02c424f82df03e228dc24840c781f601ec3b282030ab2031407c8739044603f438a88af0812099c077853b0d2a1a7c35086a306c207440ed81d30eb21dac3aa84e500de0f442a3864b09ae0db43bf8448818b03ec03d876501f21ce411180fd0e2a03fc38088af081203bc1f783e9060e0c3418186390e121dd4238845f08da0cc43a580b10a761a841b081d703a2076c3a287590ed6110432c40b1915e0fec07c80fb04b2144c28b808780de12641f5407b915e01ec06280b103e6021a058c0ff01f222bc03d80b10e0a03ec2ae85590e121efc236846f0f6601240188844818b03fc07c88af00f602c4382819b0e1203ec0c984610c69021e07c88af00f602c4100868901de03ec1308403010e0f8c1f3836906da0dcc1b887b90f6e1dac3d884e30bfe01bc1b0855f0a26191c262836e810f03e4457807b01621a2407d808703a2076c0e9879d0ed61e5c272806f01860cc438c80cd0c8e039434f86950d4603141e687b909ce0ee40ba8708818b03fc07c88af00f602c438280ef0c960c342a3870909ae0ee2061c2610806131c050c3f906dd021e07f80f9115e01ec058870504021a2420480ef01f6103425f83610bee09442a0854d14c61a8451684330d321ec405085390186021c1b58719075e031c1d58639014a1edc236800505021c24164842d040d021e457807b016203e43c487b101fe1c14100840d04d60f8406284af0e12110c2548087066214ec26f8499093609a43da408781fe03e4457807b01621c14100868901f611bc23686350f6600bc0ae80870d2e0b52062c04b01f222bc03d80b107f6103424382e505f21ed2061c0ef00f608042fb80a106c21a8425f8a630afe) (ReplayFast.packedGroup 6 0x8438981db06e6156c1fd80f901de096405080870e8601ec1f884dd0c9616042a6869f01861d1c0c980750ebe11b405c845d0e96144c28a836b00de08ac1f5849b0e9d030e05080fb04ce0984237845d0b0e22d43a9407581fe03ec37f8409081a064c019807505aa001400482790eba110c16440b9814203ec238846d0e9614ec22e407b80e222bc01780b301f6021c3a180ff0dfe008438981db0ab603e4183830306161d7c3b0875d08e2110c3a3807b032601bc11780b90071021e45780710166028407f80fb0dfe0f24010871303b60dcc2ad83fb01f203bc12c8051060e0c0c3af876108da117406185130a2a021a061c0b301f603fc37f80ef0e260f240508051060e1d7c236845d08e21d2c0038197007214ec06d869b0b72028a050c0fb074a0e8c22e846d0ebd01460038197007b02c41f8858100e500e607f80fb0dfe03bc1f483070ebe11c4236874b08ba0d84350853a805f008445780710e26076c20480ff01f203ec20187030e5a00e43c3800700a201bc05080b9060e0c343d087a908e211b431a80cd041200bc43d803d05b60d243d2405181f200e43c380ff0e06008403888af07f609640288307061a1db43d087a907d6117c236852c80a31c4c07c80ff0e06001c0cb80fb0e5a0e9c0ed83730ab603bc130840303221a8433a83f1071e0f1407287a308ba0dbc02887a90c3201ea028c431096100e607c80ff0e0622bc07d840d04d601443b98193031e18d43c784710f420c1c0508039093612a2028c07101f203ec39683a701fe1c0c01088af0e26076c1b9855b01de014403783c7013e1e7c04280b901420c1c18683030f421ea43d1847108da0c4c31a845d0f1e082429d822d0c390286457807101f203ec03780b9078e1cb41d380210e260dcc2ad80ef04c2100c325869f01ca028422e40b984c2100c289836f0a95021607c80ff0e0603bc21684430109027e004830b010306441f8405180e203e407d872d074e03fc3818021115e1c4c0ed83730ab603bc0408051085a00e4042c57d0f5100e61fd82590071014607c80fb0e5a03fc381840901de103413580850f5212a403d84870eda126c3d184cd07e21e3c31285810b7e064402882eb0f0a001414782c70f3d02161fd826701de09ac12c830d0b1a0fc4243819107d6001422d80dc810322bc038838d11ad01ee206826b093212a201cc4b5049d008603888af0812099c07f80f901de03ec07e802101660e9c05b87030e2e1eac03d8081088a12442a4879f085a00e43d4877306e2157425886730d32192c0e883c70a8a1d5a040c07b00e222bc01080b301f202dc3d583a701f6103413584b908421c7c3e2853500de11741e3854b041a14f434a86a3010209143b985370882121c2544081897200844578071016e02cc07c87ab0a6a117410683a70a7a1a7453186950d4603ec210871f0f8a01bc2a583c700f603fc381840904ce0204121854709ae113c2168441007212cc3d44081897200844578071016e02cc07c87ab0a6a117410683a70a7a1a8407d84210e3e1f14037855700f603bc1b0808104521d5a040c557084203e4077826b04b20d84116878f023e101c0c2407b80e222bc01080b301f202dc3d580fd0e2e03fc38183a701f61e1c003807b0972108438f87c50a6a01bc22e854b041a14f434d85b903b21e9426587930102227203dc8af00e2008405b80fd01f202cc38b80ff0e06001c0cb87ab0812099c07d8491007201ec03a802f006218d43d08467146d01ee07c80ff0e06099c2048491007210b407e8717000e065c201859f067e16e4294867303b212cc3d287a9087e1e7c1b888e880730c3418587a9087e1e7a010c071115e102413380ff01f6030c042849100f600e438986ff0042027c186830b0ece10fc3ae409f81fe03ec37f8743000e065c05c8072804303fc07d86ff0e86001c0cb81d701f21cb41338409092210b4077826101b2037c01087670aba12c410386730cea10cc46e809f026604040da81bf0ea5008607f80fd087e008442a40b981fe03ec37f8743000e065c07c872d0792099c2048491085a03bc20180fd0b3e0cfc2c085290ce612cc3b3843f00421d744218371055a0fc413c83a106921d8a01cc267081201c40428491085a02e426b88af01fe03e407d826101fa02f437e8711018a1c940eb8197000e00e439d843f096a0084397886110c60dc418580c70bc204cc0988101019e01cc2cf85b9014a06dc0df872a819f045c07c80fb04d60964025817903161ca2063c0fb01fe03e437e830b01fa1c441b883fb081a0cfc2bb80730556012c14782e305f61cca01cc0f901fa03ec4578071017a1c4407f86fd000e065c0eb86cd017e03bc2ae830d096219ac33986750d460cfc46e80750266287c501850d0a1600e40fa806f0a3e1e2a01cc43303ae192c05283a307422834081803880f722bc03880c304ce10240428491085a01ec22280c701fe03e407780fb0e261bfc367872d0ece1d7405d83c90aba0c342588371001219cc2bb864b055a0e8c1d08a1a818f099c2048071010a124421688af01fe03e407780fb01fa02fc05e86fd0d9a1c4439d872f0aba0c342588371001219cc5318577055a000c30480c509ba0e8c30040c580e222bc07c80fb078e0f0c03784e30e6d030e07c80fb0ee202f439e40b980e2102413380850891)))) (q (q (q (ReplayFast.packedGroup 6 0x24aa061c5cb140213f4083827d086a1302060c2a30d0d007e09e801e81630a84058829c817f04ac05ec1c302361764199409f813e24b205dc5550cc902e62b2827c816f246c20c891d125604ac13980b7017205340a8860c817309bc4ff85d30296041205bc12b023228a42ed85d50ae6172c0a7810481630d2c04240a385720a72050c34707fa0d1204fc3351225023609582a30bbd021e1a987210ca1011e0458a5501820564023408584ee16f2041c45304c500e62148038810310ac0684021861e008203dc2fd059d01d618685fa800f1094003407384761d02038c4250d2501be1c2844480db0dec2d140518846165201ec42b051100e60de821d03da0552019c2a904f900be0f480aa80430ffc202831105120a1c21383428013097412f89e8800f05a4088400587f603e407d8259115e01c400280b7017a001c037803d00120f841f283c50e66008439f82030a761a74531802f07d6116c296402f81f603fc07c86fd090e12642fd873a804303e407d88af000e01bc0388005017a02dc01e800907ca0f8401080fd0e22076c07f86fd0ab603bc017845b08e6105c39884750c6a00cc169862303e600e2017c261080600ba01ec2610806144c3be802f8f220dba004c8af000a07cc07c80fb115e001c037802100e2001405b80fd017a1c441b980ff0dfa156c1fd8259005e19d401e863503fe064c00483e9074a0e8c39f873108da1cec257848708e60faa004c6a101f203bc07d83f10a76002439f403d81f603fc07c86fd01de00f41f88307061a1cc4238873a807b03e407d803c805f00844578071000a02dc07c80fd01f602f438881db01fe1bf42ad80ef007218d4017803d874a0e8c39f84790e6100be45780fb01f201c400280bd01de00842ad80b701fe1bf407e871103b600e431a802f01921cfa01cc1ff03260d82017c021115e01c400280b701f203f407d80bd0e22076c1b980ff0dfa156c07782030a760d8434f819b0326192c39d8635060e11c43984007804222bc0388005016e03e407e80fb017a1c440ed837301fe1bf42ad80ef0a3e0f1c11280070e7e0e94101853b0d3e1a843258361060e0c340c987310e7611c431a4007800a089403883c70a3e008445780b701f203f407d80bd0e22076c07f86fd0ab61024077840d000e0e8c1d087310e6a11b423c873b0c6a066c0ff820706c210b421786a90e5e14dc2a38281091a1364161873305321cda003c8af00e2001405b80bd001208941e3851f004203e407e80fb0e220dcc05f855b01de001c39784cd0d4614dc2a384d709b21cdc07c80fb0d9a10241fd835f05321ccc24989fe801303ec07f80f90dfa0c1c186873108da1cea003c005044a01c41e3851f004222bc05b80f901fa03ec05e871106e603fc37e855b08120fec077830b099a1a8c2a384d709b20d8c39b40058042156c03888af01fe03e407780fb0e260dcc0ed802f0972108438f803901660e9c38187c500de0f1c00280090616027c003864b0496064c34f853d0c6a11bc22e400580e203e407d88af005e108438f803901661f1403783c701fe1c0c1d380210e260dcc2ad80ef0f7601c44578039016603e407d802f08421c7c3e2806f078e02d41d384b900421c4c0ed83730ab61e84002800708be105a003c0f901fe1c0c07787a90ee60c34040400581f21e843cf86d301fe1c0c1b9855b0812103400280070f0e15cc13d808500a20b2434282810c661e940418338807300bc38f88af00e21c4c07f80f901f61bfc367872d017600e4004875d007a0e8c1d0838b0ebe09ec0718762807b01c445780f901f61cb407f86ff0e2600e405d86cf0ae60024003802f08421c7c3e2806f045e0f2425c802103b60dcc2ad80ef007a0144346868f0c960d84183830d0ebe1d9c238846d0e95014633181db06e6156c0778503086e190c2c6403d81f603fc37f88af00e21c4c01c80090eba001c3a180f90e5a00bc210871f0f8a01bc11783c900420dcc2ad80ef0336063c03687670e9e133422185f1010d00e607c80fb115e00bc210871f0f8a01bc038872d079203fc37f84b900421c4c0ed83730ab603bc02880730ece00e412581930e8e11c4237875f0f8e117201cc0fb01de1c4c07f86ff01f21cb41e480730ece08bc01e830700721ef43af407383360c3401e4051915e00bc38f80710716238a017c0ff01f601c4457802f01661bfc3898051074a0e8c1d0845d0ebe1d8c2318073000e01ec3a14073915e01c4028802f016603ec1d1875f07421d8c07f86ff00ea1d9c186819b0d9e02ec010871303b60dcc07c807300960364026804f01461d3c3b085bb0196298c03784af091227fa03dc0fb0ebe03fc37f800900f610f43ae407381fe03ec37f830d033610242018073067e19cc258842f06920a043ae407b81fe03ec37f8409081a00140048a350eb9014607f80fb00e222bc01780b30dfe01d43b3830d03361b3c1e480bb00421c4c0ed83730ab603bc028858d0afa13341f88743085a17c42c0807b011a021c3a7848b13fd02360588072810f01c445780210e26076c133826b000a051c1bf81170eae02340e2407b804222bc038871306e603fc07d802f01661bfc03a8767061a156c1e480ef07e216042be842d03b601443a1819b01be08ac11380730e9e1d5c002837e80eb03fc07d8071115e00bc05986ff0792) (ReplayFast.packedGroup 6 0x1cc093867b02461c3c0e6897c8157027c023800902560534050c0470ac2174c011409f801225d2046c12b013d011e212800912cd008e196808c8013109401180091361008e0048273133a252c0508335004624340158573008d028600481548113026c044409f93ee0d3204cc2f105da103a047c3db00bd00be13980b0801310940048273016e00bc0ba891b065616a417989b301ba24ea017c009016e09e4139809f0842106405080cf0b52023411a856f05e6039401780ab036e030c044862901320c7c0658091011e06bc3cd409f8842027a072c17908aa018c08340dd80e61c3206dc3910e1502de00480b7019f0cac19681068013033c00c89af084227541958009128e266c06e890a819f09cc00c80db135e251c21084190052033a06dc4210215033e4ea89d30ace06dc0614025804a241a05bc2730b1e0232058c003011902ae3908936814b17b4199408d8c62182407c4073865a181c31780f880c70cb413980b102d5010e12b817f0ce20bcc03980628033109400c402f8e42267a00cc02f0032259a017c01904ea00bc49e80e50212263419a841901b626da017c01904ea010c01780f30156033a021c275008603f41968419010e263a021c279084210641ef80fb127d006600c8043126a10842118419130625c44c081b7066a0a8c046827d0bbe25ac30281270246143c0e680a480870064021842312dd017609181cd12c5010e20c8421003224cc196827501fe04cc4ad81b7016e030c04686090c0e18a402189170b561c3402e40a78846060200cc28f04ea029c4ce81511296108421189dd138a0a8c19a827d0046182400c890c814f09d408b8103014e03f405584230319029e0838423014e2512081c117020612e420c8190822f24dc08b842301fa26520c8c28f04ea278c4a6832f0182008c318890f0033010c00c418f884610944d4418d8842272a0c5c54d09b90606210899882f310844f24175884a10844da416b865a0b120b1c32d010905762108419130d055621089dc82a310644ec414f8832257a0a6c42112f5051e13a89f901d104ce20c8976822f10644cf410788422542081c4190842278a07fc9dd12a225ec07e89e281e710942118988805f108401740e5884210944dc40e182561d3206ec1b70b9d008e01181b70f05033e2118938814f0a8c05340c788422582060c32f0d0102de195865a816b008c2b940a58b8a2612023ca1b143e1744165850d008d024e2b68106808709d439140418126025c0e880a4805f108c4d6401d836e0cbc0174009818200640048423003900ce04d81b7065e04bc017c0890392158200ec9d1135e251c47f8973137e00cc20c89d28013007421080088033030400c801d008210844d889dd129624044ba81b7013600bc4e2841d01ca2762020c0c10032007421080410085022e24280e8808309d402088f712b625ec49981b7065e02dc4b7841d12ee04bc2b085d10aa618bc2b9808b016a0c8205bc275054a033a020c04111ea254405b8423128902de15280a7865603ca020c0a7008202dc4e5841d13c60a9c08b80b98c2203a205bc2a5065a03ca053c275120a02ac47c404384ea24ec4b3898b015626d200ec10307e60fdc1fa8043003a0a0c20c82c2803b01dc00e4019884200641708009136224044ee894b12ea06dc04d802f138a10744ec82a70c82045a017c2a50cfd002611a84230011006617080190842108c20c82350012029c01780b9126500be05b802f1289029e47a890311fa0a8c05340b992ee25ec09782a701c2158205bc04113c6045c308810c814f0cb405c405d92fa25a407f89788083026c19781b70d02195c044402f86a60a94148832b065a254200cc42104ea006421183df12ca021c4c4401d8c0600bc00e4019846a0b8413c83df001204cc47d4009883201dc02e80a708ee0b7405b804104ba086406e81b100120062053c077031a010c1fe83ff0806029c16181810c0600740f480c6814f0fcc1ff82f48033029c00c40e5825e045c072856082670a9405c4033865a04bc04d82a90066199c0084131839a13ba08bc2a7025e1972086c353052d011e0db804682170cac19689488213108c4d5410380ee282402f80eb847e03aa07fc1cd0ce103f619680fb854603ce13e87fd01d30d4c07b40c188420302062c1c7024903060608423123e249448889191246245413a80ab865e021a053c0a701560e1c00e40b7808201141de8a4e813f02dc06080f3013e246c0ee81b3037e086c107892904e6105406286290642016c1c4852d01d1031620c8a01018a24b207cc61504f903ce04f80b70182246c48e8419036624b4494892b0256030c2ef86290c2903be0f3849081d3115c49740c1813e0302072c5510ba1038e2d3808881c30d5c14940b7813e02da06fc72108aa09ba068c23101a103761098a4e81b70a8c06740d184660492067c7210c1209f2066c1e10155032e38d808f0f29032612083ea818f05ac0b18270816f02dc0608929125a246c13c80a104e6105420c80c7018a182430286070ba628442878413020e0c7c19084c30982049c1a583890a6214640908123053e0c4c0e687f10c5a10c42928930818f06dc48940c584fe09f416582a1053a0a6c1a580c50c520c7a062c5cb09fa041c08484c3024e0564298812106261202060c929124e106448b86810182)) (q (ReplayFast.packedGroup 6 0x244b7804302f609dc2168059001201cc0e6812502de006c105899680370734092816f024603ec06d804302f600a4004843b0946029c06c84ed053200ec06b865f003606c403281ed00ae0d040ab4073808605ec0148179001227341aa842100ee03da00cc073003200244b6407380320024039816f1382037c021817b04ee002400c820b132501ce021817b001200644e08277024a07044b681cd132601cc4e140df85c2023e021817b011a09dc327808e814f115c4e7408f811e0d2c14f817e811f05e4004842100ee0c7a02cc059011b00244e240598012265402f8059001225ba02cc101008605ec046817f04ee121c0478059038204940c3816104aa08cc210875a811f010c0bb817a811b002406e808d12b203cc0538168811b010c0bd82770012009c20c808f011a063a06ec0091375036e0858429039a036a053c12b0012029c0bc832f0ac206dc00e85d1026202442c840b581ba0462021c009132a010c00489c9138a09dc06f4077865e272a02fc009031d010e004817f008626ec4ca816304ae0de4179805f138a09dc0b4831b085a0b2403b8909016a1744070818e82ff002400c89be82f700244904179801225120b4c419011d016601380590ad5023e00489c680bf0a7c047805e81e315a415a802102fe0a6a010c0210be9035e26480f0819f035c0674109885604220a2c1450b5901c62158070828307940a0416385e60a6a03ec4ef07b213b2038c05105b605a4003807102ba21c40a240158636005403e414581ca10ac069803d028a1204241845902b9046e153812d02c6171a07bc27702f102564f980f713de16c404a800d023505ae1eb83d90949057e19280848283069452440e7876a0f4c0664059804e0162067c05105b601c40b48007057a0afc0738015019e0122075c1410582044204bc25b13e205aa030c2b3083a111c04b850702bd002e159800a80bf017c0758060828700942b9413987960f343e641318256024a08fc505082a106c22681ab0285045613b805a8083116c020410f84ea104a005c41d053a0a6c005841d02fd040e14e8103053503e62c285ae8073042c0e6803901b704940118668814301240a684828047042c12080f90142126c250817b0046084410a80da814304e4120810b021e0fac050837d07ea0734098866d092210a40de8114821f04e412080f90312068c291852101b503e6120810b0272043c0dd8023035e03e2087c1b1023e043a012c02b004904e6120810b027106260fc8023030a042e0e3810a82a30a7c29783d507660d6c06640f581ea05420c0c385089105fe1eb80868147107405186130b061a441bb83b707ae002c066402f885600ba0bcc571063d007e160801f0c25035e16d80d682eb13d4280416b82e60e62040c29b053a0c3c04041638c2200420b0c25304be06220afc41d141e1a9c0f585dd0bc505760d584430631001609081230cf2039411c800482ab09d4242861682a30da4267414f833206b412b84a8829b0efc1108a4e80170c3c15d8288800b00140054087800a021a084c005021102ae00280aa818f00140634099800a026209ec005067904e60028160810300140404135800a1922099c00514a50336002840e80470014138401f8046033400f411181ca107c01e84710895001600284a70222231a08ec171140a172208bc3250f9d037606e85da8227116c08e400587f6100c1ce800504c209640fd41118006235a077c38100de0acc0778678821b13b4291823703f500ee0f4803a81530e0c054410b826e048a084c679022a04d410f4107883a1132052c32f0149040e1eb836281ff0e0422740fd837a10a426a40898b4e022207dc1cd01f3048c0cf8124819b0e0c06640f186f603ba073c0d3058501fe0d4807e81cb10ac08840cf8432033a06ec2770ae5036e212847c81b3073427840cf8776293a065c385081502ae1d9837707a6103a043c28b05120ddc337405388ae02aa020c53f0a49008e09e81228007021c4ad800900c6008c1a9816300460d4c04380030a2609cc0428a0b082627fc19483270b66284451280f10646043407483c505fe0a941cb863f0a2216fc29584cd0082091c02980e68047021c01140c78226045409b815e81870d4c04240bd86a20c7a039c35500e5000e0018937010f09cc01589ff0012018e2288416800702f4043832d04e6256c1a986810c620214001845700c502f604380238046266a043c0bd065a09cc043897f08ae036a05ec32d004602f4385845713ad02f61c889d6816f0d5405e40638056269a011c0230012031c03180c3082d027e22a845713cd018e05b8009082e018c4a7827308b625540fb8391061227b4182834b1286254c14f81cd09e2027c0924063926e018c22a89a0818f0024203407d835201f2011c93304e6008c390895a81871144031405981b2016205bc455129d02c604d8094815700ac1ac40a187b20faa04fc24107b901ce01380d900e6287a04bc2b70a12111a039c5b3012d00be329802e80bb0a8432e404786aa1642017c2170c6e04e42b181230226067411c81dd04e1002e0ee800a801300bc004801912e500be0178009126500be0238009005e257419680c7029e06dc0508073024e04ac33d89570b8a0172017c0090056027c0ae8335005e10644c0409f813e00240558969008e00240a681b70142) (ReplayFast.packedGroup 6 0x2742016c27704e600a413a89d1004e00b42118582805b09dc4ec801100ca09cc014827513a2005c0138901025e00b40ac815b121a014400c842305420abc0a7800f10e216244f085e900a62672008c27704e600a413a89d1004e00642b485e31202276400889b1005a05640ad8045121900b600b8001082201640a9401184ee004413a89d10032095c0138273005215a448080170002104401e82a1005a049c0ae803102b2054c2f384ff011e252a018c42310e20512016c277002209d44e8801904ae09cc0148071121a178c4ec89db0ad224040728005007e056404b89bc802309dc139802904ea27440168183120224a446c8017004e00642f189d9007e1b6c36e86e10d5a01a403380d501a60b4415082af0c36188429386250ce600c4341829f02a200d417c86e30bce0f041d184ff01ea0042018c0170db609d424380750dca0c4c24d86df02720b9a016c27704e600a413a89d1002e009c0008411024e006404285690bc60a8448089d9005a12b40ae8055086e0234330842308b217a40a98159014100b6016827704ea27440138273005200642f189d90ad2240404282b10542049c494801700021044211845908fe05640a08153023a179c2f289bd09fe172c018800f0b4a05f404680c7136100b613b8273005209d44e880190ad2240404282a1024e24a401b8071011a1684016403784ee009c13a89d104e600a400c85e313b215a448080850542049c49489b1053e0b84016808d006a17942e585a502b212040a68048806b09cc014842304ee005c01380010822055c0a9815910e227840fb899c805b005c2c98578802f01e400b816f024200b200bc019005a05bc092829f006a121c02582f1002e08f40e6847a802f09dc03b80190ad2240414e816f006e00d400b894b0082026c4ba404b805a05bc0928019053a0a7c29780770562012c13b8928809700d4243804b01da00540b28133009e123c35c804d0db1013e01b86b5009a1b5201bc037005b00b401a4037803205bc0908035090e09dc13a815d00f500d61398277138a01e401a82b100d500d6211801902de01b414e82a104ee276c12b8929006a00c613b856912020a7c09080c505de049c056894b024a070413b8a2f039a19dc4ba89df0c4e026c01886c709b21b2a01ac1711379009e13b827513a2009c0368076804f006413b827513a201dc2b4807705b609dc48089d9003209d44e8804f004e023401b8127006a12b430f8055886e02ec007403784ee01bc03b4035809e009c00c808d0d6201dc04282810d5e0d9c14182a10d6a09dc486890113b224a446c88d504ea274416582730002049c00780370b1215440ca850b069e198c01a84390756082414f82e1026a015402b86b3079208ac05983950c7e18ec1b0853309f60cda042c277003209d403dc29d13a101be01f86ac80db00642f1404f84ee09d44e8804f00d7006414e404f84ee013c13a89d104e600a415882d90131013e13b827513a2006414f40418d8a1b2c24786bc807f04bc09689b1000a26f2018c0b101f21972016c27702e626f200cc07700f200fc13b827500320b6416d82d701ce03341e0835d07ae0f641ed89df121a00b44ee829b05660ad418a89d90196240427a86eb0de61bec36b80310dde02bc1d086e70726068431e86b70a9e01ac02782e8805b01e401f801905ae0b6406683d7053609dc03c803f00320b5c16c80cd12ea0d744ef82db08460acc15a8315120200b42688079007e006416b82d9019a09dc15989d906ba277c07383d707b201044f08975056a2404016803109ee0b6c18a84b911b223541e0827308da118c0b589db0a861bb437a86f10dee0e841808a41066d00c613b86f30df614542a186f913b611b4462402d84ee276415084f3096e189c0f58123137a070c235401988460a3421180790b0609dc14482af0156240400c813d12960d741ec89df008225d405489e101361b0c36585150a861b244ed8459039d0066018802d00f2108c14482af01560acc0428583007e09dc1a5890113b2277400c807b01de01b4248806f136209541328123025e101c4de818513b605cc36d407b84ee0acc4ec84230b06240446c88d5005a0a84192827304ea1bcc37586e907460f1417e807b0c36149c31284cf05ce121c03889b1025e10e43318375013a252a00cc07908460a24159827713b2160c48088d911aa0abc0558085007e09cc27c84f513be0d744ba80cd073e252c054809b0d821afc36182fd003100c603c842305120abc05582b3010a160c01f8277014e03bc05a80cd0776252c4868901022625d405481450136069c35d80310d7d02d603c827304ee09d41e0835d07b2277c486890113b2277427a86f30df61bac37483a305fa02bc16686e70c36068431286b700ce0ba2053c07908460a2415982a10b06029a057c27702de02bc24a89da814f09dc4d88901129627644ee812f0ac2173427f808f8cba25d2046c277121a24040338928810b01e414c80d480f309dc13a89d0806300c4355403f86f20ddc01f807784e600a2039c0850bae055202fc0b1143a17f202cca170b49010e03681e303020a7201dc0e90bae1a02014c2771389009e18b80788013108c004401b8ac216642fe4019878a062c03d400982d2023400c805f008605ec0048995004e05c405a401981ba037c0478019011a))) (q (q (ReplayFast.packedGroup 5 0x2c00385050f1a05b40e684ed00fa0324092400b800226744d2898b0016268c009899f04de174c0018423002a00344cd401581e223e409780168027262c00589a3133a269400180131336043c31785ab126d004e20e8007134626742f182b3069624dc00d81270246010c226400d86a201ca005c9a50016266c4ce83510006109c039400b80062694005899f0006109c078816d134e00044c588f9025e267413785d3020a195418e8555082624dc3c6895b13420d542b9865d0296150c041842f092d002e15984270b82040c19d806108be0a12003c0210002000c005800d0856001c0098413019e050a003c8f9000e000c006842b080e0004001800d1322268403880250ad627bc12d4007932204b44cf800d0006049c4ce8111000e0a8415980251336051c4ad400d801a268c4c8898b002a267c095899d12b624dc00d801d036e0244049400d8002000c213800d001626744ad80131336006401382a10115009e00c895b133a000c005800d084e004c4cd835302be0a2a009c2b500250056001841d082e114400680a31336184c192899d0186256a006c98b133a23e44ad800d133e00544d18033126d00862288a190005005647c8991133a24dc010899b06a60052010c9370006109c4c881290016267403181150b0a0174009c29d00420d74043400d92b626444c588f90252002c001899d126e026c00e89a3001a0a84159865d0172266a006c505083a105c08f810704ba077c08681b88017003400589a5000626444ce895b06aa070c49b80eb133e004c05289a2802710ac0de86a5027e049c07f859701fa176c1928046801b262c001899d134a2644006899f0256256c1aa81c3017e009c4d1842700c50036005899d134a264400182c10c26028c192899b06a202f431589ef0cfa256c0e1859709c2049c2798106801726940168029134623e44c8899d0016267c09680b712b5002e4c8899d0006002c4cd8351001a256c0e18095002618ac1508117063d0036005899b133a0d4400181270cf224dc0d9832f0b5616dc314800d01c5002e0058002805323e44c8899d0d4a24dc4ad8127005100b64c888f9134a26744c58129126e256c014c355038602c45138596804f000417b4003932a000c4ce401988aa1e344d040178ac224da00ac09b023500460858429037a2674001899501fe134c08481cb01a20872007c9ff0003009c139827704ea27440148011006200b44d8803d056a0abc0008019002a01fc12b8070800309dc139802904ea27440138031005a26c401e82b512020a844ec801100ca005c000841101ca00fc0ac800f02a617a42c4403184e600a413b827500da) (ReplayFast.packedGroup 3 0x4ec09b8011024a008c0b340118002001c001800b001a001409d878d00e200942b985eb007100364d2800d13362674005800306a210ac039400d80022694001800b000e0014093813b133e00344d181750542020401e400d800e002c001800502760042005c001133a001c001800b001a004c4cd80171346282c508801512b5005e003800300160034009899b12b600044ce84270f1a26843868a250c5e00ea009c1cd0012048c07d80f1082e052412e81dd03d604340d8400d8002262c001800d1346004c4cd8a0b1422256c4ce8015818224da009c007003e23e44ce85e30696256c49b81b70bfa0cbc0448628801b)) (q (ReplayFast.packedGroup 2 0x27c000800e8007002451940018056000400480628003001c001800b005e23e44ce8005133600444d180010382256c1a9805f126d000600080051336001c001800b001a00bc47c8013024e04ec4cf82a700b6104c2758a250872171c279834b09dd004e0918006800b001c00681cd000e000c005800d000a) (ReplayFast.packedGroup 0 0x6000400484068003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17829 : (runProg 6 (evenMask 217) (s17829,get4 s17829 0) p17829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h73 h74 h85 h89 h101 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s17829 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5706,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u32 Z1522 32),(R u112 Z2479 112),Z3620⟩,⟨⟨Z471,(R Z6108 u75 75),Z471,Z471⟩,Z1749,(R u118 Z2784 118),Z3855⟩,⟨⟨Z883,(R (R (R Z6856 u37 37) u101 101) u105 105),Z883,Z883⟩,(R u48 Z2038 48),Z3077,Z4763⟩,⟨⟨Z1194,(R (R Z7377 u75 75) u105 105),Z1194,Z1194⟩,(R u112 Z2280 112),Z3337,Z5186⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5795,(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1561 96),(R u118 (R u113 Z2553 113) 118),Z3677⟩,⟨⟨Z588,(R Z6240 u75 75),Z588,Z588⟩,Z1818,Z2828,Z3879⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7129 u37 37) u101 101),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R (R Z2108 u9 9) u57 57),Z3135,Z5053⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z7464 u37 37) u77 77) u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2349 48),Z3395,Z5259⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5872,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1607 96),Z2672,Z3756⟩,⟨⟨Z671,Z6400,Z671,Z671⟩,Z1860,(R (R Z2970 u50 50) u57 57),Z4091⟩,⟨⟨Z1031,(R Z7212 u74 74),Z1031,Z1031⟩,(R (R Z2184 u74 74) u105 105),Z3207,Z5072⟩,⟨⟨Z1360,(R Z7734 u105 105),Z1360,Z1360⟩,Z2401,Z3452,Z5306⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6014,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1650 96),(R u118 Z2764 118),Z3795⟩,⟨⟨Z739,(R (R Z6624 u37 37) u101 101),Z739,Z739⟩,Z1977,(R (R Z3023 u51 51) u57 57),Z4291⟩,⟨⟨(R u118 Z1134 118),(R (R Z7304 u75 75) u77 77),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R (R Z2237 u75 75) u105 105),(R u112 (R u96 Z3306 96) 112),Z5140⟩,⟨⟨(R u96 Z1445 96),(R (R (R Z7802 u37 37) u101 101) u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2456 48),Z3514,Z5541⟩⟩⟩,⟨⟨⟨⟨Z159,Z5724,Z159,Z159⟩,(R u32 Z1533 32),(R u112 Z2483 112),Z3641⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6160,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R (R Z1761 u66 66) u97 97),Z2789,Z3861⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6993 u37 37) u101 101),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u48 Z2047 48),Z3092,Z4863⟩,⟨⟨(R Z1198 u85 85),(R Z7401 u77 77),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2295,Z3353,Z5203⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5815,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R u32 Z1579 32),(R u113 Z2557 113),Z3697⟩,⟨⟨(R (R Z613 u74 74) u75 75),(R Z6280 u75 75),(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,Z1834,(R Z2838 u115 115),Z3886⟩,⟨⟨Z992,(R (R (R Z7145 u37 37) u101 101) u105 105),Z992,Z992⟩,Z2141,(R Z3154 u121 121),Z5059⟩,⟨⟨(R u96 Z1244 96),(R (R Z7523 u37 37) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2360 48),Z3417,Z5264⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5942,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1632 32),(R Z2676 u115 115),Z3761⟩,⟨⟨Z679,(R Z6544 u105 105),Z679,Z679⟩,Z1870,Z2987,Z4115⟩,⟨⟨Z1041,(R Z7262 u74 74),Z1041,Z1041⟩,(R Z2188 u74 74),Z3235,Z5097⟩,⟨⟨(R u89 Z1390 89),(R (R Z7744 u37 37) u101 101),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u48 Z2405 48),Z3467,Z5368⟩⟩,⟨⟨⟨Z360,Z6026,Z360,Z360⟩,(R u96 Z1654 96),(R u118 Z2771 118),Z3823⟩,⟨⟨Z749,(R Z6644 u105 105),Z749,Z749⟩,(R Z1999 u37 37),Z3044,Z4611⟩,⟨⟨(R u118 Z1140 118),(R (R (R Z7324 u37 37) u75 75) u101 101),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u48 Z2249 48),Z3318,Z5145⟩,⟨(R u96 Z1456 96),(R u48 Z2462 48),Z3521,Z5586⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5742,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1547 96),(R u49 Z2500 49),Z3651⟩,⟨⟨Z522,(R (R (R Z6202 u37 37) u74 74) u101 101),Z522,Z522⟩,(R Z1787 u3 3),Z2797,Z3866⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z7043 u74 74),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R u112 Z2061 112),Z3104,Z4904⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z7415 u37 37) u77 77) u101 101),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2314,Z3375,Z5230⟩⟩,⟨⟨⟨Z262,Z5852,Z262,Z262⟩,(R u96 Z1599 96),Z2646,Z3706⟩,⟨⟨Z621,(R (R (R Z6320 u37 37) u77 77) u101 101),Z621,Z621⟩,Z1846,Z2865,Z4027⟩,⟨⟨Z1014,Z7162,Z1014,Z1014⟩,Z2154,Z3158,Z5064⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R (R Z7539 u37 37) u101 101) u105 105),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,(R u48 Z2364 48),Z3424,Z5272⟩⟩,⟨⟨⟨Z310,Z5956,Z310,Z310⟩,(R u32 Z1642 32),Z2681,Z3765⟩,⟨⟨Z697,(R Z6576 u105 105),Z697,Z697⟩,(R (R Z1947 u37 37) u54 54),(R Z2993 u121 121),Z4171⟩,⟨⟨(R u21 Z1058 21),(R (R (R Z7269 u37 37) u74 74) u101 101),(R u21 Z1058 21),(R u21 Z1058 21)⟩,Z2203,Z3261,Z5110⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z7769 u37 37) u101 101) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2411 48),Z3495,Z5417⟩⟩,⟨⟨⟨Z377,Z6048,Z377,Z377⟩,(R u96 Z1658 96),(R u118 Z2776 118),Z3830⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6708,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2021,(R (R Z3051 u115 115) u121 121),Z4671⟩,⟨⟨(R u21 Z1160 21),(R (R Z7355 u75 75) u105 105),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2260 48),Z3323,Z5160⟩,⟨Z1476,(R u48 Z2471 48),Z3572,Z5634⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5746,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1557 96),(R u118 (R u113 Z2549 113) 118),Z3660⟩,⟨⟨Z565,(R Z6224 u74 74),Z565,Z565⟩,Z1796,Z2821,Z3875⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7072 u77 77),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2073 112),Z3113,Z4932⟩,⟨⟨(R u32 Z1219 32),(R Z7450 u77 77),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R (R Z2342 u101 101) u105 105),Z3388,Z5247⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5862,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u96 Z1603 96),(R (R Z2652 u50 50) u51 51),Z3733⟩,⟨⟨Z632,(R Z6348 u77 77),Z632,Z632⟩,Z1854,Z2946,Z4047⟩,⟨⟨Z1018,(R Z7205 u74 74),Z1018,Z1018⟩,Z2162,Z3181,Z5068⟩,⟨⟨(R u89 Z1337 89),(R Z7549 u105 105),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2386 112),Z3434,Z5298⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5992,(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1646 96),(R u118 (R u113 Z2708 113) 118),Z3773⟩,⟨⟨Z735,(R (R (R Z6603 u37 37) u101 101) u105 105),Z735,Z735⟩,(R u118 Z1967 118),Z3005,Z4251⟩,⟨⟨Z1095,(R (R Z7297 u75 75) u77 77),Z1095,Z1095⟩,Z2209,(R u48 (R u32 Z3280 32) 48),Z5133⟩,⟨⟨(R u32 Z1431 32),(R (R (R Z7797 u37 37) u101 101) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2433 112),Z3503,Z5502⟩⟩,⟨⟨⟨Z401,Z6092,Z401,Z401⟩,Z1712,(R u118 Z2780 118),Z3847⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z6785 u37 37) u77 77) u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R Z2027 u101 101),Z3066,Z4723⟩,⟨⟨Z1167,(R (R (R Z7373 u37 37) u75 75) u101 101),Z1167,Z1167⟩,(R u112 Z2273 112),Z3328,Z5178⟩,⟨(R u89 Z1499 89),(R u112 Z2475 112),Z3616,Z5671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z5707,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,(R u32 Z1523 32),(R u112 Z2480 112),Z3632⟩,⟨⟨Z472,Z6116,Z472,Z472⟩,Z1750,(R u118 Z2785 118),Z3856⟩,⟨⟨Z894,(R (R Z6857 u37 37) u101 101),Z894,Z894⟩,(R u48 Z2039 48),Z3078,Z4773⟩,⟨⟨(R Z1195 u85 85),(R (R Z7380 u75 75) u105 105),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u112 Z2281 112),Z3339,Z5189⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5801,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1575 32),(R u118 (R u113 Z2554 113) 118),Z3679⟩,⟨⟨Z590,(R Z6244 u75 75),Z590,Z590⟩,Z1821,Z2833,Z3880⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z7130 u105 105),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R (R Z2109 u9 9) u57 57),Z3146,Z5056⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z7465 u37 37) u77 77) u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2350 48),Z3397,Z5260⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5875,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u32 Z1628 32),Z2673,Z3758⟩,⟨⟨Z676,(R (R Z6420 u37 37) u101 101),Z676,Z676⟩,Z1865,(R (R Z2971 u50 50) u57 57),Z4103⟩,⟨⟨Z1036,(R (R (R Z7219 u37 37) u74 74) u101 101),Z1036,Z1036⟩,(R (R Z2185 u74 74) u105 105),Z3222,Z5077⟩,⟨⟨Z1380,Z7739,Z1380,Z1380⟩,(R u48 Z2402 48),Z3454,Z5309⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6018,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1651 96),(R u118 Z2768 118),Z3799⟩,⟨⟨Z740,(R (R Z6626 u37 37) u101 101),Z740,Z740⟩,Z1996,Z3031,Z4295⟩,⟨⟨(R u118 Z1137 118),(R (R Z7305 u75 75) u77 77),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R (R Z2238 u75 75) u105 105),(R u112 (R u96 Z3309 96) 112),Z5141⟩,⟨⟨(R u96 Z1446 96),(R (R Z7805 u37 37) u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2457 48),Z3515,Z5558⟩⟩⟩,⟨⟨⟨⟨Z160,Z5733,Z160,Z160⟩,(R u32 Z1534 32),(R u112 Z2484 112),Z3642⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6172 u74 74) u75 75),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R (R Z1762 u66 66) u97 97),Z2791,Z3862⟩,⟨⟨Z920,(R (R Z7001 u37 37) u101 101),Z920,Z920⟩,(R u48 Z2048 48),Z3099,Z4875⟩,⟨⟨Z1199,(R (R (R Z7403 u37 37) u77 77) u101 101),Z1199,Z1199⟩,Z2305,Z3357,Z5211⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5816,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R u32 Z1580 32),(R u113 Z2558 113),Z3699⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R Z6288 u75 75),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,Z1843,(R Z2839 u115 115),Z3975⟩,⟨⟨Z993,(R (R Z7146 u37 37) u101 101),Z993,Z993⟩,Z2144,Z3155,Z5060⟩,⟨⟨(R u96 Z1245 96),(R Z7524 u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2361 48),Z3418,Z5265⟩⟩,⟨⟨⟨Z300,Z5943,Z300,Z300⟩,(R u32 Z1633 32),(R Z2677 u115 115),Z3762⟩,⟨⟨Z680,Z6548,Z680,Z680⟩,Z1924,Z2988,Z4119⟩,⟨⟨(R u21 Z1045 21),(R (R (R (R Z7265 u37 37) u74 74) u101 101) u105 105),(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z2189,Z3248,Z5100⟩,⟨⟨(R u89 Z1397 89),(R (R Z7745 u37 37) u101 101),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u48 Z2406 48),Z3488,Z5389⟩⟩,⟨⟨⟨Z366,(R Z6036 u74 74),Z366,Z366⟩,(R u96 Z1655 96),(R u118 Z2773 118),Z3826⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z6660,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,Z2002,(R (R Z3046 u115 115) u121 121),Z4639⟩,⟨⟨(R u118 Z1141 118),(R (R Z7325 u75 75) u105 105),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u48 Z2254 48),Z3319,Z5146⟩,⟨(R u96 Z1457 96),(R u48 Z2465 48),Z3524,Z5597⟩⟩⟩,⟨⟨⟨⟨Z185,Z5743,Z185,Z185⟩,(R u96 Z1548 96),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3654⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z6204 u37 37) u74 74) u101 101),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R (R Z1788 u3 3) u51 51),Z2801,Z3868⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R (R Z7045 u37 37) u74 74) u101 101),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R u112 Z2064 112),Z3105,Z4910⟩,⟨⟨(R u32 Z1215 32),(R Z7444 u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2316 u37 37),Z3382,Z5236⟩⟩,⟨⟨⟨Z263,Z5855,Z263,Z263⟩,(R u96 Z1600 96),Z2647,Z3708⟩,⟨⟨Z622,(R (R Z6324 u77 77) u105 105),Z622,Z622⟩,Z1847,(R Z2866 u54 54),Z4031⟩,⟨⟨Z1015,(R (R (R (R Z7180 u37 37) u74 74) u75 75) u101 101),Z1015,Z1015⟩,Z2155,Z3165,Z5065⟩,⟨⟨Z1307,(R (R Z7542 u37 37) u101 101),Z1307,Z1307⟩,(R u112 Z2375 112),Z3427,Z5280⟩⟩,⟨⟨⟨Z315,(R Z5964 u74 74),Z315,Z315⟩,(R u96 Z1643 96),(R u49 Z2692 49),Z3767⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z6580,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,(R (R Z1948 u37 37) u54 54),(R Z2994 u121 121),Z4211⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R (R (R Z7270 u37 37) u74 74) u101 101),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,Z2204,Z3262,Z5116⟩,⟨⟨(R u32 Z1425 32),(R (R Z7770 u37 37) u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2428 112),Z3496,Z5453⟩⟩,⟨⟨⟨Z378,(R Z6076 u105 105),Z378,Z378⟩,(R u49 (R u1 Z1669 1) 49),(R u118 Z2777 118),Z3831⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6710,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2022,Z3052,Z4699⟩,⟨⟨(R u21 Z1161 21),(R (R (R Z7362 u37 37) u75 75) u101 101),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u48 Z2261 48),Z3325,Z5164⟩,⟨(R u21 Z1480 21),(R u112 Z2472 112),Z3613,Z5649⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5760,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1558 96),(R u113 Z2550 113),Z3671⟩,⟨⟨Z567,(R Z6228 u74 74),Z567,Z567⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z2822,Z3876⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7087 u37 37) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 Z2074 112),Z3115,Z4984⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7453 u37 37) u77 77) u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R (R (R Z2343 u77 77) u101 101) u105 105),Z3392,Z5251⟩⟩,⟨⟨⟨Z287,Z5865,Z287,Z287⟩,(R u96 Z1604 96),Z2669,Z3737⟩,⟨⟨Z633,Z6380,Z633,Z633⟩,Z1856,Z2958,Z4051⟩,⟨⟨Z1019,(R (R (R Z7207 u37 37) u74 74) u101 101),Z1019,Z1019⟩,Z2176,(R Z3182 u54 54),Z5069⟩,⟨⟨(R u89 Z1338 89),(R (R Z7589 u37 37) u101 101),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2387 112),Z3436,Z5303⟩⟩,⟨⟨⟨Z336,Z5996,Z336,Z336⟩,(R u96 Z1647 96),(R u118 (R u113 Z2712 113) 118),Z3774⟩,⟨⟨Z736,(R (R (R Z6604 u37 37) u101 101) u105 105),Z736,Z736⟩,(R u118 Z1969 118),Z3006,Z4259⟩,⟨⟨(R u21 Z1101 21),(R (R (R (R Z7299 u37 37) u75 75) u77 77) u101 101),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2223,(R u48 (R u32 Z3283 32) 48),Z5137⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7799 u37 37) u101 101) u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2434 112),Z3505,Z5505⟩⟩,⟨⟨⟨Z403,Z6098,Z403,Z403⟩,(R (R Z1735 u2 2) u50 50),(R u118 Z2781 118),Z3848⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6798 u37 37) u101 101),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2028,Z3067,Z4727⟩,⟨⟨Z1181,(R (R (R Z7374 u37 37) u75 75) u101 101),Z1181,Z1181⟩,(R u112 Z2274 112),Z3331,Z5183⟩,⟨(R (R Z1516 u77 77) u85 85),(R u112 Z2476 112),Z3617,Z5679⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5712,Z141,Z141⟩,(R u32 Z1531 32),(R u112 Z2481 112),Z3637⟩,⟨⟨Z475,Z6148,Z475,Z475⟩,(R Z1759 u97 97),(R u118 Z2786 118),Z3859⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6860 u37 37) u101 101),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u48 Z2044 48),Z3080,Z4779⟩,⟨⟨(R Z1196 u85 85),(R (R Z7381 u75 75) u105 105),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u112 Z2285 112),Z3351,Z5192⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5810,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R u32 Z1576 32),(R u118 (R u113 Z2555 113) 118),Z3680⟩,⟨⟨Z591,(R Z6260 u75 75),Z591,Z591⟩,Z1822,(R Z2834 u115 115),Z3881⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z7134,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2136,(R Z3152 u121 121),Z5057⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7466 u37 37) u77 77) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2351 48),Z3399,Z5261⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5879,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1629 32),Z2674,Z3759⟩,⟨⟨Z677,Z6536,Z677,Z677⟩,Z1866,Z2984,Z4107⟩,⟨⟨Z1037,(R (R (R Z7249 u37 37) u74 74) u101 101),Z1037,Z1037⟩,(R (R Z2186 u74 74) u105 105),Z3228,Z5083⟩,⟨⟨(R Z1381 u25 25),(R (R (R Z7741 u37 37) u101 101) u105 105),(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u48 Z2403 48),Z3456,Z5312⟩⟩,⟨⟨⟨Z353,Z6020,Z353,Z353⟩,(R u96 Z1652 96),(R u118 Z2769 118),Z3800⟩,⟨⟨Z742,(R (R Z6628 u37 37) u101 101),Z742,Z742⟩,Z1997,Z3032,Z4299⟩,⟨⟨Z1138,(R Z7310 u75 75),Z1138,Z1138⟩,(R Z2240 u75 75),(R u112 (R u96 Z3310 96) 112),Z5143⟩,⟨⟨(R u96 Z1450 96),(R (R Z7812 u37 37) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2458 48),Z3517,Z5580⟩⟩⟩,⟨⟨⟨⟨Z161,Z5738,Z161,Z161⟩,(R u32 Z1535 32),(R u112 Z2485 112),Z3644⟩,⟨⟨Z518,(R Z6196 u74 74),Z518,Z518⟩,(R (R Z1763 u66 66) u97 97),Z2795,Z3863⟩,⟨⟨Z927,(R (R (R Z7009 u37 37) u101 101) u105 105),Z927,Z927⟩,(R u48 Z2050 48),Z3101,Z4900⟩,⟨⟨(R Z1200 u85 85),(R (R Z7404 u77 77) u105 105),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2308,Z3359,Z5217⟩⟩,⟨⟨⟨Z247,Z5837,Z247,Z247⟩,(R u32 Z1581 32),Z2628,Z3703⟩,⟨⟨(R Z616 u75 75),(R Z6296 u77 77),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1844,Z2840,Z3987⟩,⟨⟨Z999,(R (R Z7149 u37 37) u101 101),Z999,Z999⟩,Z2145,(R Z3156 u121 121),Z5062⟩,⟨⟨(R u96 Z1247 96),Z7528,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2362 48),Z3420,Z5266⟩⟩,⟨⟨⟨Z308,Z5951,Z308,Z308⟩,(R u32 Z1636 32),(R Z2678 u115 115),Z3763⟩,⟨⟨Z694,Z6560,Z694,Z694⟩,(R (R Z1945 u37 37) u54 54),Z2989,Z4123⟩,⟨⟨(R u21 Z1046 21),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z2193,Z3259,Z5101⟩,⟨⟨(R u89 Z1401 89),(R (R Z7746 u37 37) u101 101),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u48 Z2407 48),Z3489,Z5396⟩⟩,⟨⟨⟨Z372,(R Z6044 u77 77),Z372,Z372⟩,(R u96 Z1656 96),(R u118 Z2774 118),Z3828⟩,⟨⟨(R Z775 u75 75),Z6664,(R Z775 u75 75),(R Z775 u75 75)⟩,Z2010,(R (R Z3047 u115 115) u121 121),Z4647⟩,⟨⟨(R Z1142 u85 85),(R Z7353 u75 75),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2255 48),Z3320,Z5147⟩,⟨Z1466,(R u48 Z2466 48),Z3531,Z5603⟩⟩⟩,⟨⟨⟨⟨Z186,Z5744,Z186,Z186⟩,(R u96 Z1549 96),(R u113 Z2507 113),Z3656⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6208 u74 74) u105 105),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R (R Z1789 u3 3) u51 51),Z2807,Z3873⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z7058 u75 75),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R u112 Z2067 112),Z3108,Z4916⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z7445 u37 37) u77 77) u101 101),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R Z2317 u37 37),Z3384,Z5240⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5856,(R Z269 u2 2),(R Z269 u2 2)⟩,(R u96 Z1601 96),Z2648,Z3710⟩,⟨⟨Z627,(R Z6340 u77 77),Z627,Z627⟩,Z1848,(R u118 Z2867 118),Z4035⟩,⟨⟨Z1016,(R (R (R Z7181 u74 74) u75 75) u105 105),Z1016,Z1016⟩,Z2156,(R Z3179 u54 54),Z5066⟩,⟨⟨Z1324,(R (R Z7543 u37 37) u101 101),Z1324,Z1324⟩,(R u112 Z2376 112),Z3432,Z5287⟩⟩,⟨⟨⟨(R Z322 u3 3),(R Z5966 u75 75),(R Z322 u3 3),(R Z322 u3 3)⟩,(R u96 Z1644 96),(R u49 (R u21 Z2694 21) 49),Z3769⟩,⟨⟨(R Z721 u77 77),(R (R (R Z6601 u37 37) u101 101) u105 105),(R Z721 u77 77),(R Z721 u77 77)⟩,(R Z1950 u54 54),(R Z2996 u121 121),Z4239⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R (R (R Z7271 u37 37) u74 74) u101 101),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,Z2205,Z3264,Z5122⟩,⟨⟨(R u32 Z1426 32),(R (R Z7773 u37 37) u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2429 112),Z3498,Z5459⟩⟩,⟨⟨⟨Z379,Z6080,Z379,Z379⟩,(R u49 (R u1 Z1675 1) 49),(R u118 Z2778 118),Z3832⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z2024 u101 101),Z3054,Z4707⟩,⟨⟨(R u21 Z1163 21),(R (R (R (R Z7370 u37 37) u75 75) u101 101) u105 105),(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2266,Z3326,Z5167⟩,⟨Z1482,(R u112 Z2473 112),Z3614,Z5652⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5785,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1559 96),(R u113 Z2551 113),Z3672⟩,⟨⟨Z580,(R Z6230 u74 74),Z580,Z580⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z2823,Z3877⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7099 u37 37) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2076 112),Z3120,Z5007⟩,⟨⟨(R u96 Z1229 96),(R (R (R (R Z7461 u37 37) u77 77) u101 101) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R Z2345 u77 77) u101 101),Z3393,Z5253⟩⟩,⟨⟨⟨Z288,Z5870,Z288,Z288⟩,(R u96 Z1605 96),Z2670,Z3738⟩,⟨⟨Z634,Z6392,Z634,Z634⟩,Z1857,Z2959,Z4067⟩,⟨⟨Z1025,(R (R Z7208 u74 74) u105 105),Z1025,Z1025⟩,Z2179,(R Z3184 u54 54),Z5070⟩,⟨⟨(R u89 Z1342 89),(R (R (R Z7605 u37 37) u101 101) u105 105),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2389 112),Z3437,Z5304⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6004 u105 105),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1648 96),(R u113 Z2718 113),Z3793⟩,⟨⟨Z737,(R (R Z6608 u37 37) u101 101),Z737,Z737⟩,(R u118 Z1970 118),Z3009,Z4279⟩,⟨⟨(R Z1121 u54 54),(R (R (R Z7300 u75 75) u77 77) u105 105),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2232,(R u48 (R u32 Z3284 32) 48),Z5138⟩,⟨⟨(R u96 Z1440 96),(R (R (R Z7800 u37 37) u101 101) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2435 112),Z3506,Z5508⟩⟩,⟨⟨⟨Z404,Z6100,Z404,Z404⟩,(R (R Z1736 u2 2) u50 50),(R u118 Z2782 118),Z3852⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6840 u37 37) u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2032 48),Z3074,Z4751⟩,⟨⟨Z1192,(R (R (R Z7375 u37 37) u75 75) u101 101),Z1192,Z1192⟩,(R u112 Z2275 112),Z3333,Z5184⟩,⟨(R u32 Z1520 32),(R u112 Z2477 112),Z3618,Z5692⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5720,Z158,Z158⟩,(R u32 Z1532 32),(R u112 Z2482 112),Z3639⟩,⟨⟨Z478,Z6156,Z478,Z478⟩,(R (R Z1760 u66 66) u97 97),Z2787,Z3860⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z6938 u37 37) u77 77) u101 101),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u48 Z2045 48),Z3086,Z4854⟩,⟨⟨(R Z1197 u85 85),(R Z7385 u75 75),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u112 Z2286 112),Z3352,Z5197⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5813,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1578 32),(R u113 Z2556 113),Z3684⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R Z6272 u75 75),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,Z1828,(R Z2835 u115 115),Z3884⟩,⟨⟨Z989,(R (R Z7137 u37 37) u101 101),Z989,Z989⟩,Z2138,(R Z3153 u121 121),Z5058⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7467 u37 37) u77 77) u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2352 48),Z3412,Z5263⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5930,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1631 32),(R Z2675 u115 115),Z3760⟩,⟨⟨Z678,(R (R Z6538 u37 37) u101 101),Z678,Z678⟩,Z1869,Z2985,Z4111⟩,⟨⟨Z1040,(R (R (R Z7257 u37 37) u74 74) u101 101),Z1040,Z1040⟩,(R (R Z2187 u74 74) u105 105),Z3234,Z5091⟩,⟨⟨(R u89 Z1388 89),(R (R Z7742 u37 37) u101 101),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u48 Z2404 48),Z3465,Z5362⟩⟩,⟨⟨⟨Z354,Z6022,Z354,Z354⟩,(R u96 Z1653 96),(R u118 Z2770 118),Z3821⟩,⟨⟨Z748,(R Z6632 u105 105),Z748,Z748⟩,(R Z1998 u37 37),Z3035,Z4411⟩,⟨⟨(R u118 Z1139 118),(R (R (R Z7312 u37 37) u75 75) u101 101),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u48 Z2243 48),Z3317,Z5144⟩,⟨⟨(R u96 Z1452 96),(R (R Z7814 u37 37) u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2461 48),Z3519,Z5583⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5741,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u96 Z1546 96),(R u112 Z2487 112),Z3649⟩,⟨⟨Z519,(R Z6200 u74 74),Z519,Z519⟩,Z1765,Z2796,Z3864⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z7010 u37 37) u101 101),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u112 Z2058 112),Z3103,Z4903⟩,⟨⟨(R u32 Z1209 32),(R Z7405 u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2311,Z3373,Z5224⟩⟩,⟨⟨⟨Z261,Z5849,Z261,Z261⟩,(R u32 Z1582 32),Z2645,Z3704⟩,⟨⟨(R Z617 u74 74),(R (R (R Z6318 u37 37) u77 77) u101 101),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1845,(R Z2864 u54 54),Z4023⟩,⟨⟨Z1005,(R (R Z7151 u37 37) u101 101),Z1005,Z1005⟩,Z2146,(R Z3157 u121 121),Z5063⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R (R Z7531 u37 37) u101 101),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,(R u48 Z2363 48),Z3422,Z5267⟩⟩,⟨⟨⟨Z309,Z5954,Z309,Z309⟩,(R u32 Z1638 32),(R Z2679 u115 115),Z3764⟩,⟨⟨Z695,Z6566,Z695,Z695⟩,(R Z1946 u37 37),Z2991,Z4147⟩,⟨⟨(R u21 Z1052 21),(R (R (R Z7268 u37 37) u74 74) u101 101),(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z2202,Z3260,Z5104⟩,⟨⟨(R Z1411 u75 75),(R (R Z7747 u37 37) u101 101),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u48 Z2410 48),Z3493,Z5414⟩⟩,⟨⟨⟨Z375,Z6046,Z375,Z375⟩,(R u96 Z1657 96),(R u118 Z2775 118),Z3829⟩,⟨⟨Z777,Z6672,Z777,Z777⟩,Z2020,(R (R Z3049 u115 115) u121 121),Z4663⟩,⟨⟨Z1148,(R (R (R Z7354 u37 37) u75 75) u101 101),Z1148,Z1148⟩,(R u48 Z2259 48),Z3321,Z5152⟩,⟨(R u21 Z1474 21),(R u48 Z2468 48),Z3533,Z5624⟩⟩⟩,⟨⟨⟨⟨Z187,Z5745,Z187,Z187⟩,(R u96 Z1556 96),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z3658⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6212 u74 74),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R Z1791 u3 3) u51 51),(R Z2809 u51 51),Z3874⟩,⟨⟨Z936,(R (R (R Z7060 u37 37) u75 75) u101 101),Z936,Z936⟩,(R u112 Z2071 112),Z3109,Z4926⟩,⟨⟨(R u32 Z1218 32),(R Z7449 u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R Z2319 u37 37),Z3385,Z5242⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5859,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u96 Z1602 96),(R (R Z2651 u50 50) u51 51),Z3730⟩,⟨⟨Z628,(R Z6344 u77 77),Z628,Z628⟩,Z1852,Z2891,Z4039⟩,⟨⟨Z1017,(R (R (R (R Z7194 u37 37) u74 74) u77 77) u101 101),Z1017,Z1017⟩,Z2157,(R Z3180 u54 54),Z5067⟩,⟨⟨Z1327,(R Z7546 u105 105),Z1327,Z1327⟩,(R u112 Z2385 112),Z3433,Z5293⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z5968 u75 75),(R Z323 u3 3),(R Z323 u3 3)⟩,(R u96 Z1645 96),(R u49 (R u21 Z2699 21) 49),Z3771⟩,⟨⟨(R Z723 u74 74),(R (R (R Z6602 u37 37) u101 101) u105 105),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u118 Z1962 118),Z2999,Z4243⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R (R Z7294 u75 75) u77 77),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,Z2208,(R u48 (R u32 Z3274 32) 48),Z5127⟩,⟨⟨(R u32 Z1430 32),(R (R Z7775 u37 37) u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2432 112),Z3500,Z5463⟩⟩,⟨⟨⟨Z380,Z6090,Z380,Z380⟩,(R u49 (R u1 Z1679 1) 49),(R u118 Z2779 118),Z3842⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6771 u37 37) u75 75) u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z2025 u101 101),Z3060,Z4719⟩,⟨⟨(R u21 Z1164 21),(R (R (R Z7371 u37 37) u75 75) u101 101),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u112 Z2269 112),Z3327,Z5173⟩,⟨(R u21 Z1486 21),(R u112 Z2474 112),Z3615,Z5658⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5788,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1560 96),(R u113 Z2552 113),Z3675⟩,⟨⟨Z586,(R (R Z6236 u75 75) u77 77),Z586,Z586⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z2827,Z3878⟩,⟨⟨Z967,Z7128,Z967,Z967⟩,(R (R Z2107 u9 9) u57 57),Z3121,Z5028⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7462 u37 37) u77 77) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2348,Z3394,Z5258⟩⟩,⟨⟨⟨Z289,Z5871,Z289,Z289⟩,(R u96 Z1606 96),Z2671,Z3741⟩,⟨⟨Z638,Z6398,Z638,Z638⟩,Z1859,Z2962,Z4087⟩,⟨⟨Z1029,(R Z7209 u74 74),Z1029,Z1029⟩,(R Z2183 u105 105),(R u118 Z3189 118),Z5071⟩,⟨⟨(R Z1359 u74 74),(R (R Z7733 u37 37) u101 101),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2390 112),Z3439,Z5305⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6008,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1649 96),(R u118 Z2763 118),Z3794⟩,⟨⟨Z738,(R (R Z6616 u37 37) u101 101),Z738,Z738⟩,(R Z1972 u101 101),(R (R Z3020 u51 51) u57 57),Z4283⟩,⟨⟨Z1133,(R (R Z7301 u75 75) u77 77),Z1133,Z1133⟩,(R Z2236 u105 105),(R u112 (R u96 Z3300 96) 112),Z5139⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z7801 u37 37) u101 101) u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2436 112),Z3510,Z5537⟩⟩,⟨⟨⟨Z405,(R Z6104 u74 74),Z405,Z405⟩,(R (R Z1737 u2 2) u50 50),(R u118 Z2783 118),Z3854⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6848 u37 37) u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2035 48),Z3075,Z4757⟩,⟨⟨Z1193,(R (R (R Z7376 u37 37) u75 75) u101 101),Z1193,Z1193⟩,(R u112 Z2279 112),Z3335,Z5185⟩,⟨(R u32 Z1521 32),(R u112 Z2478 112),Z3619,Z5704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17829 ok17829)
