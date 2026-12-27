import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s13697 : Store4 := (node (node (node (node (node (lf 57349) (lf 120410416455883) (lf 3449251) (lf 900819985864507416)) (node (lf 97316511015049) (lf 12544200349672429731860) (lf 3539287) (lf 9298113886230101524552)) (node (lf 1433647) (lf 6376087639) (lf 774708756574732316) (lf 7748524306153106620438)) (node (lf 16778756283) (lf 16980582613) (lf 1144014371850010678) (lf 16778756283))) (node (node (lf 22541666230281) (lf 61028197523471) (lf 3277083) (lf 7600815248872875294748)) (node (lf 1237015) (lf 119311441649815) (lf 3424633) (lf 81372987424776)) (node (lf 3288703017) (lf 1990819) (lf 927831144039825438) (lf 137452510462026)) (node (lf 16980091037) (lf 136905775440087) (lf 1135017068199903304) (lf 16980091037))) (node (node (lf 42333143965709) (lf 1071971074416623758) (lf 3227955) (lf 7379517371482252951582)) (node (lf 18925436956) (lf 5973385289) (lf 3539327) (lf 9076473701182937939980)) (node (lf 2506806) (lf 16913399980) (lf 1080956280485314600) (lf 2506806)) (node (lf 17114325167) (lf 139105067032763) (lf 1117012565295038554) (lf 17114325167))) (node (node (lf 9961593105864873598982) (lf 16174948557) (lf 3342667) (lf 7896161319033439420456)) (node (lf 161631296618502) (lf 8255135827) (lf 92369915805720) (lf 9224317870850037137422)) (node (lf 1515577) (lf 140203773255855) (lf 819754099167117364) (lf 1515577)) (node (lf 47834058006599) (lf 14093884496544365527102) (lf 9297915697060171284496) (lf 47834058006599)))) (node (node (node (lf 13020446858) (lf 981897982089117834) (lf 3211529) (lf 954873077803057176)) (node (lf 936845489248256140) (lf 14564368533) (lf 3440993) (lf 8855401042256591503444)) (node (lf 7449468943) (lf 8523604055) (lf 900809546141335580) (lf 9224317875248083648534)) (node (lf 8389107765) (lf 138555110080724) (lf 116560716128340) (lf 8389107765))) (node (node (lf 79791760605864921497911300) (lf 131405666967755) (lf 3408159) (lf 7600959364060951412764)) (node (lf 47832447049751) (lf 135804116164759) (lf 3391869) (lf 7305586267904576503816)) (node (lf 7583703057) (lf 16040911047) (lf 1116982328389730334) (lf 135254024044626)) (node (lf 8523341879) (lf 9372063017957968363702) (lf 1135019267223158860) (lf 8523341879))) (node (node (lf 95118293082253) (lf 5436465225) (lf 3350935) (lf 7822320294045380313118)) (node (lf 12617752724) (lf 8120901657) (lf 756694357259911184) (lf 7305586271203111387150)) (node (lf 103366442524820) (lf 69826572574799) (lf 819749701120606252) (lf 103366442524820)) (node (lf 1441185969646010416) (lf 1135045111048782010) (lf 1144046257687216240) (lf 1441185969646010416))) (node (node (lf 113810124955787) (lf 16174948497) (lf 3195219) (lf 9298239969427482083368)) (node (lf 335881) (lf 16779010258) (lf 100066497314840) (lf 1212436)) (node (lf 3825639449) (lf 1144045712428351662) (lf 981883685752750132) (lf 3825639449)) (node (lf 1035941177416278210) (lf 140204578824383) (lf 7822320286348798918672) (lf 1035941177416278210)))) (node (node (node (lf 73735) (lf 114912724082829) (lf 3440913) (lf 954876376337989656)) (node (lf 29139004497941) (lf 47834326425623) (lf 3211631) (lf 9298239994716249522262)) (node (lf 104465417232526) (lf 8523603999) (lf 1116982328255512604) (lf 1654858)) (node (lf 12685107381) (lf 2023543) (lf 131953878917232) (lf 12685107381))) (node (node (lf 109962438246537) (lf 131405666967695) (lf 3211559) (lf 9298059818845317169180)) (node (lf 14362787991) (lf 1108004270019068054) (lf 3506557) (lf 9224047651573859532808)) (node (lf 16174686383) (lf 8121098281) (lf 819747502097350696) (lf 9224281872839343685702)) (node (lf 12819325111) (lf 1693419988264353848) (lf 963886879429279828) (lf 12819325111))) (node (node (lf 774704907479523466) (lf 5436448785) (lf 3506497) (lf 9298122870339612098590)) (node (lf 2080563215) (lf 14564368585) (lf 102265521307664) (lf 9076473702282449567758)) (node (lf 450583) (lf 1648386740299874350) (lf 819750800632234030) (lf 450583)) (node (lf 1548473) (lf 1711436586065559612) (lf 927820693310210064) (lf 1548473))) (node (node (lf 927837190414786698) (lf 185823505580115) (lf 3375445) (lf 7822320302841473335342)) (node (lf 12349415560) (lf 6241869901) (lf 112161125400600) (lf 108861718052886)) (node (lf 12416639157) (lf 16175194289) (lf 927841589735833654) (lf 12416639157)) (node (lf 118761216090310) (lf 140204511707326) (lf 9298239956233342550032) (lf 118761216090310)))) (node (node (node (lf 188423) (lf 1695823) (lf 3424537) (lf 1080981565829988376)) (node (lf 117110136348821) (lf 103367511432038939215052822) (lf 3506545) (lf 5534662808028219293704)) (node (lf 1450033) (lf 1990887) (lf 102265521422366) (lf 2048122)) (node (lf 12685058205) (lf 69826975031351) (lf 963880282359513160) (lf 12685058205))) (node (node (lf 13624254603) (lf 131405532684431) (lf 3260715) (lf 9298122869240100470812)) (node (lf 10330573028832560988180) (lf 5973401685) (lf 3408255) (lf 130851011411976)) (node (lf 11879653521) (lf 16980517037) (lf 927833893154439208) (lf 9224480031222948347974)) (node (lf 12819292335) (lf 136905708208312) (lf 1117010366271782998) (lf 12819292335))) (node (node (lf 25840603766799) (lf 14027448521) (lf 3195211) (lf 8855337967672552390696)) (node (lf 10671538318) (lf 1794139) (lf 1080953530431176720) (lf 130851414065166)) (node (lf 104465954168982) (lf 140203907735759) (lf 927837191689322542) (lf 104465954168982)) (node (lf 1630403) (lf 16980598973) (lf 7379409277394614468624) (lf 1630403))) (node (node (lf 10035389090457605750792) (lf 1089988771796639938) (lf 3359063) (lf 7896107283534492270646)) (node (lf 1417261) (lf 6241820701) (lf 119857706909720) (lf 135249997512726)) (node (lf 16711622837) (lf 1990867) (lf 981891933365026870) (lf 16711622837)) (node (lf 1663051) (lf 3260675) (lf 900806791724777496) (lf 1663051))))) (node (node (node (node (lf 17314136068) (lf 120410416439435) (lf 3482023) (lf 927841584031383576)) (node (lf 114908697059465) (lf 14564368595) (lf 3318163) (lf 8855401035659521736776)) (node (lf 516143) (lf 8523604059) (lf 810737553593761820) (lf 7748542320551616135190)) (node (lf 16778772667) (lf 16980582581) (lf 109963646361672) (lf 16778772667))) (node (node (lf 40133852274697) (lf 100949364644900102929465358) (lf 3293467) (lf 7822176177757792567324)) (node (lf 30238650343447) (lf 135804250415255) (lf 3449251) (lf 81372987424776)) (node (lf 3288702993) (lf 1597603) (lf 963859941058854942) (lf 137453047332946)) (node (lf 1564735) (lf 136905775308983) (lf 927853684363739212) (lf 1564735))) (node (node (lf 42334217707533) (lf 1071970524325265550) (lf 3277107) (lf 7600878300367170224158)) (node (lf 18925436958) (lf 8120901717) (lf 89619861536784) (lf 1146892)) (node (lf 1482805) (lf 16107798700) (lf 1116985077504344104) (lf 1482805)) (node (lf 17114325151) (lf 140204578660539) (lf 1135026963804553306) (lf 17114325151))) (node (node (lf 96217938927759) (lf 14027432081) (lf 3391821) (lf 9298113868637915480104)) (node (lf 161631833489414) (lf 8255135819) (lf 94568939094040) (lf 9224443971639603740686)) (node (lf 3825655849) (lf 1144046262788341966) (lf 102266662314036) (lf 3825655849)) (node (lf 1468216364308684806) (lf 14093884494345342271550) (lf 7379481334988652527632) (lf 1468216364308684806)))) (node (node (node (lf 872488965) (lf 1679437) (lf 3293455) (lf 963880277192015896)) (node (lf 936845489248256136) (lf 118761551708308) (lf 3473761) (lf 9298122900026426048596)) (node (lf 7449468943) (lf 6376054815) (lf 918823944650850332) (lf 9076870023447705403414)) (node (lf 4094009373) (lf 138555110080692) (lf 117660227756118) (lf 4094009373))) (node (node (lf 110512261177481) (lf 114912858300559) (lf 3440927) (lf 7822320292945868685340)) (node (lf 118209782210711) (lf 135804116066455) (lf 3416479) (lf 7453160220494521352200)) (node (lf 11879702701) (lf 16577781959) (lf 1144003926154002462) (lf 137455463252086)) (node (lf 4228243487) (lf 9150697582724241866934) (lf 1080977171206242382) (lf 4228243487))) (node (node (lf 112710479126669) (lf 7583965263) (lf 3375425) (lf 7896107270340352737310)) (node (lf 12617752716) (lf 14564384981) (lf 774708755769425936) (lf 7453160223793056235534)) (node (lf 1499191) (lf 69826572574767) (lf 102266125443116) (lf 1499191)) (node (lf 1564861) (lf 1144052310303523002) (lf 1144050655733727352) (lf 1564861))) (node (node (lf 113811198828687) (lf 8855378520966094717072) (lf 3227987) (lf 7896161321232462676012)) (node (lf 101166882300040) (lf 16779010250) (lf 12483584024) (lf 130851816718356)) (node (lf 8120639541) (lf 1974385) (lf 1116991674574110772) (lf 8120639541)) (node (lf 1035945575462789314) (lf 140204310388927) (lf 7896107262643771342864) (lf 1035945575462789314)))) (node (node (node (lf 4764803079) (lf 13758980237) (lf 3457297) (lf 1080977167783411736)) (node (lf 46731190542357) (lf 65426781003799) (lf 3285391) (lf 9372081014206750490710)) (node (lf 130854635831471) (lf 1585318752055656528) (lf 756694358199435294) (lf 1720402)) (node (lf 12685107373) (lf 69827109511255) (lf 136351925428344) (lf 12685107373))) (node (node (lf 13423149193) (lf 131405532717255) (lf 3309863) (lf 8855364982673246896156)) (node (lf 117659959279767) (lf 1108004270018969750) (lf 3539325) (lf 1114120)) (node (lf 11879686313) (lf 7583899689) (lf 102265857007656) (lf 8781596043866528170054)) (node (lf 12819325103) (lf 16712130777) (lf 1117009266760155220) (lf 12819325103))) (node (node (lf 918820095555379338) (lf 5436416017) (lf 3522881) (lf 7822203205952626606120)) (node (lf 10551960982613777367054) (lf 16711885013) (lf 900809545336029200) (lf 9224047654872394416142)) (node (lf 974903) (lf 140203907735783) (lf 102266259660846) (lf 974903)) (node (lf 1548465) (lf 1711436586065559612) (lf 963849490866044944) (lf 1548465))) (node (node (lf 927837191354310794) (lf 185823505596499) (lf 3391829) (lf 8855337970971087274030)) (node (lf 101166882300040) (lf 8389369947) (lf 113260637044760) (lf 111060741341206)) (node (lf 12416639145) (lf 132507124760752) (lf 954863187500105782) (lf 12416639145)) (node (lf 114362699792520) (lf 140204243271870) (lf 711654505045000216) (lf 114362699792520)))) (node (node (node (lf 4764917767) (lf 61028197556295) (lf 3490073) (lf 1135039055815114776)) (node (lf 12080873621) (lf 135804250415315) (lf 3252619) (lf 78074452492296)) (node (lf 3288719401) (lf 1892547) (lf 107214867251230) (lf 111063962566726)) (node (lf 16980091061) (lf 140204444672231) (lf 981894680869027912) (lf 16980091061))) (node (node (lf 13624270987) (lf 1071971074416656582) (lf 3309867) (lf 9298239962830412316700)) (node (lf 10330573028832560988168) (lf 5973401673) (lf 3441023) (lf 135249057988616)) (node (lf 16174686377) (lf 16174915757) (lf 954855490918711336) (lf 9076870052035007725642)) (node (lf 12819292319) (lf 2056315) (lf 1135024764781297750) (lf 12819292319))) (node (node (lf 43432789811215) (lf 16174948559) (lf 3244363) (lf 9298059825442386935848)) (node (lf 12751986838) (lf 67626206978131) (lf 1116982327450206224) (lf 7748542316153569624078)) (node (lf 135252682408119) (lf 140203907735727) (lf 1080959579020197934) (lf 135252682408119)) (node (lf 1663171) (lf 2089087) (lf 7379454313390888255504) (lf 1663171))) (node (node (lf 10035389090457605734408) (lf 1089990970819895490) (lf 3408215) (lf 7822347338732888768584)) (node (lf 11879686285) (lf 8389369933) (lf 131952334995480) (lf 137449020801046)) (node (lf 16711622825) (lf 16846348531) (lf 1080963977066709046) (lf 16711622825)) (node (lf 50033081294923) (lf 3293443) (lf 927828389891653656) (lf 50033081294923))))) (node (node (node (node (lf 1335435) (lf 927853687049044106) (lf 3514795) (lf 1135007169977434136)) (node (lf 114910844559503) (lf 119311307530389) (lf 3375457) (lf 8855392031758801862734)) (node (lf 385039) (lf 6376087583) (lf 819744752848519196) (lf 9224281846451064619030)) (node (lf 1548349) (lf 16711852213) (lf 112162669617228) (lf 1548349))) (node (node (lf 40134926016521) (lf 100949364644900102929432590) (lf 3473693) (lf 7895963154052764991516)) (node (lf 47830836387863) (lf 135804116164807) (lf 3506553) (lf 82472499068936)) (node (lf 3288670225) (lf 133056343589026) (lf 981874339568369694) (lf 135255903092846)) (node (lf 4228309039) (lf 140204310192311) (lf 981896879892283468) (lf 4228309039))) (node (node (lf 42334217674757) (lf 1712209) (lf 3309875) (lf 9297978755151535980574)) (node (lf 10478164998020038557708) (lf 5973385241) (lf 734172510832263184) (lf 82472901722126)) (node (lf 4094074901) (lf 16913105068) (lf 1134999476013858856) (lf 4094074901)) (node (lf 516145) (lf 1144052860663513306) (lf 1117024659922944112) (lf 516145))) (node (node (lf 113810124972175) (lf 16174948553) (lf 3457357) (lf 8855401018067335692328)) (node (lf 161631833538566) (lf 138003407855819) (lf 95668450738200) (lf 8781325800401094754324)) (node (lf 3825655833) (lf 1144046262788341934) (lf 900818892459933748) (lf 3825655833)) (node (lf 1468220762757849094) (lf 140204578889967) (lf 7822203192758487072784) (lf 1468220762757849094)))) (node (node (node (lf 1409359877) (lf 1495245659191222284) (lf 3375377) (lf 1080973869248479256)) (node (lf 936845489248239752) (lf 1761367) (lf 3514795) (lf 9371909876321398472788)) (node (lf 131403519221903) (lf 8523604047) (lf 954852741669879836) (lf 9224480004834669281302)) (node (lf 8389107757) (lf 136355683926196) (lf 119859251011674) (lf 8389107757))) (node (node (lf 11275468937) (lf 131405666967751) (lf 3473695) (lf 7896107269240841109532)) (node (lf 12215107735) (lf 1108004270019068102) (lf 3441021) (lf 8781325793804024987656)) (node (lf 11879702697) (lf 991345) (lf 783718705078321192) (lf 7748542346939895201862)) (node (lf 8523341871) (lf 9372058511608756486326) (lf 1117005968225271886) (lf 8523341871))) (node (node (lf 112711552868493) (lf 5436465169) (lf 3440961) (lf 8855337962174994251806)) (node (lf 103364630315148) (lf 14564384969) (lf 783715955024183312) (lf 7748308128972945932302)) (node (lf 466999) (lf 62129856700463) (lf 918828892922937388) (lf 466999)) (node (lf 1564857) (lf 208915598884956) (lf 702640708586242064) (lf 1564857))) (node (node (lf 783713206245908618) (lf 1728595) (lf 3293523) (lf 7822239238048180518958)) (node (lf 12349472937) (lf 137453652033738) (lf 13087752216) (lf 130851816718356)) (node (lf 3825541145) (lf 1657386792661942320) (lf 102266796531766) (lf 3825541145)) (node (lf 1035945575865442498) (lf 140204511772910) (lf 8855337954478412857360) (lf 1035945575865442498)))) (node (node (node (lf 122887) (lf 14027432077) (lf 3522833) (lf 963886874261880856)) (node (lf 46732801155093) (lf 65426780905495) (lf 3457393) (lf 76974940848136)) (node (lf 130853696299150) (lf 1777873) (lf 783715955963707422) (lf 1949806)) (node (lf 12685107357) (lf 69827109511223) (lf 139650460311678) (lf 12685107357))) (node (node (lf 109962438246537) (lf 113813078204559) (lf 3195179) (lf 8855392004271011168284)) (node (lf 117659959279767) (lf 1108003719927611542) (lf 3359103) (lf 108860778528776)) (node (lf 11879686289) (lf 8120770601) (lf 900812295390167080) (lf 9224317901636362715206)) (node (lf 12819325087) (lf 16712130745) (lf 981902377450422358) (lf 12819325087))) (node (node (lf 918828891648401546) (lf 7583965201) (lf 3547567) (lf 7600959370658021179432)) (node (lf 105014031999119) (lf 16711885001) (lf 918823943845543952) (lf 1163278)) (node (lf 7986405399) (lf 132507192058063) (lf 900815593925050414) (lf 7986405399)) (node (lf 1515697) (lf 208915598639164) (lf 1134986279256260624) (lf 1515697))) (node (node (lf 1187857) (lf 120410953392339) (lf 3424597) (lf 7896161322331974303790)) (node (lf 2441260) (lf 6241820749) (lf 116559171977240) (lf 115458787917846)) (node (lf 16711622839) (lf 2023667) (lf 963870386754863158) (lf 16711622839)) (node (lf 118760746303624) (lf 3195139) (lf 819740897712504856) (lf 118760746303624)))) (node (node (node (lf 581639) (lf 43435743043599) (lf 3522841) (lf 6715326497336932417564)) (node (lf 14228357269) (lf 119311441748119) (lf 3375481) (lf 7305550239107557474312)) (node (lf 3288719377) (lf 1892515) (lf 900809546275553310) (lf 115462009143366)) (node (lf 12684992669) (lf 140204444672215) (lf 1080973872671359048) (lf 12684992669))) (node (node (lf 1155085) (lf 936862535504150670) (lf 3326251) (lf 7379481342685233922078)) (node (lf 10330573028832560971784) (lf 8120901719) (lf 3473791) (lf 81373255860236)) (node (lf 16174686353) (lf 16980222125) (lf 963862690173468712) (lf 9076870056433054236754)) (node (lf 17114325175) (lf 140204713140443) (lf 1144031964036055126) (lf 17114325175))) (node (node (lf 43433863553039) (lf 14027448465) (lf 3260747) (lf 8855364989270316662824)) (node (lf 12751986830) (lf 67626072694859) (lf 89620666875928) (lf 8781559984283183562766)) (node (lf 135252279746710) (lf 132507191861423) (lf 1116988376039227438) (lf 135252279746710)) (node (lf 1728707) (lf 69827243729007) (lf 7600815242275805528080) (lf 1728707))) (node (node (lf 79724190736521) (lf 1089990970954113218) (lf 3424599) (lf 8855365006862502707272)) (node (lf 12684992653) (lf 6241755165) (lf 136350381572120) (lf 108861718052886)) (node (lf 12752224443) (lf 16577880275) (lf 1116992774085738550) (lf 12752224443)) (node (lf 181425459003467) (lf 3318163) (lf 1134993975837704216) (lf 181425459003467))))) (node (node (node (node (lf 1597579) (lf 981896882577490058) (lf 3547567) (lf 927851479636181016)) (node (lf 114908697043081) (lf 14295916693) (lf 3408225) (lf 9298239990318203011150)) (node (lf 909359) (lf 6376054863) (lf 102265521405980) (lf 9076743922658138800150)) (node (lf 4094074925) (lf 16980287669) (lf 113262181245006) (lf 4094074925))) (node (node (lf 40134926082057) (lf 114912858300615) (lf 3359007) (lf 9297915703657241051164)) (node (lf 47832447000599) (lf 118211661586583) (lf 3219847) (lf 82472499068936)) (node (lf 7583703081) (lf 16577847527) (lf 1080953531370700830) (lf 135253218738246)) (node (lf 4228309023) (lf 9372063017957968363734) (lf 1080976071694614604) (lf 4228309023))) (node (node (lf 42334217805837) (lf 5436465229) (lf 3326259) (lf 7600959365160463040542)) (node (lf 10537304204) (lf 5973286937) (lf 734173610343907344) (lf 82472901722126)) (node (lf 12685058197) (lf 1957999) (lf 1144006675268616232) (lf 12685058197)) (node (lf 466993) (lf 1144052860663513274) (lf 1135039058432458864) (lf 466993))) (node (node (lf 113811198713999) (lf 14027399313) (lf 3457359) (lf 9298122875837170237480)) (node (lf 1384489) (lf 14698561738) (lf 98966985670680) (lf 9076473705580984451092)) (node (lf 3825639465) (lf 1080995317645164718) (lf 954862087988478004) (lf 3825639465)) (node (lf 963883583378350274) (lf 140204578889919) (lf 7600959357463881646096) (lf 963883583378350274)))) (node (node (node (lf 1409392645) (lf 14027432139) (lf 3408145) (lf 1135017065582231576)) (node (lf 1220629) (lf 65426781003847) (lf 3539297) (lf 9298239993616737894484)) (node (lf 131404458745999) (lf 6375989279) (lf 963859940924637212) (lf 1622086)) (node (lf 8389107741) (lf 138554707181748) (lf 119859855179866) (lf 8389107741))) (node (node (lf 13422952585) (lf 114912858267791) (lf 3490079) (lf 8855337961075482624028)) (node (lf 14362591383) (lf 972895731106496662) (lf 3473789) (lf 9076473698983914684424)) (node (lf 11879702673) (lf 8121098313) (lf 810740302842593320) (lf 9076707920249398837318)) (node (lf 8523341855) (lf 2039929) (lf 1144027565989544014) (lf 8523341855))) (node (node (lf 112711552966797) (lf 5436448841) (lf 3473729) (lf 7896161313535881281566)) (node (lf 1302559) (lf 16711885015) (lf 819744752043212816) (lf 8781325797102559870990)) (node (lf 516151) (lf 69826438094895) (lf 963864889196724268) (lf 516151)) (node (lf 1564849) (lf 208915598884924) (lf 900799095143333904) (lf 1564849))) (node (node (lf 927828394321764490) (lf 50033618231379) (lf 3342675) (lf 7600959373956556062766)) (node (lf 11812544648) (lf 6241869909) (lf 109962102112280) (lf 1228822)) (node (lf 8120639513) (lf 16175194321) (lf 900819991971561526) (lf 8120639513)) (node (lf 4899528713) (lf 140204511772862) (lf 8855391997673941401616) (lf 4899528713)))) (node (node (node (lf 4764852231) (lf 114362968260748) (lf 3375385) (lf 1135023662652096536)) (node (lf 46732801187861) (lf 103367511432038939215151126) (lf 3482023) (lf 9076428662987640897544)) (node (lf 130854635823246) (lf 1769680) (lf 819744752982736926) (lf 2015350)) (node (lf 12685058221) (lf 66528440148023) (lf 927851485340483656) (lf 12685058221))) (node (node (lf 9597722763) (lf 131405532717199) (lf 3244331) (lf 8855401011470265925660)) (node (lf 13745439023113) (lf 1777753) (lf 3383707) (lf 111059801817096)) (node (lf 16174686381) (lf 16980517069) (lf 918826693899681832) (lf 9076870049835984470086)) (node (lf 17114325179) (lf 16711884985) (lf 1080981569252753494) (lf 17114325179))) (node (node (lf 1171471) (lf 14027448525) (lf 3211591) (lf 7896107275837910876200)) (node (lf 104464276177038) (lf 1117012018962530504) (lf 927831143100301328) (lf 130851414065166)) (node (lf 135802102669463) (lf 132507192058031) (lf 918829992434565166) (lf 135802102669463)) (node (lf 104466222612656) (lf 2072827) (lf 7379400270195359711248) (lf 104466222612656))) (node (node (lf 10035389090457605750796) (lf 981902380739748034) (lf 3490133) (lf 9298239972726016966702)) (node (lf 2441262) (lf 8389369941) (lf 117658683621400) (lf 130851950936086)) (node (lf 12416622761) (lf 2056435) (lf 963877534855512118) (lf 12416622761)) (node (lf 118761216090248) (lf 3219847) (lf 954848888546885656) (lf 118761216090248)))) (node (node (node (lf 1122313) (lf 61028197556239) (lf 3244315) (lf 7379454319987958022172)) (node (lf 14228553877) (lf 135804250415303) (lf 3408249) (lf 9076437670186895654920)) (node (lf 7583703087) (lf 1990851) (lf 918823944785068062) (lf 115462277578826)) (node (lf 16980091053) (lf 140204444672183) (lf 1117002669690388552) (lf 16980091053))) (node (node (lf 24740957921293) (lf 1071971074416656526) (lf 3195187) (lf 7822203200455068467230)) (node (lf 6107160605) (lf 5973401625) (lf 3506559) (lf 9076464693983683182604)) (node (lf 20535754804) (lf 16913400012) (lf 981877088682983464) (lf 9224480053213180903534)) (node (lf 12819226783) (lf 140204713140411) (lf 1080983768276009050) (lf 12819226783))) (node (node (lf 43433863667727) (lf 14027432137) (lf 3293515) (lf 9298086847040151207976)) (node (lf 3691372585) (lf 6107586635) (lf 89620801110040) (lf 9224281842053018107918)) (node (lf 135252682399894) (lf 140203773452495) (lf 1144009973803499566) (lf 135252682399894)) (node (lf 1630279) (lf 14093884496544902398014) (lf 7895963147455695224848) (lf 1630279))) (node (node (lf 114908697059469) (lf 1744981) (lf 3473751) (lf 7896161336625625464904)) (node (lf 103365905588364) (lf 8389369885) (lf 138549404860440) (lf 135249997512726)) (node (lf 137451705696443) (lf 16846315731) (lf 1135007172595253302) (lf 137451705696443)) (node (lf 181425459019851) (lf 3350935) (lf 954858784151683096) (lf 181425459019851))))))
set_option maxRecDepth 524288 in
private def p13697 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e3c3fcc1cf07e51fde0b9815a8feb070c1f947f3806600bc3f8c13901d91f9e1eb87e70f711e9e1eb838e802b054c00a445b85be116c3d347ef821203da3f6c32b0fc91fae16e83fe8fd310dc07c80f483fb0b8c0fe428b85160e323f2c3ab0fca0e9a3f3c3c5036e0fca3a3c1790f0d006600c81510e8d1f760e0836107e1085610a831688df08bc18b41418fba0502230c2df08de1184139828d03da08640ff47998f4608d43cc47e5837a0fc2070c0e901c11f8e17383ca8e9708743a544938202124a3f0c6c30fbf003c374441d883a12ca3eec0c3084611123edc07d00591f66151878a8faf06fc06d47d5826e04f402a420985d208223e9c7bb062d1f460df83688f9f04bc04540fd83820fc207dc0fd01f6075a3d3c2df03f90db6098811081c7006407140f184aa0db2077c0f103aa03ba3aac2c90f4d0dee1bd87548f170dec3c5478385fe1e0a3e6c1c307dd0236134808c8f3b06dc3ce47cb839e07540ac47c9825604423e3c1b902211f160ea81d302911f0e17f83d486eb0dd43ac83728eef0c9c3bb4483846e08221b6c12906d9102e0948255090501ee205807a8c3b0c4430e447d88a211f414b43f588060fd23e0c107092d1efe3d283168f7b07ac12c81ec8937065c0a4419f833e04ac07f406180c203da23fc47f05c2126a3ddc20704ae08223dcc37707ae0f221aac3550f6f096c1b9477187ca1dc2218c29102a210c2226c41908991ed60af81408f6700cc01687b1859a1ebe13383168f5b06fc1ad83f28f5705bc16480bb08ef11dc03c42ad859a0ab23d4c0590356034a3d3c16f07611e9616882cb03d51e8e01d823504091e863cb837304d200c23cfc1c301b91e761e183ee8ec307043b0479b837a0fba3ccc1e90f2607b23cbc26506e51e5615580b085cb0b942514793859a1e120c1c32b03051e4612d835d02620dca3c7c345068209841b9478d85960c5a3c5c32707ca0e9a1fbc1b501b5038e0a883f701c51e260ce80c88f0f0b3c1dc416b82d60ec2055c0ab0376036a1d2c1bd074a0fba046c13d01191df616680b083070aac0f641818302072c0c1461d835e0f822fac61d014a17d22afc27505cd109603e802e8817100c21240e582a200640724061881601822adc55f0692156a3b2c4a9089d00e601c82130409078e23384bc8027004c0f1476186c20fca3abc1750771071e22a84510806106403c81c70179031e06380cb0332027a1eec1bf01b9078e1ee81e28ea306d40be44ab832e04ac0eb44a78eca0f821fcc367027a01c20afc75707f105760af81cd02b9128e1bf827c88b7116c138440b881610ea24bc1530885124e10c80cf00e5123e2338454891b0a3c14986f089170b7c139845b03f912260d5877c890f0b7c0ff8141088e1182139c2df04e5120e1b6849508a90b161628786841b0bd4106444982ee1d82217c48d085d111e22484468847120c2114467892e119a232c49708c911f6251847c88c712ac231442189261082204c4a708110c4e247831288ab122c189445189120c4a227c4870625072622881c887eb113c0e4400387ea000a102c1db040909e60ee827883d707640f541e783b2079a0f4c1d903d109ee0ee827a84fb077413e420983b60822103c1db040d013e0ce804e8873050421c80f48897112c0e44453839211542294443828203dc21cc439088508e6194823903d9045e0ff845b04e5045608a81cf022d1d2e00b875087f30fe4001447f85c209ca205c483081510ce233849708fd07960f2874b08690fde00183f70865115e145838887bb000c22b84a707e90d461ee83508923129c2484787812605b405e41f584d204f404541f383e60c540fa478584be0c5a3c1c18f07a51e06166877f84b20c5a106c24f04191df6123805f08270c4c20980d283170afc05280b8818b062c01f80c48ef70de40ee828704f51de60ec80088eef0dd4192474983b20de43a4477582d60b2404880b88833128c20c444d889a072223bc41909461042202c40508ed12de252841b891a106a256c03b0011121618980770806122a209c4270909100e2018412884f12dc2134475895a11d23b9c2e10861105604c8388880f101c20a449588061252254c4ab095112b625184ac883b101c20e4771864e0d8a3b7c32903d91db60da80dc83db07640f6476b8362075a13bc27705cd1da60ea81cd02211d9e0e881cd02f919be1bb83248c8f06440be427784ee09e41bf82ea8c7b191c02e805b0c79191e32380590cdd1d963b281c889430dec1d3440188021282027c04f019511ce25584728ecb112c25ac4b709691c8e10082e68e431c8c16f87208ec70b541dc449b818611ac20fc49b083d04ce099819701fd1d860cb813303ad1d7e12f81f68873124c21c40d7836a035a22dc45b08d51d7619483248eb70c241f14759864e0c923aac3e5064e0eb223cc30d07c511b625b8478887b0c9c1d543ff83fe1d5407b43fd87fe10f21fdc00307ef0ff41fd40e587ee0392234c27303ca115c253846888b7126c22d443f82a60502218c273028211b42418444802b005408580e487ef10c41fb843f02811d5e24984428eab10ec22fc48308bd1d4e10d875183fe07943a584588e9f00dc004474d887603da3a5c4a708ad10de24d84368e930a9c13e4747820e1d0c07284350e8b129c2184743820e03da3a0c01d01c9) (q (ReplayFast.packedGroup 6 0xdcc1e38353064a16c41e884f70126143a0c6c7a706ee0f5c1c4818d02f205220c6c18d056e200c1eb86bd068106363d38147011e200c1eb834104c20ddc1c481790776153c18b82cf076609e41e883250b760f1c173878904260d1c1b88357019604ec0eb81a3036a063420282f905ee18e2202c4050501063633a868b0c9e1a3433086150cd6046c0c6831102da129a202c471080a12d425883cd0ca2187434947898f120dca2ddc3d706821e741a9878e8a9f1e9c0a3808f07ae0d041bb838902f20eec09187b9036e075c1b883f3073a0e6c19283d18b6216ec2a7818d05ee0f4225bc4b70171210e1cf879a86a31fbc084835108691f5e1be827c8f8700dc03e88168f7f04b40dc81128eb70ddc10b83d7062a0e2403b83b88eb301bc3eb80708dfb07741be875888d30a3c234466d8142036a329c3990eb518fe0f086fc87bb018c1ee45ff859e0c5a1c7c0910126159a0fbc1f7071d04ee09d80ec8bcb0e6437c42c184920c34160446581d21aca22ac09f104d0bd61d9831685830bd4160845508ca0832012c0350ce2194c2ff866d0c7e179401280a30d4d1e260e7817c8eb706a43ad476f835e0f7a35ec261062d048e1bb876e80f7048c03d43c180a61e2402a417f86f20f040bf46a38f8a1c8234ac25904ce01ba23ac22b0409003e12e87c2801b0034351800b0d790036007800d0d290a9618a823c8393033c14680b4830f0cac15282790f7a1efa090c121030e07221e8c3d108ea0a02390c1910e4120ae12b83168fff0b4c3ff47d38396074c088423f864e08fa3e7c37d04f20a6c18b47c380ce1f3a3d7c07702ae0eaa063c0c701391dfe3e9827a8c971ef418b40c58386036a03dc0c5007e01ea11fc3e506c9080e0658055040600dc11f42258492089223bc1c107dd067e19f819f068502f623b80bc8807100c22a449981e2126420d80b9017a008c325476786f20a1c13c418f831e1f0a3afc2ff0eca1e0a374c1a100951abe051816501750b0e161816a861f093402d830e8d3309bc180847c861f0c3c2094225860e08922d7c2551055165e05280ba89870b543bf40f9906203e426144ff82a2054c35744f18ab216ac1a585ae89c715c406f85588967210c27443d585aa0c5a1dbc02d04ce00ca1dac4e5004213321c7c4c9005a14e42708531000a02b4289806f0146016c34c434584ba09640fbc4c902f7008c29a409581d21a9203bc3b7062e1ebc0bd83b7012a07dc12e82591092025412b825d048a01dc27841f789c20c5c12e82590992212c29a417f84ea0e3a0bac59704ce135a07cc02509dd025604a86e909e6130c126807709e205ec270817509d21ebc1da83b70ebe13bc012884680ef05ec270817909ce05d427481d1039a01dc00283d702fe13b203bc4c3024a05840e881d509fe062417d80f909c603fc01e83d5095e12cc201845300ee069402b876909c903e610580f9068902560bd80950ece1ebc1db81f70ebe14da0fbc17b0f5e0edc0e881cd03ee0f5c0bf853283ef082c0fb4095812a1ba40e881cd004221320fbc33f04ca07da426c17d09a102563b387af076e05e404a809f0702213c0fb40958f5e0ed41db817902ea21441c0884d108e15cc04a86a090a30c5c427c25f04ca0cfa426c8470ac11d9e37487af02f61d9c42484c91097008c359484990621aca3b3c7670b0520c6010802709a51ac635882470d551ba61db81790dd2027c1c0831704d2098c19f46e9800a07440e6883103a207340be86e8908f054c35d46e983a2032428381790dd202442b146e782a2054c3734845908a15d40518522908b029405385168a1b0254048850c8f5f0edc0bd80330f5e00b2421c4e101be1392420c30b062216f21b6c36d06c5103e190840e907f0c740f582a108dd103e16882cd04f108b6116831684a3094417d807707a612a420744dd81de14ba04bc097012a13720f9c1f30d6603a441ec5410a860cbc29a483b89fa13bc39ac33509c110ee39a80dc884716541a78552848f0b8c2c642238876108c0604193832603fa0fdc24703f6088a095c12b022520e60e780fe808300fc020854c906f085407f4835867e04dc07f4833803e02ea418c17d09d920be0da8646905b0c840ae8159037a1d32415c12900f120a61d283688923087c24881fe904f0684064482585d609f23b8c25904ca1dc2241c03b09050fee08383fa8e9b0cac1d343fb87f61d32411c21f0ff520861eb838a8cf3041424b464b8c9619e405286408c97029c051864a8e6b06ec05880d88e6302c406d443d87e210f41f7472d8e6a1cc4396473585be0b8c39a422583c20892276c4eb09da002240fc13501fd207602480fe8a37067407f45198a32146c004481b825e0442025c04b01951dae0dd87f68e4305c43b5415f82be10fa38fc72105c60b8438f481984020baa248c45906a312441a842b1856a0ac416681e8902f036c036481584d20dca409c06501b120461bb838f07120b540bc83b88fa70b2c3e9401383de004a407c3b7016202bc406c1bb02b502661c58389075606640b88099029112261878488901707643a74809820a110a072c10501c9201e0c9817c8edf0f5c1e2423384661dba256c1db0959201611a81ec90070f5c1a2480187ae0d023d3c3770f4d1ffe16583aa8e630b8439847fd87ae0cfa3fdc2df03fd1e3e18c83d7078e) (ReplayFast.packedGroup 6 0x158409f8383070a11042bf82790ae610dc10682f7097210a41f083470fde034c14983d085ef0bdc253432582ba054c2c0430f87260e5c2c042ff8b960e642be420d863a07ac16a820c858b0b643a942c1800a01cc036825d062d092e1348362838f092c16081c70ad90b06057824b042602cc1dd82c1049602cc0ae82130b6215d2160c84102ba16043b784bf085e06bc0698057020a06cc2a8424b8166052c05a824982a21be20d9c1b30fa605f2109c0b30a4614ac057815d0a2e0e6426f88450df1083618e864a8403211426f41c78166065e057815c82f308a4115811481670f5c05940f1898607aa05ec077009d02ce18e84a100ee0c841d683c70362013a053c4f10ab60d3c1a685c8811308c418b404f815e0562024c02f01dd00e626c832f09b500d601186a6804b0ddc1dd83d70f4e0e240bc80b3032e0d4c01a833b026e075c0d180d701e206dc0da87210072096c1aa8325029203fc01e8373062e130c1a382cf0766203c076809d00660124012856f0a6a166427780a70129009604480bd0972013c29d802501be15ca044c0890a8d02f61f0861d0612148a027c4a908c60f3410685a880731e9c0598035026e0ddc1eb838902f20d4c0cb81d701e206dc091804f007209a40e3831d06ea02f20e3c0350f4e02cc09b837707ae0e240bc819703ae03c40278039036e035c1b48814809f1e9c059819706ee0f5c1c48179006a04dc0eb80f1036e035c4088797064e0da201cc0b3006a1e9c0cb837707ae0e240bc813703ae03c40db812301ae00e41b48327017900e61bb83d70f4e02cc0cb838902f200d409b81d701ae013c1a980f1036e048c19d839b01da071c1d08038838f0c940c7c0ff0a6e14e429d85350a8e00f416040f187ae0ddc20240d7838206cc1e3404f81661e9c0cb837707ae0e240bc8035026e075c02783e906d20c9c09180bd8e8e00e2027c0e7009e00c4044c0f90d65013e05980350f4e065c1bb83d7071205e409b81d706a60c941b9831507720f9c1d081230073065c13c80ff00720b9a01ac3d7067e1e9c059819706ee0e240bc83bb0a9e0ee43a38811062a0adc2588471006a035c109804f011202f409980f1068e20e41f940bd809e02f40c7802706660804162824b060e092422781c70be1092e319824b0d0d071e183844f0c7619dc17c809300ba071a162c6370d22092e162841d0f0508062f786350d1e1a2434282530495063e1008253031e17dc30b86150c22092e183875e831f094c199861b0c32063c30940bd809e02f410086090c1e182c30683570c0d022609a808903ae00ec10bc1c300e5035e3d3837707ae0e240bc80b3062a035c10b81b701f502f6027835f017a070c0ad8730817b02f42f4867f0cf61a04338864905fe092a05ec2f9012602f42f686830cfa19cc326824b8356029418740bd817a178c2f385d9049606ac02f85eb060e029420940bd824e05b4010863d04aa02f21afc5d70c5e18a431686310c560d5e12a818f860e16ea078c40b01e2176c32d86570cb2195417f835e81e30d5c1b88253031e1d7c257849501e21994183865c86af177c2ee83570bc1102e310861f0c46189431383070492113a1b8c6630cce197c33482f906bf0c1c20542018ba617342e885cf06ae175201ac3d70a9e1e9c1bb83890e8e0cfc01a83c90402035e1bb83d704f20dc201ac4b106ee0f5c1c487a702f2153c1dc82b710221d1c19f83530166065c0db844901f6075c1f98135068e0d7c192803502921d6c047815b101e08dc06b84990bea17e60a8884509d1126629884c90a8213840b284988beb03e435244b187ae0ddc1e383890f4e153c3a3833f016612c41bb81230f4e02cc0cb80ff042609e4173454f87ae0cfc3d380b3032e0ddc1c483b3041e153c41b420f841e0c5a2f9c0e90d41153e1bb83d707120d4c2a783c9078e0e7413b45bb8572113a2d8c0cf051a211405484e8879b0bdc1e6444f85ee113a2a7c4b101650d4e3d380b3032e0ddc1eb838903b607741b883530963073c403435382f2075c0db8352895706d4403444f889e129e25483cc88e307042554405878e0fa41f3839b86e60c541dc437185ce0f221a9c2e7024507b616782ae816702cc0ee81db05ce200c1eb834104c20ddc1c487a702f2048c3dc8191036e075c1b88788831b0a4c0aa857481670ddc1eb83891006063409187a7078e02cc0c8826d02f2052417380c78426031a0c6c0b310060f5c1a0826106ee0e243d38179031a0c5c16a82cf076616ec1a9832506b20fa41b881ed02b603b44078033073614f42ba815101290e6e1cd829105261c9a1cdc48d0df1063640183d7068209840bc83770f7206dc0c881d706e20c5c1d987e6816702cc1cd818c87a30a5400c873287370a341bb827910060f5c1a0826107120c5c16a83b303d6203c37a871d052a1ca21a9c7f906e502ce1eb8377071202cc1e483c7073616ea059c18d051a0ddc13c87a703220f5c1c48341063a200c130817907760f440e781b7036a0dd41aa812307720b9c10980cb03620a3405983530de90f4632387a686a70adc16a83530152029c2fd85f90be60d5c2fe43538bea0f4418580a50c02180c1a9860487a3190c320864506af0c1c1a9c2490ebd063640183d70682098418b880307ae0d04130837707121e9c1dd82b7059e06340e981990322))) (q (ReplayFast.packedGroup 6 0x2ea0e0c4f304b2097401780ef107506ce12b8342831b098c1a141638b5a16ac1988538828f00843d54041807e010428040358062053c1cf813f00560c8401a84a3018a0ef409887670716126c1a040358062053c1cf8315064200d4021c09b051500d609f8031029e0e7c18a8171006a010c0a4809d070e0d02021c32107b2051c22b4035808600ac0e1803107ca001409583d705ea00d2021c13f04c60cfc018802b038603143cf8131010a0f640eb403f808600fc0b14043898a010c285416389aa010602080470995053e01581c30e6104fe01883e50056070c002825b04d2025401a413186420c743d740958262044a01ac0710f3d00c61eb803100ee00ac0e18321071605c4398403180561e7c18a83b9006a00ac0e1815b0fea0d1c02b8231006203b40eb818500ba1eb403180950b7214f419885b6812b04fc04a857d0b8a136c093816301d216bc0a783f4812b025419885aa812b025412f8175866a0cc42ce4095800a081404a83310b4d025618382bd048a0eec0598175077a0b9c136818d072e02542bf418d857a11f417d83310b8d05d619885be827f09141dd85430a720af4183883d04be14dc04a854501660ef429f40b383f60bc4247405d8462001418e807104d20d9a018c231000a00c201ac02b038619b2018c10d010a01c2015c02b062a063403b83b9031a01dc057831d00561ef409f80b307ce0f941cf81b3006200d402e8175036f04b4089417584ae00141af82430f760ef419f409585f61d941e9405d81ce0d7c02e85210ab216ac08f809509ae016408840958ae215640d28075027205d407981d70576007c0c284f30d5e0594226405d81ce0d7c04a87f100b7016c28a805d098d025600286c90d9e078410d81070d96155412f820480b7017c02d84cc806b02bc0c6802b027e0c743de80b307ca0e7c0d983e700620edc01a826704ba025429a863f0a7100d600280350d2a096412f8115040a06dc37b84b3038200841da84d7069a13620e0c6a903821aaa0dbc1150a2613242a085390a5a0d3402d86ce806b17d427084c9006a14d2018c00504b60984134826501ce0814018813b036e03e435486ab0d5a070610d84e2836f07dc270413b80ee04ea018c077027600c20d9c0b3031a0e7c100813e806309a41328030831b02bc18e802b0f7a04fc0598321031a06dc0d983e707ca0eac08a815902e60d541db81c1014a144c1a9825b04d2099429080f9098e14740f0805d0d3907061db84e106a6099441d41b3831a02bc0d9813e836f0634057802b027e02cc1af81c106e21e2c0d9c15d04010636057802b016600140c6869506be07041b8823106b601bc041809501de20f20c6c0af031a0d3c0d980af031a06dc1ba8552836f06cc057802b01660c8418e83e7075605640b983b7012a14ca0d9c0af031a00ac0598321063a06dc17981d5036615741ba83ab02b205cc2a183b701290dd608286d0836706cc179c02b016606dc057818d06be0bcc1b8c321063a0fcc08987cb07550d7e002806d04ba01ca0eac0af031a07541a7c11505e71e2c37c41d5827e0754015800501660f0c3dd8321036e0efc057818d063a1ef4122834f05e6095c12f826106ce0fcc1d5815902e60edc1a9883c85e70af418085a90a3e1be42ab82f307ca06ac121841300be168a1a7c13f057a0754015800501660f0c3dd8321036e02bc0c6831d0f7a0bc437c83e50756090c0ac8173076e02542898539091214b20eac0b3078606dc1df818d0056091409f85250b82170c18582bd03aa169417d8451080205ac323856883ab02cc1e185c10056097c13081d485ef0af415d859e83ab166c19785be831b02bc059818d09460f0c1c8815303a90bd612b825b067d07560ae856c831b0e440ae831d00561ef409f80b3000a054c28b818d03aa0a3c17a857105ee01bc039826304d201fc0cf42f78d92041402d8551099e070440d42f582ba00143b0825d0aa201b408286c883ab0574002870103aa15bc0f085710ec209742a8806d020a1b320eac517000a1a54133825903aa1b320c6c31d00561ef40c6813e83ab133c02d8570831b063414a871c825f054c3834111820e1b3a073c00502260454097806e805704fc0ea802b05ea01dc10080b50ec61fcc07780950a62054c37f402b827e075410080b506420c741d580e7005603bc2988543072e1be2015c1d501ce007c18e8321075604fc10080b501661be40a9851709d215f4298830b057e05bc2cb8417084e044409c802b01da07ac0bb848d07161bd41de84a28223145c00284cf0f5215440e08761025a01bc08840e7863a0c840ea83ab027e080405a80b3000a039c04a802d0df2054c2be83310af604f43d0835906b6154403981050d8908062d8820083ab04fc05981bd05ee075403b817302e202bc0ae83e5062e044c1908373069e0d4c019835785a20e321aac515014a13921a9c09506a6029429483310a4d0d4e27e833109f50d3e28984e10a5a0294192c1070ded0bde05981bd009d084e190838c838f0c840cc8415029104fe2c58523016606dc1e185b5017e05f40ca850e816702cc0e3813f015e05740a98574841b16541c98592827f071c10980b3015e0f5c0ae8325073204fc42083bb0afe0624106842909520f3a106c399035e05742d8880901a504fe1cc81af061e0bfc42083210776) (q (ReplayFast.packedGroup 6 0x21428984c90a5a151429b852f023a01640c48250810b001403781150109020602080050faa03b43d080fb001a01bc08a820500560c8418e83c5078e06c42af83a9010202160ca803f01d21f0434f408180820014029819d031d016e18b8041000a09843ea836f04b60814015832100ee0e6c1ce80250abe0f12021c041042a0cfa020c0410266010a020c04100b60cec01a8025070a010a02dc7930055014614f83168087010c020833d0f0a00340158321063a063403b83b9105600941d1839d03d202b41e28275055d010e04b802a808300ac19087fd067204dc41a8193039607441e38043008209a40468317059a1fca021c35b0255010619083c707920034015800500da010410282f506b20c5c120829f07e50106015855f004900fe02d81090ab10036047800d062e098c13487fc801b00ac1668315001a023c06e81cd039e1fcc045400d807e00341df83bd0f710036015800d05960c8404c403f811e019418e802b001a0b34165806306d200fc3d9807d0082029c3f981d102ee027c06680510dd50106047803f010200340328063063a0da418a8372807f023c0328063063a0da4015800d059a0c54167803f027a0dca01fc31d03d2010a006c08f00c601941908005062e099c1318269010a01fc041803f00ba081402080a7008601dc0ba80cb03ae06d406a83c707060e0404d8051001a1b942f980e2819700ac19083d9078e0f140c8817f05cd010e07781f280830014047806500560c5c131820500c6017403f82690642070c02087f5018a0aa417380cb008620bc1e4819b103e0d0a021c3210085032e19080cb033206841c540f9873a0aca047c08f005e03bc07c86b2828706cc13540ff86420e2204cc2cf0711025e1658024812300ac1eb802510060d0416586bc811f00ac166831700f7097c13287fc80a3025c0bd850280830e741f9403f863a08bc0f4403186420b2c1c6402b805600c40db8317007e01040dd83b302b500fe01f81b700561e2c4068041808200fc0158321087602c406283f700a208dc3f14051863a03143e880da808300c418b8321050609e201fc031062e014403d80910512023c0158321036e00c418b803f008202dc1c880a1056e0e241de80ff0b8216cc17785b9060209bc04c40ff82de12dc3aa4091811e00ac19081b700620c5c01f8041016e0e4405082b709ee024416884f507120ef427c830104de0bbc04cc297050211cc23d4091862e0a2416b407b805601440db8031062e00fc02080b700f6024427e809909de1fcc07787348133050c19083568123050c0158321036e00c401f8041016e0e3418b8041016e1e7c05082b705a202443f980ee81230e44190831d006603fc29a85f301221424413809881ff050c1908169004e17cc07f80910716209c28841698a8614f407f80230992019429c81e1060e0a64236849d02d503fe0b480bb083612943aa407b805601440db8031062e00fc02080b701fe01ec16881d30ad6159419a87f309b9074e018831705a200ac18e8321077606dc01f8041016e0eac1c881490d461f140c2819b01da074c27581f70b3e150c19985c483ef1d5424f84a9079e16842e383330a8901ee03d856681ff09fc0db802b007e010402880b700f6084a05bc1c3073e1cc2028c02b036e00c418b803f00820c741d984a080832034058403f805600c418b83f7064203141e380db0396073c0dd83cb016e07dc17282d90402204c391805100820c741d6803f0406032619c87fc807f001402980ff007e00643604051863a031419083ad000a04fc16a82d30706027c06483c101fe00fc028404183ee0b9405b8321005603141fb83cb05b20c7406d81bb075a0f1c018831703f604fc02082d307061152100c31d018a0c8406d81bb075a06fc06c8317000a1d6410286e9066e029c0fd8041827e0b4c1c1809d008107ee39b870b08621cf2020c13f00820b4c04b86ec83ef00ac062832107ee0f2c018831706460b9c1418276816f0c8401580c507ee0f2c06c8031062e0c8c18e87a50f3209da03dc32102920f641c44051805e001402881f7016e01ec02080970dcd01ee28285490ade15cc267825301260be4011807a816f07dc3608697016e1afa0fbc4e902a6054436041d5800a0c7408683f883a700c418b83730f8a0a2401241c185de1a620bdc097071e139a07cc0f9099205ec27041b780ee00ac0e6873102e206361908820812f025c28684f48083054c2b04031805600c4020825b04d20dbc1eb8321078e06d40c6419581d21ae2020c02b006201020c6c321000a0f1c3b6875100e2074c08940418ffa2004190833d09560f1a01fc03f008215320bac32101960f640ca83c682db0c741b28363046206fc12b87c90685058e0358114827f04fc17f85b8829f07340e780ec827f0c3c2de83950ae904c60df81b680ab008435d403980420d2435c4035907a05d42e283330b3d00c618e87bd005600140e1803107ca04fc0a7839f006a03143cf80a10262058c1db80390432063403881130256074c065805504be084441e80f90d721adc10d86b482c71efc3f8800500e2096402440398382015c1228005031a058c03880390a8613242a0834502521eaa0b1c06b02c500e602b8245000a01c412c883102da00e4269418d80fe021428d818c82db05b409280790f5610442dc841905ee) (ReplayFast.packedGroup 6 0x41c39d402b801a0604151829d059e0ba42c9858d072a1cac1708728804f00340c0856d02a20c9200fc005007608ac1318070801f00340c08005004e03642768519005615b4051800f022a154c0828110801f00340c0800509da009c01a802b0ada007c3c08583009a0c8418e8229062e0b3c02f85530ed21f743f9800f075213fa02fc00d030200d400f804d04520c5c1678781000a13b401380d90a3200ac2b680a30b06017c0a9837480bf164c190831d07520d641978590805700340c0800509da007c01a87810b060b1c01380d90a320e94071815d074616542a983910b2606b4188816f00560d1c1f184bb08020ec2015c00d0302009c071802a806b009c026801f001a06041908005087600d413680cb04f20b6440c809909da162c28c858500a2160c15f830b049e1b1c082807f0cf20bf423e4051800a02942764035804e007c01a804d00be0c5c028805b001a09040c08321063a0ecc1d3859306b20fac2c8815902e20cbc2c180990719016e190831d07660eaa028c00d05d210ec013818102ba17e42c6856d025e054c170870c806b10ec013804d003e00340c08321000a0c7411981eb022a130c3f683ed02ba04fc2768553108a0dd2013c08d009a007c0138227013d009e00f80c70f020134013825b00be0aa402d8034804f007c01380fb001a0c7418b824101760b2c167836505d20142063c0c7015a053c06e40c7803e1e0402680c7062a097412d805f005e0aa4070817301d6073c3fb40e18eae00d2063c01f004e03ec18e831701760a841208365001a0ba418b82cf059601460268005040e0cdc07f4027809a007c3b48179004e037418b80af015a0a8c0ad404d803e031c02880e1004e1f2402640e1803e031c028825904ba0324006818101c604cc0a8856c80a3031c08a801f06ba1da40288781062e0b3c3f980ee80a3003400f80c70fba0c7411e8051087607ac057815d098617e409f86f8818f007c07080c7011a027c11e40c7818e038400f800d030203e40a8856d00a20572052c58b014a1462028c321063a08f402880f10e9903e6064800d0302154c2c681050d960b8c36940c781c2007c064800d03020c84002831d062e1e7c07d82a50f4a09ec07c85190aa616340638105025503e600f80e1062e0c7415287a5001a06040a880f9074a15b207cc32101f6007c3cf831d03d617e4261882d02e20e32070c01f0192003418a825d04b2044c09080fb01c208b40968843026603e42fc4133805e00340c080050d6213b42c1802309a104b600f825d04b200bc12d80ef81de00d2090c01f04b60c741b280e1819200340c08553020e0382089c01f04ba0964017825b062a0c743cf80d901ba0d940e681cf0376090c0758795077200d2015c02b0aa5017e006800505d21eea00fc00d03020c7400f805f01f6044c1b485870aa6108c06480e1801a060408280e082270c7408a802706d903ee006879f015e0e9405640e18dba091c371405f803e00340c0800501c213b402f82eb0b19017e00681810b0e001406c851901f6154c02f832105b209f408981210ada028c095c2470d95048600681810b0e001406c85190aa6017c190827d063a0e941b48423048e1b72089c5870aa6017c006831d0da6028c083856d10521b8a07dc2d9000a00340c080d90a32038c2b680a30df600340c082470de5038e3e587c681c3007c06c800d05da0604002858d0a32031c17182e10e06039436d40c7818e0b7c37080d10e11031e36f80d10e09007e006800504120014102820f000a081400f8285018d007e002840f040a0c841418279059e0e341c4819b02920cdc00f40d7800a00340c084ed062a00340c08321050609e43e78589059e05741c4856d104e1b9c049c0930a0d026612c8098819b0b842c640cb864200143bf827c8193003417540bb853a0232053c22b062d00ee01d8474813f0a8418b400b8d86002c359409d82de02ea04dc12d01d902661688316812f005c11081e50fdd024610f810907fd023e155808d887602ba045c2b90381013612c804c8113059c090408783b61dda024c1af00910216168878481030eb40f683a8802300440704027837e06e4056401f82ee00d2007c01f0046009c00780ef099101fe11180f680cf0d240ca405b80ee1e1a015c105005500360068090808708c4125804280b30b2c04e405384b60da2026c25d04ae096c0a140498622034a020c067022900fe09680eb039a044a019c317053e08ea015c1070dad0036015803f0f62010401f800d010e01243f9803302ee0632024c5ff005500360068321009204ac1eb80d68093003401f800f0092043c020807f0056013419c80fb00ee1e3407f404d808200fc02687fc8093012408a400d807e04d4006831d00b607d4045805901de09741b380530212065429c805f0a25016e020803f009a0034015835f062e0b2c16780c901fd016609a831d03ea022c12e83670db2041c077805388ca14b201fc02b007e0b3401782cf05960c84077803506720e22024c321063a1f2406b83e906720d8a021c08900dd00fe1eb8041001a001418b804304c21f5412d826500a606741b78059039a01243d0803f02fa14ca01fc00500de04540ca803f01d21a6a02cc0430082001418b826100a6016c006825b00de1f541b7811504ca00f41dd80fb038e03b43d0808107ce)))) (q (q (ReplayFast.packedGroup 6 0xe42c381d5060e075c0c2803b0b06103c16882e90b12163413782970206114c240403b860e07841128433053100e606280a100420e4400f800f001a060411b835900ca03242c884d10b1a0954197808b0b060b442c44035801a060401080310b2a0e9400f83eb009e001400681810a3200840188595073e164c1d2858b003e003c02b816102e205cc27680510ac614cc01a81ab0aa60d6c1988590806b0c2c069842b084e10642258145031500c60108391003e0d1c00681810642001418e83db0056164c1d380ab0a320c440d7802f87c612ec200875509d900ae01083a307b6007c007800d0642001418e802b04fa09e417582d3014e081418b826106c500ae007801f047200340c0858b07b6001418e82e90b1a120c396802b062e08c4021816d0b0e09940f0858280570ecc010402387b6008400f800f063a040402e8369062e0ecc0068181003e003c11b80c90b1a0c5c0108321063a0e9c14d871e8043007c007800d03020c8418e80210f9a008c1b4823701921634015856d0156209438f402b801a060401087cd0b2a007c18e802306d2003c11b80c90b1a0c0c2a9805d062e0adc0d68365068e054c0a680df07c614cc25d813b08020ec42c94023804206fc336800d03020084007806b0b0e018c268824d00ae0014011880d0ed613b403b85330b2604940a34023801a0604010800f00d6161c03187cd0b2a007c1a38057000a15b43ac8023062e1df42c1802b0b16194c0f18224805700340c080210f9a00ac2ca4023801a060401087cd0b2a003c035858700c61344126830d003e0c741b1834700ae001413282610b0608142c280c90b1a02cc16384ea804300340c080210b2a11dc0068181004216540028519003e003c039835f046e0c5c064879b07de0adc2c6856d039a073c1828023004f00340c0856d0aa606ac0078057000a034c2158419029a037c29980f3106613b2010c005001a06040078027005e15b40ae802100e60d7c057801f001e0c5c0068181046e03242c6829d0e3d0086002800d030214640078057004e00bc2b6815d014201242158419085e06bc00f81b9021a056c3fb81d100ee05c429984ed0b26158c164809d01121dd4010854b0a0e2074268402f800a00340c083db003e003c18e8399072a162c2c982cf005b010c18b4027800a00340c08519035e0c4400f8347001e015c1f184bf085e0124050815d0ada008e05184ea803f003c0068181003e162c0138023005a0fb42ca8031005e15b405a85e4806300340c0802d07da165400f858b006208341cc8077101a15b2018c02d001a0fb401181810b0e003c01880d50e4a16542118349012a1642018c02d001a0fb40c080230b0e009c38580db037e108a016c391001a06040118587003e003c1908005063a00c42ca83ad074e00bc0dd84ed006a0f743df809509a214cc01680390b2100d60068181001e008c0188595003e162c2c3830700ae00142a98071084606b41f184bd08ce08942c1826707a900c6006800507e203f410b4023803e003c0068321063a008c01883ad0fba0fc40e1835f00b60c5a018c00d0302007c2c580230ada0fb42ca8399061200ec00780570986160c15d803d014e0c5c0648035048a097412d82570b1a154c26885910b0a00c409482f1090900f60068181004e007c19082d3016209e4386870705d2033201dc00d0302008c01d8592806b00340c080c9006a163201dc00d0302007c2c5856d072e009c05886f8804700340c0801f0b16003c002803b00ca06ec26883f109da008c0ad87f700ee14cc016820d00a9008e0068181003e162c002803b09da0afc007806b0aa606ec1f88595035a0c2403284d1023a009c02b8321063a0e443f284c30b06094c0118079081a100c25a846d07be0a5c13682db05d2163201dc00d003e0c8418e803b032e02f43f2403b801a060400f858b000a14641858027001e015c0d181cf037a06e40698553085e12fc0cb85950b160c2c1c883e306961edc2c8403382ba0c8418e80c503760e9c03b8158805f001403981b901cd009e050800d030205442b6815d003e0c8418e87e500ee05640dd8050803f00340c0801f0aa6003c07e8595004e0c5c0178587006609a40418591007e0d240ca8532806700340c0802f0b0e007c2a980fd0b2a003c002875900de035409880950f6614cc0338590805f009c18b8245001a060400f855301fa16540078057000a029c3c0825d04b6095c0b182eb0b0613442c885850a3216341788311005e13aa018c03d033d00be16380230626101c2d74027801a060400f8553059e0b340138041005e1e440774027801a0604002801f0aa603f42ca80270ada00ac19082cf063a0ea4165800f0eb20ac41ee827b01ce0bac0e580d7040a012c02c4027801a060400f85530372009a00fc00f00ae00340c080050202007c1d280ab0b2a01cc1af806d0a320b043c082b705960b3c27685890b2605bc01381cb00620574050883f053a012411d82e90856081c20c804b012602e2018c01f001e040400280ab00e60b0401381cb001a060428c806d06be0a6c01982e9040e163402580bf0a0d009e167802702b205c40184027859e0b2c151815b02e2084a00fc00d030215b4080800f004e02b406a83f10b2a00ac18b801f05d6054c2c6803505521c7a01ac00d006a041c171873e806b) (q (ReplayFast.packedGroup 5 0x13200ac15100a9003e00a832b03b2003a00ac05103b20054194800e802b1c5c36a87151046005422c40518e26001600282a700a6014411a88050f46079c18c808504f10146028800505d61d22028c053000a0a9c1bf827905060c5c237807b03cd00f638a87c10e2d00160288005007a1bdc01e87c10df100161bc800480ab03441718140802b1d1400a405380a200fc36a405186fa061a027c71506a21c5a026c32908c1009e16f8443090e124c0a0400d801a009a025c21b0ff501261f2832700a608fa021c37b02961d04080823f06d2096c11e404182960722002c1d9000900fe33c8716807b006438a403b851a033c0574039820201c201ac10b092100ce143802480631dec3b3828d05890016002875c805f001437e402d800a021a015c0051015009e0028778804700142564021800a1d3a004c0050011007e14680b0801f0014337400d8556060c0478069015d0016007800d03020c84002801f004200ac01183eb005a017418b80270b220d6403980c5054600c2013c00d0302008418e83210056007c007802d00ba0c5c3ff8589056e15b42a981a50722015c002836b06ce08dc064858d02a2037c299802f09a2019409c8519060a034c013842b00ee05dc20085930586158a017c00d030200ac2b6801f001e0c74016836b06ce08dc19080210046017418b87ff019205442c6858907d60e44002807504aa205c04582a30b1500b6006802f0042007c011832100560fac0168031816e10f2017c00d0302007c01183610b0e00b42c5830700420c8401583eb087a15b41a3800f00ae001428c81a70152034c2168467044a160c16a8695062d00b600681810042008c1ce8593003e0d6c1968590804700340c0802b0ada00841c8801f068e003c1908005063a16541d48023035201dc2a9810d021e075c0c2802d00c601ac26884ed0b0e0d8c23c813b0a660594260812508a500b6015832100420c741d483ad059e007c0078005005900ae0108391003e0d1c0068181000a00c40e2802b0b2600cc1d280ab0b2a1464188802e805700840068181073e00ac2ca40338062008400f800d03020c8418e83af074e00cc3ee83590aa6047c2c840338042007c18e8321075e0e9c1f58031001e00340c08005006a00cc0ac807302e60d6c29981270b2100d6006818100420c7419083af074e00c40ab8039006a02ba01cc1190aa6046c0768532806b007c007800d03020d6c031859102521342018c021003e00340c08005006216541d2839f0b16164c01a80c509da055c01c835b0b220cc404d8532807305bc06280a1057a008400f83eb07220d1c0078057001a06042a9805d062e) (ReplayFast.packedGroup 4 0x40a583e50101004e0ed81dd05da060438f858e8023001c0dc81bb00d9000e00e80030e8a0074001840903de03a40098011003e00a200bc04503f9003636a80170e1e039401f800d0ddd005e0158713005a00d410e801705be00c201ac02d006a00041f2803905b2048a01cc3e5064e08740fc81df03fe1d2c22c828d0e8a010a01ac21d0e3204143f5402d805a00fa018c4690e2d00b6388802d000100ae002800b005e00fa012c28d0ee5006e000871a80330b7c012827f08b609c4105846b0fd2200a005c70f00031c54000800b0036006436a821b021200f4377400b80760064000800b0daa00ac251828d012d00ae16c809080170064000803b04361c6436a804f00560242004c0210015000600c803b006a00040ee8009006e00c43f040198e2200e400c403d812e0184054844280771c5401d801980321bba01dc7130076086c02582df08ba108424381170082030a01dc711007300d400080230daa088408480610076025a01ac01d07f500ae16c82a90fad006e00b801b0d89007e10c8075007100560a5801e801f1c44028800f002a08e4146827308d610dc20f82df091603d4060804700561b0a00ac051002a0cac01e401588c20ff43a18714801f0014007871f00a21c6436a80150dde00d40068716806b00d421f8715088e))) (q (q (ReplayFast.packedGroup 3 0xae00f80290296110c0808049062d00a600f800d00220764058800b054610940ec877103e1007e006801103ba07643ed8425055a02c43b580ae802307740ec8011056a057400f80290df21ca40ee81d903b600ac39c872f02a20b74176857880570a440a8857680530774008815d03b20ad4014802b0de20a3c0a985768057077437a402983ba07640aa8577052a0a4c38e401f8022003400f87c30202110c24b8248803f00340ec800b00fa077418f800703b6043c1f4806d07ee1f8a008c01f001a077418f81d9000e0c6c03e87c300da00440628080803f04040ec80f7086a004c387874503ba0c7c0ec831b0e82) (ReplayFast.packedGroup 2 0x10fc3da8439088a002422f8007002e1b0a001c0050006002c387801d005e1c5c0af80330fbd000e00281dd001a1b0c3878007006e1acc00480028023004406780ad015e052c012401188fe00540a040078042004c0ee8713001a076400381db0052052c00880270035004600f800d002200ac21282d50fb1)) (q (ReplayFast.packedGroup 1 0xc388400583f2003c38782df08621bbc00880190e31000600080050e1d0006000800380460032000c001005e000c00e800d03ba1c4438c871702a6) (ReplayFast.packedGroup 0 0x8713000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13697 : (runProg 6 (evenMask 217) (s13697,get4 s13697 0) p13697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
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
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h52 h66 h67 h73 h76 h77 h82 h83 h85 h89 h98 h110 h111 h116 h117
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u34 := (R u52 (R u50 (R u49 Z2525 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u16 := (R (R (R (R Z6361 u18 18) u34 34) u82 82) u98 98)
  have u80 := (R (R (R (R Z6362 u18 18) u34 34) u82 82) u98 98)
  have u64 := (R (R (R (R Z6363 u18 18) u34 34) u82 82) u98 98)
  have u128 := (R (R (R (R Z6364 u18 18) u34 34) u82 82) u98 98)
  have u13 := (R (R (R (R (R Z7401 u18 18) u34 34) u77 77) u82 82) u98 98)
  have u19 := (R (R (R (R (R Z7491 u18 18) u34 34) u82 82) u83 83) u98 98)
  have u25 := (R (R (R (R (R Z7512 u18 18) u34 34) u82 82) u89 89) u98 98)
  have u118 := (R (R (R (R (R Z7526 u18 18) u34 34) u54 54) u82 82) u98 98)
  have u122 := (R (R (R (R (R Z7528 u18 18) u34 34) u58 58) u82 82) u98 98)
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u9 := (R u25 (R u13 (R u1 Z423 1) 13) 25)
  have u29 := (R u25 (R u21 (R u13 Z1483 13) 21) 25)
  have good : Claims4 f s13697 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1899,Z3333,(R Z4992 u76 76)⟩,⟨Z385,(R Z2159 u58 58),Z3724,Z5772⟩,⟨Z1148,(R u48 Z2402 48),Z4130,Z7363⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R u122 Z2984 122),Z4510,(R (R (R Z1517 u77 77) u85 85) u89 89)⟩⟩,⟨⟨Z158,Z1996,Z3446,Z5080⟩,⟨Z512,Z2224,Z3860,(R (R Z6750 u18 18) u82 82)⟩,⟨(R u32 Z1212 32),(R u113 Z2519 113),Z4222,(R (R Z7545 u18 18) u82 82)⟩,⟨(R u96 Z1561 96),Z3033,Z4582,(R u96 Z1561 96)⟩⟩,⟨⟨Z262,(R Z2028 u111 111),Z3557,Z5248⟩,⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),(R u48 Z2253 48),Z3886,Z6930⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u29 29) u57 57),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4298,(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u29 29) u57 57)⟩,⟨(R u96 Z1607 96),Z3141,Z4698,(R u96 Z1607 96)⟩⟩,⟨⟨(R Z326 u5 5),(R u112 Z2070 112),Z3670,Z5397⟩,⟨(R (R u19 (R Z959 u17 17) 19) u51 51),(R u13 Z2314 13),(R Z4058 u76 76),Z7157⟩,⟨Z1413,Z2833,Z4422,Z1413⟩,⟨Z1770,(R Z3235 u64 64),Z4797,Z1770⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R Z1923 u117 117),Z3352,(R Z5014 u76 76)⟩,⟨(R Z403 u80 80),(R u122 Z2178 122),Z3760,Z5839⟩,⟨(R u21 Z1164 21),(R u48 Z2407 48),Z4150,Z7382⟩,⟨(R u32 Z1532 32),(R u122 (R Z2993 u114 114) 122),(R Z4526 u29 29),(R u32 Z1532 32)⟩⟩,⟨⟨Z164,Z2006,Z3462,Z5149⟩,⟨Z531,Z2231,Z3874,Z6770⟩,⟨(R u32 Z1221 32),(R u113 Z2613 113),Z4242,(R (R Z7752 u34 34) u98 98)⟩,⟨(R u32 Z1579 32),Z3047,Z4614,(R u32 Z1579 32)⟩⟩,⟨⟨Z287,(R u48 Z2035 48),Z3613,Z5270⟩,⟨(R (R (R Z720 u77 77) u80 80) u110 110),(R u48 Z2261 48),Z3986,Z7059⟩,⟨(R (R Z1354 u82 82) u89 89),Z2795,Z4322,(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R Z3156 u117 117),Z4718,(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩⟩,⟨⟨Z341,(R u112 Z2076 112),Z3699,Z5413⟩,⟨(R u52 (R u19 Z999 19) 52),(R (R (R Z2344 u77 77) u110 110) u111 111),(R Z4074 u76 76),(R (R (R (R Z7205 u18 18) u34 34) u82 82) u98 98)⟩,⟨(R u32 Z1425 32),(R Z2839 u117 117),Z4450,(R u32 Z1425 32)⟩,⟨(R Z1814 u67 67),Z3252,Z4861,(R Z1814 u67 67)⟩⟩⟩,⟨⟨⟨(R u19 (R u1 Z91 1) 19),Z1954,Z3394,(R Z5029 u76 76)⟩,⟨Z471,Z2204,Z3820,Z5858⟩,⟨(R (R Z1195 u83 83) u85 85),(R u48 Z2411 48),Z4178,(R (R (R (R Z7523 u18 18) u34 34) u82 82) u98 98)⟩,⟨(R u96 Z1546 96),Z2999,(R Z4538 u29 29),(R u96 Z1546 96)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z2013,Z3500,Z5155⟩,⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R Z2238 u111 111),Z3878,Z6778⟩,⟨(R u96 Z1236 96),(R u52 Z2646 52),Z4266,Z7775⟩,⟨(R u96 Z1599 96),(R (R Z3075 u58 58) u64 64),Z4650,(R u96 Z1599 96)⟩⟩,⟨⟨(R Z294 u66 66),(R u48 Z2045 48),Z3618,Z5301⟩,⟨(R u13 Z735 13),(R u112 Z2279 112),(R Z4006 u29 29),Z7066⟩,⟨(R u25 (R u19 Z1374 19) 25),(R (R Z2813 u51 51) u53 53),Z4374,(R u25 (R u19 Z1374 19) 25)⟩,⟨(R u96 Z1648 96),(R (R Z3181 u58 58) u64 64),(R Z4743 u76 76),(R u96 Z1648 96)⟩⟩,⟨⟨(R Z349 u67 67),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3707,Z5544⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R u48 Z2350 48),(R Z4086 u76 76),(R (R Z7311 u18 18) u82 82)⟩,⟨(R u96 Z1440 96),(R u118 Z2870 118),Z4482,(R u96 Z1440 96)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z3261 u111 111) u128 128),Z4899,(R (R Z1865 u98 98) u116 116)⟩⟩⟩,⟨⟨⟨(R u19 (R u1 Z102 1) 19),Z1977,Z3434,(R Z5043 u76 76)⟩,⟨Z504,Z2214,Z3831,Z6732⟩,⟨Z1201,(R u113 Z2512 113),(R Z4210 u29 29),(R (R (R (R Z7530 u18 18) u34 34) u82 82) u98 98)⟩,⟨(R u96 Z1557 96),Z3018,Z4566,(R u96 Z1557 96)⟩⟩,⟨⟨(R u65 Z227 65),Z2022,Z3522,Z5181⟩,⟨(R Z588 u16 16),(R u48 Z2243 48),Z3882,(R (R Z6802 u18 18) u82 82)⟩,⟨(R u96 Z1244 96),(R u118 Z2775 118),Z4282,Z7796⟩,⟨(R u96 Z1603 96),(R (R Z3103 u116 116) u128 128),Z4682,(R u96 Z1603 96)⟩⟩,⟨⟨Z308,(R u112 Z2061 112),Z3663,Z5378⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z2295,Z4034,(R (R Z7133 u34 34) u98 98)⟩,⟨(R (R Z1407 u83 83) u89 89),Z2821,Z4390,(R (R Z1407 u83 83) u89 89)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u122 Z3191 122),Z4774,(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z2133 u73 73),Z3716,Z5666⟩,⟨Z1095,(R u48 Z2361 48),(R Z4102 u76 76),(R (R Z7318 u18 18) u82 82)⟩,⟨(R u96 Z1452 96),(R u122 (R u113 Z2927 113) 122),Z4496,(R u96 Z1452 96)⟩,⟨Z1871,Z3323,(R Z4927 u76 76),Z1871⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z1912,Z3335,(R Z4994 u76 76)⟩,⟨Z386,(R u122 Z2165 122),Z3756,Z5775⟩,⟨(R u21 (R u19 Z1159 19) 21),(R u48 Z2404 48),Z4138,Z7370⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R u122 Z2985 122),(R Z4514 u29 29),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩⟩,⟨⟨Z159,Z2001,Z3447,Z5081⟩,⟨Z518,Z2225,Z3861,(R (R Z6754 u34 34) u98 98)⟩,⟨(R u32 Z1215 32),(R u113 Z2520 113),Z4230,(R (R Z7551 u18 18) u82 82)⟩,⟨Z1572,Z3035,Z4590,Z1572⟩⟩,⟨⟨Z263,(R Z2029 u111 111),Z3559,Z5250⟩,⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),(R u48 Z2254 48),(R Z3974 u76 76),(R (R (R (R Z6949 u18 18) u34 34) u82 82) u98 98)⟩,⟨Z1307,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4302,Z1307⟩,⟨(R u96 Z1608 96),Z3147,Z4702,(R u96 Z1608 96)⟩⟩,⟨⟨Z334,(R u112 Z2071 112),Z3672,Z5401⟩,⟨(R (R u19 (R Z960 u17 17) 19) u51 51),(R u13 Z2315 13),(R Z4062 u76 76),Z7169⟩,⟨(R u32 Z1418 32),(R Z2834 u117 117),(R Z4426 u29 29),(R u32 Z1418 32)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z3236 u64 64),Z4816,(R (R Z1788 u33 33) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1924,Z3388,(R Z5015 u76 76)⟩,⟨(R Z404 u80 80),(R (R Z2184 u98 98) u110 110),Z3761,Z5841⟩,⟨(R u19 Z1167 19),(R u48 Z2408 48),Z4154,Z7393⟩,⟨(R u32 Z1533 32),(R u122 (R Z2994 u114 114) 122),(R Z4530 u29 29),(R u32 Z1533 32)⟩⟩,⟨⟨Z186,Z2007,Z3463,Z5150⟩,⟨Z557,Z2235,Z3875,Z6771⟩,⟨(R u96 Z1229 96),(R u113 Z2615 113),Z4250,(R (R Z7768 u34 34) u98 98)⟩,⟨(R u32 Z1580 32),Z3049,Z4634,(R u32 Z1580 32)⟩⟩,⟨⟨Z288,(R u48 Z2038 48),Z3614,Z5271⟩,⟨(R (R (R Z721 u77 77) u80 80) u110 110),(R u112 Z2269 112),Z3990,Z7060⟩,⟨Z1360,Z2796,(R Z4326 u29 29),Z1360⟩,⟨(R u96 Z1643 96),(R Z3157 u117 117),Z4726,(R u96 Z1643 96)⟩⟩,⟨⟨Z346,Z2079,Z3701,Z5488⟩,⟨(R (R Z1036 u82 82) u83 83),(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R Z4078 u29 29) u76 76),(R (R Z7211 u18 18) u82 82)⟩,⟨(R u32 Z1426 32),Z2840,Z4458,(R u32 Z1426 32)⟩,⟨(R Z1815 u67 67),Z3255,Z4862,(R Z1815 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u118 Z1960 118),Z3395,(R Z5032 u76 76)⟩,⟨Z472,Z2205,Z3823,Z5862⟩,⟨(R (R Z1196 u83 83) u85 85),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4190,(R (R (R (R Z7524 u18 18) u34 34) u82 82) u98 98)⟩,⟨(R u96 Z1547 96),Z3005,(R Z4542 u29 29),(R u96 Z1547 96)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z2015,Z3505,Z5168⟩,⟨(R (R Z563 u67 67) u76 76),(R Z2240 u111 111),Z3879,(R (R (R (R Z6796 u18 18) u34 34) u82 82) u98 98)⟩,⟨(R u96 Z1238 96),(R u52 Z2647 52),(R Z4270 u29 29),Z7778⟩,⟨(R u96 Z1600 96),(R u122 Z3081 122),Z4662,(R u96 Z1600 96)⟩⟩,⟨⟨(R Z295 u66 66),(R u48 Z2048 48),Z3619,Z5333⟩,⟨(R Z749 u16 16),(R u112 Z2280 112),Z4010,Z7067⟩,⟨(R u25 (R u19 Z1375 19) 25),Z2818,(R Z4378 u29 29),(R u25 (R u19 Z1375 19) 25)⟩,⟨(R u96 Z1649 96),(R (R Z3182 u54 54) u64 64),(R Z4745 u76 76),(R u96 Z1649 96)⟩⟩,⟨⟨(R Z352 u67 67),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3708,Z5547⟩,⟨(R (R Z1041 u82 82) u116 116),(R u48 Z2351 48),(R Z4090 u76 76),(R (R Z7312 u18 18) u82 82)⟩,⟨(R u96 Z1444 96),(R (R Z2891 u116 116) u128 128),Z4486,(R u96 Z1444 96)⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z3262 u111 111) u128 128),(R Z4904 u76 76),(R (R Z1867 u98 98) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1989,Z3437,(R Z5052 u76 76)⟩,⟨(R (R (R Z506 u66 66) u73 73) u76 76),Z2218,Z3854,(R (R Z6734 u18 18) u82 82)⟩,⟨(R u32 Z1206 32),(R u113 Z2513 113),(R Z4212 u29 29),(R (R Z7531 u18 18) u82 82)⟩,⟨(R u96 Z1558 96),Z3030,Z4570,(R u96 Z1558 96)⟩⟩,⟨⟨(R u65 Z233 65),(R Z2024 u111 111),Z3524,Z5188⟩,⟨(R Z590 u16 16),(R u48 Z2247 48),Z3883,(R (R Z6804 u18 18) u82 82)⟩,⟨(R u96 Z1245 96),(R u118 Z2776 118),Z4286,Z7813⟩,⟨(R u96 Z1604 96),Z3105,Z4686,(R u96 Z1604 96)⟩⟩,⟨⟨Z309,(R u112 Z2064 112),Z3665,Z5380⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z2301,Z4038,Z7145⟩,⟨(R (R Z1408 u83 83) u89 89),Z2822,Z4406,(R (R Z1408 u83 83) u89 89)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3211,Z4789,(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z2134 u73 73),Z3718,Z5761⟩,⟨(R u118 Z1137 118),(R u48 Z2362 48),(R Z4106 u76 76),(R (R Z7319 u18 18) u82 82)⟩,⟨(R u96 Z1457 96),(R u113 Z2930 113),Z4498,(R u96 Z1457 96)⟩,⟨Z1873,Z3325,(R Z4929 u76 76),Z1873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z1920 u117 117),Z3337,(R Z5000 u76 76)⟩,⟨Z389,Z2166,Z3758,Z5819⟩,⟨(R u21 (R u19 Z1160 19) 21),(R u48 Z2405 48),Z4142,Z7376⟩,⟨Z1519,(R u122 Z2988 122),(R Z4518 u29 29),Z1519⟩⟩,⟨⟨Z160,Z2002,Z3455,Z5082⟩,⟨Z519,Z2229,Z3863,(R (R Z6765 u18 18) u82 82)⟩,⟨(R u32 Z1218 32),(R (R (R u113 Z2521 113) u114 114) u117 117),Z4234,(R (R Z7562 u18 18) u82 82)⟩,⟨(R u32 Z1577 32),Z3044,Z4602,(R u32 Z1577 32)⟩⟩,⟨⟨Z266,Z2030,Z3560,Z5256⟩,⟨(R Z697 u16 16),(R u48 Z2255 48),Z3978,(R (R Z7054 u18 18) u82 82)⟩,⟨(R u25 Z1313 25),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4306,(R u25 Z1313 25)⟩,⟨(R u32 Z1629 32),(R Z3152 u117 117),Z4710,(R u32 Z1629 32)⟩⟩,⟨⟨Z335,(R u112 Z2073 112),Z3675,Z5404⟩,⟨(R (R u19 (R Z962 u17 17) 19) u51 51),Z2338,(R Z4066 u76 76),Z7184⟩,⟨(R u32 Z1419 32),(R Z2835 u117 117),Z4430,(R u32 Z1419 32)⟩,⟨(R (R Z1791 u33 33) u51 51),Z3248,Z4819,(R (R Z1791 u33 33) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1950 u34 34) u54 54),Z3392,(R Z5017 u76 76)⟩,⟨(R Z405 u80 80),Z2189,Z3763,Z5842⟩,⟨Z1184,(R u48 Z2409 48),Z4162,Z7397⟩,⟨(R u32 Z1534 32),(R u122 (R Z2996 u114 114) 122),(R Z4534 u29 29),(R u32 Z1534 32)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z2009,Z3464,Z5151⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R Z2236 u111 111),Z3876,Z6775⟩,⟨(R u96 Z1232 96),(R u52 (R u50 Z2639 50) 52),Z4258,Z7769⟩,⟨(R u32 Z1581 32),Z3051,Z4638,(R u32 Z1581 32)⟩⟩,⟨⟨Z289,(R u48 Z2039 48),Z3616,Z5273⟩,⟨(R (R Z723 u80 80) u110 110),(R u112 Z2273 112),Z3994,Z7061⟩,⟨(R u25 (R u19 Z1362 19) 25),Z2797,Z4334,(R u25 (R u19 Z1362 19) 25)⟩,⟨(R u96 Z1644 96),(R (R (R Z3179 u54 54) u58 58) u64 64),(R Z4733 u76 76),(R u96 Z1644 96)⟩⟩,⟨⟨(R Z347 u67 67),Z2083,Z3704,Z5525⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R Z2346 u77 77) u110 110),(R (R Z4080 u29 29) u76 76),(R (R Z7253 u34 34) u98 98)⟩,⟨(R u32 Z1430 32),(R (R Z2864 u54 54) u64 64),(R Z4470 u29 29),(R u32 Z1430 32)⟩,⟨(R Z1817 u67 67),(R (R Z3258 u111 111) u128 128),Z4864,(R Z1817 u67 67)⟩⟩⟩,⟨⟨⟨(R u19 (R u1 Z100 1) 19),(R u118 Z1966 118),Z3399,(R Z5036 u76 76)⟩,⟨Z475,Z2209,Z3829,(R (R Z6721 u34 34) u98 98)⟩,⟨(R (R Z1197 u83 83) u85 85),(R u112 Z2481 112),Z4198,(R (R (R (R Z7527 u18 18) u34 34) u82 82) u98 98)⟩,⟨(R u96 Z1548 96),Z3006,(R Z4550 u29 29),(R u96 Z1548 96)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z2016,Z3519,Z5174⟩,⟨(R (R Z564 u67 67) u73 73),(R Z2241 u111 111),Z3880,(R (R Z6797 u18 18) u82 82)⟩,⟨(R u96 Z1241 96),(R u52 Z2648 52),Z4274,Z7781⟩,⟨(R u96 Z1601 96),(R u122 Z3082 122),Z4674,(R u96 Z1601 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u48 Z2050 48),Z3620,Z5374⟩,⟨Z767,(R u112 Z2285 112),Z4014,(R (R (R (R Z7085 u18 18) u34 34) u82 82) u98 98)⟩,⟨(R u19 Z1380 19),Z2819,Z4382,(R u19 Z1380 19)⟩,⟨(R u96 Z1652 96),(R (R (R Z3184 u54 54) u58 58) u64 64),(R Z4749 u76 76),(R u96 Z1652 96)⟩⟩,⟨⟨Z353,Z2110,Z3710,Z5566⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R u48 Z2359 48),(R Z4094 u76 76),(R (R Z7313 u18 18) u82 82)⟩,⟨(R u96 Z1446 96),(R u122 (R u113 Z2921 113) 122),Z4490,(R u96 Z1446 96)⟩,⟨(R (R Z1868 u98 98) u116 116),Z3319,(R Z4909 u76 76),(R (R Z1868 u98 98) u116 116)⟩⟩⟩,⟨⟨⟨(R u19 (R u1 Z104 1) 19),Z1990,Z3439,Z5061⟩,⟨(R (R (R Z507 u66 66) u73 73) u76 76),Z2219,Z3858,Z6739⟩,⟨(R u32 Z1209 32),(R u113 Z2514 113),Z4214,(R (R Z7532 u18 18) u82 82)⟩,⟨(R u96 Z1559 96),Z3031,Z4574,(R u96 Z1559 96)⟩⟩,⟨⟨Z247,(R Z2025 u111 111),Z3525,Z5225⟩,⟨(R Z591 u16 16),(R u48 Z2248 48),Z3884,(R (R Z6907 u34 34) u98 98)⟩,⟨(R u96 Z1247 96),(R u118 Z2780 118),Z4290,Z7828⟩,⟨(R u96 Z1605 96),Z3134,Z4690,(R u96 Z1605 96)⟩⟩,⟨⟨Z310,(R u112 Z2065 112),Z3666,Z5393⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z2312,(R Z4050 u76 76),Z7148⟩,⟨(R (R Z1410 u83 83) u89 89),Z2823,Z4410,(R (R Z1410 u83 83) u89 89)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3222,Z4791,(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨Z380,(R Z2135 u73 73),Z3719,Z5764⟩,⟨(R u118 Z1141 118),(R u48 Z2363 48),(R Z4110 u76 76),(R (R Z7353 u34 34) u98 98)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R u113 Z2933 113),Z4502,(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z3326,(R Z4935 u76 76),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z1922 u117 117),Z3339,(R Z5013 u76 76)⟩,⟨Z392,(R u122 Z2172 122),Z3759,Z5833⟩,⟨(R u21 (R u19 Z1161 19) 21),(R u48 Z2406 48),(R Z4146 u29 29),Z7381⟩,⟨(R u32 Z1530 32),(R u122 Z2991 122),(R Z4522 u29 29),(R u32 Z1530 32)⟩⟩,⟨⟨Z161,Z2004,Z3460,Z5086⟩,⟨Z522,Z2230,Z3868,(R (R Z6769 u34 34) u98 98)⟩,⟨(R u32 Z1219 32),(R u113 Z2612 113),Z4238,(R (R Z7739 u34 34) u98 98)⟩,⟨(R u32 Z1578 32),Z3046,Z4606,(R u32 Z1578 32)⟩⟩,⟨⟨Z267,(R u48 Z2032 48),Z3561,Z5269⟩,⟨(R (R (R Z719 u77 77) u80 80) u110 110),(R u48 Z2260 48),Z3982,(R (R Z7058 u34 34) u98 98)⟩,⟨(R u122 Z1352 122),Z2787,Z4310,(R u122 Z1352 122)⟩,⟨(R u32 Z1636 32),(R Z3153 u117 117),Z4714,(R u32 Z1636 32)⟩⟩,⟨⟨Z336,(R u112 Z2074 112),Z3684,Z5406⟩,⟨Z989,(R (R (R Z2343 u77 77) u110 110) u111 111),(R Z4070 u76 76),Z7186⟩,⟨(R u32 Z1424 32),(R Z2836 u117 117),Z4442,(R u32 Z1424 32)⟩,⟨(R Z1813 u67 67),Z3250,Z4860,(R Z1813 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u118 Z1953 118),Z3393,(R Z5019 u76 76)⟩,⟨Z459,Z2203,Z3764,Z5848⟩,⟨Z1194,(R u48 Z2410 48),Z4166,(R (R (R (R Z7522 u18 18) u34 34) u82 82) u98 98)⟩,⟨(R u32 Z1535 32),(R u122 (R Z2997 u114 114) 122),(R Z4536 u29 29),(R u32 Z1535 32)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z2010,Z3465,Z5153⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R Z2237 u111 111),Z3877,Z6777⟩,⟨(R u96 Z1235 96),(R u52 Z2645 52),Z4262,Z7774⟩,⟨(R u32 Z1582 32),Z3052,Z4646,(R u32 Z1582 32)⟩⟩,⟨⟨Z293,(R u48 Z2041 48),Z3617,Z5292⟩,⟨Z724,(R u112 Z2274 112),Z4002,Z7064⟩,⟨(R u25 (R u19 Z1371 19) 25),Z2807,Z4346,(R u25 (R u19 Z1371 19) 25)⟩,⟨(R u96 Z1645 96),(R (R (R Z3180 u54 54) u58 58) u64 64),(R Z4741 u76 76),(R u96 Z1645 96)⟩⟩,⟨⟨(R Z348 u67 67),Z2084,Z3706,Z5543⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R u48 Z2349 48),(R Z4082 u76 76),(R (R (R (R Z7310 u18 18) u34 34) u82 82) u98 98)⟩,⟨(R u32 Z1432 32),(R u118 Z2869 118),Z4474,(R u32 Z1432 32)⟩,⟨(R u52 Z1828 52),(R (R Z3260 u111 111) u128 128),Z4885,(R u52 Z1828 52)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1972 u98 98) u110 110),Z3432,(R Z5040 u76 76)⟩,⟨Z478,Z2212,Z3830,Z6729⟩,⟨(R (R Z1200 u83 83) u85 85),(R (R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112) u128 128),Z4206,(R (R (R (R Z7529 u18 18) u34 34) u82 82) u98 98)⟩,⟨(R u96 Z1556 96),Z3009,Z4558,(R u96 Z1556 96)⟩⟩,⟨⟨(R u65 Z221 65),Z2019,Z3521,Z5179⟩,⟨Z567,Z2242,Z3881,(R (R Z6798 u18 18) u82 82)⟩,⟨(R u96 Z1242 96),(R u118 Z2774 118),Z4278,Z7792⟩,⟨(R u96 Z1602 96),(R u122 Z3094 122),Z4678,(R u96 Z1602 96)⟩⟩,⟨⟨Z300,(R u112 Z2058 112),Z3644,Z5376⟩,⟨(R (R Z771 u77 77) u80 80),(R Z2292 u76 76),Z4018,(R (R Z7091 u18 18) u82 82)⟩,⟨Z1396,Z2820,Z4386,Z1396⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u122 (R u118 Z3189 118) 122),Z4758,(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R Z377 u16 16),(R Z2131 u73 73),Z3713,Z5582⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R u48 Z2360 48),(R Z4098 u76 76),(R (R Z7316 u18 18) u82 82)⟩,⟨(R u96 Z1450 96),(R u122 (R u113 Z2924 113) 122),Z4492,(R u96 Z1450 96)⟩,⟨(R (R Z1870 u98 98) u116 116),Z3320,(R Z4914 u76 76),(R (R Z1870 u98 98) u116 116)⟩⟩⟩,⟨⟨⟨Z141,Z1993,Z3445,Z5078⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z2223,Z3859,Z6746⟩,⟨(R u32 Z1210 32),(R u113 Z2518 113),Z4218,(R (R Z7539 u18 18) u82 82)⟩,⟨(R u96 Z1560 96),Z3032,Z4578,(R u96 Z1560 96)⟩⟩,⟨⟨Z261,(R Z2027 u111 111),Z3555,Z5228⟩,⟨(R u13 Z622 13),(R u48 Z2249 48),Z3885,Z6915⟩,⟨(R (R (R u25 (R Z1276 u17 17) 25) u29 29) u57 57),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4294,Z7851⟩,⟨(R u96 Z1606 96),Z3135,Z4694,(R u96 Z1606 96)⟩⟩,⟨⟨Z320,(R u112 Z2067 112),Z3668,Z5395⟩,⟨(R u19 Z941 19),(R u13 Z2313 13),(R Z4054 u76 76),Z7151⟩,⟨(R (R Z1412 u83 83) u89 89),Z2830,Z4418,(R (R Z1412 u83 83) u89 89)⟩,⟨Z1765,(R Z3234 u64 64),Z4793,Z1765⟩⟩,⟨⟨Z383,Z2136,Z3721,Z5768⟩,⟨(R (R Z1142 u82 82) u85 85),(R u48 Z2364 48),(R Z4114 u76 76),(R (R Z7360 u34 34) u98 98)⟩,⟨(R (R Z1514 u85 85) u89 89),(R u113 Z2936 113),Z4506,(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z3328,(R Z4972 u76 76),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13697 ok13697)
