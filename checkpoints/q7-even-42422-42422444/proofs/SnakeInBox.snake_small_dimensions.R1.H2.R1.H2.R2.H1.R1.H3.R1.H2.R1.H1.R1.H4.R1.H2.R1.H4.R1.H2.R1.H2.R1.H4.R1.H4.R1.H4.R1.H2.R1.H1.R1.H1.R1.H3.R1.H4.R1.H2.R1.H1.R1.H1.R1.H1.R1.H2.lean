import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30551 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 3288719401) (lf 7822257242551085383708) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 639588116256112652) (lf 14027448525) (lf 14027448525)) (lf 69827109511223)) (node (node (lf 44531361898509) (lf 819744752982736926) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825639449) (lf 8043618180232095678508) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 9002758786880050085908) (lf 8120901719) (lf 8120901719)) (lf 139105067245757)) (node (node (lf 1270064576834289691) (lf 1135006073083625524) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325111) (lf 9372026969911710318676) (lf 12819325111) (lf 12819325111)) (node (lf 2105553) (lf 9002893904764476096550) (lf 2105553) (lf 2105553)) (lf 3375389)) (node (node (lf 125905692598437) (lf 5756068777307456864272) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614661) (lf 11140382753) (lf 114912455614661) (lf 114912455614661)) (lf 69826438094895) (lf 3227987))) (node (node (node (lf 1155211) (lf 900809545336029200) (lf 1155211) (lf 1155211)) (node (lf 11879653521) (lf 8855419025868775440412) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 115458116829196) (lf 120410953392339) (lf 120410953392339)) (lf 1144050661371592886)) (node (node (lf 46731190542357) (lf 837761900606865448) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232307) (lf 9371783754641110941742) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564270233) (lf 9002902902068126203924) (lf 14564270233) (lf 14564270233)) (lf 140204578824383)) (node (node (lf 15944730714125) (lf 981886984287633466) (lf 15944730714125) (lf 15944730714125)) (node (lf 466993) (lf 9395511308) (lf 466993) (lf 466993)) (node (lf 15369543845) (lf 108864805060676) (lf 15369543845) (lf 15369543845)) (lf 3326245)) (node (node (lf 57727112241189) (lf 8043483061248158040088) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 17248600134) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1144046262788145326) (lf 3473761))) (node (node (node (lf 112711552835723) (lf 837759151089598488) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593222676) (lf 8043600158137004769310) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117112149942421) (lf 91268994875406) (lf 117112149942421) (lf 117112149942421)) (lf 9445854497302812360888)) (node (node (lf 116560313417877) (lf 918828892922937388) (lf 116560313417877) (lf 116560313417877)) (node (lf 4094124085) (lf 8043681238323460374586) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 11006263332) (lf 6241869909) (lf 6241869909)) (lf 3252619)) (node (node (lf 846764701413179532) (lf 981896879892283468) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 2105521) (lf 738678859507204116) (lf 2105521) (lf 2105521)) (node (lf 136904835670185) (lf 137453047332946) (lf 136904835670185) (lf 136904835670185)) (lf 3506487)) (node (node (lf 8560118009301034123428) (lf 9372080980121890029592) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432077) (lf 17249026170) (lf 14027432077) (lf 14027432077)) (lf 16443662547) (lf 3244399))) (node (node (node (lf 87420906365067) (lf 819744752848519196) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424633258023) (lf 8855419026968287068190) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856315822162) (lf 8560235084195285319694) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 139105067032763)) (node (node (lf 1253525) (lf 963865988708352046) (lf 1253525) (lf 1253525)) (node (lf 16980091061) (lf 9298239979323086733370) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 8560235096289913225252) (lf 6376054815) (lf 6376054815)) (lf 3490065)) (node (node (lf 270365) (lf 1144030864524427348) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 1157559254585868308) (lf 1630279) (lf 1630279)) (node (lf 7181279277) (lf 1107994367903711282) (lf 7181279277) (lf 7181279277)) (lf 3293509)) (node (node (lf 91277957943850287122137102) (lf 9371657643955939688476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040714439) (lf 1157552661676752978) (lf 16040714439) (lf 16040714439)) (lf 139104933028053) (lf 3375481)))) (node (node (node (node (lf 581671) (lf 3441023) (lf 581671) (lf 581671)) (node (lf 3288702993) (lf 9150422815860589019164) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 81373255860236) (lf 14027432137) (lf 14027432137)) (lf 1684415537923153974)) (node (node (lf 10035389090458612408332) (lf 927831144039825438) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8120639513) (lf 9371864818334892130348) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 115458653700116) (lf 5973385241) (lf 5973385241)) (lf 140754468946108)) (node (node (lf 102814874558603) (lf 918834390481076278) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292335) (lf 9298239996915272777818) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 9002956955159259398182) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 1026919682362613922) (lf 5829873768000938803216) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 128107132035271) (lf 1157540564095877158) (lf 128107132035271) (lf 128107132035271)) (lf 13503584176538449985582) (lf 3391829))) (node (node (node (lf 1155085) (lf 963859940119330832) (lf 1155085) (lf 1155085)) (node (lf 1378133375436881971) (lf 9372026939125384740892) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133055538446547) (lf 135249326424076) (lf 133055538446547) (lf 133055538446547)) (lf 66528440393817)) (node (node (lf 1243039678521868309) (lf 954855490918711336) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 11585104751533025091634) (lf 9372080992216517935150) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 67626206978131) (lf 91269800181786) (lf 67626206978131) (lf 67626206978131)) (lf 1153061709118554302)) (node (node (lf 85835946946058649289785356) (lf 1144016570873266234) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564857) (lf 1157552656979132428) (lf 1564857) (lf 1564857)) (node (lf 62129453998121) (lf 134153572876356) (lf 62129453998121) (lf 62129453998121)) (lf 3506473)) (node (node (lf 10920940896786848227364) (lf 6641539518842936737816) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14698520715) (lf 15570108449) (lf 14698520715) (lf 14698520715)) (lf 111225898279995991730552880) (lf 3162467))) (node (node (node (lf 112711552966797) (lf 954852741401444376) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996881045) (lf 7822257243650597011486) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 108861181181966) (lf 134704738771093) (lf 134704738771093)) (lf 2056315)) (node (node (lf 14429905055) (lf 981879287706239020) (lf 14429905055) (lf 14429905055)) (node (lf 4094074925) (lf 9298077849736501100602) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 127554355527716) (lf 6241820749) (lf 6241820749)) (lf 3449251)) (node (node (lf 52231030431771) (lf 1144026466477916236) (lf 52231030431771) (lf 52231030431771)) (node (lf 46734412161093) (lf 17248190484) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020815994978472) (lf 137454523727976) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3522875)) (node (node (lf 97318390243469) (lf 6641539521041959993372) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1157540566109143108) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 3441009))) (node (node (node (lf 113810124972175) (lf 927831143905607708) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639143) (lf 9372026940224896368670) (lf 12416639143) (lf 12416639143)) (node (lf 14564384979) (lf 9003056021156922195982) (lf 14564384979) (lf 14564384979)) (lf 9372081034555501134010)) (node (node (lf 1777817) (lf 1135002774548742190) (lf 1777817) (lf 1777817)) (node (lf 9298010295745849426076) (lf 9371864833728054919240) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 778333) (lf 11140481062) (lf 778333) (lf 778333)) (lf 3277077)) (node (node (lf 1319069) (lf 1135024764781297750) (lf 1319069) (lf 1319069)) (node (lf 5839118407) (lf 10805788698) (lf 5839118407) (lf 5839118407)) (node (lf 8389238829) (lf 1108013059601662002) (lf 8389238829) (lf 8389238829)) (lf 3293511)) (node (node (lf 105015105872015) (lf 6862963500321660567580) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416623758) (lf 1157555961688080488) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 139104664461525) (lf 3473785)))) (node (node (node (node (lf 13490266265) (lf 734170311808974864) (lf 13490266265) (lf 13490266265)) (node (lf 7583703057) (lf 7822338307344378200092) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 6051225687487578062860) (lf 14027399313) (lf 14027399313)) (lf 140204444672215)) (node (node (lf 14026940559) (lf 1080953531370700830) (lf 14026940559) (lf 14026940559)) (node (lf 16711622839) (lf 9371927868729675431980) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 137448886583316) (lf 14564384981) (lf 14564384981)) (lf 69827243663455)) (node (node (lf 120407194820747) (lf 1080963977066709046) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325167) (lf 9372081028500401651824) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 13153894450) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 3691323431) (lf 7895918111459421437968) (lf 3691323431) (lf 3691323431)) (node (lf 15638012103) (lf 1318962) (lf 15638012103) (lf 15638012103)) (lf 140203907735727) (lf 3473751))) (node (node (node (lf 42334217805837) (lf 1144003925214478352) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 6862963501421172195358) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 9076870017950147264524) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955258445950812216)) (node (node (lf 99516339658901) (lf 1116985077504344104) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001528610971) (lf 9372026952319524274228) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694811) (lf 115459056353306) (lf 67626072694811) (lf 67626072694811)) (lf 1056893)) (node (node (lf 86322065875085) (lf 963880282359513160) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548473) (lf 9529729038) (lf 1548473) (lf 1548473)) (node (lf 1621357445551554600) (lf 127556637229126) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3162419)) (node (node (lf 11879653543) (lf 9297870665461944008728) (lf 11879653543) (lf 11879653543)) (node (lf 128656686547082) (lf 15973228654) (lf 128656686547082) (lf 128656686547082)) (lf 132506789224625) (lf 3309923))) (node (node (node (lf 918828892453707914) (lf 1116982327987077144) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 846777897163456660) (lf 9150422816960100646942) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1098997070630109332) (lf 134149948997646) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 68727731871803)) (node (node (lf 117659959279768) (lf 1144008874291871788) (lf 117659959279768) (lf 117659959279768)) (node (lf 8389107757) (lf 9371873833230728282170) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 137449960325156) (lf 6241755165) (lf 6241755165)) (lf 3178765)) (node (node (lf 86441664369572614550798350) (lf 1080977171206242382) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178126521466949) (lf 1157532866306408468) (lf 178126521466949) (lf 178126521466949)) (node (lf 1007723) (lf 135256305746036) (lf 1007723) (lf 1007723)) (lf 3440961)) (node (node (lf 96768634421388) (lf 7526983236581629083676) (lf 96768634421388) (lf 96768634421388)) (node (lf 12322920488879407095822) (lf 1157560357318737988) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 68727329169461) (lf 3539313))) (node (node (node (lf 113811198828687) (lf 1080953531236483100) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577388711) (lf 9371864816135868874792) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164807) (lf 7231862348601457147924) (lf 135804116164807) (lf 135804116164807)) (lf 9372076526007534436538)) (node (node (lf 1269787) (lf 900818892459933748) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 9372026965513663807564) (lf 4228341791) (lf 4228341791)) (node (lf 761937) (lf 127554489745446) (lf 761937) (lf 761937)) (lf 3408153)) (node (node (lf 1368227) (lf 1135026963804553306) (lf 1368227) (lf 1368227)) (node (lf 13826064583) (lf 1157560354500165658) (lf 13826064583) (lf 13826064583)) (node (lf 1639378441197944876) (lf 9224480030123436720196) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3457353)) (node (node (lf 855780697969049742) (lf 6715398554930970476572) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 1126027460996972648) (lf 7583965263) (lf 7583965263)) (lf 9298276040563618513108) (lf 3219847)))) (node (node (node (node (lf 13423149208) (lf 774708755769425936) (lf 13423149208) (lf 13423149208)) (node (lf 16174686383) (lf 8043708243428550230044) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 91268860657676) (lf 50033618231379) (lf 50033618231379)) (lf 140204310192311)) (node (node (lf 14027202705) (lf 774711505823563816) (lf 14027202705) (lf 14027202705)) (node (lf 12416524441) (lf 7600896323561772761134) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 1044916484390141972) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186634616894)) (node (node (lf 981886983952629915) (lf 918836589504331834) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516153) (lf 141302814277665) (lf 516153) (lf 516153)) (node (lf 15638241477) (lf 15972810802) (lf 15638241477) (lf 15638241477)) (lf 3195173)) (node (node (lf 95668787273890) (lf 9372026932528314974224) (lf 95668787273890) (lf 95668787273890)) (node (lf 14564270277) (lf 17248583748) (lf 14564270277) (lf 14564270277)) (lf 140203773255855) (lf 3318163))) (node (node (node (lf 95117487743115) (lf 774708756306296856) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987412517) (lf 8043564129339985739806) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 84671925010446) (lf 119311307530437) (lf 119311307530437)) (lf 136905775554777)) (node (node (lf 98966516727957) (lf 810742501865848876) (lf 98966516727957) (lf 98966516727957)) (node (lf 1126004373065261210) (lf 9371864823832450269238) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14698569883) (lf 891797393312727066) (lf 14698569883) (lf 14698569883)) (lf 2105597)) (node (node (lf 6936696433977169445004) (lf 1135017068199903304) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1515697) (lf 1157555955648282638) (lf 1515697) (lf 1515697)) (node (lf 136904835899561) (lf 137452242026566) (lf 136904835899561) (lf 136904835899561)) (lf 3309875)) (node (node (lf 12416524453) (lf 9150548914451132366872) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 16509747233) (lf 44535388872717) (lf 44535388872717)) (lf 9445818464106941382832) (lf 3309929))) (node (node (node (lf 43433863553039) (lf 756694358065217564) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675319459988) (lf 8043699237328807100446) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 65426915254355) (lf 1044913185855258638) (lf 65426915254355) (lf 65426915254355)) (lf 13946306040904549089338)) (node (node (lf 1261056276323049492) (lf 900815593925050414) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 12685107357) (lf 8855419042361449857082) (lf 12685107357) (lf 12685107357)) (node (lf 8523604059) (lf 7748515306650433257508) (lf 8523604059) (lf 8523604059)) (lf 3375377)) (node (node (lf 12819095695) (lf 963886879429279828) (lf 12819095695) (lf 12819095695)) (node (lf 116561924391109) (lf 1044923634168954900) (lf 116561924391109) (lf 116561924391109)) (node (lf 2056427) (lf 1107993268392067122) (lf 2056427) (lf 2056427)) (lf 3547567)) (node (node (lf 1433647) (lf 8043492070646436053020) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 1098987171535028294) (lf 14027448463) (lf 14027448463)) (lf 139104664576213) (lf 3211639))) (node (node (node (lf 927837191354318991) (lf 756694358199435294) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655849) (lf 9371729710346070769708) (lf 3825655849) (lf 3825655849)) (node (lf 1108004270019068102) (lf 91269397528596) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 8389615709)) (node (node (lf 50031738740763) (lf 963869287243235380) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 9298239990318203011150) (lf 8523341879) (lf 8523341879)) (node (lf 106390194915959185433296928) (lf 137450094542886) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522841)) (node (node (lf 160531650773029) (lf 1144046257687216240) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259987013) (lf 1157540563961659428) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574799) (lf 9076870049835984470086) (lf 69826572574799) (lf 69826572574799)) (lf 3457359)) (node (node (lf 8781505959783715618958) (lf 8043591149838238384156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448785) (lf 1126035157578367094) (lf 5436448785) (lf 5436448785)) (lf 9298262528114529304756) (lf 3416479))))) (node (node (node (node (node (lf 1327242) (lf 3359103) (lf 1327242) (lf 1327242)) (node (lf 3288719377) (lf 7896044218846057807900) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 8781289767206029213708) (lf 14027448521) (lf 14027448521)) (lf 66528440148023)) (node (node (lf 10035389081661512728588) (lf 837759151492251678) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8120639541) (lf 9297996777246626889772) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 9932521492) (lf 5973401625) (lf 5973401625)) (lf 140754468946164)) (node (node (lf 87421711769739) (lf 1144013272338382900) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819325103) (lf 9372081013107238862932) (lf 12819325103) (lf 12819325103)) (node (lf 1712289) (lf 9076680881059448520742) (lf 1712289) (lf 1712289)) (lf 3391773)) (node (node (lf 125906229502117) (lf 5829855753602429288464) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 11141390374) (lf 119310502125765) (lf 119310502125765)) (lf 13503584177088541573198) (lf 3277139))) (node (node (node (lf 10403045515) (lf 918823943845543952) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 9150566931048665137180) (lf 16174686377) (lf 16174686377)) (node (lf 119861130461395) (lf 127552744914956) (lf 119861130461395) (lf 119861130461395)) (lf 1144050111280234678)) (node (node (lf 46732801155093) (lf 900812295390167080) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624059232283) (lf 9298086850338686091310) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 9003056024455457079316) (lf 16711884953) (lf 16711884953)) (lf 140204310388927)) (node (node (lf 33537051025429) (lf 1080966176089964602) (lf 33537051025429) (lf 33537051025429)) (node (lf 1056825) (lf 17248124940) (lf 1056825) (lf 1056825)) (node (lf 1908841) (lf 115461874925636) (lf 1908841) (lf 1908841)) (lf 3326247)) (node (node (lf 57727649128485) (lf 9297861658262689251352) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698537165) (lf 14093533217) (lf 14698537165) (lf 14698537165)) (lf 1144045712696787118) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 900809545872900120) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973625493) (lf 7379535385880762466334) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 8781397854696597929998) (lf 134704470319253) (lf 134704470319253)) (lf 9445854497302812229816)) (node (node (lf 12282224793) (lf 927836092177694764) (lf 12282224793) (lf 12282224793)) (node (lf 4094124077) (lf 8855337977568157040698) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 107763145932836) (lf 6241869901) (lf 6241869901)) (lf 3318163)) (node (node (lf 1302559) (lf 1080976071694614604) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 1157515274120101908) (lf 2105505) (lf 2105505)) (node (lf 1117024664621449416) (lf 130857453863016) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359035)) (node (node (lf 1417261) (lf 6198817663272125448220) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 141302814277682) (lf 13758931085) (lf 13758931085)) (lf 16846348531) (lf 3285391))) (node (node (node (lf 96216999387275) (lf 837759151358033948) (lf 96216999387275) (lf 96216999387275)) (node (lf 65425170161703) (lf 9150566932148176764958) (lf 65425170161703) (lf 65425170161703)) (node (lf 12618104422856315822150) (lf 8781596013080202592270) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 140204578791643)) (node (node (lf 12416393365) (lf 981880387217866798) (lf 12416393365) (lf 12416393365)) (node (lf 12684992669) (lf 9372026955618059157562) (lf 12684992669) (lf 12684992669)) (node (lf 8523604047) (lf 9002956954059747770404) (lf 8523604047) (lf 8523604047)) (lf 3522833)) (node (node (lf 270361) (lf 981902377450422358) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 1107974028952256532) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389533773) (lf 1098993765584617522) (lf 8389533773) (lf 8389533773)) (lf 3342661)) (node (node (lf 97318524477583) (lf 6862945485923151052828) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 1157559258746617938) (lf 13893165199) (lf 13893165199)) (lf 139104933028021) (lf 3408249)))) (node (node (node (node (lf 11342651537) (lf 3473791) (lf 11342651537) (lf 11342651537)) (node (lf 7583703085) (lf 9297996768450533867548) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 666609714020384780) (lf 16174948557) (lf 16174948557)) (lf 1684412239320891446)) (node (node (lf 9731956877) (lf 954852741804097566) (lf 9731956877) (lf 9731956877)) (node (lf 12416639157) (lf 9371873825534146887724) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 127553281785876) (lf 8120901705) (lf 8120901705)) (lf 140754468896956)) (node (node (lf 120407060603019) (lf 927841589735833654) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819292319) (lf 9372026973210245202010) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 9076843010646034153510) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 1026919682631049378) (lf 6862891436130552741904) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14027399367) (lf 1157552658723962918) (lf 14027399367) (lf 14027399367)) (lf 140203907735787) (lf 3359063))) (node (node (node (lf 24740957921293) (lf 1080953530431176720) (lf 24740957921293) (lf 24740957921293)) (node (lf 168228903354419) (lf 9372080982320913285148) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 137448349712396) (lf 1744981) (lf 1744981)) (lf 66528440393785)) (node (node (lf 10182981059645553180693) (lf 963862690173468712) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 94905178124558541550665754) (lf 8043618184630142189620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978075) (lf 10335174682) (lf 67626206978075) (lf 67626206978075)) (lf 1153061708850118846)) (node (node (lf 85837127663781805736280084) (lf 918844286085726280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 1157559254048997388) (lf 1564849) (lf 1564849)) (node (lf 66527500509225) (lf 135253084520516) (lf 66527500509225) (lf 66527500509225)) (lf 3522857)) (node (node (lf 97318121824421) (lf 6862900447727854010392) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772262539) (lf 15570575464) (lf 15772262539) (lf 15772262539)) (lf 132507192074449) (lf 3195235))) (node (node (node (lf 774704907479523466) (lf 963859940656201752) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134702859460773) (lf 7896044219945569435678) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 115458251046926) (lf 134704470204565) (lf 134704470204565)) (lf 69827377979483)) (node (node (lf 12215107736) (lf 1080958479508570156) (lf 12215107736) (lf 12215107736)) (node (lf 4094074909) (lf 8043708259921224646714) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 130852890460196) (lf 8389369941) (lf 8389369941)) (lf 3482023)) (node (node (lf 10551816850933027127310) (lf 954876381639639118) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1459212463857270853) (lf 88520618557460) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1117024664621220008) (lf 134156391448686) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3350935)) (node (node (lf 103915460010125) (lf 6715326497336932417564) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197523471) (lf 1157552660737228868) (lf 61028197523471) (lf 61028197523471)) (lf 68727597867093) (lf 3457393))) (node (node (node (lf 113811198713999) (lf 954852741669879836) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577405111) (lf 9372080983420424912926) (lf 16577405111) (lf 16577405111)) (node (lf 135804250415303) (lf 9076870019049658892302) (lf 135804250415303) (lf 135804250415303)) (lf 9372081034555501002938)) (node (node (lf 14564139161) (lf 1144009973803499566) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 9372026963314640552008) (lf 1564735) (lf 1564735)) (node (lf 778329) (lf 107763280150566) (lf 778329) (lf 778329)) (lf 3293461)) (node (node (lf 1319065) (lf 1144031964036055126) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 17248239642) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1639378441600843852) (lf 1099009158747635762) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3375433)) (node (node (lf 131404458746023) (lf 8043555121041219354652) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 1157559260223012968) (lf 1712209) (lf 1712209)) (lf 139104664461493) (lf 3506553)))) (node (node (node (node (lf 11275534480) (lf 734172510832263184) (lf 11275534480) (lf 11275534480)) (node (lf 11879702701) (lf 8043699236229295472668) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 84671790792716) (lf 16174948497) (lf 16174948497)) (lf 140204444672183)) (node (node (lf 114910844559503) (lf 1116982328389730334) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622761) (lf 9150666019036560490540) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 882786895388885012) (lf 14564384969) (lf 14564384969)) (lf 69827243663423)) (node (node (lf 120409073901723) (lf 1116992774085738550) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 9372081032898448162936) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 13288128562) (lf 1990819) (lf 1990819)) (lf 3490079)) (node (node (lf 1324087980348211239) (lf 8043492064049366286352) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035269) (lf 2105394) (lf 128107132035269) (lf 128107132035269)) (lf 132507191861423) (lf 3391835))) (node (node (node (lf 1206988891270283277) (lf 734172511369134104) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 31339638579237) (lf 8043555122140730982430) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 81373390077966) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955258445145505848)) (node (node (lf 117108525703317) (lf 1134999476013858856) (lf 117108525703317) (lf 117108525703317)) (node (lf 104466222637210) (lf 9372080995515052818484) (lf 104466222637210) (lf 104466222637210)) (node (lf 104576584825608357357961242) (lf 130852219371546) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056889)) (node (node (lf 103914386186389) (lf 981894680869027912) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548465) (lf 10805690382) (lf 1548465) (lf 1548465)) (node (lf 1621361843598065704) (lf 130855172161606) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195187)) (node (node (lf 12416524455) (lf 7895981166252251250712) (lf 12416524455) (lf 12416524455)) (node (lf 128657491853450) (lf 17248927854) (lf 128657491853450) (lf 128657491853450)) (lf 1153054011731804368) (lf 3342691))) (node (node (node (lf 1171471) (lf 1134996726496591896) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 9297996769550045495326) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098995421161226388) (lf 135249460641806) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 69827243499579)) (node (node (lf 14362787998) (lf 810743601377476654) (lf 14362787998) (lf 14362787998)) (node (lf 8389107741) (lf 8043735281518988918842) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 891802890870865956) (lf 8389369885) (lf 8389369885)) (lf 3244301)) (node (node (lf 10551960982613844549646) (lf 1117005968225271886) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111747322053) (lf 891801246838079508) (lf 117111747322053) (lf 117111747322053)) (node (lf 8255299691) (lf 137455329034356) (lf 8255299691) (lf 8255299691)) (lf 3473729)) (node (node (lf 103365905588364) (lf 7600770212876601507868) (lf 103365905588364) (lf 103365905588364)) (node (lf 100949364644900102929432590) (lf 1157562556342026308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1675405039931916340) (lf 3178869))) (node (node (node (lf 783713206245908618) (lf 1116982328255512604) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107989974287311014) (lf 7822347321140702724136) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14430134471) (lf 7305649324896429572116) (lf 14430134471) (lf 14430134471)) (lf 2072701)) (node (node (lf 32437673631771) (lf 918833290969448500) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 9372062994310682837068) (lf 8523341883) (lf 8523341883)) (node (lf 729169) (lf 130853024677926) (lf 729169) (lf 729169)) (lf 3424537)) (node (node (lf 1351717) (lf 1144034163059310682) (lf 1351717) (lf 1351717)) (node (lf 14362935495) (lf 11006148641) (lf 14362935495) (lf 14362935495)) (node (lf 1957999) (lf 9076743949046417866822) (lf 1957999) (lf 1957999)) (lf 3490121)) (node (node (lf 1071961176731410598) (lf 6862972507520915324956) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465169) (lf 1157562558757945448) (lf 5436465169) (lf 5436465169)) (lf 9298276040563618513076) (lf 3244411)))) (node (node (node (node (lf 109962438312080) (lf 783715955024183312) (lf 109962438312080) (lf 109962438312080)) (node (lf 11879686313) (lf 8043735265026314502172) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 9395650572) (lf 185823237144659) (lf 185823237144659)) (lf 1144050661371822294)) (node (node (lf 7674638256168252850316) (lf 783718705078321192) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 8043618181331607306286) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 1098959680723894292) (lf 16711885013) (lf 16711885013)) (lf 115457138711704186097745982)) (node (node (lf 981886983818403978) (lf 927843788759089210) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 516145) (lf 137449759055994) (lf 516145) (lf 516145)) (node (lf 15638241445) (lf 16375513138) (lf 15638241445) (lf 15638241445)) (lf 3227941)) (node (node (lf 100066833784994) (lf 9372080975723843518480) (lf 100066833784994) (lf 100066833784994)) (node (lf 15638012101) (lf 13288128545) (lf 15638012101) (lf 15638012101)) (lf 1144046262788374734) (lf 3375457))) (node (node (node (lf 112709673787531) (lf 783715955561054232) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412501) (lf 6862999530218191224862) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771155) (lf 7748326143371455447054) (lf 134704738771155) (lf 134704738771155)) (lf 136905775456473)) (node (node (lf 116558702772373) (lf 819749701120606252) (lf 116558702772373) (lf 116558702772373)) (node (lf 137451571470490) (lf 9372026953419035902006) (lf 137451571470490) (lf 137451571470490)) (node (lf 138003407855771) (lf 9076680874462378754074) (lf 138003407855771) (lf 138003407855771)) (lf 2105593)) (node (node (lf 720662262378037388) (lf 1144024267454660680) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1515681) (lf 1098966829294845966) (lf 1515681) (lf 1515681)) (node (lf 136905372803273) (lf 127557442535506) (lf 136905372803273) (lf 136905372803273)) (lf 3326259)) (node (node (lf 15637749925) (lf 9150566928849641881624) (lf 15637749925) (lf 15637749925)) (node (lf 6241755205) (lf 17248993398) (lf 6241755205) (lf 6241755205)) (lf 1153054011328954544) (lf 3178861))) (node (node (node (lf 5301854223) (lf 774708756574732316) (lf 5301854223) (lf 5301854223)) (node (lf 9002857885867424645268) (lf 8043708244528061857822) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65427317907539) (lf 1071934784022134798) (lf 65427317907539) (lf 65427317907539)) (lf 140204713140459)) (node (node (lf 10330573028833030774804) (lf 918829992434565166) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091067) (lf 9150566947541339553850) (lf 16980091067) (lf 16980091067)) (node (lf 6376087583) (lf 9002893903664964468772) (lf 6376087583) (lf 6376087583)) (lf 3408145)) (node (node (lf 855771900802187406) (lf 1080980469741125716) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125358017413317) (lf 1157552657516003348) (lf 125358017413317) (lf 125358017413317)) (node (lf 8389533803) (lf 945864778902454322) (lf 8389533803) (lf 8389533803)) (lf 3178821)) (node (node (lf 26941189316623) (lf 8855148809891132719132) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967751) (lf 1157560357452955718) (lf 131405666967751) (lf 131405666967751)) (lf 139104664576181) (lf 3252619))) (node (node (node (lf 927837191354310794) (lf 774708756708950046) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655833) (lf 7822230229749414133804) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 7231871355800711905300) (lf 1777753) (lf 1777753)) (lf 8389566557)) (node (node (lf 1270046982769180699) (lf 981883685752750132) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228243487) (lf 9372026966613175435342) (lf 4228243487) (lf 4228243487)) (node (lf 1777873) (lf 882796790993535014) (lf 1777873) (lf 1777873)) (lf 3244315)) (node (node (lf 160532187643941) (lf 1135043456478969976) (lf 160532187643941) (lf 160532187643941)) (node (lf 12101460473106039095364) (lf 1157552658589745188) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826572574767) (lf 9224480031222948347974) (lf 69826572574767) (lf 69826572574767)) (lf 3539279)) (node (node (lf 1071961176664227982) (lf 6863008536317934354460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965257) (lf 6051171644292049518604) (lf 7583965257) (lf 7583965257)) (lf 9298276040562678857908) (lf 3441021))))) (node (node (node (node (node (lf 319503) (lf 3383707) (lf 319503) (lf 319503)) (node (lf 7583703087) (lf 8043618171436002656284) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 9076437672385918910476) (lf 16174948559) (lf 16174948559)) (lf 69826975031351)) (node (node (lf 82209907429036952849072140) (lf 900809546275553310) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 9371783753541599313964) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 107762072190996) (lf 5973385289) (lf 5973385289)) (lf 1153060609606975676)) (node (node (lf 102815008792731) (lf 837769597188259894) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 9372026971011221946454) (lf 12819325087) (lf 12819325087)) (node (lf 140751985574048) (lf 8781541983078813581350) (lf 140751985574048) (lf 140751985574048)) (lf 3440925)) (node (node (lf 810742502202319010) (lf 7822104113566684741648) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 128106595147973) (lf 11141128230) (lf 128106595147973) (lf 128106595147973)) (lf 13503584177088541573166) (lf 3293523))) (node (node (node (lf 1171595) (lf 927831143100301328) (lf 1171595) (lf 1171595)) (node (lf 16174686353) (lf 9298140883638609985564) (lf 16174686353) (lf 16174686353)) (node (lf 133055269994707) (lf 130851279847436) (lf 133055269994707) (lf 133055269994707)) (lf 2039929)) (node (node (lf 46732801187861) (lf 918826693899681832) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624193450011) (lf 9298239972726016966702) (lf 67624193450011) (lf 67624193450011)) (node (lf 9150562459341049888920) (lf 9003083046053221351444) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 1153061709118619886)) (node (node (lf 51129237069845) (lf 1116994973108994106) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788214909369626001440) (lf 945844441829752844) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642313) (lf 127556503011396) (lf 66528037642313) (lf 66528037642313)) (lf 3424553)) (node (node (lf 57728185999397) (lf 6346391613663047041048) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278989) (lf 14094180434) (lf 15772278989) (lf 15772278989)) (lf 1974385) (lf 3514795))) (node (node (node (lf 112710479126669) (lf 918823944382414872) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025317) (lf 7527109338470707314718) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 9529868302) (lf 134704738771141) (lf 134704738771141)) (lf 9445854497302006923448)) (node (node (lf 14429708441) (lf 954857689941966892) (lf 14429708441) (lf 14429708441)) (node (lf 4094124061) (lf 9298059835337991585850) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 108862657576996) (lf 8389369947) (lf 8389369947)) (lf 3350935)) (node (node (lf 34636696870927) (lf 1117004868713644108) (lf 34636696870927) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 9932382228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1117024664621449384) (lf 134155988795496) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3391803)) (node (node (lf 3020201997) (lf 6346391615862070296604) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 141303619682354) (lf 114912724033677) (lf 114912724033677)) (lf 16577880275) (lf 3375473))) (node (node (node (lf 113809185431691) (lf 900809546141335580) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437512784544570728498) (lf 9298140884738121613342) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 119311441748167) (lf 9002956941965119864846) (lf 119311441748167) (lf 119311441748167)) (lf 140204578660539)) (node (node (lf 14563877013) (lf 1080959579020197934) (lf 14563877013) (lf 14563877013)) (node (lf 16980091053) (lf 9298276008120105762874) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 8781695104366632828964) (lf 6375989279) (lf 6375989279)) (lf 3178773)) (node (node (lf 270353) (lf 1080981569252753494) (lf 270353) (lf 270353)) (node (lf 5302198343) (lf 1157560354097512468) (lf 5302198343) (lf 5302198343)) (node (lf 8389533741) (lf 1071984262045827122) (lf 8389533741) (lf 8389533741)) (lf 3162439)) (node (node (lf 131403519221927) (lf 8043537106642709839900) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714383) (lf 1157560358258262098) (lf 16040714383) (lf 16040714383)) (lf 136905641205973) (lf 3424633)))) (node (node (node (node (lf 13490135185) (lf 3506559) (lf 13490135185) (lf 13490135185)) (node (lf 3288670225) (lf 9371783744745506291740) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 7305577262904345001996) (lf 14027432081) (lf 14027432081)) (lf 1684415537855774774)) (node (node (lf 97316511015053) (lf 963859941058854942) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639145) (lf 9298113870836938735660) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 130851816718356) (lf 5973286937) (lf 5973286937)) (lf 2089087)) (node (node (lf 120409073885339) (lf 954863187500105782) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 9298276037806919712880) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 9003083055948826001446) (lf 1876131) (lf 1876131)) (lf 3408159)) (node (node (lf 1368103) (lf 8043483056850111528976) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 1125991177113255974) (lf 128107668906183) (lf 128107668906183)) (lf 132507192090799) (lf 3408215))) (node (node (node (lf 42333143965709) (lf 1116982327450206224) (lf 42333143965709) (lf 42333143965709)) (node (lf 168229171789875) (lf 6862945487022662680606) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158341) (lf 1098955282677383180) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445950943320)) (node (node (lf 1243039680132481045) (lf 981877088682983464) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 11585104751533025091610) (lf 9371864822732938641460) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909905947) (lf 107762474844186) (lf 52232909905947) (lf 52232909905947)) (lf 2105473)) (node (node (lf 85837127663781805736280076) (lf 927851485340483656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 1157560353560641548) (lf 1564833) (lf 1564833)) (node (lf 1621361844068098120) (lf 137452107808836) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3391789)) (node (node (lf 11342766245) (lf 8043492068447412797464) (lf 11342766245) (lf 11342766245)) (node (lf 14698537099) (lf 17248878696) (lf 14698537099) (lf 14698537099)) (lf 132507192074417) (lf 3228003))) (node (node (node (lf 918820095555379338) (lf 981874339165716504) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702859460757) (lf 8043618172535514284062) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098997070630109380) (lf 127552879132686) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 69827377979451)) (node (node (lf 14362591384) (lf 1116987276527599660) (lf 14362591384) (lf 14362591384)) (node (lf 8389107765) (lf 8855364999165921312826) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 134151425392676) (lf 6241820701) (lf 6241820701)) (lf 3514795)) (node (node (lf 10551960966121102983182) (lf 963883580894396494) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 178125984563269) (lf 141297176690708) (lf 178125984563269) (lf 178125984563269)) (node (lf 1925227) (lf 135255903092846) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 846773498580074636) (lf 6862900449926877265948) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12322920488879407095878) (lf 1098986072023400516) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 68727597867061) (lf 3482023))) (node (node (node (lf 96217938911371) (lf 963859940924637212) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819292327) (lf 8043618178033072422952) (lf 12819292327) (lf 12819292327)) (node (lf 14564384967) (lf 9224443971639603740686) (lf 14564384967) (lf 14564384967)) (lf 9372081034554964132026)) (node (node (lf 12416393365) (lf 819754099167117364) (lf 12416393365) (lf 12416393365)) (node (lf 4228341815) (lf 9372081006510169096264) (lf 4228341815) (lf 4228341815)) (node (lf 778321) (lf 108862791794726) (lf 778321) (lf 778321)) (lf 3326229)) (node (node (lf 1319057) (lf 1080983768276009050) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 1157552657918656538) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441600843820) (lf 8560181070686570725444) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3408201)) (node (node (lf 131403384938639) (lf 9297933718055750565916) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465229) (lf 1108013059601661985) (lf 5436465229) (lf 5436465229)) (lf 139104664330421) (lf 3539321)))) (node (node (node (node (lf 13423018128) (lf 734173610343907344) (lf 13423018128) (lf 13423018128)) (node (lf 11879702697) (lf 9298077833243826683932) (lf 11879702697) (lf 11879702697)) (node (lf 8855378520966094717072) (lf 90169349013516) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 136905775308983)) (node (node (lf 11879456909) (lf 1134996726899245086) (lf 11879456909) (lf 11879456909)) (node (lf 12416622745) (lf 9372026947921477763116) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 891794094777843732) (lf 16711885015) (lf 16711885015)) (lf 69826975227999)) (node (node (lf 837756402579759242) (lf 1144014371850010678) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 9371806279240076607646) (lf 88520216551438) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 133056612303010) (lf 14093533234) (lf 133056612303010) (lf 133056612303010)) (lf 3522847)) (node (node (lf 100617059377319) (lf 8043618164838932889616) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399365) (lf 13153894433) (lf 14027399365) (lf 14027399365)) (lf 140203773485263) (lf 3440987))) (node (node (node (lf 1207006484530167821) (lf 734173610880778264) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 33538661834789) (lf 9371720695450234617886) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400632852) (lf 7748299121773691174926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 113643749955257345633878072)) (node (node (lf 117110136316053) (lf 1144006675268616232) (lf 117110136316053) (lf 117110136316053)) (node (lf 137451705696443) (lf 8043618185729653817398) (lf 137451705696443) (lf 137451705696443)) (node (lf 12765696389844770185242) (lf 134150754304026) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 1056881)) (node (node (lf 103914386186381) (lf 1080973872671359048) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548449) (lf 17248141326) (lf 1548449) (lf 1548449)) (node (lf 136905372803301) (lf 134153707094086) (lf 136905372803301) (lf 136905372803301)) (lf 3227955)) (node (node (lf 15637749927) (lf 8043618169236979400728) (lf 15637749927) (lf 15637749927)) (node (lf 128657491869834) (lf 16375513121) (lf 128657491869834) (lf 128657491869834)) (lf 1153054011731804336) (lf 3178857))) (node (node (node (lf 25840603766799) (lf 1144003925751349272) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675520925844) (lf 9371783745845017919518) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1098997070629994644) (lf 137448483930126) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 13946306041455445884986)) (node (node (lf 1253401) (lf 819750800632234030) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 8043744288718243676218) (lf 12685107381) (lf 12685107381)) (node (lf 6376087639) (lf 1044925280483164196) (lf 6376087639) (lf 6376087639)) (lf 3293453)) (node (node (lf 10671579279) (lf 1135020366734786638) (lf 10671579279) (lf 10671579279)) (node (lf 125908377215173) (lf 1157533965818052628) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846282987) (lf 891820483057057842) (lf 16846282987) (lf 16846282987)) (lf 3506497)) (node (node (lf 103365704188044) (lf 7822131141761518780444) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027448519) (lf 1157552660871446598) (lf 14027448519) (lf 14027448519)) (lf 1675407238955171892) (lf 3277173))) (node (node (node (lf 927828394321764490) (lf 1134996726765027356) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1515577) (lf 9372026945722454507560) (lf 1515577) (lf 1515577)) (node (lf 16577650899) (lf 7748371182666264117268) (lf 16577650899) (lf 16577650899)) (lf 8389615733)) (node (node (lf 50029859676187) (lf 927840490224205876) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 9372081008709192351820) (lf 4228309039) (lf 4228309039)) (node (lf 1056857) (lf 134151559610406) (lf 1056857) (lf 1056857)) (lf 3473689)) (node (node (lf 29140078370853) (lf 1117024659922944112) (lf 29140078370853) (lf 29140078370853)) (node (lf 14362984647) (lf 11007172644) (lf 14362984647) (lf 14362984647)) (node (lf 69826572574827) (lf 8781695123058330501190) (lf 69826572574827) (lf 69826572574827)) (lf 3539273)) (node (node (lf 1071953480082833550) (lf 8043564128240474112028) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436448841) (lf 1126030759531855982) (lf 5436448841) (lf 5436448841)) (lf 9298276040563618382004) (lf 3375485)))) (node (node (node (node (lf 9597722763) (lf 819744752043212816) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 9298113862040845713436) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 107761535320076) (lf 185823505580115) (lf 185823505580115)) (lf 1144050661371822262)) (node (node (lf 1220629) (lf 810740302842593320) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 8855274920576303972398) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 9002893894868871446548) (lf 14564368537) (lf 14564368537)) (lf 115457138711701987074490430)) (node (node (lf 981886983952621706) (lf 954865386523361338) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1056831) (lf 1157503178955145228) (lf 1056831) (lf 1056831)) (node (lf 16443547845) (lf 16509747250) (lf 16443547845) (lf 16443547845)) (lf 3260709)) (node (node (lf 100067236438178) (lf 5829873772398985314328) (lf 100067236438178) (lf 100067236438178)) (node (lf 15638077641) (lf 13288874054) (lf 15638077641) (lf 15638077641)) (lf 1144046262788374702) (lf 3408225))) (node (node (node (lf 95118293049483) (lf 810737553325326360) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987297813) (lf 8043591150937750011934) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 90169483231246) (lf 119311307530389) (lf 119311307530389)) (lf 136905775456441)) (node (node (lf 954862087519273109) (lf 837764099630121004) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 137451705688218) (lf 9372080996614564446262) (lf 137451705688218) (lf 137451705688218)) (node (lf 16846119067) (lf 9076689881661633511450) (lf 16846119067) (lf 16846119067)) (lf 2105585)) (node (node (lf 846764701413228692) (lf 954875282128011340) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 2105529) (lf 1107974028549603342) (lf 2105529) (lf 2105529)) (node (lf 136905372803241) (lf 130855977467986) (lf 136905372803241) (lf 136905372803241)) (lf 3391797)) (node (node (lf 15637815465) (lf 9372026936926361485336) (lf 15637815465) (lf 15637815465)) (node (lf 5167947789) (lf 16778215457) (lf 5167947789) (lf 5167947789)) (lf 16577896691) (lf 3244397))) (node (node (node (lf 5301985295) (lf 783715955829489692) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 8043735266125826129950) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 8781532962685419290638) (lf 65426781003847) (lf 65426781003847)) (lf 140204713140443)) (node (node (lf 1261056277933719577) (lf 927837191689322542) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685058221) (lf 9298140900131284402234) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 8560181053094384680996) (lf 6376054863) (lf 6376054863)) (lf 3440913)) (node (node (lf 1318945) (lf 1117009266760155220) (lf 1318945) (lf 1318945)) (node (lf 125358554284229) (lf 1071945231933227028) (lf 125358554284229) (lf 125358554284229)) (node (lf 8389484621) (lf 1044943972181000242) (lf 8389484621) (lf 8389484621)) (lf 3227973)) (node (node (lf 61026049777679) (lf 9150296715071022415900) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 1126008769299300422) (lf 114912858267791) (lf 114912858267791)) (lf 134706483601589) (lf 3277175))) (node (node (node (lf 1187857) (lf 783715955963707422) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 9371765739143089799212) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 7748380189865518874644) (lf 5973401685) (lf 5973401685)) (lf 8389566525)) (node (node (lf 1270064574955225115) (lf 1080962877555081268) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341871) (lf 9372081009808703979598) (lf 8523341871) (lf 8523341871)) (node (lf 2105561) (lf 1071947978161668134) (lf 2105561) (lf 2105561)) (lf 3277083)) (node (node (lf 160532187676709) (lf 1144050655733727352) (lf 160532187676709) (lf 160532187676709)) (node (lf 12101532535098593321030) (lf 1098968479837356068) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129856700463) (lf 9003083092232709718120) (lf 62129856700463) (lf 62129856700463)) (lf 3162451)) (node (node (lf 1450033) (lf 8043600157037493141532) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 6124958620587021942796) (lf 5436416017) (lf 5436416017)) (lf 2023543) (lf 3473789))))) (node (node (node (node (node (lf 581647) (lf 3408255) (lf 581647) (lf 581647)) (node (lf 3288703017) (lf 8855274910680699322396) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 6051198665889813790732) (lf 14027448465) (lf 14027448465)) (lf 1684415537923154006)) (node (node (lf 10035389090458612408334) (lf 918823944785068062) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639529) (lf 8855337969871575646252) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 108861583835156) (lf 8120901717) (lf 8120901717)) (lf 1153060609606975676)) (node (node (lf 120407194837147) (lf 900819991971561526) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 9372081014206750490710) (lf 17114325179) (lf 17114325179)) (node (lf 2900074) (lf 9076689888258703278118) (lf 2900074) (lf 2900074)) (lf 3473693)) (node (node (lf 1026915284316102818) (lf 9150269686876188377104) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13490512069) (lf 17248337958) (lf 13490512069) (lf 13490512069)) (lf 13503521126143666798638) (lf 3342675))) (node (node (node (lf 1269899) (lf 954852740864573456) (lf 1269899) (lf 1269899)) (node (lf 32439284441139) (lf 9371927859933582409756) (lf 32439284441139) (lf 32439284441139)) (node (lf 133055538430163) (lf 134149814779916) (lf 133055538430163) (lf 133055538430163)) (lf 66528440393833)) (node (node (lf 1243022086335823893) (lf 927833893154439208) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 67623924949019) (lf 9372026949020989390894) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 90170288537626) (lf 1794139) (lf 1794139)) (lf 1153061709118619838)) (node (node (lf 33537051025421) (lf 1135009371618508858) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564861) (lf 1157540562351046668) (lf 1564861) (lf 1564861)) (node (lf 66528037642281) (lf 130855037943876) (lf 66528037642281) (lf 66528037642281)) (lf 3457321)) (node (node (lf 10920940896786848227366) (lf 6420178589958019465240) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 13893214347) (lf 17248698450) (lf 13893214347) (lf 13893214347)) (lf 7584211049) (lf 3539297))) (node (node (node (lf 112711552868493) (lf 927831143637172248) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025301) (lf 7600896314765679738910) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 107761669537806) (lf 119311307415701) (lf 119311307415701)) (lf 9445854496202495295672)) (node (node (lf 14429905049) (lf 963864889196724268) (lf 14429905049) (lf 14429905049)) (node (lf 8389107771) (lf 8043699252721969889338) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 115459727441956) (lf 6241869853) (lf 6241869853)) (lf 3416479)) (node (node (lf 52228882915343) (lf 1135019267223158860) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 10805739540) (lf 1613893) (lf 1613893)) (node (lf 1080992018976014504) (lf 135255500439656) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3506491)) (node (node (lf 11068316686594672459788) (lf 6420178592157042720796) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114362968211596) (lf 1157533969039278148) (lf 114362968211596) (lf 114362968211596)) (lf 16846315731) (lf 3408241))) (node (node (node (lf 96217938927759) (lf 918823944650850332) (lf 96217938927759) (lf 96217938927759)) (node (lf 11437512784544570728486) (lf 9371927861033094037534) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804250415315) (lf 9224317870850037137422) (lf 135804250415315) (lf 135804250415315)) (lf 9372081034555501134042)) (node (node (lf 1515673) (lf 1116988376039227438) (lf 1515673) (lf 1515673)) (node (lf 16980091037) (lf 9372062984415078187066) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 9003083054849314373668) (lf 8523603999) (lf 8523603999)) (lf 3227925)) (node (node (lf 1319071) (lf 1117010366271782998) (lf 1319071) (lf 1319071)) (node (lf 5839069255) (lf 10335035418) (lf 5839069255) (lf 5839069255)) (node (lf 7583932461) (lf 1099005860212703282) (lf 7583932461) (lf 7583932461)) (lf 3211591)) (node (node (lf 131403519221903) (lf 6641602571436743295004) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 1157562557281550418) (lf 131405532684431) (lf 131405532684431)) (lf 136905641074869) (lf 3449251)))) (node (node (node (node (lf 13490266257) (lf 3539327) (lf 13490266257) (lf 13490266257)) (node (lf 7583703081) (lf 8043681221830785957916) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 9002677717688710758412) (lf 16174948553) (lf 16174948553)) (lf 136905775538391)) (node (node (lf 11879456911) (lf 981874339568369694) (lf 11879456911) (lf 11879456911)) (node (lf 12416639129) (lf 9298140892434703007788) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 134150351650836) (lf 8120901657) (lf 8120901657)) (lf 69827243729007)) (node (node (lf 102815008776331) (lf 963870386754863158) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819226783) (lf 9372063014101892137072) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 9076870032243798425638) (lf 1990891) (lf 1990891)) (lf 3440927)) (node (node (lf 30239724216359) (lf 6862900443329807499280) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 409633) (lf 14564270279) (lf 14564270279)) (lf 140203907735759) (lf 3424599))) (node (node (node (lf 42334217707533) (lf 1134996725959720976) (lf 42334217707533) (lf 42334217707533)) (node (lf 168229171806259) (lf 8043537107742221467678) (lf 168229171806259) (lf 168229171806259)) (node (lf 46734814781461) (lf 9076842996352382992396) (lf 46734814781461) (lf 46734814781461)) (lf 113643749955258445950943288)) (node (node (lf 1243039680132513813) (lf 1080956280485314600) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 138001394393243) (lf 9298113875234985246772) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195803) (lf 108861986488346) (lf 67626341195803) (lf 67626341195803)) (lf 1056895)) (node (node (lf 85837127663781805736230924) (lf 954873083104755784) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 1157509776159227918) (lf 2105535) (lf 2105535)) (node (lf 1621361844068098088) (lf 115462009143366) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359023)) (node (node (lf 128104447402149) (lf 9150296712871999160344) (lf 128104447402149) (lf 128104447402149)) (node (lf 128657491869900) (lf 15972810785) (lf 128657491869900) (lf 128657491869900)) (lf 132507191877809) (lf 3260771))) (node (node (node (lf 918828891648401546) (lf 1080953530968047640) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322458773) (lf 8855274911780210950174) (lf 134702322458773) (lf 134702322458773)) (node (lf 972894631594852500) (lf 130851414065166) (lf 972894631594852500) (lf 972894631594852500)) (lf 68727732002907)) (node (node (lf 14362787992) (lf 1135001675037114412) (lf 14362787992) (lf 14362787992)) (node (lf 4094009373) (lf 9298086856935755857978) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 135250937036836) (lf 8389369933) (lf 8389369933)) (lf 3547567)) (node (node (lf 10551960982613844549658) (lf 981897979403911246) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 178126521434181) (lf 882794047583322132) (lf 178126521434181) (lf 178126521434181)) (node (lf 909419) (lf 137454926381166) (lf 909419) (lf 909419)) (lf 3408193)) (node (node (lf 103365905588388) (lf 7379409283991684235292) (lf 103365905588388) (lf 103365905588388)) (node (lf 12322848423588720590862) (lf 1157559257807093828) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 66528305913909) (lf 3506545))) (node (node (node (lf 113810124955787) (lf 981874339434151964) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577454263) (lf 9371846801737359360040) (lf 16577454263) (lf 16577454263)) (node (lf 16577667287) (lf 90169885884436) (lf 16577667287) (lf 16577667287)) (lf 9298289549712696230074)) (node (node (lf 14563877013) (lf 837768497676632116) (lf 14563877013) (lf 14563877013)) (node (lf 4228341807) (lf 9298113888429124780108) (lf 4228341807) (lf 4228341807)) (node (lf 761945) (lf 115459861659686) (lf 761945) (lf 761945)) (lf 3375385)) (node (node (lf 1351843) (lf 1117012565295038554) (lf 1351843) (lf 1351843)) (node (lf 117661570236615) (lf 1157555956453589018) (lf 117661570236615) (lf 117661570236615)) (node (lf 1639371844128178220) (lf 9076743947946906239044) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3424585)) (node (node (lf 131404458745999) (lf 9371720694350722990108) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465225) (lf 1157560359734657128) (lf 5436465225) (lf 5436465225)) (lf 134705544077493) (lf 3187075)))) (node (node (node (node (lf 13423149200) (lf 756694357259911184) (lf 13423149200) (lf 13423149200)) (node (lf 11879702673) (lf 9371864809538799108124) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 9002749775282748817420) (lf 1728595) (lf 1728595)) (lf 140204310421719)) (node (node (lf 14026940557) (lf 1144003926154002462) (lf 14026940557) (lf 14026940557)) (node (lf 16711622837) (lf 9372080991117006307372) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 945837291111596052) (lf 14564384921) (lf 14564384921)) (lf 115457138711704186634747966)) (node (node (lf 981871590655615114) (lf 900822190994817082) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 516157) (lf 88520619204628) (lf 516157) (lf 516157)) (node (lf 16443580645) (lf 15570108466) (lf 16443580645) (lf 16443580645)) (lf 3178789)) (node (node (lf 819750800968704162) (lf 9371864802941729341456) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 128107668906181) (lf 13154656324) (lf 128107668906181) (lf 128107668906181)) (lf 140203773485231) (lf 3539291))) (node (node (node (lf 86321394720907) (lf 756694357796782104) (lf 86321394720907) (lf 86321394720907)) (node (lf 29140480991253) (lf 6862972508620426952734) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 9002677718788222386190) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905775554793)) (node (node (lf 117110136348821) (lf 783720904101576748) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004373065261210) (lf 9297996782744185028662) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16846119123) (lf 135250265948186) (lf 16846119123) (lf 16846119123)) (lf 2105599)) (node (node (lf 103914386137229) (lf 1117002669690388552) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105533) (lf 1157552657113350158) (lf 2105533) (lf 2105533)) (node (lf 136904835899593) (lf 135253218738246) (lf 136904835899593) (lf 136904835899593)) (lf 3277107)) (node (node (lf 11879653541) (lf 9371864807339775852568) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 17248977012) (lf 1679437) (lf 1679437)) (lf 1153054011731607728) (lf 3211625))) (node (node (node (lf 43432789811215) (lf 734173611149213724) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098979476296204436) (lf 8043681222930297585694) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761367) (lf 891790796242960398) (lf 1761367) (lf 1761367)) (lf 13946297033705294348346)) (node (node (lf 1261038684137005076) (lf 837765199141748782) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 12685107373) (lf 9371909862027747311674) (lf 12685107373) (lf 12685107373)) (node (lf 6376087631) (lf 1107975676205875236) (lf 6376087631) (lf 6376087631)) (lf 3326221)) (node (node (lf 12819095707) (lf 1144027565989544014) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 1157540562887917588) (lf 125908377247941) (lf 125908377247941)) (node (lf 1958123) (lf 945863679390810162) (lf 1958123) (lf 1958123)) (lf 3522881)) (node (node (lf 846773498580074636) (lf 7895918118056491204636) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040730831) (lf 1157555959406379078) (lf 16040730831) (lf 16040730831)) (lf 139104933028083) (lf 3309941))) (node (node (node (lf 927837190414786698) (lf 1144003926019784732) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655861) (lf 9372080988917983051816) (lf 3825655861) (lf 3825655861)) (node (lf 16577650887) (lf 9002749779680795328532) (lf 16577650887) (lf 16577650887)) (lf 68727732084797)) (node (node (lf 50031738724379) (lf 954862087988478004) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 7896161339924160348238) (lf 4228309023) (lf 4228309023)) (node (lf 729121) (lf 135251071254566) (lf 729121) (lf 729121)) (lf 3490073)) (node (node (lf 1315079681447624741) (lf 1135039058432458864) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 17248321572) (lf 1646665) (lf 1646665)) (node (lf 62129856929839) (lf 9076843028238220197958) (lf 62129856929839) (lf 62129856929839)) (lf 3359055)) (node (node (lf 1071961176731410574) (lf 6862999529118679597084) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965261) (lf 1157560360539963508) (lf 7583965261) (lf 7583965261)) (lf 9150688575524852891828) (lf 3391869)))) (node (node (node (node (lf 10403029131) (lf 837759150552727568) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 8043744272225569259548) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 108861046964236) (lf 185823505596499) (lf 185823505596499)) (lf 1117028513516011702)) (node (node (lf 29139004497941) (lf 819747502097350696) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 9297996778346138517550) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 8781541973183208931348) (lf 16711885001) (lf 16711885001)) (lf 140204578889967)) (node (node (lf 1286173) (lf 963872585778118714) (lf 1286173) (lf 1286173)) (node (lf 499745) (lf 1157506477490077708) (lf 499745) (lf 499745)) (node (lf 16443547813) (lf 16778215474) (lf 16443547813) (lf 16443547813)) (lf 3309861)) (node (node (lf 1384489) (lf 6862891440528599253016) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 13288611910) (lf 15638143177) (lf 15638143177)) (lf 1080995317913600174) (lf 3440993))) (node (node (node (lf 112710479093899) (lf 819744752580083736) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 6863008537417445982238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 8560027918612425900046) (lf 134704470319301) (lf 134704470319301)) (lf 136905641107641)) (node (node (lf 116560313385109) (lf 900814494413422636) (lf 116560313385109) (lf 116560313385109)) (node (lf 1548349) (lf 7527172404258653405242) (lf 1548349) (lf 1548349)) (node (lf 137453652033690) (lf 91270471270436) (lf 137453652033690) (lf 137453652033690)) (lf 3187075)) (node (node (lf 846764701413228684) (lf 963882481382768716) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1450145) (lf 1125988427059118094) (lf 1450145) (lf 1450145)) (node (lf 132506789159081) (lf 134154512400466) (lf 132506789159081) (lf 132506789159081)) (lf 3359031)) (node (node (lf 15637881001) (lf 9372062965723380514840) (lf 15637881001) (lf 15637881001)) (node (lf 14027432133) (lf 16778535034) (lf 14027432133) (lf 14027432133)) (lf 16846332147) (lf 3211631))) (node (node (node (lf 43433863667727) (lf 810737553593761820) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307680295) (lf 8043744273325080887326) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907527) (lf 8781541969884674048014) (lf 65427317907527) (lf 65427317907527)) (lf 140204713140411)) (node (node (lf 10330573028833030774804) (lf 954858789453594670) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685058205) (lf 9371927876426256826426) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 9002902910864219226148) (lf 8523604055) (lf 8523604055)) (lf 3457297)) (node (node (lf 270367) (lf 1135023665269669972) (lf 270367) (lf 270367)) (node (lf 125358554316997) (lf 1098966829697499156) (lf 125358554316997) (lf 125358554316997)) (node (lf 8389484589) (lf 1098987168514752562) (lf 8389484589) (lf 8389484589)) (lf 3260741)) (node (node (lf 11142328850567662002190) (lf 9297870667660967264284) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131405666967695) (lf 1157562556476244038) (lf 131405666967695) (lf 131405666967695)) (lf 139104933028069) (lf 3309943))) (node (node (node (lf 26939175854093) (lf 810737553727979550) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639465) (lf 7527109346167288709164) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 8781397857995132813332) (lf 5973401673) (lf 5973401673)) (lf 114852675792889672658288700)) (node (node (lf 1270064576834273307) (lf 1116991674574110772) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341855) (lf 9298239993616737894484) (lf 8523341855) (lf 8523341855)) (node (lf 1777825) (lf 7748515307749944885286) (lf 1777825) (lf 1777825)) (lf 3293467)) (node (node (lf 99517413531813) (lf 1144052854756982908) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532535098593321028) (lf 1157559255659610148) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 61030076637231) (lf 9076870068527682142312) (lf 61030076637231) (lf 61030076637231)) (lf 3195219)) (node (node (lf 3288719405) (lf 7600896313666168111132) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 78074720927756) (lf 7583965201) (lf 7583965201)) (lf 69827109511255) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p30551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aec2fa824f1d192f6e06f8e6b025d1f663f887d88bbb060c57985dd1cca398a2eec18317b62bcc2ee8e631d1f06b472d4e8b8d761ae435b85bd0c3618742f9845704ba08c46dac41b1b6a08aa701c50106860d041b88015006e019404d4bdb97b6060c1a183371c063a2c28985dd15e6038406580b9000600f4081813e9d173a34732c6bb0d72093c28f85f29c8b007c7124e038d761adc19e832f04e616f423b861a97b72bc40c186bb0d72140427e8bdb0742145c70185bd0be6093c7454e038a2e285c22184fd067a0cbc23c82731ba303840674bdb8886060c35d86b909fa0cf41978e651d1a147c72d85f3037606b42de827308f2380c53e8e4517de37445ed4e458d7a1aec35b8e449d1b060c745ce6315e53a0e35d86b90a1a144c2f94e658d7a1aec1a0833d049e17bc05a80191cca05c4740c543038139967328af286cf0d9c1a74e038d7a1ae435b8aed0ac62baa579c6bd0d721adc5798e03162139fe2958a749cb705bc28f818894df149c5374e459c8a158c58786031609391635d86b90d6e2c4c3018b069c8302dc2f84e038ace2a5a579c6bd0d6e158c2b48a9495e3112c72d4ae994e20d32556c39b06b52a261a88a719c8a05ea50bc6bd0d7606d42a249978d9e1b8a0c1c1831cc63a0a0c1c6b70d722bd435e8af11cfe1aec35b8af30d7a2bc44cb8a710a4e2eb435d8a1703061af44cb8544942f1aec35b8af30d7a2bc44cb8a710a4e252435c8af5155a06242e6851f0a362faa4cbc1730d6e1aec57986b915ea1af457886ad132e2ba424585250aca2a240bf8181155a0d6c2e682cd050618d43f186c70e7a090404e8e41136f1aec35c84fd0be617d42e0844e932f1adc35c8af50d7a2bc474086b7002226dc00789970d762bcc35c8af50b9a1adc73a894906860cdc701809d013e285c744c13d1d0f007c0014e038d761adc579848f05061ae457a82cd02ca05cc06f82411c061bc2742c48f01bd3a0e35b86bd15e21ae473f8af49d032ab40bf8e7f8aca2a2273ec7e90c6939ee28d86bd0d7606bc2a24e7984be377a73bc27304c229f273ac33706821adc35e8af10d722bd42b281d3151139ce3ad83509ce31ea42834e6f890218d2736c34d1c8a05e2735c7030ff21bc2734c6cb0f95399e01c80029ccb0d0419b80031cc605fc00b803903a5398e1a08337039d398635e86bb0a8a00442a14e5f8d7a1aec5f58b7f1ca706ec2a54e398c6a0dfc2fdc7e90f9a1dc22fac5fb0a1617d255dc09d08a92ae6367872a94fb1adc35e8abb0d722af42b18ab90aca29f448a8e531c7139761a0833703a5396e28e835e9cb300840014e57827e395601380028d93022436e86c90de60372729c0410005394610883ff0111393e0b180de9c9b1fe43fb4e4b886a1e8c3f14e479c8e0d42724c5070d7e1ea21a5c34b1c8f1d8c390817c9c8b1c7c721c7990ec139062a18bea8df31b3c37c4b6596ca189c5ad4e3f82561c0c36386f101bd38f61a6875b8a0e1d6c3f787a89c7703840654e398d6e1af455d86b9157a0d0419b856503a629f271bc023023938d623983749c67008c0014e31847a05f2717c6b70a0938b6085813e9c570c14087815a93db38ac16382c313d938ae4f482d1141538a6359848109aa13e2713ce0f0ea1385635b8e149c4b0cbc0ad41098212000a711c01f009d382627c8e09086d200e27c88030d31388627c8de5100738143cd47f5900620143fa4e1f82d20b6418083449b0f0ce41948d869c3b146c0c44e1b8426074a2ddc6bd0b7538663a783249c2f169c2c34e079c0e0c9270ac3e90aae1672709c5c30c3526fe35786b3137d384636787a69c1f1b243f24e0d89f21c0c3fc879c9c1705a4024813e9c131e743d1c7f90f111b3636687a309f1381e3a68e05900a200a701c7f90e79380608087818f021bee3ed86fa9bff0a9c6884dfd8a320d726fdc5410c8d37e64d885cd135d37de10d82dd02fe07326fac5c30a2937ce0bf8df185ba094a6f7cb9317220d125c3cb83170e0d126f6c30105652d265a38b4906891a7635784df0d3937ae34f86228e8720143a14de98aaa14526f3c6af09c61a726f2c6af0d39378e35884d3064a04bc3a78de18ff21c0a6efc6b50b52377619287cb0f9a1d4a6edc7db0fe5376628f85148f1720143c54dd78f8a1dde40287768d871e142ea86c30fad1eee3f787ba9bab093c0c54d938f56141a57cc6bd0d721adc57e857b15f11da62e28d928e471e643b446c58d8a1c8a6e9c47301a537461bb837906b62f426e7c5551b9b1af435b859a8e431b143904dcb976e10b45cc4dc987860d7a35fc6bf0e2e05f26e3c41d1b8b0d446e1cd970ef91b963f786e49b83048407f4dbf845a36d420e4dbd8f321e123d7c5070f5e1e0e3e187829b770acc3344db98f5e36626dbc41f045e36d63c287990e7136ce1308d9d8a0e36741174db1824202ba6d7c261045d36b63d785069b47368c6d5c17d0e6236a63f787169b4f368c6d2cd9d0a0d368e11c822c8da31fbc3684da1888203026cfc507045a36763d787378f861cda6cdc7ad1b33153c2834d978fde1d6a6cac6bb0d6e11c430d4d938d761adc23a861a9b23007400147678fe21d9a360c6c11b1f1eb42834d8d8a1e11cc2144d8b8fb61eb26c4c41f174d361e0b881f09b0b0fec10785290b51360e0ca81c09b03140427e836d0741) (ReplayFast.packedGroup 6 0x149c5768a770022003c4e0899b042201b41ff86b90d6e1aec5898289090e01044bf8343066e08fc0148eab01423a245154a2996b62f2c2178be093330e842eecaed0a4a2eb2020c999008217742808a2908960f1a514c0410d761ae41a083370bea093c0e64a278b7a283628b85148083177402089ef8d721adc4bf8002933308fc010899893c3147c6ea4999800601b435c86b712fe1594468423f8d761ae411f89990bba1e2428e844b0be226f62898002933308fc4cc49b788e603324ccc003067a0cdc0b782511d051fde03686b90d6e15940158a2a8f1314041e3476d8a3a3aca3a7c16f00051cf60b18289091e036c75286348e131ffc3d287088e5b16f428a4703870e006236dc51d0a29071e0e38a27141a03e44f041c7838e295407a8ade8d9f0d0419b851f03ad1b1e5948b6d02422d6a1fcc353078d0eae5b58bc1054e2e4a120c6cf0e2908fe012802706820cbc72e8ead07520e9c1d58dcd03ee0cdc1a1813f00da1ae435b823f145615944f7423f868638942808341013601b435c86b7047e15944cd8aa915fa00ac02c8b1c847f01b435b8a8b14f228d4548857d01ea2dba0e3c0f701e6299a0a6c387002901b619b8e0d06861adc35e806d145204fc4bc8e548103121c0b08289014238fa036ce0d16461adc35e8e0d066e0d0403681d7152a07145bb406d810201b436387890d721adc35e8b1109a638344bc86bb161e14041a08337029a0f1c1a383530a422c042e58487086e02844de801103a6061a0a6c1831c1a0d0419b81d315e502060b9806d0d8e1fdc39e872d0d721adc35e8b1105a6134c70689790d762c3c3568341066e020412081c715621734141867f047e000c1fc8023029a074c54a43f98c921adc35e8337065e0adc57182a716d5090670686bd0d6e25e435d8b0f0a020d0c1a08a6f0a962ca4090801716da38cc04d41c782e601b4363872d0d6e1af44bc817f152a3a840a6c6b90d6e1af458882d31c1a14041a18341013626640158209038d020628083410686383435b86bd0d722c44269816100da1b1c3818e9f0d762c3c169873d02e6053455880811332026c35b86bd12f23a82040c6bd0d6e01f40158081152905362e68283048102060bf801680db1adc35e81610d762c3c378806d137a01fe247828901b901b63f18e0d0d6e1aec35e8b0f0d5a1db4582848100da26640a680e10016003453a854b050e2ca45ad863302420202036c6b70d761af4587876d160a01fc55889b700da0a1c36d8a7480db1adc35e807f15621db4582874f02c21ae435b86bd16220b4c35689b7064a1e7435b86bd12f2000c35b86bb0d7a2c3c24086b91622134c0b08e0d0d5a01b453484e107f213e2036c6bd0d6e0d0c0618a7d05da0bd45718aa700da38aa36dc3430d6e1aec35e8b0f09021e7436d86b91622134c0b089790d5a004457583fd09f238a404384e11616014c5348e951c491db635b86bd0e9e1ae458882d302c21aec58786ad018a031c5348a7d04fa0bdc19280e10d6e1af403f8ab10e1a058470686bb161e14041a183410eda26dc4cc800b013605342a5805316b62ca4090814a936f383435e86b7041a082453a8df715291db635e86b7001a00444cc820d14e901fe38686f10d6e1af40b08e0d0d762c3c280834306823ae44de807f09d6120458280c5018e29a453e82f702a6014c04d89990d6e1af435d8b0f00fe122c5758481160a1bc475c89bd05061d3c35c8b1105a6058435680c5018e29a453e82f7064a08340088a7480ff1adc35e86bb161e1bc475c89bd05061ae458885cd04621f8c36d81611c1a25e43568635000601fc0a68999136e2cac3b68088936f38341fcc3f915f639d23b6ce0d0d7a1adc1a08337065e0834104820314ea2a54553801115d607341fe8e8f0106014c0f8414d80160034537407f86861adc35e86bb161e1bc475c89bd0eda0a0c35c8b110b9a1ab43f186310e9e1c3416981611c1a14041a0812101022c1406280c714d229f417b814b064a014c03f89b681031e7438686b90d6e1af458884d302c2383435d8b0f0d5a14041a183410c0629f40618a6909c213e40a68053010226de04d89988edb1adc35d86bd161e0a0c35c8b110b9a1ab43f186310c6a1bc475c89bd04622c7c0708b610d721aec2fa84fd0bfa1e743b686b70d7a2c44269816112f22c3c3568003136e0d1c28e843f16ae3a341a98aeb14de002c4cc83fd09f20dec22d836108f22c12746c6b70d7a060c1ad802d001a26624dbce0d136e2bec28f8e8c963f38340708b1e9d730a0c0b0848f013e036a75bc16309a6027c74f4b6596ca2d8275ac6f50e4f1f343934bdb82c62f6a759c6bb0d7210fc2e085f09d630c9406e87510de71f9c3794eaf8ea20c92722c343003a3912756caf30305389e71383249d57058c06f80891d531bcc3f386dc9c1b1af435b89791cb11cfe402873e965f38340964afb8d7a1adc280834306820cdc1d48025004e0e9c585809b027e389457d8999145229a402b80f5165d3a9e144863101be3a963f58ea38f4a1bda750c02500053a7e169812e9cff0a0c31a4a6f8d7a1adc53785251cfd29be35e86b714de2baa74ece970f353a6e1a183371cae02ea36fc6f30fce1e7a365c6cb0dbd1e5e36787969d331f1474bc8050e153a5608880029d2703844e04e9188e610922eec5dd0d72)) (q (ReplayFast.packedGroup 6 0x1b845f5852714ee004436746e18d721adc35d8b13008213f422a8b03067a0cdc2e7825515651b265b08b5116ca10b45ab85c51b2901fe37187590ee900e635c86b70d762c4c03680390a4a149c5768a770e16004400789c11336058c144848f07fe1b2435b86b900da1aec58980390a4a2bb42938a77001e266c00889c10a0213f429183a106860cdc014807f0dc202740a08a2b0056027c54b817f15651b8601486b90d6e1aec589804112fe18bc51587f7005a2a5c57a817f06a62acc05f8b030b9e2d82317c343066e395a03fc02900da1adc35c86bb162600e42928aed0a4e29dc007899b0022270428084fd0a460e844bf807f03f23a6c01486b90d6e0d0419b835314cd07e602086b90d6e0cf419b8b6104b62d0c5598239169901fe02086b90d6e0d0c19e8337013a050412d8a2b013e2aca01cc6b90d6e1aec5898039133200e4385807f073613c435b86b90f12266c0b281f90f4a1b8404380890c5e1f443ac872b0f961f343f486f70d762c4c3568a6914ee00440dd89c1091e037c31a809d0fc918be014806d0d721adc35685010b5228d43178bc694d300a435c86b70a020d0419b81a902e60f1c533c1d715ea00bc54b41f98d6e1ae43c4899b007201fc1cd84f10e161aec589806d0d5a1ca43e785a90ae607e40c681b514ee0a1c0d347898d721adc4bf83430a020d0404d8a670f12399c54b4a678d721adc4bf876d8076000a279c0a1099a2f6a278c0410d721adc35d8b1300da0d0c28084fd068213cc27883ff07ee266c57a809b001e00340238045005229dc4e08a9714560a1c1678bdb01421db203fc0390e1601b435c86b70d5a0d0c28084fd06822cdc1d08bd5146a01fc2d483ff07ee266c57a83c3013501fe01c804117d61c2c35c86b70d762c4c19e83370f961f443e687590e5601fc4e0801114ee0a1c0d4817301c228a65ad825b047a2aca03fc6f516321ae435b86bb00fe2c4a385c06d0d721adc107821114ee003c4cd403980821ae435b86bb162601b43568aed07f6122c01c89c101c228a45f58b3717aa2d6c385837f0ee61e943e78a350b5236141088a770016266a51ac6b90d6e14042b983cb07d22bf2385c0410d721adc27e834708661c2a514c6b70d7200e44e080e10d762c4c576848b00da0fec02086bd0d5a0cf419b854b036a06ec005825b13362acc108828303f215cc2d485430f9614643e687e51cf907e62808341065e07e201cc6b90d6e25fc06a80150072000a3f2c0410d721adc35d8b1309fa0cf419b825b08aa2acc2e78b02807314041a0834301361ae435b803b00722bcc57a476d813a1c2e22a8b0283f30fa40fc870a8ed707e4554470b8d721adc57e806d155215f435c86b715fa1af455485a100b22ce22f7c7cf0bbb1e94370423f84220ffc0424041847e148c2f780410b921ae435b86bb16261af43568343066e17743b68141145628a44e08289091e18d43f287e70dba1dac0b0806d0d721adc1a083371336004c10883ff03761c2a514c23f0bde39823b6c23f0bde1ae435b876d1cc227023b6c029047e148c2e486b90d6e1aec589806d0d5a058c144848f0c6a1f943f386dd0eda39444cd476d8d7608fc2ee85ef0d7a1dae00785448e17022401581d7152d1b3e35b86b9138225fc1a184fd066e3a1c09e8a2b01422c0c22784730006391406645dd8d7608fc2f786bd0a8508fe19b8041068608fc0a0813d003e27ba11fc6b70d7228ac0b086bb162601b42ee8289091e1b3c292852715da29dc007823f133600a410883ff0d911b3e35c86b70d762c4c2ee848f051228d4515462f877a0f1c57a45dd8c5e1ae435b8a2b02c201042e486bb162601b4356850109fa27042ee83a1001a004411f899b14ee00a410883ff0a4e0a1c04486cf0dc211cc3d28b070fd639ba2eec6b70d721aec58985dd00d91b3e35c86b709fa113c5148b028c5f1adc35c8a2b02c201042e486bb162601b435683470eda18bc57683fb0a4a122c5ad8be10d9e0dfc18c832104fa0a1c144876b0ee61dbc55e8a77138220143d287e700161c2c3f586dd1336031c061862d01122c1c535812108b6053a317c6b70d7228ac35c86b70d762c4c3178999850e0a2453b8011138118be1c3876d0082172435c86b70d762c4c03686ad0c5e27042478a670a4e29dc007899b04220ffc534863114de2bd41a98b0301422d5c4cc8b5494df058401686c894d301b41ff82110d721adc35d8b13091e05843f287eb0fce1e9436e86f70112037c01680a115ea0d4c5814a678d721adc35d8b130c5e27042478a3582c2172435686350fd61e9437b80dc8c5f0e1c3b681610bde172435c86b70d762c4c03686ad001a00444cd8a7704220ffc2938be117aa26645f7862f0b7a1f942f887e706a61b7457a802d0111266635c86b709fa17f422e8479160d1b3e1fd8525091638e22f7c6b90d6e147c2f78e63152d17be35b86b90d9e01044bf8343066e3a24367851f0a2e070c010804b0d721adc51589990bde2acc02086bb162601b451a8aed0a4a2dec5ad8175013e29dc00589c0946b147c28b86b90d6e1aec589806d001e266453b85ef0a4e2acc0ba8b7a8f131ae435b806d0ace2bd2367c51d0d9e1e2475649998d721aec28b851d0d6e2c4c036850109fa26642858e910a2e147402086b90d6e1aec589806d09fa113c5818a290a4a) (ReplayFast.packedGroup 6 0x1de63e687788f1f1f9c3c7476f8fce1dba3c9c7f90f251d163fc87448f6f1f0c3ea46fd8f861bf2374c7c30dd11ed63ed87bc8da71f6c36947b18fe21eda3d3c7ef0fa51e863f787b48a0f1ec428344f98f4e13e23cfc7a109f11e763cf84f88f371e7427c47558f3613e2192c75506491d4e3a98324829f057c0a7415182be05420a5c15f0295021e0b2808682a7057c0a94a778ab229da343c6b90d0d1c5635c87148e2f05b438b46f782da1bda54bc16f1c3908fe0b2823e952b05a47164805852637ca3b0c76115f104f60b4813c813705b404d413b82d204ea09cc169027104fe0b4813e8b731af42dc45b78d7a16da2dac6bd0b6916ce35e85b28fe71ad46c2419982e20662345c6b90d15191e35d8646833705c40cd419d82e206720cbc171032d1aae35b86aa8c8b1aec32246438d76190a320c6bb0c81061e0b78186831305bc0c4418582de06120c5c16f0315056e0b3815a8d531adc35446a78d6e1a9a352c6b70d491a2635c86888d0b1ae434246838d721a0a3e0c2e31c151d460d383250ea21c963f387248eaf0c9427c8e110ead1d363a683248f5b0c943ac87568f13055403a43e787ce0dd23c2c5071b3a1ec43d687990fb61e143f98789083d1ece01187b283f7141c6c587c083eb07d419581fa8b13154c2c4472f900a1cba3dfc4570fed1eae28387ab0fe21efc70b47e58d761adc30e825d0fc92a3e34785a700d92a2e0038b388fcb141c3d88d9d0f321dd43f240418d721adc0204a7d8cea2faa53cc1551c6d29de35c86b7097a170c3334a75894e0a7c6db460b8c4e182a3c8c7790f9a1e42537c4b9076929ae35c86b7096e199a3eec7c30fb929a65dd8ba708ba2e82533c675007128d635e86b900da2c243268ad89457154c33a8d990cae376c3d64a298fb61f024f7c5530d1e19624ccc377033e152a32cc6590d831b043f94621933218824e0c15501a5266e3b086bd0d6e2b342bd8ad0933309746ce47f78f5e107a3f2c785083d1f2e5dd8341065e0cf419b8b871cee37ba2c4c68f0b111ece0aa807a8f531fc43df47978f66141a3c4c6050cb11dd6329865100711dce3258a828ee31594564476d86f20d323b5ca810c9a2a3a3b0c5810afa01b2395c05700b228e206fc16101420a1406f45d98bb217a428a4717843a026a076c0ed017d1c5617386888e17102428245a98d6a16a237bc41101351a1e2f686868dc71ae414b85e30c8505060b481408dbf146455646cf8926100c28246c98a7614f400b46c789f23a740a9437b890a0d241bd46ad829e12cc3cb87148c5f059401684d1025d13c60b082cf005604ba1a1c239047a32520fcc5c10886109a06dc4f90dbe036a01cc039004a27ba020c5c30cd100e601c86c707221b1c1a1803900821ae435b86bb162601b427e833d066e13c412d86cf1566149c53b8387002207e422a89c101462c0a278c6c70d721adc35d8b1300da1ab42938a7700720e1c35b86b9001e266c04e870b09e21aec3178b128d5b027436386b90d6e3a4c35c86b70d762c4c2478039070e13c435c86b70d762c4c144834316f62c641bb803900da1ab406f870b070e1bdc5e587a50e521f3c2d485730d9236640c687b10f52069c3cc87ef0ec21c5c1a6856702f11b1e1a1803906c21ae435b86bb162601b457683fb0a4a122c1be87710f9a1bd43638b190d9e027437189c10512037a371c6b70d720d0c03686bb16262bb429286c701c21b3e0208beb16f61ae435b833d066e28a2363c06d0d721adc57683fb0d762c4c245803906c214941be87730f4a1fac1a180410d7a1ab419e83370a861464363825b0fca39fc55946c78d761af401c85430a321ae435b8373008225fc27e8473089a038405d8e0300050d0e363809d02e61ae435b86bb162601b41a1870b0d9e003c0068a771382149c14386e102c6123c75a80de8d9f0d0c01c838709e21c2c363809d0d721adc35d8b1300da266c367852714ee18be00889c10512123c75580290d721adc4bf85010c5e0f1c515802d15e91b3e35b86b9133605941a18039070e13c438586c7013a05cc35d8b1300da1ab436785730b521f2c3e887cd0eb21bd439586e114ee00444e082891d091b8614381a88d9f00e41a183910d8e1b240d680e100251b265f48b370d721adc1a0832f0d9e2e2a1a1c03906c21ae435b86bb162601b43568341065e2bb41fd852509160df43b987a50f9e1b2459b83431336005c10881ad0b522e2c2b986cf83ba1daa1a1c6c90d721adc576897f068614041a0809b0dc61b3c37046e380721b8c1b946e180da1ae435b86bb1626149402084fd179611343708b028dc711cc01c46e18d721adc4bf83490eda2bd2364c6bd0d76394a363c1730072010435c86b70d762c4c4bf806d068614041a086c71336026c3648aed0a4a397c37086cf8a421db41ad46c980821ae435b86bb162601b41c38391001e1b8453b852717d51b1e01c80410d721adc35d8b1300da0d0c27e83370d92050451586c7070e0e4422a86e116062fac5b08b2b014a149c0158ab314ee05fc54b46c78d721adc19b83430d920504515806d00fa1aec589897f15da005c29281bb1caa1b1a364c06d07fe08440b2803906c21ae435b86bb162600a404486e30eb21dd43648aed0a4a122c1be46c98072010435c86b70d762c4c03684fd070e0e4422a8b030d92))) (q (q (ReplayFast.packedGroup 6 0x15c635689e90ee61eec324854f0a1213f41a0833d066e0cbc28c85170a3611345e48be316f219d42b88e71076e0ef46d482b9164a38c40be84bf16ae08c409880c08f771ed46cd47738f761dcc4f4854f0f7e192c5b547bf8a161adc35d87bf0c351dce4f4850b0d6e1aec3dd861b08ae153c28483b70572129c3fb42b98c921ae41a08337065e0ecc01380210572074c3b587750ee51eee4f486490d5a142435c8341066e0cbc3dd83b713321a3c5f28a7d0766009c01082b916e2074c258876a94fb19243dd899917ca1a3c35c84fd06820cdc25f8a7d17ee19d453f85190a362f44226842d039e2a3253fc54f17de169c5b64a7d8a1a14745e883bd1d0e2cb24ccc06d0ac600e23ddc54f0d7a1aec3dd868f007219d453385190a2e146c5e78b7f1ce236a46cb817913320d32533c06d0b4e153c35d86b914ce147428f8bcb16f639c46d48d9702fa0d44118842b0be9299e03680390b4e29f23ddc54f1ce2394c3dd8bef0ae2145c33a8bf693d31adc35c850b0a1227a43338bc093d31ab428585090d721adc19b832f13d236ec25f49e98a1a39524cdc02500f51e666cb83508ee32ecc73d877100da145c2d38bac8ee32f0473d8a67176d1ab62848a6b06820cdc19786ad1b9a1e6471a82b907561dc40fb899b15162f5a4cdc99b15311dc62868ea08d5b142453584170a1a1af435c8501066e0cbc75e8473056a000c013802500420e9c1d683ab1c2a056c70d813f1d5a1ab459185211646146c1d58337065e0ad435e86b90ee22b8456c8d81157e192c5e946ad94fe2a0c4f48a811462133c26c864b01ea0bfc356477187560cdc19782b50d72159c3b84abf87560cdc19782b50d7a1ae45618ac50ac62afa75ec50d0a1610a41d680029d7719f43ab4b35800e2cd275cc67517813ad6721834e9d671ec46c94ea782e21452591cb77038a2c8a74fc23915393a76063819a9d3706b400c4b2f82c20b3c0188b2e96d72dac2b84e9582fe073a745c1c1002d2e4e11e817a8b131aec35c85bd0be210ac5d38e8b172507ee0fd85889cf739ec5d94a778d7a1adc1a0832f03e607c41f2859a80830cdc197804114ee0aca749c6270c0d29ae2e38a6a9d231af435b83e10b3529be22b8a6e9713067c0d0819917113a36475857911c93a2674b81529d0b39343cd4e838a862eb23adc75b069d36962bc8aa4953b36941154a99953a2a6273fc47706e92a7635e86b7153a2a825f9c47706e52f9e5f9837497cb2f943478be69cf72f043478bba953b15e454e4bf3874e000a5efcbbb175a1a3c73d87ca97a72f7c5e9837917e539f63bc880a9cef0de471e4e758b321aaa190c1650f3e1e7436586f3010e0c847274e6f8136088400c4e63827604fc16f80be9cc33a840ad4e5f85c6074a72ec1f503ee08540cd4e57861e056a729c5a716d615ba728c5c70976109a297c6270a5d39161848e3f851e09ca71cc37706e538de33f8e4d1c3138b612e819a9c570c141594e2989761f326aac0091aa92c9e16e821306892c965938b250689375e1e98dd70b5138962df85ed0cdd38760dd851b030d385e21685d49c2309841154e0d881616ea705c4790199380e2168c809bf7087c2db4df781c202fa6f9c1af0331378e703869a9bb3115c1b74245848a396a6eac457083536ae28d81bb0722151a6ccc41b06ee115c1b94d958c4a17c26c5c669061a1aaa6c2c6710cce0b6c3454beb8522190a5f4c04d05c6073a5edc38717ab11cc1b94bc7813e393a5c5c5470a860a6c3214b6f8cde1a2c19386aa96db15b45b5c7bb1ce12d9628e835a955310fc21247cd8b8e10a2046c08d00950ac612385f6803f007c09887cd022e02ec06082af0562059c5544b618aaa2ce25adc40b0b6d2d5620285b696a306d40cc4b4d8aaa1b6a298c5a70a612d0e218841a967316fc5064b37873637f236bc6d70ec52cae10b81f296530e041b8466d870a0dc2335c66d0a1e19aa58fc39106e12c76389832496331c4c3a34b1387220dca588c7790f3d2c3e215835e961712543214b0984e60a3c0664b07870e0dca582c0e100312c0e1c38370960309740cf819a95fb189c2e947db8fb6141a57dc1ad03352be60d6818695db0abc5764af58b7e1554338866f0d421a041a24af3847608aa576c2b106892bae25180be8fc71f8c726867e835707940d5819895c706b40c24adf835a0662568c405044616ea0bbc19f02ed1f9e22b87e683db07b40cc4acd85ca1a2a556c23715592b26218823b1b692af61bb83c906e12ace21787d4956308e4556cdab04552aa614a83448db716fc36d4a6f885a106a3fcc0e101751fc6366880c8fdf0ddc1b847e787920dd23edcdbd08351f566e2841a8fa705bc2df8dd88f9b007c098811a8f87183420f868d094e19c2356c15f0d591ef63598ea68f4b05846f144f3891213ca040c4cd01011e660138a6e81bf122406f473d8d661cf21bdc3f506f51d660b08e9e8e971aec6fd46358d6618d2319c6b30c6518b6359862c825b0584096412b82c204aa094c161025104be0b0812e8d331abc34c469b8d5e1a6a34bc6af0d2d020e0b280828c631acc318408982ca0222042c165010903660b180d881af058c06b40dd82c6037233fc6b10cfd1d263ac87488e271e94389473b8e961cea376c74b0dd91b5e3a586d68dff1e6437f46eb8f321baa36ac7990da9) (ReplayFast.packedGroup 6 0x5ac4db4b778c6e17ca5b8c67516d504ae095814f1d2e1c025b6ce4f0de63aba5abc2d30cfd2a662038a98966b0a4c145819a965b12c420f41d580260064208871683a3074419981d4964f0ce4198828b03a60612592c0190026124c591c41103052bfe10883ff0b512bd618785910d552bb6144848f01ba3aa40434ae7892611e2572c05505f6054a570c2890c612b46258841c839712642488372839307240e58176959f106c6e1834e95930c3430c86aa8d0f0b843434ac7804a0f8c1d84ac5946a16e4561c413002d2afe2ab83e507612ade136819c954b06b428d8df303122be40cd8309051600e2551ca9f00261bdc74d4aa18626056a54fc28f03351cb628f872c9533085c035809a95230c4473a4a8f8cd619c42df868a950b0dc43ba837494ef19d42ea4a6b9d0a19fa534c1b9031128d620785b8945706b40c382dd0311285e23b80ce937b0a64065499986f20d3a3ebc4b70f991f2e20982250b6d1dd624982b887070e0c0c1476984360b5c0bb476182da05ac0d680128e9711344f0844e8e83103c2d947238922060a385c69f0c351b3e2ce85a315a20662362c4b707651af6171813c8d7718545f546b9892a191227bc4ef09ea13dc32682f31c6d1ade23a85c508491a4e14d874a84ef0bb413b8e188c430a0c2e686308beb0c3430c86a68bb70b94344458d8926128406745878b1a16da2b8c5bb0b6e143e34485550a0b2ce434543ab826e02e21a5c6df08a90d1625186468683176c1708515066f1554344432f8a1a151201cc039164d007e01c801e857b00e457a42bb80722bb215cc0390e15096601c86ce84af00e470f4183807214120bbc039068901b615d83270579010612c833104ad00e601c8041094e0cdc19786b90d6e19ac1598027137a01b2020c0390ab229ac5d3804102ee29a45d0841f0f0636b42a78bb31b9e0f9459a4177807201b42df85130ab229ac5d382b915322ecc2a785071b7a107c20e84570856372c5f3835e80db00e42ac86b90d6e0cdc19786670cd212f415940418072156402040398306143c01c8e910b0e373201ccbb3178215443cb85070e4236f431083ab007201b435d86b90b4e15941a0842b0bea08c40c185bd17820ae435e86bb17be2eb45bb81770a890d061d5806d007215942d38337065e060c31082b50b7a15c45e086b706822f7c0e7841d150a129c1a546918c062b9a310cbb707563ae401c43ab978215443d78571030639ec2de8bc1075619d45e2864b0c9a154435d86b7083e115c31043ab83061a441d5802713791a465e08bb30d261a4419b832f1cf60ad435e86b906822b842bd8579153e2b3c0f981f7031a014c0388a5304e21ae435d8ae50bfa2adc13e826702a61c4c3a045718ae2060c5d385c51cf515c65d381830b8200e42b88bc08b131eec532450181ea282a27eca9f1542192c54d434b8d6e1dd43268a908327175420e8dbd0fad060e0c18192867b0edc5b5419395460ae435e86b70a2a05c453b859d1765060e5e08193067a19d4325806d1332060c2d3856505721af435d86b909fa2edc5d685f10be6150c215823106ee0d4c5cc834b16ee39945ef8769089d0cf65e081930eea1af435c8337065e00e419e857b056a2b8219ec573007239ec15c86bd0d761ae41a0832f0a0207cc55285a7067a3a0a280c5730072162473d433d8d6e1aec30d857306820cf419b832f03e62e1c280800906da2e822c4cbc103261dd42a882b90d7a1aec35c86b7066e0cbc30e825d056a2a7c57081950b4e15146ce8bc28a031d8428041938ae62f0435d86b7066e0cbc15a85890cea00e473d861b0c3a28ac1d58457178215443cb85070d8a1c8c6de8193146a12e46c4419384ba115c01c82b90d7a1aec1a0833d066e0cbc2d3857b0af22eb42a28543033e0ddc0c9836b170e2e840ca836d0a0116262b98bc10572162473d8bbb0f962a3c50b8bac8b132edc15c87690b112a8e2ab8bb294e329c41a74a998aae3a42545c3e307692a0e45988af0aca2262401c4e705fe200a53fc2ff0d35296621687d48f6308ec54e45319b261ec42984a3384ba115c5644a13942629640798ac6946312ec08b49c5938a28cc07b8a3094fb14442898667022619a2533c08b002914ce0cf8532830726640c149e98512123c31987ef8b521f9673487e88f13008c3c447bf88ee09ca3ddcadd01e6289203fc07f06f91e666d4817a8ee7383c3ce47718fde0d3a356c73704550ae628486bd0d6e0ae4748859b0b0f0f9459a8ba085730ae45d9456d8a5205e215cc6ad174e0ae42a785090ada169c2c38d8f0f6a15ac1db87710ee6147c3cc47738a12153c15c85870ada169c6c787b50ad60edc3b886ad0ee61e6659180210766129c3df47738d721af427e8521089a372c57f477193d219242b987708b0f27a42b686490ae61dc42d3806d0c96153c3df456d93d22eb428b856d0ae319d45db456d93d200e43478bad0a2e13f43568519089a0ae42a786bd0d7215b45fb8bd1085a2bfc73885670f3115b64f4854f0a161aec35b8341067a0cdc197861b08ae1f946f7450180721af435c8da515450ae64f482b91332299c15c89990306143428085191cb20f1a15cc6ad13d21dcc3dd86490a9e14242b88be10b4e15bc2b683b70cea0ae45f184bf0a3e009c5bc83b10792363c7388a291b52161c0bc81d91711)) (q (ReplayFast.packedGroup 6 0x27640ae832d0f5a1d343f6877b0fa21cbc31985fd0d5615cc56a8ddf1442163c2c88a1913ea139402b83d3001207822adc6730512123c33b866b0d6205a40b6898d02ba140c19f832d0b76288410883ff0f5a0c943f685dd1d46156c3198ddf0bfa15cc355455b8ce619ac0b4833f0a0616ec5108525141e20043f6816d131a0ffc24782890d62059c4ec826502ba158c2ad8a130cf619fc27c85cb0b9a051c3cb823f1c9e1bb46d8467b891e13fc0b48503065a19ec2658ae1143617f41a986ab078e0e8401083e1174d19de358816902da26340b389d904ca0574281833f065a19dc35381c709ce282429185bb144208442d38de29413059c0b489d909ce1ac40b6898d02ba2824510821107fe1eb43ab87ed0cf618d2504c16702d2276427386b102da26340ae8503067e16dc2b9869b101220344078e0f0f5a18d4101867b13ea1b342c983f3143119de358816902da2634132816702ba140c2fe86770a4618cc3f087ed1c0a1eb41048203042227ac4fa8a211bf616442b98697038d19de2fe82650d6205a40b6898d02ba140c19f85bb17e2288410885270aca1eb44f289eb0fda18c431085c9100a27e2190c2c70d6219cc0b3816913b20bc40b6898d0ed6099427f833b02ba140c19f83210cd6071c27e85bb0c8a191c5f88a210bfa17242d382110d2e201c4078e4d0f5a19fc14084cb13f2179c50d44fd82da05ac27e8541002513f60b6816b002912be6e1853b00350c8633984ff06760cb419086ab0d4e190c2aa85bf0cdd0c860b3816b095d09960b3832d02d6192419086a704ca12be309861101a112ae3ce82a38f1e1182132c321066a1924344816702d2099415180f901ee19444ef42a38c920cb435385fd0d5205b40b489f1054612ac27e80f513160ffc1f98a070b1e27fa255c31d091e0a2419a86490d12140435884af095605b40ae81690a060cfc2c486cd0a461fac2dd86310cee1d5c33c80f513160844503467982da059c4c78211149d0a8e19a86490d12140418e832d0d521a9c2fe8679054527c60b3816914a203d4504450182ce05a4280467982da05a427e80f505f6262c4f983ff0b22281a27ec16d02ce263c1ff83f3149e163c523431d82ce05a40b5899f01ea26aa151c319063a12bc255815d091e1b343f584fc84cb192419683210d4e17f419a868902da059c0ae8503067e05ac13285bb143e0a8c526899515ba26d456d8ad90d620b4c144848f042219e44cb86f90f5a0514152c23f0242393a151c16d02ce057415182a50ed603cc5318a65132627c45304a1f82da05740b4816b140a2894511898d1342288415182a513e31ac4144848f04221eb433cc7ed09fb19d431842658c920cb419086a70bfa1aa419a868902ce05a429184fd054e0a8c152867904ca288c0798a6284cb1dac2fe816d02ba05a43598289091e18cc3f087e90fda1cfc73487ad19b616246dd80f309ca13844c68a19143e099410185990c3227c26ddc57302da059c4c98aff040629842c88a3899b715cc0b6816715aa03cc4c98aff07e629842c78a5a95ab15cc0b68169131a2bfc1f98a210b1e286233cc3350c921a240b381690ee619e4512477381e6134c532476b82ce05a40b589ad01e626822c4c6b30512123c3b9863289fb15cc0b6816702ba05a40b58a4d132a2b7450289b515b61ac42698289091e18cc3f487eb1cd22bfc56c858f159613941f986cc86430cd4324868902da059c0ae81690a060cfc0b581c70d5e162466d8a4d132a2b7450289b509ce134c6dd8ad50412084410682030ed62b6453684fd1bf616ec29e853f0b262b6c5608acb091e0ff402b879f06421b2c090808295ab05a450283350c921a2456e84d305a6059c52684e705fe05ac4da816d132a1abc0ae8503067e2b543d6880f0fda37942fe8dcb15b216ec2918dcd15b614ec56083fd091a1d5a6e6c3350c921a2456e816b136a123c33a86349b9705743d687d102d626d40b6899509fe0cec1ff8aff0eae148c247864515b52b560b38a4d09ce0bfc0b589b502da265435784ff06760574142827b05120a045368ab515b62aac6e18ad907fe372c3228bd70bfa18545698de515aa11f43f84dcb8a4615042d48ac10f9e12343664dc38a060cfc29e85ba9b770cd4324868902ce05a40e3858919b6281456e82d3149a139c17f816d132a1abc281833f0ae616dc56c857b04220ffc27e816b136a05b44ca8167149a057419f832d03e607dc0298d89156a065453682851b4b021c6cfc6cb0ea5366e3a6873f04cd362613d8b1d963a054a6c0c47704e203422c4c16702d2194c326858899b7059c0b4864b0a0314045294c77866a0cfc0e74bf788ba2d0a5f7c1cb03052f9e5f38c77085e336a5f3c42d086231c25f2c16102ca057c4c4800d139d2f8e17380b302812f863538b610d552f7e024814097af0a5c2f3864697a711140c14bd186e6100c1ba455f8abe175238bc2dd04a1168638b8407082616825e7cb2d096238025e5c3b308020ed25e4c52108820d7a5e2c42b01812f0e0e888c0978310b457e4bbb8802171c3e68723084d2ede21c8dfc976710bc20e4bad8a9e39c25d3c55707692e860e281788f7f0cec0b3832d02d6032c3df80cc97331a7c2cd4b898a9e394a5c3c4570199064e33a819296ff067c2a44b7b82da059c1f1807496f308dc6cf49b782ce) (ReplayFast.packedGroup 6 0x123c0a241df82d2218c19a84c50982282c50081498bb21a2a0a2c16d02d2262c1ff82110d6a057427c8997010d048e0b6816901be03d44c58863063a059c18d82ff028a0bec17b81c713e627ec4c689e5140e27c41ff8aec81bf059c0b481df149a048c56c80df05fe0bec0e3898d1535037e0b481df140a059c52689210a060cfc0918ad90b6e16ec09287bb05a6134c2b9816b136a037c56d848f051207840b6899504ca05740a481c709ce1a6c406880f0d9a1eb41f982031596164c54d41498a060cfc2db816d132a059c526815d131a163c54d8acb040613941f98756828f139c53f41278fc618d2092c3350a1d048e0b581df136a037c56d848f051207840b48a0502da26540b38a4d02ba08441ff8147024a048c0938eaa828f05ac4da816d132a059c526814515d904960a383ff04221d5c19281251d46393a0a3c2110292051c19285dd1d460a9206fc1e103be24840b589b502d228140b6899502ce293413284ff0676057419a858701be0a1413d828114da2ad45558dc313ca2b640e383ff09ce0c6434586430d261eec2fe8ac109a61234401431982d626d40b48a0502ce29340ae85c90bce178c56987bb099a122453541e183be24840b38a4d04ca05a419a8503067e1ad435786b116362b640e387bb0cb614142dd40df83be19ec2c381e102d626d40b48a0502da26540b38a4d04ca13fc19d815d066a0cfc1928e191d5e177475184eb1c9a1c9456084f514da037c56983190d16191c3dd85230a7606a456c817307fe15940448a810052075a27ac1df0cf6161c0f0826509e919ee4908167149a05a417f82f7038e279455a458782d2077c5028167149a0cd416582d315561b8c3dd44f582d626d40b48a0502da26540b38a4d09fe05741928e191d4639342758ac10d260c64569848913b113ae75185dd091a1dea18cc5c90bc21eec269867e83c305b44ca820d042229b46e18ad883bf09940b6816702ba05a43b581df01e60b144c9888f03c213ac27a84ef0912120c246848f14ba297c52b8a630632156c0e385870cf61eb41068211145e21bc530467b89fe059c1428281145e28f42f386928b0f13fc19d8167101e200434c85fd0c8617242f089ea8ab713fc19d832d0c2219145f086428633059c447816905da0bcc52089e5038d07860b381df01e6223c0b68993058a1dac132833b02ba05a419a81e1145e08341428319038e161c53086b507fe156c1768a4113ca298c293867b1d56022404e809f0dba28f470787250c6a1b842e4817304b519ee142820d02ce05a419a833f005200ac09089c51c9e075c37a81730e4e1b822adc285041a0c942ad85dd0cf5161e0b6816713260574281833f0b6e163c4c68a5b00f228e41f9872b05de2c546d243198ed60a140b6816701e6264c10682c502ba140c19f86af05e6156c3d683250242203c2ee808909da0ffc34d8a610ae616da0f0c16703be03cc447816d13261dac132815d02d20cd40f08587063209ec14482811482298c51e8dc314c20ffc4f281c70d2a17f430a8a5f09be1a6440686cd0ee61b8e2f1868a8d2b059c0b480f3111e27940e3816d13260ffc16284ff06760574371864517d61dcc532866b0a4617245fc867f0ffa1ffc73486cd0d2a2bfa4f2c4ff06760cb4309864517c22faa2c3c1df01e6059c13281690b0e0bbc17682f3147229040e3819513ca27d419d832d04e527d634f8bbe93cb0cfc19681f2931b140c19f85910b6d161e0ef80f303c205b40b3899304ca05740b483350a060cfc4c68203042228e453085870b6e21bc2b985930b22295c52d81c7151e0ff427186890d361dcc3f8498d83be03cc0f0816d02ce264c162876b04ca13fc0ae87ad1d5e0c9440086f30bba1dec52b89e5147a263453186930b92178c3b989eb8cfe29924c6c1df01e6059c4f28a3d0ed605b44c9815d03c20b1475786f3064a17743bd8a5710de29843d68801066a263434585ed13b229724f2c15d03be03cc0f082c51d5e1bcc5e3876a93b30284727498d83be0b14079826502ce05a419a833f0ee6299433f85cd0aca28f474a89c490df140c19f853f0b751dee1fe872f9c9e19ee090808883c3059c35a86b314c2370c53141df8ed605b40b3815d02d20cd40b589d9131a0bc40f08a250d16077c2f185e113f202f450d82c10502028c2448b170ab627946e18a2104222db22adc20d16d9077e19a816903c22894344868b0b7e059c4ec82f110de1dac281833f14460a24247855b0b76288433d865b03be0b044fc85eb0a29077e0b4816d131a0ffc108848f05121acc2e4816713b2057419687ad0e9a0c943f6872f0bba18d457085270bfa279435589eb03be015402b89f51cea28620efc57302ce05a44ec815d1b12077c4fe877b13e927ae0b4816d131a059c4ec8147010d1dee19d833f032a1f4c0e0467b82d20cfc28181e1144a1dac5118289091e156c2dd8a21066a1a2434585bf0ce2155433bcbb10b4e2eaa2adc16914461acc19a86890d1617240b389d905e205b44c6886f02ba140c19f852316c2145c31a85b70fda288410887ad05860b044f589f91d2a1512190c32d0cb6289c5f041e182ce05a44ec82f102da26343b585030ce60b1c1908a230512123c33b866b0ab6148c0f08209040608444f589f5144216446fd41e18ce619ac24782890d6205a40b6898d02ce)))) (q (q (q (ReplayFast.packedGroup 6 0x2e32091c0df00f203dc07c816702d2140c19f85b70246136426b81c70b1e274a091c0df00f203e407b817f0246059c0b488570a060cfc2db85bb024a277c16384c50d62148c0b6816b04ca057436684f90f3a1ffc39486f90ede19fc0c089cf06fe0d1c0d489dd1b86006a0d4c5c902ce05ac0b4899d09fe0a242e58e4f157627520c0c5c902fe059c0b488570a060cfc2db85bb024a277c291816d131205ac4ce833b066a06a443789dd13860a242e6820d0dc227247278173013a096a0bfc16702d605a44ce848d091e273c0d489dc824701e40b380df01f203dc0b488570a060cfc2db85bb024a277c16386b10ae605b44c4816b133a09940ae84ed07e60ff44e989cf03ae164c0d481c7138e277417982030512378a03cc0df04ca05b40b3815d02d20cd4281833f063a01e44e6898f11060c6409189f1051205fc27683ff07e6293c52385b703ae164c2b88573038e28dc28082fd04060b4c6f1417f81be0c7409189f1091e0a2418c816702d201e44e684c702da263c132815d0a060cfc0bf81c709b21b3427c880d03be16dc2b9869b063606020efc0df063a048c4f8848f02ba059c0b48079139a131c18c817f038e13641a9417f81be0c7409189f1091e0a2418c816702d201e44e684c702da263c0ae8503067e05fc27c81df0b6e0a920efc31901be0c7409189f1091e059c0b48079139a131c0ae817f09f21be44cb86cd0fd60a24441816d131e140c19f8321148e12b42dd898d0a46049451b86350a02080c02c85cb0ef6021452481df148512b60b380790632037c18e812313e2123c0b489cd098e05740bf835389f20a240b682a5131d0c8618c80df063a048c4f8848f02ce05a403c89cd098e05740bf84f9051205b44c781d7054b19e40c0c6f9132e1cba0bfc0df024627c40b3816900f227342638883063a099419a833f065a135425684d71496291c0eb8a4f02fe0a942ca83e102921a243538bf10a02159430b8527138a14545168181039d052634f84ff066a11e42e3866f0292109a152c48f02ce220c0b489cd066a0cb435586a90bfa185c2ac866f0a2a1a2c2f585c90bd228ec5708a49013e392a0bfc07902ce037c26b8a4703ae13545258883066a0cb40bf86ab0d52185c2ac8a270d1619ba0bfc52300f219e40b38a4f01be0c7409189f1091e0a240b489cd098e220c0b6898f04ca15cc0928aff0a021f3c16985dd024e172c2e685630aca292451d8a4502fe27120ebc503067e163c2db41238632059c03c888301be05a40eb82a50246135426c8a4b0ab6071a18cc16700f2220c1328169066a140c19f86b50d5e1ac458d8a4f038e294c2dd83210d150a960b38079110605a44e680df063a13fc19d8489090612345248a4b1486156c0e381a90cf2077c15286450c8e2f5c30a85e1147628fc28082cd013e0a0417c87a4854b06a433c8167149e075c0b6898f067e0cb42918541145a0a1404486dd0bba1c943e781a70b5206342b9857b03e628da0efc16702da263c0b489cd0a0600a401683f9148906a6281833f0351075e0b3816d131e140c19f83ff07fa293c52181a98a7616ea091c0df02ce05a403c89cd098e05b44c7831d02ba140c19f86cd0f3613e43ff87291bc2265c37c8123149e16ec6e1853b145a290c10682850ef5048e06f816702d201e44e684c702da263c18e826509fe0cec19a85030b4a084409185c90d16191c28085230ac6159452289c5035229240bf8a3b05023adc3bd802907f2290a0bfc16702da263c0bf8029011105fe19a8503067e075c1e3851b02fe0d4c2a341a982ce05a44e68335067e02842e88759147600a40eb817302fe28b414281a88247059c0b489cd066a2d5c529868b0bc2178c5248a3b0502276203cc33500f2048c34481458ab22a3a091c1df02da05a406f80f51316051450383ff0422059c03c81c70d5e048c26d831d04ca0574280866b098a2fd42d38bf109fa27c4144848f0eae1b3433e87eb0c69077e0b6816901be03d44c58145140e0ffc108816700f2071c357812309b60c7413284ff0676057419a85730d36202c4068e690b52148c0f086890a021314366848f13e2077c32341e1866a155454741df8b92201c726880d02ba05a4262867f0d9a0b3424489f70bce28020a2c16702d201e40e386af024605b406f80f510c6136c18e82650a060cfc0b585b70b7615cc29181250d361404404880d101e13147078145095e27c20a2c16d02d2262c0ae8289091e18d4366867d07e61eb44ff82030b2627ca03cc12302da05a406f80f51316218c26d826509fe0cec0b3815d0a060cfc0a28a070b6e16ec4c6858f0b1604944f989ff00f2077c280820300aa0fcc59f86b10d3e2d8459e8643167627c4314862b1d7505160b480df01ea218c0b3816b028a0a940f089f0854b05b40b480f5131627cc1ff86b509b60c740ae848f054a1d5474b8ae4854b05a419a84c5141613ac34441458246037c07a8169065a051435586a90bfa0a944f88319098a282c275c65b03bd0c6606f831d091e0a240b6816901ea262c1ff82110d6a048c26d815d066a0cfc2c487570d9a149c3f589e30c621724345850113da0b3474a89f6854b05a407a886302ce05ac0f0c9e50ab603420a2c16d02d203d44c583ff0d6a218c26d831d02ba165c2cc89ff00ae077c0a289f10ab6280c24186c6828b) (ReplayFast.packedGroup 6 0x278e11b86c493c3153c6934243854e2f3a0f6c1ad03d906160dc82430309276e23784f48abf10b411c855e93b30a4c0e041df885a077a2b6c5071b1e39c472187b51b5215b41a646778cee15ba4ebc27103352756201801493a70a9c2a88da693a3085c0bb49cf8a9e34ca2b6c56d0add272e216842f1941271e3458d8a938b067c53849c381c2395c06549b5876e39ca2a5cb1f036a06640cd84c50a95265e7218dbd132b36641a7498f80421e940c1898d87aa0ec24c5c21f044a013a437c4bf0769200e12982df0175200624b8493017600dc00a47fd966a05da3dec11f01fd1c6e24884548cf30b5412946578cea195a33bc7b50e35157e33c86770abd1eee1ce80168f5704343ac47a9860205da3d2c3c103051dee1c580148ee7142c3ab476b871e0dca3acc2d902791d5e23281cb08491d465e581828e9713ec22a47498d3e199a397c1b303351cae22a84248e5306d40cd470b82d605a405c454b86da1c2c1b6854b080a164c2db472782f61ab6356871c8e4b0c44354470b8432152a37cc7b70ba51b0e390873b0d851b8e3be86e19b52365c3d3817b069e14ac2e946c58e3e1ce4361c6c302f5077e11c841b03be1df46d48d9702fa15a41a846c3833e38b411546bb85da1d4227bc50b04e21a7c27b819b0c3a11bc29c829b0c8d1a6e2a78c4e8cf719ec1b9438d871a11b41b9469587c20dd2349c497017d19f6234842489fb12dc27e8bbb076919ae3b1866a8cf7115c3ed466b9c720d3a2aec6790aba157e1a887630ebe1c843db855f02f915762b0855d02fa19ac2ea46799b5a1e5c73987b70e4217542b4817c8cef15842ae817d1c2e19ae3db871c8cb70de43ad462b897e01e2314c3e106e20dd43ba83b08c2f154462a460f843207c22f5c3b1076a0edc2538dc68bd310b42178c368bb3058c6c445978a9e1eaa0f0c16303c10d2e24e834a8b2b057c40145318a9e14c22c5c4d1165d096e0b2825a870706b45514277858209da1c0c381070516260b7874a857b01e415e458782c61ef21fcc40107f116162e08aa8868308141a04571851a2c9a2adc16f178514de2aa8df484cb123c132451b89a62d5a287c51d08960d72282c55517310e5e1cb8bb68a03123c57044fd8ab21b1227bc5c31bd513d62e1870a89e70b8c5ef44eb804a2dea26dc3130d4d13663b08aa4898f127c3494345853a0d12262c4950d7512be290835a895b05bc4f0448d880e026a1fcc4fb08060d6c1ac851d08a10e96138819c86ff122c292863286a7084c0f843418afa16a2190c215061206540f8431d86720ccc128431981ba099c39f86ee854b100c1d84265851218ca12dc2c304121eb20fdce4f086e1e8c37841e1891e0a2475841df84721b0c20d41d780420eca0e3c749100106a62a981fa8303171423a842882ff1714238842882930f945d341198d1e183203cc16702d2046403c8b68828b145c31b8542824b145c31b854482471ea42c240df850213ca05ec55116e101e627f833b02da059c0ae8169066a05ac13280df00f203e407b899d1312048c4ed86b504220ffc09280bd0ae605140e381e105e61a2434d89df100e202c70284c5058e393473487550cfe16a424785c90a46191c4ee4145817a15cc092816901be01e407c816d02ce03dc4c4812313b60ffc35a885702ba0cd40a2814915fe1f3c36684c50982277c4ea86890d16196c2ec414981be01e407c80f7028a02f4092816902da059c4c4812313b60ffc35a826509fe0cec0ae83350a4605242fe869f0d12277c26282c70aca1e6c3ce89c51c9a383c33f85c90c8e27742938621138620144e441498a4605140b4816d02ce26241ff82110d6a05ac4ce84ff067619144ee82890a4a273c0b4816d02ce26240b5899d02ba140c06e86f50de61b2c3ce80890986130401489d107f2275205ec12502d2037c03c80f902da059c07b89890246276c1ff82110d6a05ac4ce885704ca13fc19d8335017a1a2c4ef84c5058e05240e3866b05e62fd42b185790b4e27444e98bf102fe120c246848f13ae273c4ee86430a6e183c1d2851482ff059c0b58169133a13fc0ae87550eae381413d82890d32272c4ee85fd17d5052619a868b065a1aac35485c30ab219ba0a2c16902ce05ac4ce88570906123c4eb855b13b902f6092816901be01e407c816d02ce03dc4c4812313b60ffc10886b502d6267442b826502ba172405e89df098a0b1c33f87ff0d9a1224241848f13aa275c4ee85e70ab627240e3828109ed02f62e4812502d2037c03c80f902da059c07b89890246276c1ff86b502d626740ae80bd0bc617b44ee89d50512123c260879d1c1e18d42918676817b0cd4344812502d2037c03c80f902ce03dc09189db028a05a40b389c9066a1a242df816d13120ffc0b5899d10ae057419686ab0cb617f428a85d90bbe275405e89dd0982028c2c485a716b9049606f807901f205a40b380f702d6267442b8335065a135426c89d7038e049435586a90c32185c4e585590a2a19bc34585e90bd627544e480bd0146089c5a5412582d2037c03c80f701f2059c42b8335024a0b1c16089df13921a2c2f58340824b01e406f80f901ee059c0b484d9038e135c4e98599138e0bbc2ca857302d6267442b84d513ae156c4ee828902da262409189db07fe0844132815d1bbe14944e7836d029217d45ee819d0012)) (q (ReplayFast.packedGroup 6 0x33a40b78cbf19ea115c58d81df19dd2c6e0b88ce902de32fc67a82390dc2201447b80010a22108458d8019033e2a241db83b2963705c4674816f197e33d411c88f709220d1c0708454900b05c467a86e105ba2e0c215843318f22c6c05f47658a1a0a4c14b85488dc305bc020817119ea1b8467580e102de01040b8856119e233a465f8cf50472000400c819f100a06fc12982df017610ac54483b700a20ef460c46e182e205bc65f8ce9047214341ae842b016a110400c8cef033e05ec38f871d1b7a1cdc20d84570ec9158616e817119ea2e0c289850d0ac20dc467686e106ba33ac1bc892f085a33bc212846903051b860b8856106e233b429182dd19d205bc65f8cf504722e0c28686e111e218f41bc86e319d518f647888f506c623e22b0c2dd02e205bc65f8cf519d208e45c185130a1a158431e8ceb06ba10ac5db8da90f4e174c57e862519ee186c7178447008231e4478852b17252ede28681710c7a33ac1ae856105ba33a467a8b830e621d9463c8af313b309744ccc0cf093a060a3b2c17119d205bc65f82390ec91b860b8816f008202d400a80190442276231ec56102e218f46768ce902de32fc67a823906f223c402086e10e621d96115825d1ba11b860b8816f197e33a411c85131b2e1b844cc842b084a33ba2b0c1710c7a33b41e482dd02de32fc67a8ce904722e0c28684570dc633ac1bc836b0eca1d9c6d48d971b2605f42b0876c8dc71c8c1ae463d85ba05c467a8b8319d205bc65f850d06e6115c2398cef0c7a33ac5f7835c8c7b08e421686e308350b7631e817105ba2edc6784bbf99da2eee0038c40976f13ec0b88b8302de32fc000851117160ec41b887a5077e33b460c81d119d607141bc88be971714340b88401080a0f541eb835b19da33cc67585a706f224d237cc1c5117d18f6000851108060e2620483b085bb0e7416e84fb17560e222a2c0010a220edc1d843898a1a2e2a16ec50d0002144416e83b707120e742a1840507610e2616e83b70002144415282dd076e000428883b102e205bc65f82dd076e14341ad8ceb0c4a33d46748239080e10142a3819f176e05ec478871d06921be216ec17119ea151431e8bbb19da0e241b88401080a0b725ddc17119ea151431e8ce902de32fc11c851117560b74204840d08022edc47888fd11ea0d8c47c86111206166c2bc8cf2976f05bc0208bb181c2005216ec17119d205bc65f8cf5047223cc4a1825305ba0b844608ae98aca251a2a2c17102de32fc67482390a1a2eac2a1854506ee0e4c0cf8ae919d52eae0008511174f10145ccc40b07610f0e1e1835a971b349c0ee8cea96f7239445b856511d12dde0b88002948710b45214b7183ba34625b6c24f1cb52da60138ca68bb30bdc2ec4801892220022cac6af0b2913f62ac84fc87070ce41c14b3b8a2e2cea56dc51715b50d061f88340947b009c51e49f1804e27c25b0c02719512d7614a82528e5b05bc3964b5785ae0aca5a5c3910a912cfe0b88559167128de3618a36967b05c47504b3b8b7a2dda597c3791ad12c9e0048ce8947b156451e49f18ab227c258dc0ef030502a60b080a8962f10bc56a40a982c602a258ac4910c3d2c0606a801895c3102c56ec2230b6d2b6e2de86370be12b660028cec95ab39c43ed8d9706cd2b4e0028c44959700146254ac1800a30f255dc28d04e52ae618986aa956b006400a822103812aae236876a8233154c08c466b885a19aa554c7811b812a8e21783e3158e0ed41db84a71b8a2eca54dccf90aa633ca547c44f0bf12816502822a932b10b44ca4a85847229fa315c78b08c50ade1968335056e18aa33bc67702f12a0671386308d5b1ab44f64a7f8d861e5a538c55114a529b607480188cd708e40ef86c308ae19aa535ca210c351f7631b81450a92088c5aa41199b5a1f7408c47fd8ec21ff2532c6fb1b1d298e6f2815314c309044074a5f8c6e186a52ec44f0bed1ff65158adf035a2be40cd818904260c243fe4039966a00e252dc3070d55263e2ac898e949b0ef41a840d181a20e945268e568c53155c3144a5783862be2529c2a71b6529461538cd0949f08ec66f4a4d9cfe034403883a494970c442cc86a8949306844f6472f84d21cba2b6c3bd038a15b2068c27108ee2fcc0cd801101a1291e0028c32948b02540bb45fb8c6617ec1be4137826e05da521c433191129061ee8182941308dc5044a19846e153c50449e39432278a51fc32b039d28f625e83b29477071436bc3bd02421b5c1a84a398a9e32322a5c54b1625287e18481f089d713ac50f4a378f0e1d8c4ca4a19885e265a33dc42f14320ddc33d4a2f876e2e22516c2a71a71289602180129447153c1de81c51ca5288630f830d0d51287e56383e315091d062da8741044a088c00b4a1b9a2e145c68d4a098f2e2a743908a0893e727cc3cb4a0f8512283a114cb0104512866217875a814f05840b180a694270994507cea501b9282e01a86d50e3d282658089ec8daf1b5c01a4a078d3e19c2502c6e50e61280e1de8e728d830ef473b448d8442123232bc4b1054e154436086569403004c37b801893ef10bc4fb49ff847636c24fec237181d069e3f981a715721f424fdc239046e323a4ccc42d133127e60e28c1893ef10b464749f58dfe1ce24f9c72113d927c625e83b493db08dc0bd49eb851609424f2c5510a0d) (ReplayFast.packedGroup 6 0x14343bf87870fb21cec116822b04ba034c303861f0c6e33c44b8893386ba24cc6758379125d25c60b880e51706000428882b90761181e0b88513084a33bc1cb81df0a1a33dc22e89710d1a136c303865d1b2925c622288f9053e077c28981710a2225ac30089670bc625a4334864d19f124ce37681710a261094677850d06ba33ac070842f18f11bb60b880e51706000428881830dda0ec415c8783881a0052376c4030cab101c00a455b928e156c2b0c56512851516072844502e22e0c28680bf11ee31e4217854481cb077c289850d02de19542f880e50bee0b84128828b052a033c0b885130a1a077c32a85f701ca05bc2f882e104a20a4c14a8b8316490396289867d088a0e5c2538171170605bc65f8cef01ca115c24b841f0efa36a40bd819f164903960ef850d0a26158412386550be20e5c376861b0cba12fc07280bb020e0332376c17101ca1bb232ac1df02e217ae24a86391265158657585f6888b077c0b88ce902de32fc118823718f2111432a844915d511160b8897119d611141cb84a7170600042888561097233bc0c1898f085617ac20e83d70f062a6c6d6456182e211140b78cbf19d208dc63c8231072e077c289850d0ac2110c25f498f82e205bc65f8ce9046e31e41188df692e305c4674844502de32fc11b8c790462077c289850d089615862fc871501811516675835d05720d7a222c17103be144c286823102de32fc674823718f215142fc85f7017e128c34080c11706158409f818302e22e0c00085110782263c22283b08ac312f41cb4545872e129c0ef81710856112c221844919d633bc6e3817117060ef42a28c19131e060c222cced07b22eea1cbc0010a220ecc0b88b830a260edc2b0842919de0e5c67b8445030610242008bd119da11744a68365126111160ef8171126611144b1c0e9019d111632a81df02e233a4289850d02de097411587391c8611142f885f705160b84128827301ca0c2c066444583be05c4215844513b124ce31f84a30ddb033c066864f861609ca1cbc1710a2615840ef8b83000214441cb8b010c35174e0038cec872f05c45c180010a22174c2b0851303be18e430f817119d2193c12e865504561cdc4998cf9072e1c54376465583be05c4674816f197e144c2868231046e17dc2248c78872f158428981df0c72187c12e868d072e05c4674822f0e6a1cdc6ed893319f2154432a493382e21a7c6dc8cf28c9f0e5c0b885130ac210a467781df170614340b7896912e210644af8933124e193c0c18639089217cc30f894f85aa27aa327c96902e210242008bd11272193c4aa493382e2144c2b081df17061434000851102de0a7c3378cf90dda192c31c85d3979638ba1cbc56103be05c45c18ce90a261434000851102de19cc2e9829f072e19bc4b18cf90dda0a9c3268ca912e6047426d864b0c72060c204840117a224cc4a7864f86c633b2325c5f30be2187c16f828b016e09422e9c67302e2144c2b0842919de0edc0ef8b83000214442e9891f0cde248420c8cf90962192c327891d195224a45e583b5023a136c1898e2f0d52163c22281cb093205146758ced1cee33c22e9c67302e2266467c89b50a26144433383070ac210a467781df0a1a27b42e9827305160a442f945d3860e077c289850d02de033c2e985f30be20b5414a80b504a1174e0b88cf71706143400084a3053a060c3228409081610345e8854719da1da422e804b0ba527b63398171133233e428985110cce15841db81df170600044f6861f160318e43a849ed83be05c4674816f0a26143412e826b0c2608bc2f985f10e720b54128842b1c86112c4ecc35119d526d628985110cce0c1c2b081df0a1a05c40b782d90566041406680d3051e095c13986130be617c405a831c93331584000864900da266408b82d9056a0c0406949998c92144c0ef850d060a0ad416a85f9085605c467481df02de32fc2a8899919d6112c5bc8c78933315444da480580da0ad418281168ddb05c46748001053e0a9c08d8ca88ac3115c1db81df02e22e0c674816f197e144c28680010a2215843768cef100a08c411b8c790a1e33ac3ea842b0bee12543a8480582e233a41db85610dda33bc22b81df0a1a0004288880519d6143c1ae8c790856106c3be87870dca1cec057822d023e0a7c08d8ca9054e03dc67c8e2511f520160b880010a2220143cb854f19e60ed41f083e5177d20162b08171076e1bb4677845702de32fc5598c790e4205ec0cf8b048ddb077c0b88ce902de32fc289842703f210ac21f8c7919d608dc1a88a890ec6067c3768b01015915860b88b830ee90e5e14f851302e2144433986510cde33e216ec77506bd077e0ef82dd09260e5a16ec17119d205bc65f8cf50472144c2b0842519de0b740208c79086223da16ec5611bee15840b7880503be0b740b88b8305be02ec2508182900b094c370c28b052a033a2e9c171183205bc65f81d1038a231a2b0c1df09320e5e16e81711706060a0efc17105ba2e0c28681df19d61b8c286817103be33ac1ae842b0dc2158467882dd02de32fc67a8ce904722e0c289837311f233b41cb8cef08ba33dc4cc825d04561cc46d487a70ba618942a4861b033e38bc4f6844718f10e5e1cb818283bf1b8416e817102de32fc67a8ce904722e0c40288f703be060c24e8019033e276439341df82e2))) (q (q (ReplayFast.packedGroup 6 0x2e3c0538ba3021e2d1407080fb170208ac39c87311b7a1e9c20d841d08ae19445dc845d15fa2e6c5898ba88ca303340b1816102ca19444c0883300061bfe03081108ca3129c32886ff14f2044237fc4a716ce12c45de85590b8619bc36bc2e70d15194608282d91bd9043e0b18161021d03ee5da80a71746058c0b0825d04d209c41368b8f01f62d14218810f95e608ec055c7390dd602aa07dcbb9171e2ed40ae80e1021e03ec22b845d17360dcc5e8838f030503ee07d841a821f2ed40ae842b085a02fc05d8b9505be094c0bb8521035a2be407ec21d002503ee0ae877f0f0e1f6439d860b04562ea411c8aa516e5029e05380fd171e03ec5a2823b046e2ed45b9816f1d1e2e0408785859c6604460028b30821f029c5c780fb168a08dc5b9816f000603f411d8bb50a3e29a40c58e5b02c605840b2815f16ce043c088898900162672088c2e3007a04e2087c1c30b82057418580c9039210942c28b2108561b5c5ca40fb814e03f45c780e1017e02e42218bb504722dcc0b7874f01f6043c185816f1cc1043e05c80bf02c605940af8983019a00dc262871905ce1db207dce3302062cc40668473000e2e6a053c25d171e029c5a280fd04561ce437f810f177a058c0b0815f01c220f405c89a90006040c5b382a701f5043e12e8b8f014e2d1407e816302be03844d480c90fad03f65c7825d046203f40538b44821300444c040a7940a029a07ec16302c2057c07e80e1021202dc419899d0006032408781111c52267c4d08bbd0d0e19444d1410981fa03841458e5101762ef416f80bb1ca2058c0af86b7021205c43278834821304c40b1815f000604240818a95135626b40fc86510d0a26c207ec231171e05840af825d16ce1f5405a80b1131a129c07e86fb0e6a08aa4c6cb67171e05840af84270846171c064806d177a0a9c4e647d5971e2d9c118816302c2057c12e87d5133a032411587390dfe03ec07e82a7094e1f345de47d5816e0b7c09f87d5019210942898e588fab058c0b2815f106a1f524b8c0e10e311f564c187a9806e000a3b6c16102be1db405989c913be17344ee476d82c6057c6fc89a88047008c05c82e30e311d9e14587a88e9307ac55b473f885602fa0eac0e103a91c6609f80b88d772fbc1f445e78bce33fc680843118f5179e2f38e0318f9179e219842f1a111516160827f0e991116058813c84cf089404d41df861208640bb41a589221d420d1c5550e9103960b881df034a03942a28403080a05145c58cf081cb05c40d18ceb034a039422281df0a1a099c5e88ced0a8a100c20084050bce23cc47888fd06f233c42a185e10c0f158c48045e7834a151420384050806077c072817104ce2f4467681a319d610ac222816f197e14342f3854319e20de44e280168a8b05c40d281a319d613ec072842b088a2e0c0b78cbf06d60edc15c840d15120e5e0cf801686d70004152c5110761099e0b881a319d6069427d839701ca10ac000851108ae108423c8cef0faa0edc4c641a3834a13ec07281df089610fc1fc82a5165211e407281df087e0694225842b02e233a42228397094e33bc6df8c79083a1e1c39d822b05da05bc65f877d0dca02bc16280ad04f636a45c08b850a1a17f4133873f0e9a068c678839306b6102c0a241a3834605ea152c44502e233a407281df087e33bc2258c79072e129c215841d0f0e1cec115825d0efa1b9405680d5019d06961cb80e50856111425381df02e22e045c28b8319d205bc65f8bd3030633ac224843b039631e46778ced083a36fc3be87870dca36a46cb873b015a02bc0be817b069e08ac13d82c5040e0de435d40e582e22e0c0728183072e129c303845702e20dac677841f0efa36a40d280e5088a077c0b78cbf0a1a0a940bd819f0a92151c31b840506e211e2152c60702e22e0c000851105490dae30380e502e22e0c000851103060dac152c77505490dae0b8816f197e14345c1844519d20e5c25c8ca9000213f467c82a7045a1cc46d4817b033e1cdc0728183034a151c6d685ab153506960b8850d1706181c0d28cef054233ac67884570a8a1c6438f87671c860dac2398cec86d7000428883790eda0dac1db83c9076115160b88b8301ca181c0d28cef02de32fc22281df0a2614340bd819f164a1adc2a24933880e0dc22a2c0e101ce19142fb82dd8be20b8412842a185ba0d720d2c17102de32fc1cb860708ae111425381df1706144c286841f0efa36a40d285f70be20b840bd819f164a0a540708250834b11140b88ce9072e129c3038457083e1e1c39d822b045a0bb43be8da902de32fc67880e503be0a842f18545053a19142fe817d02f60b0c0d242a185da0a7c0b8816f197e33c430380e5088a077c67485130a1a14442fc82970c8a17f4308866919f20a840bd81a582e22e045c2816f197e068c0d28d9a8c0f03940b88b830c0e33b4376cbd10305181e376817119d2144c2128cef01ca11141cb84a703be2e0c499897119ee117420f877f0f0e1f6439d822d0456097430380d292e318dc56d861b0cba060c1eb8a6a92670d8437680e502e22e0c2868cf112660ae4201835f07411bb60b886ed0a26109467780e5072e129c5c1850d12e2266415c835f131d26660b88513084a33bc1cb84a712e21bb4286835d131f33ac5d980e118f125c60b8837519da33a4289844503be) (ReplayFast.packedGroup 6 0xe2c499877a8c531564275460b80f210922f2c403081e1412150c92b0a2905b6239816c80f301e4150403980f200e205bc079016d168603c86e28b0b01e42c241df80f2077a0d2c079034915d603c87508a7301e4391453380f21d9a281c0790d7512b603c84ac89ff01e452044fd80f213f21c2c0790f490e0603c8628867f01e45e941c980f2072219dc07916490cd603c8774865b01e43b442bb80f20e0215cc07905750ade03c82b884b301e412c41af80f238ba0c1c079030505de03c817682db01e45e88773030505ae138819b0c3e14e414d85e50936191a0b4c7df0f72189c0b485750a5e14b40cf837703360dcc12e84570c1505a631387df0f723a4c304845704ba0dcc0cd83770a650526012814882cf14840c3414d804a2afa03ccb9102d6059c03c80cd065a05b44db814d0676032c23a8273002a13fc0b6850302d616820a6c079029a05ac0b380cb04ba05b4009819f019a0cec196847504e61d8419a833f16ea2d2411b86ac829b05a40b58441017501e603c8361035e053212ac5270e7906be0b3816b019609c403c80091705053627f816702d6382a03ccb9d029a2e940b3816b0f7e032c066825d08ae09545cb87bf174a06bc0b3816b0196033422b825d16ee2d1c217841b0efa1e1c6cb873b045e0a7c03c83ad0ee109560b8816702d2095415b811514ea045a15bc171004e095636a82b6835f05a40b580bb035e2e920a6cba502d205ac0a680bb035f1c2c215823102ce05ac06580cd04ba115c6da414d974a05345a98b5f066a0cec12a816702d61efc06580cd0da6097422b84c516c606bc5a082390cd608ac5a787330fb2182c5ac8727070a14645bf41af96c606bc20d842d169e1484328818a835f1dfc3ec860b16b206bc54b414d829a08dc11d8b7d17b21d843df414d974a05b40b3816b0dae2f6406580cd04ba115c11587391b7a106c217814d17991b5e0b3816b019628cc06646d58ab21b6a369c16702d63602328cc770ec20cd419f865103a631dc0b78d91166519460028b828b43004c0da83a08347170c0d14585888e060a2b8c0c7003112b61e9819d061e05da245c49b08490f4e0cd821503390eae24b849d08490d3618580ce84d3187c35342678cbe136a0dbc4df0c9a1a643fa867e82bb113c5b2845080ff122c295807f010d04e626181378f361e4c25a411186c60df2087c36307a5042e10b81f68207040c0ad40fd8e3204e207dc841000502de18489d08157042c00140a99106000a053c045027d00ce2098266804705940af80a7174603ec011842b0066038406380c3168a10bc5ca851d06ba0d7c1bb800d17ca20544c88003083200fc4c9810b027500ce07d80230856058c0b0816502be097405580bf0462093c5b98b8f04561ce436a80a91306194459081c5006502a612e80fb0156008c21580bf171e08c411587391c86093c5b9828b02ba0c2c0548b950e4e067c00c801306ee0eac1a683bd164102a62878395073202a2055c0a7174603ec011842b02ba2d142178b950a3a0d741af8399057102a60ae818280470574055826904ba2e3c0538ba3016e2ee40118b73021e2d1407080a9017209b407e80fb017e11240888b21026e03240db845d0dda2e6a0dbc163038a26ca09bc16302be07144d240ab84ba029c5d180b7171e008c5b9810f168a03ec07080a9017e112c5ca8111170206dc25680ab04e60cc4146871900320ddc37b8acf02aa2e1a055c16302be0c9c1858719106a1612054c25d171e029c5d180b7177208c411587391c8636f420d845708ba2e6c1b98b0706ee0d3c5ca402381f6058c0b0825d171e008c118824f045602ac5a2402381f604442b8851f02de2c8405b816102ca3a3c0c5827303860c24185830d0006008c5a280a900661b4c37340239702044405b816302be038401181b7134e2cc42d081dd175d04465c780fb02c605840ae816504ba0444134826d0dae2dcc0878b4501c20eac0098981036204da36bc1ad0a3e07240c3411184ba2e0436b80e1168a043c5b9816f1b22044236bc0b7170206dc04581108ca3058c0b0815f106a1ea44ce41b782c605940af8983002604261858aba816f03ec12e827104d609bc5c78b8102122d1405b81b702210eae04a83ab049a05da0dbc0e102c60594045801d1022000a05bc15d170204245a280e102c605840b281b7049a05dc0028b31011e261405b8980836f057407081b7170202fc05c8449095a05dc1738b3b038200645918012895b038405c816302ca057c1998719095a088440889830206000a256c013011e044207ec2e302ee086c07e41b78a3e093c2568189017207240c2c21b1cbd04260878b730a3e02a40b1816102ba05943758739045608c4004818903162e6c0db81c917e6397c0078108821f08dc50280a881f72ed40538ba302ba03ec2158431085a2d145ca80e1017e02ec14582df166e2ea40878bb904de094c0bb8521036e004c10e8186821f03840b1816502be17f43208627135e261c42880c9000626e401b8a95083226ea07dcbb504ba2e3c0878b4501c2194411880bf017203ec06684c50dae1db207dc25d176a2e3c053810f168a03843288231017208e45b98185017e03ec5c0815d06161bfc00a8013093206dc226817706aa0b8c0c546ff8dfe1d3a1d5c3ab148906161468571144a0612328c25d176a)) (q (ReplayFast.packedGroup 6 0x26044998d3e866f14d4199868b0bae0cdc2ef85370b6514d62eb83370a6a14dc2dc469d992e326c2168c928c830be434e45e3982e27f461645d78b760ccc34443378bc62fac32085d70a2a16ec2d98333066d2fae19c85ba8bc7177c29a83390c810a5e14b85e304a52f9e17f86988e131c240964be595b60ec2594c3d516512f8601284fc97bf008400186bd0a222f7620383b08d7b013435e804e96fb171c5be41fb891207ea5ecc403082201d25ebc3d907612f4e28c85a0979f171c07e4b318012001c0728ea116612f362348962978f12740c144ad86ba0dc2123c0e1017e093412384ac87170e2c0c146cf8aaa14142d18219143d00e6285819b0312066401c8186811b07ac367830d0339007600e808c9787171c6f449c78a12271a01dc1b500752efe10981ce977b050c22b80d2951700945454bb986b20e9c1b8447188e22ede2128bb597a2072c0c142ab8582089c13b874505552ece10382c9064914ce16a8532975f10040c14b93804213f258ac5210ff91c0e24d8b148cdb0fe4594423d847a106c3be86e51b5202b45c980d5033e1c0a01dc19907361b7c00b840d16ee018c01d866c83c7078c0cb463f864e0ccc0f842b18b7e18fc22482b0975317142128467030519f621e867c974b0a2c139832704a52e8e148826b0c3d0d761ad835d080216125cec5590b7e3a9a2aec2390ab92ade55b826d061e032a5cbc0e107412e4607080bf01762cd45c843a18032004c20883a0972b0a4c19d4803900602fa5c8c2df04a52e3e199833904a52e2e14580ca82d7142c23a816b0d6d2e1e2a8856c970b110c72841a5834a109a5c1c49701752e06048807496ff2f440d74b7d896e109a59dc4df16752c0626f8b0096f3088c146817696eb1a7c2aa859c821f0fbc08740db82c6133405080da969f173c5a74b7389ce017c2c08a62954b0d0402f82fb15492d9e1f88dd6825b134c169812c96cb0bdc272815296c70c9c19981f696bf386c109832703ed19b610b809a871b19b41c683d503051b7618886a68bdf2bfc2f7874e86471b7436586f30f3e0c8c06e4b598b82110c21243f78d5e15ec1fb8e20946b088c29f8a3496a712141a48e08969f0a0c31a4b498bc2191a5a3c65d0d4e05143414b45866616da29ac5350b752d061788150967717fc34c4b338bc2190a592c203010d277e24389de9643057c1f9805716412c8e20c84d509552c8627286c6963703cc270858a9617128c14e86429603181434c410f89ba043a57ec36308c52be63088b0a8e9f0ffc3a74af3998a071460f4aeb9a62169c6994ae7892e060a01cc309007112b625680ca8e7f08c439f4503979611cc1c083e30a06108a56dc49f0806060a567cacf034235f411c8d64959f343411c8cfc957f23744a8857b12ad2aee288800107692a9674c8152952f004c2088018952b14342d5854694eb14442d5859e94d314442d5859a85230a6c148829d0676033a530c92d08222092165c2cb0251291644d8175116d290e4618363118d2906432886d06c621a2051c0a3013e21aa519c2c501e604aa512c06b1b0d27160b8828d1389281e0b88aba940b053c530869893db1ad4107874c93d71384273896a93bf173c1418630937305bc0588250936b0c0471f460f8c1e166a4d6c0e5135a277c4dc8bd11369277e4ef89b90926060c1c58ae693bf03944ef89ac9367144c4d949df8a261d5e4ef87570305277e2398bd093bb16141ae49d98a2610f421249d1800a03924dcc0e5135a26e4072800518a60dcc23684fe939b05c428880cd1352034c2d189c9851e271618682729377243c1b1890693730dc44d58d36936f08540f849b5871e060a4d9c499092610924d8c37107b6060a4d7c00518a526b60048d369357002407249a982e2033472280d2934f05bc0b8800100160a6407481c10306086c200804e934b029405188329347000428883c10762101c0264985930a22e24d0c97b12be173c48042dd8a2614340b78041052a0b724cfc001124203d4054499d8a1a1024205854281df03bc05d4999915e22c429288a29327254c1b18936869b0d340ad499185b60ad24c7c9290b02235a4c6c47509b526265f38cd919c610cc63a49878b1e1aa24c2c8c5014a216a4c1c23d1a3526065218d2308623212499c9f71a5120164028237047a359a402cca304723262400c2e5043f05bc10f81ce8feb00040b782d70ed2013410e81ce8fbf000440243ed87da0f423eac901014a257a3dfc171042607ca3dcc5130a1a05c42fc80c119011dce3b98ca68e131c2428d47a982de1dcc60847a5924e15a448c477b924e24942e5891c8eeb21ac1a488668ee7071460941e1858607823b8c8c5006224f23b6c02b005a23023b4c16f03a1135e02980868273135c1f68138863b05bc18e476790ea15a44334761850e149c3194751851203723a7c211010d03f6220860a807b038405c803d05c603f239ac15501991c8e5e881828247169c0918d928e17038406646ff836206cc0bb46ed85ce04f21aac3550a720dca2e1c5c30aaa281a1c9c40107260d6a373c35b08021682371c5c1087e182a36dc16f1c3a06ec73386d78722005a35dc33105261c62328c069080e056c195830b0136374432888010305194632886bb00051b4e0d283b3008a02ea35dc0e50d5b0024335c00518911946070846d0306) (ReplayFast.packedGroup 6 0x17f41b48462840f081c4b588971252255c49d84e105e203cc1b1847f029e118c3c7870e840f081c27684c7122e13a444244ed911a247c274c0f304ad131e000847f098e02a444482f306c62a3434c44c788fe095c5f380f31012246c3c78afc80fb384c28986230bfa144432486690cce0c0406684a300fa2ebc263810d056e081c27484ed127225a444a895508fe0d8c5468be689d3215c4368207148221945f3847f151904360868cde840f13a410344ed898e384c06684a300fa2ebc2fe864909a60adc2fc820789da137c2718207126117e670985110a2619a4311830105220334251807d175e0adc2698161098e1abc2fe81710c9214ec12b82ff17ce201c4068e4d0e26146c0a985c900a6191c36780f105662d5c19980530a1a05c450f8b5b16f6151c5b980550016209229dc88d11120b4444244c78a22144c3338e130c4619a418080cd094601f45d785fd12d6225c4bf895709c2057c35884c705662d5c19982d911a221dc26982d1127615944bc853b1c190b4623f836307de0b42263c6b1175e255c08682b7030621dc49d83eb09a611fc1b182d18c561d5203ec5130c46144433483010cce17f43248cfd00fa0ccc15980f105a2338c12b8cda85a3221c4a4825793d60bfc502407d80fa15cc28685111c260a4428986690cce188c1808cfd019a128c2fe81710c92095c0f982d11aca0eec0c18adb07d6101c1ad84c70c6e113450885f9129a2854150494d96f61eac2bd88ca8f57159c2b489768bf3336c4a444c782e205bc74542d18a26188c2888669060201f42b9817103e6384c14880cd094605bc0c182d1038216d41dd8403087f101c00b43bb957e0d2e74685810afa25e2103c94d1112081c4ab42d18d6e033431b834a840f11fc2ca407d8a22384c14885130cd2199c311830119fa033425180010c920eec10382d109761adc15982d900a201f4323834b8e160d2a1fdc5ab1a1901f628885130cd2188c180866709760acc1998e130522033425181830d6e17f40b8800102de297c21f81c107f607cc03e801700e62b6c2f284c710fa206c02b88dc898f131c02a80591111179660183bd18b9131e40a883116e6298203ec07d080e1044530888512762dcc46c43fb8bca2b0c68642d18c92384c28885130cd2188c180866719fa0eec10380cd0946131c16885f9030617941fd45f98a2614340b785f90e16253a168c2910a22144c334866719fa128c32382d10666343429d88bf0b5b15a449c42d189460a4432381770b5a0b4233cc16f0cf1131e263850d06b6384c06684a30b630e540c14541919e159c4bb44c79c26144428986690c460334251850d02de131c385894f151d131e70985110a2619a431183010522199c67e83bb0a1a033425180010c8e16c42638be50a8d131e2a08c9a85a3128c14886470a1a05dc6b38183073a151a103c2910a261434288816f0542221c460894713d60b4467f85c9098e19e410343fb8e1605721ddc7ab06ee14341ad8e13019a128c1dd870b08a90eee70985130c460a442888669019a128c3238d010a1a0ddc1ad85fd0c9216c42a381951ace095c508800b1a4e0eec4a183fb14290eee1a483bb12c20bf446f4d6789460a440de86468b6335942d881829acb00042888b55076134061bb8e130522144428986690c460c0406684a30f56191c6808d0d0b56060a242c48508fe2562686c17116ea14140f88d0987be060a680c50d0b5a151c10a8b748f57144428986690cce188c1808cfd019a17f43d54cfd96ae04343fa47ab8b92144428986670cd2192467e89eb19fe1eac23f89690ad2231a67fc949128e0bfc0a38807101a3934389851b029e219c0788cdf85b20aca3d5ccdf0992133c66c895f01661eaa67ec87b112a15a44434ce390f615a444a4cdf87ea165466dc8d10ad225fa66cc4cf09a221d2103c8871292229447988c102be27ac17f827f040e175a607c215002d285649e8887181e25224cfc99f01ee03cc44743bb87ea0d244ac882712c211fc0b283bb1429328e35a86b312e9326e49588bf0ace24d22f5c5eb0305325e18883030cd132062728aa498fb0c14089815a954f0bd417c8aa698f70c041394c77862601ea590c2fb164131d626e8e4d0f3530de4388a4110ca2174434857d0a5235d2607c4850b29301e43b885d16e621a25e2c4e70bbd1e6e0b2847f0f350996132848f1d4a393a577c239038a368a557c559096e0eba554c5e3047608e460349959c8636f44ca46e38b8a10a2368c4b115522b421aec35f06b6100c2c241a78a52069a0cac215061206540f942bb85760d7229bc51d0dc513de27b8536806b1b446cb803506a2047c5e24a8d90121e3c23146418c0a190253dca7b151a0b245574a7b85a20b3453d479b87fa1e6a50ec19d0381285626f8c0e9423287450884cb099a2852508ca1d1422134c5774a1d8992133c2688a1c985b019c72b4c1782ca1b32608c5e10899303e3578e20852f0b8414b4bf982be177a5fac90311ea21fc5b988d297e329140ba887b11a2230c5b9c2fb16e52fbe30980ce97d7027c05088f6866f0cdc2518182866f0cdc0b7817105222d4e4fe85bb044a004a572c067002527f611181c0930321ec572881892670d2426481fa8bbf0fd42648b528baf1abc6f1429d89460a74322429b8536062c0e045b9998e33342168cc28a6b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc5d289b904a217b4436809d12b21334519407d82e2003411983b904de0394130890f019a0a3c139832b064e045c4d488e1009225ac17f89eb02de19240e7807c846709bc1dc804913d6003428981710a2205bc32480d313520334147811704e619a4175832706560a8c3eb84b5052e073c2a285810466235c46982c109d203c4079870b027a2172119c07d11de22e416184e901e203cc282885e80fb039403e8235117a13a407880f30e1604f442d407d84661abc0af82c903fe01f43a681dd1d1116060b78cc508ba331a2a2c9eb1252234448182c909d203c4079850510ed12d606682a313d6131c25a89b9090a0b0427480f10a0b1c2c09e44ed91d617fc47344e9829e2c6415644b5898e000408a84b501e621dc2ff8872898f24a42ff8924896b32bc22e8cb0896712cc11b8239194112ce5278c72890b240c2ff88fe88ab1a2c33443b993560ee221bc5ff0c0624521fbc97d0c0a244a1dcc0cd0546344a1cdc0e903050d061b9849f0e450bce07480cc85bb104c2cd42a386e61284391426f801a26b203ec233046a175a024c0491116225c44684df001a144c28886491352034c066887d04ba0a3c24e82fd022e19a43388b33094e224c2ff848116762024707878f08c201f468e42079002167203ec16f083a1e1c39d822b050618c411c8cce809300342898511040e012403e8670840f0034289851100fa19a208bc17118f501f60b880cd136a034a024c88d08fa225c35784df0002192433080a905e6012444985ff1676201c404880d1bc21e8c70789df10fe0334170842b02de0b7414a809d0162094c42b85c902c20b1426686cd025e10dc1f5802907720d1c1e388868093144c2158425111a00340b7829710fe0124066829d01c201f468a8cc7046e322203ec45d08562c4c59b80e11a4210bc643404981a6192444b888d09be000433080a905e61a644058e69101a05bc14b887f052211f4357800d02e209cc4d480cd064e0cac43e84a30546073c4e68889040e160443c8bf11995003628980010c9217f43118e1300fa0034024888d112e137c3578117111611f4137866101520bcc34c880d08aa0a8e5d78183110e0fac20384c9182e2052137c47d112e137c28985110c9219c444782db06020acc260841901e212cc1518794822f012444b888d09be003403e8e130a26188c2fe80010a22178424d826f0ce21b8c16d83010566114408b80b3019909be24d85e10d5e05bc14b887f0a1a00043248661175e02a456d8183110e0d6c17982c1080a101c3a586991122205404e8807101e08440b28de10f5a18bc1408857016620d2024ce1300920334251800d04af060c052c17107ae0f640fa404993d600340b78e1300fa0a5c2fe864900920afc17382db019a128c56d8183175e0fac07087d702ba0fdc494890310ee258417880f3099a0294095404993d601f470982910a26188c2fe80010c920124137866106020acc0bb80f1022e03340fe825712e623ac45a82fb16f208840a7897910621c34388805507fe1e4c3658085096a00a42608be312c109be0248e1300fa00342fe85130a1a14443388adb08aa060c5d7840506b61f5c25e8c1107360d040068513030610141f58baf1c262b6c14886230bfa1924066826f02ee086c4d3813f07ee25ac494897911a225244b0887708fa1ad458d43f784ae0fdc48e80f310d50fde1fb859508fa121449843f7899a1324433439b93d6057c45088b51156226c45188a9115e2294178847f09920fda024ce1300fa003419b8001073601240398407098e18e40c144c78d1601f222ac4a301990cde19b8b74873700347098adb06e50126709807d001a0cdc0cf80010a2201241f48be5087d01264f5815f001a05bc709807d052e144c31185fd0002144432483a30ce20c0415980f1022e095c48188eb12f209fc17d86b5029e1c4c5d988d10092074219bc405066e0d0631b868a801b000428883b50a26188c137800c840f0a440b8816f0382148c29e83411121003603e866102de384c14b82910a26188c2fe81710c920034103815f13d60e6c22a86af05fe2f9c4068e050e26054c02986cf03ea301c5fa82e702ee07f42638b731236151445344c791ae151444d44558bfa00040b7892912ae240c43b88b505e20b04173827f08aa20040ef88eb00f62fc402f8c3c88ab255c0af81710a0a25e44f68e9702a6014c02f81f511d50e6e103807d1c260a442898623000219241cd895710ee0b9c0bb8b79042a14141dd88eb00f6017c627439b93d6144c31185fd04ae0bfc5f380f1101a1c4c0a980530642301c38586ec840f05bc709807d052e0a4428986230bfa000432480a9111a225c42b888910fe0bcc26f82e70d3205dc702820710f22de410a82210a0a01ec1dd887d102a0164627420783fa1abc17980230a8900362898623019a01f433085fd00021924103839b09da137c22a800d0bfa05c432482ff17ce03cc406891b0e262dcc0a988d700a61b3c0fa44558c9217f427684df040e033428986230002095c006c0a905e61a6440586cb111205c40008011001a21e440a807507e6083436781f5010e016443e439b8bfa01f43308e130522192410380cd094625ac44b892912ae138417882c501e6131c277847d0256258404e85e116920e6c22a44c78cc224a407982f112d613840a7870f0f1e) (ReplayFast.packedGroup 6 0x41c43844e189020d8c29585fa895713ec322897502e214442cf88e5080624d425588af031e14ac68544ab8802250c201850d06b625d427d851302e205bc0e089a701c2086c18e815d14ba232c47e895b005e173c2f143ed88be13ec322817104e615cc288816f07da244c41684e10b3e239c2008403095624dc27488b104360702274c211031e09e40d344e182e207c41a982150956102400b44ab919a159c4a2445f82e2144420382ad0b3d0fb627d864502e214440b783ed0a4e149422f89990382086c10a88bf0b3e10042b3892a88bf05c428884030812167c0f88353042a22642b388a487db13ec3228ca302e209cc2b983eb0a1a14440b783ed103a059457f87c91cd2383c255859f0802100c1ad8909120e117c141828711da227c0e080e10639117e24086350c661724226890d09920d243cf845f1ad912ae240817102de07c431f8353042a22ec44f82870ec218d42e4825311da05d4670845d19b90fb63018d468593328c067857302e205bc487896712ca09f41f688ab0382086c0708011001607f410a88c7063a24c441488e111f214940b28aff05ea0b246ee43ed84fa25942b983eb0a22149c10785a907da167c4708403031e069c49843ed8fa20034189817103e20d4c10b88c710520fb448f825b85da096a1f6c65f0aca25a2131c4fb0c8a05c4006831304e62ae42b98bd102de014c1ef8093038205dc15f83f915ea019c131896711562594255882884c7328c1f684e11226254c4ba882d09ba13a40b2820f04f2254c1f584ef0ea6098c07244ef8ef20f42274c5ef01ca0594107827902de068466b874f04be367a270c3eb09d21384255895089d30a1c0b8881d1056180c293820f17da342c73c8d6889c30fac1b5840909c212ac49a44e1841a0d8c03f44ab8a4e17ba1f6cca307d6227c45888a7115e205c240860309ba05942558409114a158c45983ed0cba22b21f6c3ed09862c42255c8a313320d8c6bb444f82aa00321fcc3df0002144403b84130b3d024e1ef800103ce024c03b43c592ca20a44b48aff10da1f1c726851a86bb16ac286831f873a150a18bc171000208545c081f085e708540f942f185e221f402c881485e3017c02b881a84830a440b8816f04810b16209829102e205bc0a586c913f9090629e89fc8297104c207801682570d8c2fd40b58a221a840bb85af0132167c2018016801b052c006807d8a2200045e5400d801a034c0b8830d019a0a3c13986130d3e0bcc0a583eb00fa0004288816f0c921974332812b016a0d7417882c5023e0ec405289a3080a101c0e88ca30482225449389471636233a120c11f1422090427088870ad221ea120c16109f209045bd89810ad21582178c35d09f60fac15b840108161034137831719460bc4227815f07f20c7c4ae83c512a5113e44588150996059429d431f82be0fe418f895b078a25421fcc92f11b224b441084cb16410c7e0af8525063e237c46e83c589960b4218fc15f05f62a944a588250996015436342f1912a25ec49c895512ee23a42928aa4858b0d7406980cd051e0fac162889512be21d44bd894702be138426480490d661e744808e0f13bd0b161ae82c509c213a418b42c581a6033414783eb0002144416280f107621014178870b063d0ee635888ff11ee21fc47885cb17f10c7e5ef813a85e3219c2b18870858b144c28685f1000205bc16280491be20454028877310b50b1616282f102be0c7c449888b10fe18842e587e286bb120423e895c862f138426e888885e31ac416284f90f3a1b341208e0f0ffe0bc4449862110fd0bc60a7831705e21dec33f42c58996133c49e40b589f6144c28680010a220b1405a85f3089a0efc1ae83b0858b13ec0008511089e0fe41df83b082570034332865d01a605c418680cd051e09cc30982f3029601f432484171c521adc09582c50772215c43a815f09c221cc35984fb07d605c40b784610f161f84310875510be133c05a831d10ce0adc206899d1d150ee606685130a1a00040b780b30c9604ec3a58097078a1af2162c001090211fc43989370166104420486bd027504ae1f583b9058a12ac27080f305e2053c386870f1c9a1e3c23084ef090211fc095897b126e027428d85c9072a1d2a255c16107d6224c44a86b30902134c25584dd11121004274c405110e158c44843b982c2220c492892709c21acc24084d309550bce00681710bfa034c4e480cc855b085c0f842a38b96049a137c171000207cc0fa821700e908d60b8816f156908ce1c78b7e80fb01f40a5c2f3030501f6006817101a60c34066828f04e61a7c03e88e10296071c0edc23301c9071e000823482970034069830d02e2033414782730d3e01f4470870b0c26259c44685130a1a05bc32482a3123e052c07880f310da1bb44b480490c9609ba0a5c0e505f605bc0a588f904a20b7c02082bf05c221b42e482ad12d2071c28d414b85f61acc0af828305820ab43a387430e261d340ed814a8547259c289850d02de197c4a789690be609be47c85cd13f6333203ec17100fa07ca11ac09100e508ce5b88c4480fb02640b8800103ea08545ec80168093144c286816f05be09447208252801b0124119896b05fe09bc1dc89eb001a144c288816f01ca098448780cd051e045c33482a3046a23e403e84b58012331211ac171051e09cc1938117123e)) (q (ReplayFast.packedGroup 6 0x25dc4a3895512721ad466c8262825300740948403080e0e5a09cc031104504a6154801d058204e42088089800204a4028808880631db4018881882731924006807f0552144c30f801d05820004028819f05222f4427d850d082a151c09c80b30c8e0b4c26985c90cfe1fec3b782c901222a847148b0504ce05743b882e91286159446042e98ad2290c1bd42c98e1203c40488aa08583067c13bc409081a005a00ec511000200743328bca84c71374168413982de074409c8954825b156c088c7ab04ed00761548001003a1044204811082530004026855a803b0aa4000801d0802101c088c04d0ab60004026808982de07442a0816f03a21eac2b188ca803b01fc15485fd003a1034067800b115e22ac45288a71146216435a84dd19b20584168401d97a20034189807f0d3e00740008077154203c4006800117a20c4c03f869f0552007403b8aa11c52033c289861f052213ec1f5817102de192400b80e104c605dc0e082bf0a4618dc020845105d20b040e8802902521c14383876f0d9602244148825104211fc08840898112084410188e4825304a409687d48583204c434887110ba01642be85ee84c7005c1488bd109f600040fe81bd04360c74323804b09f217240b2826302721ac4059870909a6146c0158e4d118e22fc26e879a816705bc42d8a4115e500760b881f303ea1efc10a801d016504e60b78969119e04e449c42a980fe003428982a9058a187a154c0c301250a862898ba284cf144c2868511117e16b415041cd8446052a059c16f1156226445381391145024e209840f0029020e0b8821903e501fe00683131572020c12d807f081e0f140a5407f81060a4403f8331067205bc04981cf1199024e041829100fe25d4133800d06262ae412d85730ace2514154840915fe24dc1e287f3133101fe133816501060a44651800d06262ae412d833106720fac000816f00fe1f3c73485dd09560edc26b805307be121c04984811c521f3432e81cf009e04fc66c84e88127020c133807f0f9e177425584d700a6121c0068ab907be0edc734829119460c4c12d809306620ce427d83eb000202cc0e68029009e08fc0e182c0839b0edc0b2816f039a1a2c16484cf09d31e7c26e88c312a200bc11f448786620ce40b78965047e00a401781cd118d02ce0b78481091e121c4b2884b12b208fc2288029005a00bc05981cd10b5135e00683131572096c041833902e214440f8859f08060f1400b40e381c6033c14580be895701fc1338083001a0c4c55c825b06620ce40b782a90956073c46044ab8f9e17743e287770ae60fac28884010812167c6c3805309ae0f1425588aa89af083404342a98f9e1774133800d06262ae412d809301060cc41f5851104120aa4200859f09ae361a255c8a7021e228a1f6c1050cdd0aa64a1868b15d101fe133800d06262ae412d809301060cc419c857302de01fc4b28aff0a4a24c40e7868b0812231c3d5893e80ff099c00683131572096c049808306620ce42b9816f055201fc0e788cb11822bfc2048525117d01fe1988573041201fc57f85650a4a1a2c4a38409127101fe1f5851112861004204859f12a224d46c3836300a601fc45783c585320052154c083001a0c4c55c825b01260cc41548331067205bc1608563039e1a2c46742c186620ce40b781cf11950aa634587aa84ef232c2b188ce84cf020c00683131572096c0498331067205bc13381cf1031099e41583310aca1a2c417425b88260fb2049c0010a222e9c049417582de20a440c8825104204e61b18af281271724041829104ea0cc419c800d157215cc1f5816f039e024c414882b105a2064240820b0272149c40b828d095504e63f786348127024c00682670b92020c0068ab90dc219242b9816f06620ce40e7813902ca0a44651827505520f14240817504b6244449188cb11fa180c16082ed04122a0212dc13904ea0a441e2848119460fac10884e90c0618c43f487ed1cd216a429282771172096c47742778422059413b88bd05820bb43d6427784ee159c48c8409122d13a644f84ab8532033a1e2cca3122625d449288cd04ee23fa0bac16f078a244449188cb11fa089c301817519ad0f1624085270c6a1f9457f413982ca0a4465183eb12ca247c4638211058604e447c8277121e0aa6146828f152d09de161821102ca0bb411382770e8a0aa209cc29112ce09d41458293121e22ac17685271bbd024e04182910a26143437085f28107003455c8573062605c43248273027216ac1f6835d0b9213a455080cf00a60f7c04981770d0212ac29183eb081203841e287c1027600a427c85ef010625944a889350db21ddc08744f9905620bc2b28818878b0f1427c882b102620bc41288210d6a0584269851b09ba11fc74244f98bde21c44bb8951126a134c28d86b118e913a60068ab902720c4c2d581710a1a144451e84010812167c2a3821502aa07c2270c213043629d42018a9489570e7420a435d89f6190c1ae43ed8a22101c22f80670b3d0b264bb89470ace233a131c90b12a2246c47a86b505da0aaa09cc17102de04e4209840f13fa005a09cc171001a0c4c1398263019e2a8471480f109f6191455c8bd107d6192465182c908be0fb44888975105609f4301848102ca12ac54881f106a6254410a88cb09ba22bc27089350812250c09c858b12da) (ReplayFast.packedGroup 6 0x5c4067827309ea068c19b849f016e005224ec01d0ed6060a227c5130a1a05bc02082510d0217c2119c01d030602cc00685130a1a04a42438233094612744dc82ed8bee1a2a119c00d05da041408389f109a2113c11984aa899f059426744d1801a041408389f106e6055425544cf82c62042255c0b3003a00341f485c301d6033a243c2e7025110de00e85b283bb0774072441589822c8a1bdc01d030602cc1bd8e13094618ec24f8234872b028c5f5883c86f7003400e818301660cb64b180eb82e2193a059c0b3003a03ac0c142cf9552302a040c8ff107a22e447b885f059e0202151c16f194a35ac11b8ce684eb05c42f3816f131206841cf880484ab1264071c53511ed035e197816f0a6a22a44ae895b0a4e201466440b381ae0cc400e800d065a1a2c0598129027a060c06782a101c612644e28018822712640c140d786620a4400e800d0a26143408980cf0516060c1bd8395019e0a2c0898339003a0034324832d01ae163c5aa40d78306006424c83310d1611ec0b78339039e0a4413a80d7117223fc42f889d120223dc47e82cf0a4e0a8a06bc29106621a2c0b78339039e09d454180a3002601a404d8aa1005203c41fb80d70de23784165887310e221d42e6825487ef213c41c856510a50cb600e8183019e0a2c08982910a2614341964395819e0a2c0898291003a144c28683950bee0fb609c8182872b003419883951c56033c089833905220074289850d0a221a2c0598aa103060a846c583ed07ed0a8e26682a2824f0a4413a886b12be257426985cd024d0fde2888ae50b3d028e4d280a310910e56067826b003a0034148818302260ce4194850d02e214440aa81f1072a1aac2cf83ed8b760e7c2a44395803a003414880cf03060a2c08983310a2614341bdc0b30d160cb62fb813989320062089c28d019d00765d5801c81670cc419485130a2219a433381130565012e0b78b5c803b0074206840706d5007609c800d003a13ec02582910166148c28986450c46030c2048234863f0ccc0f940b382720f0405942c98a261444196821b0cd20b940bb426782de0c9c51f40b382721024006801d04ce02cc0b08016816700345e8801d04ce04e42008409059205bc0e88175000201dc18f802b01660bb409f832702b50c7e1dd88d1118e232c46188bf116e137c1088a4300b22d9a164c01702c20eec6124139801a00740258267052213ec289816f0c920b2431186450c860c7c0e8837b006230940b781d1006204e41f583950776100c1cb897912ca20ac49a894312222a9c43886af09be059423f8b0109a21fc21cbc567129215ec46d43958002144415583b08273144c31188d1118e232c45d860518620bcc2bc82ab118500c609c803111810dee289851105da04fc34082d90cd10c7e286800102de013c02682e305da073c195821b0426056c2a3840300ed0bb62898511020e041433842c9800214441d8800d01862752155c17106f5099e0b8851104cd012e00e800d02e2144402582678b3a166c1ef830f0806101c60781f08097007400682ab0002144418f8389009501fe4a9852712a1012e006801d0a26186c15582e905520b24176831f07760584197830f02e21efc0fa8bd1082a2704133804b072a266403f897d0af225d21cac1711aee0024685404b8002012c4348825125a254c4a888c300561494617431f8a26186c17482a905920bb45e881710802100c18f837b80e207d218fc50d0a860d6c15485130c3605c418f8d0b1a06341c1bc893b126a15ec46c431f8552144c30d816f06f60c7c667437b8a1a150c15485130c36351a18fc50d0a8600040b781a113320a6450e821b009e0bcc0048af285e72344465857b116d0bb65e881711af2002468742e982e20c2c71f42a985520fdc4b342d3846e18f2164c40705920eec00584110a1a150c16980891a850b4e28685430a26186c45a88b1115626642ff8d7e859305c41878b2a8557144c00e861b001a2a5c13280ce855310dc4b58601121d09961858a0682c305c418782f2811301fc4ba8529126d01fe293852b12690076006807f0d3e0aa400e861301122a8406182a102c22a5a131c28904c90586286817102de06540b0841104423a020b0c00113aa01da044c089001a041c03e408980fe007430982a90a1a0c7c0448161003a003415582628583290c45f42638a1a0e541ad408982c201fc00e861305521a7c00684fb02e200040b782630806102413580c3152e06540e080770666086c5508e2905821a2c04442c18a26143416080b914b90b0618e80bb0bda0222018c1390062216a131c161003a098c00642ab8812098e061801482c30aa4286807f003a184c2088543001a030c54b828d046903de46588bb10b622f440c88b911921ad410882ed02c203dc155415d9282159c4b6413982ba00ac09c415d902600bc433401d8a22000400e865d17950076289807f0c3e0a4434f800d062600740948aa104c60004288815d081a2f720aec1710002099c027813f066607cc0ae426782e20004200807703e60ccc1e0813e84c700340948aa100fe1a7c18980010f7e0b8c0bb821d02bb0f6403b41298a26144408383ec803b144c03f861f05220aa434f85fd001a0c4c5e884fb0a1a00040b78649003a067c16081290f7e0744014804d0822101c2a38c370c8e05842e482c912d2))) (q (q (ReplayFast.packedGroup 6 0x166a03fc16f00fe200417280b5024a2efc288816f0b3a06bc27081ce824b003403f88010a1a02d4092825902de0b942a3821b039d049605a852300fe0b94400801f02e200040b7807503ea023c09583bb1886316c13381cf159a0ce410d812504e631ac130881d0bde2442095c0b500fe2004006850d0256150c13380b28257060c1ce80b5803e05c40b780b50436070414689bc816b003400b833506d602d400641299a1201d2086c1470d2e224c3008880816b096400b407f8ed200040b7818300fe102c4c58be880ff060c00f800d02e20004288826700fe04a4200807506a6167c05a829101660b2400b40b582e205bc4ce801704360f140e0407f8ed2099c0c183eb0052007c006800102de013417181cf03fa0ce410d8213016a0214059804900fd021628985110cce0434334407f8256000403985130a1a0cbc2f9807f03ae0214141894511e6149c1034085994622444ba882b11fa25dc0af82fb050e02141668d9e8507144c28685f30c0e081c293856312f5081e0b78c59187e08e4634407f8a2614342f982f100fe07740ebc8e511d2158c46d407f865e005c12c807e816b00040b78769009a0b8c0e7821304360ce40c18511016a1672095c8b3114a158c4574129866a003204ac46b0305023e1788889104a015446e407f82e205bc47a807f159e339200fc5110002007c095800d011e02541828127881a0ec204ac12b066e02540068493092e125427d801f011e04ac2868511185a056c55085a306520cac2558234803f023c00f8c7d0256003428980010a22101c0c18305012a30b40ad8aa10ca211b41938669027a0e8c1f4820700a1025625e801f803e0034095808f1576101c1828511008a075a00fc00d0256023c55d8407060a025400f8183092e0cec24a84910506144c286800102360b6c15c829305d9007e006812b011e2aec203830503061244141801f0a26109c24b849508f6096428685a1000214443248a7d0cde04a42f8831305720a8c23786ab0b1e0ecc0238535125e256c53d88f712ba149409343058306125c1824389837e16ea1bdc69d086210cc6ab4337812e060a182c09b04420cea156c17105590a0e04785130a22056c55083050ce1023e0068337092e124c533800d066e124428984950a1a023c2f88469092613ec2d0849702de0e24198880300820a0c1bd4389801a0cdc24884930a1a13ec2d084690a26125404785f1092e0e2405d82a306f70dec1e7c0a3072b05bc637853513f623da1c4c129027d0dee05d82a30687028c641408f825601a42888001011e19741da408f825601a4006833709260dc42868497092a124403381710a22168c19d808b011e150c1dd823506620a4c0768141014631fc0048c9e811f04ac047833700d2144403385a309f616da19bc12b0122060a095c00d018a04aa196c17117fa30041308c04825704ac00a42a38a2614340b780bb0be20102142c26114250a0e73180bf090e050213ac8c3119615e4468412b801a1444000825909260e240c140a381460e5442f40b38c221aaa00ec3dd06e100360b8800d003a02cc0c1812b0946127c067830b046609ca095c00d016604ac27a80eb003a098e4b1818282571f5c09542558966357c1a18cd2834705bc020884b10a220f44218853108e17341b184b31abd04ae0d1800d06f6144c059801d03060cb4157861f018604ac12a82750892126404e8aa10bfa11ec141843704c50a0e04e805312ce24dc1418e4f0dde1bd43bb86cb050a0aac03488e7105a0ff45924285926e254c4c983ef09ba0f3a141c50d02e205bc140828511fe22c45c784d084eb02740068513016600740c1832d055e187c06185fd08f614340b788030b9217c432e858712de2574260896709aa106413a4255813a003428980b3003a060c19682af0c3e030c2fe847b0a1a05bc42582550932200c42485c90be2197442684d50832130413ac461086a1e8c3c642558626030c2868019046a06f42a18b4502ed04ae006837b0346144c059801d03060cb4157861f01862a842fe847b04aa0cdc4258851050609d44218015046a01a4291884707de04aa13ac8510462014c289850d093221242fb89df0b9e1fa415186cb04ea065451a883b109e15f442380690e9e204213ac499109208c428685130bee20dc1cc8274866f08c400681a30a2602cc00e8183065a0abc30f80c31542014c2fe847b0a1a0a0419b84a50bee0fdc1cf8399002603740478ea3158a14d43f5895b12ba1d8445443f7946a0a0423d817102de003c1cf80dd03821bc437a8ea30666086c6f086cb0fd604f405183f713be256c3a7882687ef2574439882d119a133427843378a26060c19682af0c3e030c2868499003208d40de84aa84ab00341bd8513016600740c1832d055e187c06185fd08f6095419b849907ee23fc41e828901ba3a8c3f58633086f148c11a43f7803a060c24c800d0a2602cc19682af0c3e030c2fe847b0a1a05bc38b825100820c7417085c909ae152421b83f709d223344ba856512f513a6507850089af14340b8816f09a30704255c5b70a851276507862c866f113c47b4255885602cc006801d03060cb41bd82af089e144c30f80c3094a14342fb839904a90abe2518bee846718ec11a41a3803a060c0748001046600340aa801d13e2127425e811b055e0fa40ab81830166) (ReplayFast.packedGroup 6 0xb6409d84bb0579017e0218001009e012c199805f02822e1409f405f8666007c4e280cb00860004006804b0c9228c415980e100bd039e3d487a501ce044444340e781e61d9a02fc03106660a64000804f0a2614340b78251037a1ae42fb842101ee1ea44cf815d10ae03e4431404b8a22012c02f81af025e06fc073818304460f5c2cf412f835e017c025801f042a04bc073c1af00be012c00f86a10d3e039c0c141bf80be06bc025801f025d06be02f804b003e003424b8207035d057e0af8163106906be0068497003e032c0d7805f0a2614441468117037e19a2097c125025d021604289a10b9623fa103c69f138a032a092c0010a22060c105812502e2081a105c3df05ba04a2103c303136d075e2488b82837f281c193868a835f003424a89db0095063e1828014825f017c025801f02e205bc0c1812f064e0ccc19880e707f607020a8c16f00820e5464140e7940e26f40b8816f06ba070205ac6b10d6625ea02fc00d00be124c12c804b0086007c0b880010a22060c2048bd9081e167c31f868b022223045748942810b17444d0405f803e003402f80b5010a0cac0a5804a810b012c0068085092e039c19381830297005c0a5809108bd039e0068085092e039c0bb818300961a84288812f060604962ce84050b45039e0738085824a017e2b8800c80a30024650404b801a012c028828d051e0cea028c00d00962b24028825d08ae144c0b8851100be0cac1998273018e11bc23a8151053e1a2c04286670172129c22880a3191236dc641415180960034564805f066604be289851108a9017e02585130a22017c0bb830108a904ae273815280bf05c4025832704e600342378183018e017c20684090029017e0b8804b04e600342378183018e000428883b104b21952028c00d0a2605c4288816f171e0a2c5d2853304a61864170866880970144006804b0086000402f804f080e060c24b8125803e032a045c17100d607d2028c16f024a022c5c7805081170034021804b00be022c092812b04b214341ad801f0a2605c400085110172030424b844d084228c4097866f0ce21a2c188831e825f05c4181831f056503d643f88b910be23ec07a87a882572a6412c850d06b605bc020812b0e36028c24b8256825700c4604412581160034025805f0086007c05a8407080a071c0188c25016222dc47280ef8ace236a058c1dd17fd022e006808b009609640b7850d00be02c4203801501c228f409d40df90f6015440c40b381c20502058c2590306124424a8497002a088454c84ab143a0cc414980ed0281022e006804b04b2005c19d840715cd014628981710a2201440f9405f803e003402584010169012e00f85130a22012c1378051864e1a2c64b404b93e2007c02580510f96023a028c001003e01ec62280df0002007c03d8c4f00a2017c43e88d5044e234c61c80f310ba032c044c2df0889017e0b78c51187a08e42a780e502de30f454e8e71031e1e62028c16f11ae246c2bf8c511b4e30f2025c0df0002007c03d804300960144058808b189e017c04488dd1216089c07288f5031e0a4c45340b18002007c03d8c448117037c02580510002007c03d804302de313c02f80891112242c1138c3911ea03cc12982df10d102266518089112225d4465891111ca057c27282f704fa0b0c0ff8b1c811305bc2be88b710fa239c46a82c30416057c27282f704fa089c19285d911a61c4c41d804102a202c4079885c80bf248c46b857d12350146000801f00f600341488af90776313a025c0df003e0034286808f012e01440258291092a2be432383150a8e08840bb404b80a2003406f801f011e025c021812b0a1a150c045808901de017c02580ca80a3003406f801f011e025c1b880430a261434288816f064e0ccc198812505c20b7c33480b30a8628740448051081a060c24b801880a300040b780511a86077445b88dd07962bca092c331001a037c00f808f012e022c021850d00be049424a86470a8e04ae00580ca824b0cc4199850d02de150c50e808901df03bc0ee8d4281df05bc46b8a45044e335206fc001003e01ec021800d0a1a05bc06f80ef024a0eec183865f01660acc199833105b2014409586f70a8628740448c4d03ba2dea095c00100a201ec0954125800201ec0928051006604ae047803117fd049600082d90eb20acc09f8329009e19e4209818309221a4a077c0df003e003405a816f081a102420583bb060e02cc159899d002e0ccc1988a1c81bf0dac000801f00f60034627808f081a02d60c1807f892e032a02fc8d311ea017c43f4043801a01fc0218097892610440c1408b9102242c02f88d48087007c04580190086049411a408b8ed201fc04b8ae70019010e3b4807f012e143400680430a86011e24a818280871da403f8097043a16dc3b4807f011602d4286800d012e20040c184950a9206fc24b804309220a8c05185130bee011c50880ef08f6148c014801f04ce087c3fa82c9057e163c06f88f510fe23cc48084e50771037e286835b02de037c0958c71192608e464e40df9086219406f892e82571dd409787010e0a3a5c707812b1116237c4a5891d00be13940798b4082570d2409540b582e207d42c98171016a07d2095cb4f128901fe006807f092e124c00a4125851a032a044c089133102d628981710a220d4c64b86a11002)) (q (ReplayFast.packedGroup 6 0x26344cd887d19563114079808f10ba1034022830487b7003425f84210746292c12c83c991b6237c1a488d8878f100c089436d801a025425f8513084a2ed41b6831e86e7003404a84bf0a2610945da831f06d605bc1d1805f06e60e140d2815d03a207145214373801a144c2128bb5063e05bc4ec843b00820e2c31e41a5801a05bc1c2815d03a21be204ac1f3001a01b40b8809506e62c9c0d243b98946032a1b9c51100020ed4006851302e213ac34a837303b607d456d88e311ae29ac32986a511d502560008511179607cc006806d02e20db40d284eb070202541dc41a5834a07cc006806d19720c7c6ad84b11241069628980010a22069421443b98d4a076c0fa88eb11c6194c46b43af801a1a0a1cac50d00f10e2e1c5836a8727002418f438b9306320a1bdc16f00820034036831f04aa23ba1b6c171164d0dae0b78cc0869b144c1d5846904270d3406641f3801a347a0e7c21303e60c9c0e7432d8aae0cb41d7435d854e08b21acc3d903050cde5818b0707aa0db42c28358865f155c1d8832d87ae060a192c00d17850c8e21c8182863f344c5168cae863301a400a43159b522e82183cd8514b62dba181c7bd01810bee0068b3885e300945eb42ed870e143a16ec1c518410b3635381f10b450b2669682c79bfe32b2161c3e106e21a54249838a857b2ffc0e28c3c85730adc1b842b38d6a1ac43598b0c856316fc34085f2853f08546c14219843216442da429382920f943d984be82471a3c0914287960a0dc4286800317620194246428384420052081c0e117620064110806103820ca414981030171085e0708adf035a018e00c801300c6085c37b41e38362078a13bc02709f9099e33e8b9684af10b456a423d833e2802113c30316c60aca10fc495043b10340c141518dfe0662088c11102a107fe0cd819d033e07640ff4209960e115c218823c840f0a6454f41238a9e048a0ffc597157a14c205bc0b7002507ee28b854a83bb15245708542837f2e3462341b78c6e288407b41af88ee1c2c070834c82c70014623415f80de056a0aecc1318360a9c6154151960e0e1c33685a081b7122406d414782c60c8a0a2c47d0829050613d8318825f0b1c0db412b88a60542092c5c906f50216215808481eb03d45e94111870e12b2086c2ff025503de2de8a5e81eb14641c940e78b8a11c202fc499056d012e5988b9a808716fc52e402183a2086c5f4401f9d42000c00a80211cdd00761878309019500362868513001a012c00e8491092a125c2fb80f5003e017c025800d003a12542868493092e0ac42868015046a022c2c98542803f017c0258513001a007424a850d092217c434085f70086124c27d85a1092e11ec000851102de007c45b88e71076236414480e711b60f1c1d18029172a094404e86d310360ff41048eaa81cf003400e8497092212542868513009617dc07380f5972a113a073c00d003a124400f88df0992124c46c8349092e20ec24a88e70512012c2e4809d03f5007e02f804b0a26003400e84950a1a12442f88681003e125c0af85f70086124c27d85a108f617240b7864901ce0a4c128809d03ae005411a82210a46150c5aa81770ae6163c17580f701f203d4180810d1182221c4a28949123207fc0a386b302490436086893b12fa04444b0410d8d5e043444288bf126e245c0a381ff024b0a241618e06821b0434449888b02230a24499410d8d5e139c0a385df1012257470782890c6903e60af8835108621244df8855178a211207bc045078d03d60778e4f0dde3a8c70287eb021a18d44be40ef84f60a2448940e7803a003424b833a80bf003400f801d009612542868513092217dc2f88681092613ec24b851100be150c2a4876504462b740bb86a10b46077c03f40df8012315a02fc33b052608d200ec18300be007413b836a80bf00740c1800d04b210fa027c1c51849007600e81d900be007c0068457000214440c181c7009e13f42ba84a713a2313c2bb87f7189501560ee816f1995013e02580430306007402f801f001a144c2868171000205bc27e804f08162ebc204840d077e22444a8837108f217f40a28b73078a25e400a80e10382184418e8a5c809f07640e3850d000214441d88259080e10141ad804f1122232c415894300aa00bc05885e4803b010c00f800d0002144400e818301be2e9c47240df916e037c46e8baf01dd037e0c1887d000214441e483b10812103440d808f002a1d3c06386d911aa3a5c5b2401d80be012c021801f0a2614340b880010a2205bc0fa821503e60c9c1948c970382060c5ec801d0122005403a8b550fba2ebc2a1804f16660a5c0708141006226ac073405f803e00342898171000214440b7805f01be04940c186690416101c20284010b3a08546c381c104b2010c000804f00961a04286816f136200542a1814516660a5c070814100622ffc00380e782de2bcc4c28c0c81bf017c00f81830a22166c2d18171000205bc1058a691b0e27f202fc01f0d421a7c0c1805f15220c5a02fc18302e214440b7805f0b3e29d42078413078a27f202fc01f001a060c0e3804b00861a7c4e286a1000205bc2c7840708020f6c027847901960a6402f817701c21a0407b80311462037c6048af301ce199416a80f5000e2fec11b8c0081cf007c0008a310086039a06fc8bb116e037c19640f78096) (ReplayFast.packedGroup 6 0x432017c91902e205bc01781cf1179013e006806d005a235c39289290002125c07d804f120a0be402c404f801a01b401688d706120222016c02b00a6003403680010a22076401685f5019224a403980a900fa11ec24b8491092a03ec48e8925051202241938469021a12fc38783b30de6029c0278e4e8113125c2378a07067500b60ec802b001a01b40168841092e031403ec1c7030500b6006806d120a0bd40ec802b01aa032c0ac86a912520164016818280b30114006806d08f611b423784690922125424984bf072a249448b89210c02050403e8059197635c42588d6e80fb32f46bd84b11ae5016613d8379050900b6000851105e20f642068076805700b4109802d067600ac01680590196056c1958329064e096402285130a1a05c40b781c1002a03d420386510306094409e834d092212542fb83ce80b300ac12c802d0caa00ac12c802d03060d34236846f00b20a3400c40598a220004015800d097e0ecc0c184950922143412c851302e205bc139832700b2029c0eb82510bee26ac1bd4059805a005202bc46f04e501560028c54805b00b41cd800d0002144425f8bca805b00ac022800d00da144c286817102de0eac0c18405080610041ad8059094e02941eb83d500fa248c48b891911ae00b40df8349123a015c02a8c3c80af08dc11c8057011232342218d4a8113154c2bd8658805b00ac1eb80a50802101c006806d103e246447788d70112218c4d1802d0162309203ec0e5001a0e4a02cc513075601f40c14057801a32442218d528057015c04a8045001a0004288816f07620ed401581dd078207440ae88c3038a29443b9402b8a2200041da809503ba144400083b50762015c006817102de0f04205840d081212fc0e8815d06e20c7c02c81f50c7e166c09f86dd08ea05d4520802b0581016602c816f03a2015c288859f116e02841e582bc80b305bc0e880570a2207642cf80a1079615f415e88ca80af0254006806d000214440b7891b07620ed402b88d701e607741e08059011507760068513097e0eac0c1405983860dd40008511076205bc1e0840d081201640ba40f382de2b9c1e0840d03a2207c45e805980b20af202bc51100020ed41d8800d00da246c04a817102de07d431f8bbf117a015c2cd80f308162b9a02bc001001a01b472b80a90a2605bc18884bf055a0eac40f838500ae0af2079ce5701e6034a00ec1710a2207d400e860e834b03342fa80ca81e705c428881f50c7e361c0ef859a814301140068cb3054e353a04ac00d000214441da84bf0a2200041d8834d03060adc3c1405f9376242a027c0a110c5011600680010a22025402281d9009e076c02f83b10b3e102c0c1834d097d017e022804f03b602540068001074612fc1a6832e809f02540068513097e017c1ac83ab009e025400684bf00be144c21283c70632013c066405f809e144c04a800d008a076425f84250a2213ac0368001076201dc1b9805f081a245c48d891f03060d8c4ec843b06f5013e02281d9012a003400084bf01e60e8c027807708d20872027c09501e60e8c022800d097e013c21081d90a261434288816f03b6167c2d1840b15ce060c5d486a7064e0ca40d2825304a217c438a81d6834b02fc09e834281e7025400684bf008a0694000851107620bc41eb81da809f000428884950306013c19782f103b5013e24a818303b2000428883a3043e102c03b859f03b50116006806d000214440b78045009e03cc1d881dd092a0e140f941dd808a0034036804f0002144407983b1066a245c0b7892504ea060c1c2840b133a074449188bd0a4a077466a4275812a013c0068469097d03ce006806d008a025402784bf08422474289850d0c16235c0b883a304b2029448c891703060d242328d5519f5013e006806d008a235c04a8513009e03cc05284bf0916060a079c00d00da011448f891b06d203ca0f9c1d1117a33040eec1c5183503ce02783411a25022e0e888bc809f00340368045123e235c04a85130a1a00042888925009e292c3928591097e0ec41ba891b1246109402f89170a860d8c2928d5c809f00340368045123e235c04a85130c36131c02780a5097e060c212832313660eac0e58d59122e022c5978d60809f247c1ba891b06d23582022c0010a22013c0228373076101160278045012a07cc0068513097e109407988eb0c9a23a40ee85e10d05077602788e1008a144c30d84ed1a3903ce0f9800d012a0e8c2868513097e10941e3835b058e2ed418f816f014a060c1d589d9093610ec04580410716345c1bc88f0809f02540f9800d0a26143425f84210c160b1c02783a304b20f2405281a4811714342a1859301160052027c1f30a26025400684bf0a1a108430582c7008a0dac000851107620cd41b8831f01e6168c46e88eb11b219341bc88e91a2e176c45b81dd092a060c1c2840b0696013a0eec50d03b903ce0068095000214441d8833506d607cc28984bf0a1a108430582c7008a03cc0d2c469030503ce0068371063e000428883b102e205bc27d83c1081610340d2815d03a2166c1bc81c5119620640fa827500a617ba022c36b012a07cc00685130a1a000428884bf06da108430582c707b60ec419a8371063e011436e8ba908ce18440d2899d06f2345a022c0010a2202541b681f30a26003425f850d0842182c16383db0762)))) (q (q (q (ReplayFast.packedGroup 6 0x128400580010a22041408383b309e601dc4ad891d11be2124462820505de078203bc9b30932144c286817102de0e7c1cc81c1063a17dc29a40719946133c005816f013a02ec40181070b9201dc2c3884b109e21344248071102101de651896712ba25d44b7882d00e30ffc0a240538016096425080cd02ae163424c800d0a2614340b8816f00a60a2c139802d04a2094c05d87150c95014e12c858d0016128439a80cd02ae01a44d9849901e20034289850d017e17dc029802b020a0ad408b82d70c36261c1cc80d7010101a6006851302e2292c6c3861b04e5014e28684990a2617dc0058259094203340ab858d001a014c4c3861b01d60cc4342805980b201a4035c085134217344ae40698a2614342fb80bf00cf05bc6478d1b046e333202cc8f911de23dc46984851206240404282ef099604ba029c50d0932144c2fb84a1017e26cc1cc80d701c5013e201800b001a05c4000816f02361f7c015833303820e7c0c14045880e0f12017c00904a900ae006832906620ad2005c00b0056003428889ab09d60c7a016c2e105be0a8a005c02b001a144c016802f0016013c351804507f2060c23782af04d10116017802d009e1a8c006806d001624142b9802b00a60114289859103ce248c35a805904d20a440bb82bf00d601a4033881f02ca01c403b88a104f21d4c12f80e480ef05c40b781c10a4617ba038c00d00da00ac016804f00b2166448d891f09ba164449183f10ae6014c277406b801a01b4016804f0b32246c02c891f09ba00bc289800b0d4609a448285730056014c00080a905ee054c3888779021e245c24f8bd903050166006806d005a013c2cc891b0b22248c1f8802f001624142fe85730056014c0008611124a09f402c80a900ea139404b891706fe1f843bb83d080b30034027802d0b320004288898d10dd013e006806d0016241401785fd005a15cc01585130002144449486230c3a1abc02782f90522235c0f381ef02ee0afc02c8067018a01c440f80fb1236166c6f382411142133c13d880f041a1eb202cc00d00da24a402788d70016144c017861d0c46125448282f90bfa00b42b9802b00a60004054812909ce01ac6f2891b101a1c4c5b2400b805e17f401685730056014c006806d0002002c18d8059124a01dc2fa80c9125202a42738a6280b300bc006806d0c2601644944077801600bc016800d00da144c312861b00ee292c2c788d7040a248a03bc00d00da246c017802d0a26189430d891f0902002c2fe85730056014c000826b00f6245c03b8069019a2f64250818280ef07f40b8851102de235c2cf8201114214fc0e04069805a00ac006806d0b22019c4918211103d002e01785fd005a15cc006806d000205bc03489290bea184c48f89250016030c07d826b00ee16642c8891b12460fc44f485230a4e0a7c4504077890200bc01685fd0ae600ac029800d00da0fe40c18077123601ec48b89b3052501ee26e8363021e1e442314077805a0f94015400b801a01b401780691252184c49285f5123e1204015802d019a002c1fc839a801700bc2fe802d0ae600ac006806d000216642c8891b00ea248c00583f111421d8429387ee80d300bc2fe802d0ae600ac029800d00da144c000868d00b2186c06480a909ce01a202cc02f0c2a0162034c2ff14c50166346802d0056144c000851100b2109424d83590762060c205859a80b300ac016800d097e0522027c68d005a00ac28881d900b100be016802b001a144401784db009e01661f285a2809f0034036802f005601c448d8067103e0fcc0298001009e0ba4075826501f60a444508925041a2bb2027c00d00da00bc01580711236136c494802d0ae6014c482804f0306163448b8059123e190473e810e80b30034036802f09b624a417c8001018a016407d404f801a00bc26d802b00e200b4288859b00022e62017c00d00da00bc49486dd000200b4027802a805f0004016802b005e013e1f2807a805f0004006806d015200ac0298171005e013c482810d0e1e1bcc18489a904e6031c14880fb124a123c3a8404f80020034036868d005a00ac28886050c02247c49284950416060a017c001001a01b405482ff09ce00b42b9802b00a6298a016c02b005a013c034802f01a501a6006806d00d21a94494802d123e01dc2638605052203ac482407780d20034352802d009e0dd4036891b123e00ac0ac807706d235e203bc929131e15e4041892280d317f4027802d0056144c03486230c3600bc0618077185a06540094077801a01b4015804f00d224a4016891f12361374029800111ae01dc4c782fd1bca202c3bc810f122e104424f818280d3003400086a90e4a31da027c02d00560034289804f00d229ac3118a4b0d520c4c0e383b9030501a6006806d005a247c02789050d4a24a430289ac809f00ac02780690616030c03e8a07002501f6006806d005a247c000804f018603ec241802b00e2235c18586a912520bf426f8069103e080c02985130bfa29ac56d891707fa021c36c81471c0a1e2c34c8461082e12a425f892080e705c4584404f805a03340748359005500be000807b061209ba016c02b009e060c048800d00da00bc01688d70056000403a8161018a0cea017c04f03060034036802d11ae1c94494802b00a60004203840508020aac40f8923015200bc11f86d91d2e) (ReplayFast.packedGroup 6 0x1160398d0e805f007404c81bd0f7500b6007801d0016003428981710a2209a435482c504b6167c31f81f106a608540a584091c461a24022402b801e002c00681710a22055c166401d8736007414880470056060c24f80528057007402380cc803b00ac027801d04d6002c026818301921294289800d0616186c3548155001e05c4288816f073e00b45a9859e805b0ab419080128057013402780c9003a09ac2fe818308f6003c017802d016a05bc24c802b008201242e48023046a148c02b849d1096211c421885300a220ca02bc0b5001e254c4398967126e25ec028c4dd09a60b42015c04f001601340aa830b00560ab400a402b801e013c02680c90a260034185801d0c361aa4288859f0032003c027804d01920dd4017802d0a1a144c2f981a3003a09ac2fe800b030611ec0aa830b01e205c40b78b79044627f400a8523013600a409a802b04aa0a0452080dd013e39ac165402b801e18f447a88ff11e20a241f785fa803b002c0268183009e03240aa802d001e003426d826501d60074015828b02720162027c04d005e00b4007800b000214440678183092211b402781070769013e0b7850d0a2617c4020806b014601443dc404d805e00b4289850d02de033429c8079030617c4020806b08d205bc020806701c500be016800b0a2614340b7802f009a041c02785f1017e2e2c401404f801600bc02681070a720332026c04d001600bc099802d001a144c286800102de047402784db0626060c237864b054205dc40184990506002c0268001023a003402784db030611bc289816f005a00bc286864b054204e4401404f80160134000811d00d200bc0988a79009e01f403883391401013e0c1800b005e04c4067858d031d0136005802f0266003408282b50602032a017c183017602e40b8816f03ae112421e8447005e2e944b1402f82de2e3c24c842b0462003c005800d0a2614340b880010a22186c381830d0a660a2c35481150236094c25381550c7e0ec42cf83b70b7615240cf802f1512348c69681931a5100be006816f199a33440c98cc6805b002c0068001005e013c03d805703061a9c03b811500fe00b405c8687017500b60068689001a00040078511009e015c03d800b00ee060c354804d022a00b40e5815507620edc215867302e218fc2cf85a501ca00341a8875d0f6a00242b585511a7100b6017804f00ae060c00686a7000201ec0058077022a01fc289850d08de0a8401685f70d0500b60b7802d04a101fe28984970186187a03bc00d0e290136006804f00f6002c000804d0e2a046a026c04d05c20034000800f009e015c3548381001600bc0c186a700ee041c289850d02de11bc30f80c30d0602e42fb8113067e32146908d1105a6330a03bc07b001600340008715022901ce0028c6a80af144c01780730c3a020402b807f001e060c249800b092e055400e89ad001e14442d1807703b6020c13080e48107003c006890b107e244c48a890d120e0fbc07786b309c6036c38a8860810301cc131407f80e614e45e380ce80e7015c027802f00fa0a3414783ed00e501f6289817104e6032430d4073801a144c2868331051617dc3424057809e01ec017800b001a144c2868171000204541738685030601cc29c85f700fa0a2c02b407d80fe01ce289861b00e6034a03dc00d132101de47588e70c022352034c1570015013e00683270d1101360068688805f0ebc0b885ea801f013c026802f001e0a440c18495019a014e067823301d5013e026802f0ca9013656d800e805f003c251818300160034000816f080a10042038017005e1c540108e23025900be070802f00021004203804d002e1434202800f001600340b8851102de074401880450d120c9c19982db0536045408d8155168e18fc2ce8c2501620bcc1cb88e4808b05bc0e8812c805f00042008407009a1014007829102de0a5c38b812c801f014c0278069044a011427d800f00320e24022800f0032013c034822500160034289850d005e055c0aa898702ee123409a83c300e2033c5e6849103ae00b405185f7025501ae042806b11ed01c628980c90c360992017c171009e01a4112800f003205bc0e08523008a2aac23d800b001a144c2868001019a032c373849108de11a42fa8a07022e0bac193811d074601c42fb80bf01ca00bc0714071801603c40b8816f174a09442e4809d01f2036439e86ef12fa224c74b84e7029d01a6007801500a703a4022404f801e013c5368044809f14340078543008a13ec005800d0a2203a45558015046a289414680cb019e055423783e909b61672022c00f0306101c00a801705321434007800b008a060c2028543080e005420080c50a26030c30f8157001a09a41548017134e05c40b780530382086c0188c28808b003c0278183080e011400b404f801e002c2868001009e04540c18405080e150c00b8053801e05c40b781c1046a0ccc4d380b2809f003c006850d02e205bc0c18405080e150c00b81c106560ccc15a400f8806060c12c800b001a144c23d84a109321634066815700a60a34503800f0bfa186c4c38071009e01dc4ae404f80160964250873500a611ec24c80cd0b1a0a340078157140e17f400685130c36261c03880690a1a05c4000816f00f6013c1d1804d073e070410d831d00ee00c42fb88f701460b3a03dcca30932)) (q (ReplayFast.packedGroup 6 0x661038b35036600640768499074103ce02889f51b8103ae2a88d4e81cf272c20e405381d6039c0298cc70a9e330c33d8c6e806300c45898b3f098a1ca2029c05301ce011465f80ef96520e1c0888b7706aa2ee2029c05301d703340058cc480a733040298cd10aa600845328c6f198e12c41538dc11829014e653806901b2014a073c0cd198903962168a028147028c080401381c21ca40da8b5104da042c00940e388562b4206ec51d0b8203f206cc02716ed0336003806b1879032e1db80bc81572a7439f875a815302ac1b840a5849e037203dc9f700f500465f989d704e2004450b4099885e0a9c36840878462026203ec23115c501ee4fd8a3680db029c05480cd1401016e3fe8cea801711cc1ba800b155613fa026c1c5197d00c60fd807a805f330c6428a091a21002e017805b18720b0c01780e7006211cc3eb800b18d6310c62d8a7118d9002e0178c45005e11cc3eb800b0042016c0b68c550aa60a9c6ce8dad04ba1bf439b8dd3045a050c1188101094e38d4026815f064e0cac0e9818a805f00bc018805b000a32a202dc4b9004e01366c680ca805f039c017803100b500be018802f000a33da017c07d01e201b4018804d000a0b0c6798cf90d1e2a6c239802f0d4a084c56b8b0b0d223672026c2a7009901f603e82c3010d01f62ac87d3001500c606c800b97b60b0c0188c450062002c02dc00519d100c6005803100a730f40028cbe8063002c0188c4f000a33ca028c23706b900c60058051006231542a9806f01ce310461c8a5318a500c6005805301ce00ac2a98797000a1cec5b082a7045a08dc0188c7880a7002c028804d800a33e2005c051001634640158d1f0aa634445ea8e3506ee0eb4029400b801630f40058c4f001601440378c551872154c153802f1b4e3142005c36100160254005805101ce01bc015806d19a22da402d8cce80170144005836100de00846a7809f054e30940178aef1a95002e02880e700de00ac03680a501c6013465b82a717aa38d40178377075a3544005823908563ad403e404d8aa601343cb819f0e4205ec11c805b005e32d202dc5530d1e0a9c6ce825d033a076472e81a9061e0c4402d8a5481c70b242a98da7005e34a2052c02f1aa6153c542403188e602946e88b59021200c206ec0c1031206140c540db82ee07940a840d982da1ff206bc52100ad011e023802a81770d1c05d40838872020a069c387003d033e10781a6819b0a6435d40cb8a0638d2024c04916d903260b98044818b142c4e340c3944634ca016c02d005502ee34e8125085e358a05ac23713e6064454e40b39c8636f41a8834f0836107426a84c308fe0fd409b40b1963e0e44055cbb1091a2c12054c1c11401029e1998b8f0e310296239870a814709745de40a1885627fa04fccaf058632ca04ec42f046e391a04dc38f056d025666282c3199501160048045012902662178db0808b156427580451989025e2178a02812b0114560409388561064181404580120112044cc3303f23142042c46d01d2084a022c021011618a4042818d0126148c0d080050112311c000838718a201141048c32811318a41618bff077a0222049c6290ab200145ff8c4d05f62c4c1c68c5108ae311c1de8a5881132ffc0448c4e81231e0407f408f8ec62932045c06b0cd502260e285a70a9e19da043c5c7096e15640bf8306810b02146978629159502160288be10cd5020e1ab832c8103070c517407580e601d203fc271138501f638f8739045205ea03dc1b5169501e611c842d1b7d01de2e28475036d000600086d4803f000400f4075800213da039c001169901c600080aa80df000472a406b80023a82034c0011c65019e0008a2680cb000474340618002364202fc0010a29016628e8057960e0e1c373837080a71d6c215800a805f11cc01740518b8e1d5a027c51f0ff901360cc819b03b209740d487e702310126127850f00220122006c0bd0cea0edc58785d48007000428e80e10006112c1af87f9017e0b7c0064049889602fa023c1bb163e1b6c6d586d700ca00ca022cbb1160a0114110828d038101160008003020638ea01fc001141900de33180f68063000438580e1000637441858013174a09cc03080b9067200dc500402f8b822eda016c4771cfe06bc037870a8057000400140218002396200ec001070e2ee40014015873216c2007c0011b22078c37f8b7702ee065c14a8062801b00fc09f400b88e6108a000c01d0056024c0058001001e1444093801c801700ac005801500020074204816f00422a5a005c00f005e05c4005878903ea00b41dd802b003a003400a84091c4630940188715025900b600686a9062600b2017c02b003a003c00581710a22166c2cf8311005a05540f88215152d00b6015800d034900ae00e800f0a2200ac02384090816103400b802d0b36167c1888316805b00b4007800100560074023840d00ea13ec15c840b081205c40b781f5011e0e140e882bd118621ec45b88bf119632040df8379189100b600e83bf008d00ae00780c506ea002c0ab80c302aa00742898171005a188c01781f100560114154829d058a0e741dd8049000a317c62d826100bd01260b88c43000e3412022c00f003a01145d583ba808f000400782a4808b05c4022402f8a26188c00e800f02e214440e6859b03ea0eec017829d0552) (ReplayFast.packedGroup 6 0x1ac03780e100d901ce69c8d310aa239c40d08da917420372032c00900ca112c59b4065803a34e46978d350aa2279433a8dbd00ca2bcc19e86de80cb14640328dc901c632ba038c3b715e1007602482ed058603ac0108387066e00741db842b06ae0aec1b784570fb60b746a080bd1a7d017e0038c4c80930014028806b0092035c62a80df1896314432b806f187101460358012802b012c00a84ae80970efc00a89dc80830b0c69e403f800e34e2006c189030e08c40e1800c80772ca4069403587060002019cb3d0001005e28f80c4802730f40028001197d00463d38bc08007001c62540018002005c61e4001802e31140098033002e0044001800106c2008415e86170aae1e5c50480410e42170401f8179033e099c61940138042005c02f803300e601c4009803a8067005c62280170022017c5be842b004212dc13b8c3917fe157451d80888023036400b8c45002e00040088c4b1872008430b8a09006601fc619403398aa2ffc62984b1054e00cc22e8db71866090c12e81431c750046000801700be00d462580210aaa012c59f808d057a2ffc626872f077a0de406d809d1cda0ccc0088c328097157c628403580be005c000804b006a318c61d8c67054e154c6d68d9d1b4e1cdc12e8c6500a21ca461a8c610cb610ac1234035804201cc62782bd162e03f4738823117fe30cc1de803480e7313c2a98c548097005c02f802100962cfc038cc4d0d3615b45ff405f802e000c623401181c208f2001c017188a000c29b8003002e017c02080110c2d017e00185370097005c34d8041950a3142001c06f0042005c6258017008230e4000805f0006012a02fcbff186608dc01986c318aa1e1c039807518a22fdc6294041802e0102025cbff014e3142020c2bd189e03f411c82371866000c628403b941230ca00cc55700bd005e0038001802e331400b8cc1002e000400c806f0016331c04a8ca714a2329c25880d113de333a00cc0170002334200bc0170032344a019c4b1054e03ca017cd3503f2110c03887f88033008400b8c1f00321ca412e8017005e00cc01d8d2f007e155c0e28aad0026321a01dc03b1a422d440da8b77004e018c657809901c2321a019c019002e1ca412e80fa8033005c00c8d2f1a6200bc0198d21170e307a019c017183e00045bb80270a6e0c7c5778d34805f005c0008d388033005c0008d39005e307c0198d2116ee009c657831f0962026403c8c871a6a038400c874901b6093405f80b90856047c0488ad0806734c40618d20805f000400b8d390aa22bcc7248239046e34d4643801b80de000a00bc01b005e002c68a80210066005c68b40339a22015c1c3851d050e346c1048c8280630a9c2588b2d014608ba017c02f00372c4c0fd81b50e520e44063801b0a8e0084019402f858600bc00580311a4634ec69e8a23021100c601782c3000200c46938d4f13c63234037809f054e12c40168d4d01d61e12018c04113c6008402580311812154c6c7850714fe1bec4cb823100de10ac0608c1302ba047c25880fe8097010402585530a0e29fc4cb8231085637dc4f182c301e9012e5118d48808334b42a985071b7a363c37d8a09190a29fc118806f195a0b1c5688093165900c60108c2a805f2ca40058057160e0e1c28e83710056007c1d38bb9092e0cdc2284011864a12dc0418b7c800300046898001011e330468880111a362e7450d801785863464511802118350046688802f00620b0c68c8d17002e004468e402f8016265468a401782d2141a000c001002e330c6628559012a0b0c029803100560084664802701a2038439780a9199e2adc1bb802f020e153c05583d2805f330c0058cc7199a16e44ca81690eb5005e000808f19890006000802f008234846438237002e2cfc69a84330d861d8c1a88021077a307a00bcd21190e08dc0108c1f00962df43eb8103085612446d886e90e3a1d7c0bd8351069e067c1db837707422abc00b80c71532065a025cc871a42008460f8237173e012c3248d2f085e1b143758db101650106000802f0042307c643823716ee009c657812100f634bc29b804115e6074409d89e680f708dc60f812115e605f4724871f139e1bac03980af086234d2017c08f005e0b0c00585591912321403d82fb01ea0084604402f811e0b0c005802f13c603da017c9e1005d023e00580ee8003023c05b80ef01ba02dc04780ef016e04140008d34820b01bc0478d2f014f08e42e4802901c2029c500819f036605ec39388030e3e09742158dbd1baa374205bc0b7020a00c416180211846309460e80e101520ddc0ff854f01570974055410980423082082c0b701bb008460f40b781ba023c2ac82c3020a0044070872f156e041c19983d3036202dc0a841078b7e07dc0bb819d049a1a046c582d90171041655580e10e5e113440140dd811e34bc690806f01ba34d459f8d3101c200a43978ab715e60ef45118d3301b60ccc1268a010172067c08f8a0b1741037607080290b9208e40538a01033e05ec393871f04ba36f45378dd080ff01fc1d2408f81ba002c0478b93183d040e0058277195d023e0058d2116fa10ac2218d3504721b0c04740dd888203745c841018016344a01fc5c1007d03ae2a780ea81fb1afc5d640fb95e62ac469a40f988ba183207bcd3d1432322207acc8d1446322a076c45d0f85))) (q (q (ReplayFast.packedGroup 6 0xef404b808f004e01ec3da8721012a05e413f80ce802f00a4000857300e233a2006c08b19da003401980210112147c0008d2f1a42307c00b8d34801b02dc676400b842e00ca004c51f014900060258001004602ba000c00b001a004425a800d00120184005800d00222bcc0008d210a6e005469a80bd190d00060058061183e000404e8d34800317040058061183e000400c80a31a61003600e806100460004006853719ea32fc4fc80c301960532006c06100190076030801d001b008c005800d19d9007601180691952008c016853719ea023c39d803f0dd614840308c19003a33e45e78c79014200aa016cce9004700cc26c80330046002c0168b150ffa06b4285819b085202ec06383a0805b00cc01681ad1d3a0cea016c4b900022cf401980230112142c29087490426056c38580be804700042e0802c801b33ac03a8c1880030004068800d018a0002006c00b004633b4324800d005e0402006c101001633b40088cc5004634cc35b800d1b7210ac69a87b7018100360c08475000201dc01b80668003002c006805d0a6e344c5758d331a6234d40318da90f42017c6768001006634dc31380830a5a067c1bb8167010212ba02fc00b002200546628a49190d0176035805c805f00440058d37005e331202ec00d00ba002c6908b7d172610ac0558c1e80bb00340058d33001a002c04b8a291a722bac6988c4915b2002c62480011a6e1a3c091805d0125011e12e80a6801b001c05980cd001a004400080b0801b02cc0668011000e00346298b3d19ed003602f80b3019a011c0038011012200346798b3d189d003603187a10a6e169c00680b50a5a189c59e8c50816b14841bb84af076e295c5c4400d8b4e018c3d3801101723104041819f001a030a023c0b3019a02440238011167a33aa059c173013f00cc064409983420c54031405f80d6017a048c02100ea001c0358bfe80eb0ef404f8009012201d426c8007167a3132048c417006602ca017c0990e6e002c1308daf016a024418f802f190d000659e800081a30314064c06b00122eea062c4d90065030e5f08cf8815f02bc62040c1847229da05ac261016902760318da9038a0ef4055817d0ba2027205fc3ab0e5502f60398e308177109c214843d0e3500d628f80ba800300d400040b9817233aa05dc24b056102e629b8cf4816f2c5401940b5846e026a059ccef001601e2038ccf319de30644fc807302fa08dc11c8c7919ea01c4678807f00f101c65118b8900e233aa058c06b18810076078835d13a608c411d8cbf003a31e2057c00b0ba501fe03f838d19d501fe01483bd015e2c4c058845700fd02be1de83e306e20ddc03d4017802e0392056c017162d02ae00b8a028153005c56a40a7802e1ec2051c0170ad9027e00b8e76813b005c5b5409b802e2a7204cc0171b59025e00b8d8e812b005c2b74093802e160a048c0171d3d023e00b8796811b005c12b403d807a2d0a044c7fd00650036290800c8107005c759852e80f7005c71e40739b52018e00b8e7080a710bc4cb803e808b265401fc0170a0d00f600b87ae8073005c05a403582d61ff2013c0171c9100960d681888047014c6764017802e0044022803d002f01cc00b80eb167a0b0c30b8551007d005e2a680730106000400b87d3058615cc0d684d9162a2b7c0d58039033602345bb825d0046008401a806300f605dc06a8345018e1f5c27a845301d2009c57182e305ca0b5c3378669094e0ea41d6868d0432060c50882b307d614d4012841d01121dfc3be8d371a421f646cb860d0c120d3c22c845b0f3a1d543b7877706fa0f342958a72811310743bf87d9011203e469540898efa365c04480070bd102261a7836706ca2bda013c54d04620b54170866f094e009c1158d151a2202ec20e877d0dca365c056834f192a0de464c40278e7236f40138d2f01ce3482013c7391b7a1ccc3ec854d004a03b420e8d51085a34aa00bc07301062ddc00081ad004e022456f819b16c6089c4eb801681131ff40004083967a01ca03dcadf03d606b40f680db04922b8c0e481d480e701ec039407f956631e203dc2c300f333b403ac06b177501ce2a78cf280cb153c3604055806632fa029c011198a032469c4049802a014a00cc517003100b628f801880230084008802c808306e4122402b8b8e182a012c0030081004600880250a12148428f801b001613ac29a82c3009200145ff8a03188d009600d8057004a01ac01540258022006c161800b00aa1564032807313c228e4012804880e701ac565406580aa004400d800b00ca141c6de800500da01cc04b8c4680e715641f18a8b158e129c04d8dd9083d01b60358c4a80ab004400d800b00ca01bc002806b00a901960358a4680ab311c62a8c4b013230e2012c02515450046008804b8016006a020c0411a5d00f62a8803c808f001c623403d80d60152008c011005b01ac569401180d60044565402b800a2ffa008c01b008e012c037806b005600540168085007a08c412789af1c2200143988c4d00223142025c01500d6058a01ec0e1007a162405f4047808e006e03586ac802b006c00a80448093001434d40158a42005200ecbc90a42062c3e08da08037007400d852100962f2200dc049031a008400d4049803a110459b401d803a05cc024401b803601b200ec06500920074004807280db) (ReplayFast.packedGroup 4 0x33a4035800b068e00a403f8097007e023c37d86eb1b7a1cec0378085195200c467c8559002633d428f80410e5a191401a801518f2021c0214015849e25c2009c00b008a000a007c00500a1000e000800f000a331c0088cef035a3454001800d00420b0c0cc819b16c6097470d807d0135000e0008003001f00040028cc700222cf4677400b800200140058cc71a4614840088cef1a2a00941188057001a28ac0d6809b000e0974625819703d2003a005c01300160014661801100b5002e0028013198600540088ceb16ee0084005401580260014661851f1a5200446758c8515f6011c6884013800a0074290851d00aa004c00b8ccd002a332c637803d08ae0f9c00d401d80ae003400e801100d602dc5dd401d80ae027c0064017800a012402a400581660034011801d000a014c00f4005804605cc0198017004200140358c4d01462ffa011c02702e600cc00b8163004e05cc01980170042307401183e3163e0264692401f82e600cc00b8b1f07220f8c1ea8a4701c2007a013c06b02e600cc00b8015148e00e4569401d8002007403640238166003200ec1730066001400bc079058600046778021183201fc6788cf30b4e05cc0e889f9002e33ac1c38741150e01cc0bc852b00b200ec1a28a92802f005c00cc0211831005e0b9804d002e)) (q (ReplayFast.packedGroup 2 0x400680030016023400380a9015a10ac00780091865003e00580030002003426c8007015a02340f6800f184e35140328d4a801f06b45b6806b18650006010800f000201ac001800b0586013c56f8afb16be097401f808f15c6265439d82310456346a004c00918a10006007801100320004001800f0022) (ReplayFast.packedGroup 0 0x1001a001406680030022000403c40038042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30551 : (runProg 6 (evenMask 217) (s30551,get4 s30551 0) p30551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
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
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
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
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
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
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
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
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h73 h75 h85 h89 h101 h110 h111 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s30551 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1206 32),Z5141,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),(R Z6890 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3006⟩,⟨⟨Z357,Z4206,Z357,Z357⟩,⟨(R u32 Z1425 32),Z5459,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),Z7224,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3191⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4462,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5849,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2484 112),Z7594,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3451⟩,⟨⟨Z922,Z4733,Z922,Z922⟩,⟨Z1845,(R (R Z6401 u21 21) u85 85),Z1845,Z1845⟩,Z2807,Z3701⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4010,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u96 Z1244 96),Z5183,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,(R (R Z6975 u21 21) u85 85),Z2110,Z2110⟩,(R Z3050 u115 115)⟩,⟨⟨Z472,Z4270,Z472,Z472⟩,⟨Z1473,Z5541,Z1473,Z1473⟩,⟨(R u112 Z2286 112),Z7262,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3252⟩,⟨⟨Z676,Z4534,Z676,Z676⟩,⟨(R u32 Z1636 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2558 113),(R (R Z7643 u21 21) u85 85),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3496⟩,⟨⟨Z993,Z4916,Z993,Z993⟩,⟨Z1865,(R (R Z6460 u21 21) u85 85),Z1865,Z1865⟩,(R Z2838 u115 115),Z3761⟩⟩,⟨⟨⟨Z283,Z4078,Z283,Z283⟩,⟨Z1333,Z5253,Z1333,Z1333⟩,⟨Z2171,(R (R Z7095 u21 21) u85 85),Z2171,Z2171⟩,Z3100⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4334,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1520 32),Z5712,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3322⟩,⟨⟨(R Z723 u110 110),Z4602,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u96 Z1656 96),Z6178,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2674,(R (R Z7672 u21 21) u85 85),Z2674,Z2674⟩,Z3578⟩,⟨⟨Z1037,Z5056,Z1037,Z1037⟩,⟨(R u101 Z1954 101),(R (R Z6492 u21 21) u85 85),(R u101 Z1954 101),(R u101 Z1954 101)⟩,(R u113 Z2927 113),Z3821⟩⟩,⟨⟨⟨Z328,Z4142,Z328,Z328⟩,⟨Z1375,Z5303,Z1375,Z1375⟩,⟨(R Z2212 u11 11),Z7152,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3141⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4398,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1558 96),Z5748,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2408 48),Z7546,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4670,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z6224,Z1765,Z1765⟩,⟨(R u54 Z2744 54),(R Z7703 u89 89),(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3639⟩,⟨⟨Z1173,Z5072,Z1173,Z1173⟩,⟨(R u101 Z2015 101),Z6632,(R u101 Z2015 101),(R u101 Z2015 101)⟩,Z2984,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3883,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1215 32),Z5145,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),(R (R Z6905 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R Z379 u4 4),Z4222,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1432 32),Z5480,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R (R Z7231 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨Z652,Z4478,Z652,Z652⟩,⟨(R u96 Z1603 96),Z5864,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2507 113),Z7615,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3456⟩,⟨⟨(R Z933 u66 66),Z4751,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1850,Z6424,Z1850,Z1850⟩,(R Z2813 u51 51),Z3708⟩⟩,⟨⟨⟨Z247,Z4026,Z247,Z247⟩,⟨(R (R Z1275 u9 9) u17 17),Z5189,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6980 u21 21) u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3055⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4286,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1488 u21 21),Z5586,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2301,(R (R Z7411 u21 21) u85 85),Z2301,Z2301⟩,(R Z3261 u111 111)⟩,⟨⟨Z692,Z4550,Z692,Z692⟩,⟨(R u96 Z1644 96),Z6080,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2647,(R (R Z7649 u21 21) u85 85),Z2647,Z2647⟩,Z3514⟩,⟨⟨(R Z1015 u4 4),Z4924,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1906 101),(R (R Z6469 u21 21) u85 85),(R u101 Z1906 101),(R u101 Z1906 101)⟩,Z2865,Z3765⟩⟩,⟨⟨⟨Z293,Z4094,Z293,Z293⟩,⟨Z1350,Z5261,Z1350,Z1350⟩,⟨Z2178,(R (R Z7109 u21 21) u85 85),Z2178,Z2178⟩,Z3105⟩,⟨⟨(R u75 Z557 75),Z4350,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1530 32),Z5723,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2359 48),(R (R Z7506 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3333⟩,⟨⟨Z740,Z4618,Z740,Z740⟩,⟨Z1723,(R (R Z6188 u21 21) u85 85),Z1723,Z1723⟩,⟨(R Z2678 u115 115),(R (R Z7677 u21 21) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3596⟩,⟨⟨Z1133,Z5060,Z1133,Z1133⟩,⟨Z1977,Z6544,Z1977,Z1977⟩,Z2946,Z3828⟩⟩,⟨⟨⟨Z335,Z4158,Z335,Z335⟩,⟨(R u75 Z1394 75),Z5309,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2219 75),Z7160,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3153⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4414,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨Z1570,Z5760,Z1570,Z1570⟩,⟨(R u48 Z2456 48),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3417⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4686,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u3 Z1783 3),(R (R Z6302 u21 21) u85 85),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u54 Z2754 54),(R Z7721 u89 89),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3649⟩,⟨⟨Z1191,Z5091,Z1191,Z1191⟩,⟨(R Z2028 u111 111),Z6660,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z2989,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3974,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1221 32),Z5158,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),Z6932,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3031⟩,⟨⟨(R u68 Z386 68),Z4238,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1446 96),Z5502,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R (R Z7237 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3225⟩,⟨⟨Z659,Z4498,Z659,Z659⟩,⟨(R u96 Z1607 96),Z5871,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2517 113),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3464⟩,⟨⟨(R u3 Z944 3),Z4778,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u68 Z1854 68),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2822,Z3721⟩⟩,⟨⟨⟨Z267,Z4046,Z267,Z267⟩,⟨Z1307,Z5211,Z1307,Z1307⟩,⟨Z2146,Z7032,Z2146,Z2146⟩,Z3075⟩,⟨⟨Z497,Z4302,Z497,Z497⟩,⟨Z1508,Z5649,Z1508,Z1508⟩,⟨Z2314,(R (R Z7427 u21 21) u85 85),Z2314,Z2314⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z702,Z4566,Z702,Z702⟩,⟨(R u96 Z1648 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7654 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3553⟩,⟨⟨(R u68 Z1021 68),Z4935,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 (R Z1920 u97 97) 101),(R (R Z6478 u21 21) u85 85),(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,Z2885,Z3773⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4110,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1354 u89 89),Z5265,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2185 u110 110),(R (R Z7115 u21 21) u85 85),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3115⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4366,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1534 32),Z5731,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3372⟩,⟨⟨Z748,Z4634,Z748,Z748⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6196,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u54 (R u49 Z2686 49) 54),(R (R Z7685 u21 21) u85 85),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3616⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5064,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z2001 u37 37),Z6564,(R Z2001 u37 37),(R Z2001 u37 37)⟩,Z2965,Z3832⟩⟩,⟨⟨⟨Z346,Z4174,Z346,Z346⟩,⟨(R u75 Z1406 75),Z5389,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2229,Z7205,Z2229,Z2229⟩,Z3157⟩,⟨⟨Z618,Z4430,Z618,Z618⟩,⟨(R u32 Z1575 32),Z5813,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2462 48),(R (R Z7572 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4702,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6344,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u54 (R Z2759 u50 50) 54),Z7768,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3656⟩,⟨⟨(R Z1195 u85 85),Z5103,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2038 48),Z6670,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2993,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3990,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1236 96),Z5167,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,(R (R Z6959 u21 21) u85 85),Z2084,Z2084⟩,Z3044⟩,⟨⟨(R u68 Z398 68),Z4254,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u96 Z1456 96),Z5534,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),(R Z7242 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3234⟩,⟨⟨(R Z667 u73 73),Z4518,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1628 32),Z5930,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2551 113),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3489⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4900,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u68 Z1859 68),(R (R Z6456 u21 21) u85 85),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2833,Z3756⟩⟩,⟨⟨⟨Z276,Z4062,Z276,Z276⟩,⟨Z1316,Z5230,Z1316,Z1316⟩,⟨Z2164,(R (R Z7070 u21 21) u85 85),Z2164,Z2164⟩,Z3081⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4318,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1516 u85 85),Z5679,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u101 Z2339 101),(R Z7435 u89 89),(R u101 Z2339 101),(R u101 Z2339 101)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z718,Z4582,Z718,Z718⟩,⟨(R u96 Z1652 96),Z6156,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2669,(R (R Z7659 u21 21) u85 85),Z2669,Z2669⟩,Z3560⟩,⟨⟨(R u68 Z1029 68),Z5044,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1937,(R (R Z6485 u21 21) u85 85),Z1937,Z1937⟩,Z2891,Z3799⟩⟩,⟨⟨⟨Z310,Z4126,Z310,Z310⟩,⟨(R Z1358 u89 89),Z5280,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2192,(R Z7122 u89 89),Z2192,Z2192⟩,(R Z3131 u57 57)⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z4382,(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨(R u96 Z1548 96),Z5743,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2404 48),Z7524,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3392⟩,⟨⟨(R u75 Z767 75),Z4650,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6210,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z7695 u89 89),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3620⟩,⟨⟨Z1148,Z5068,Z1148,Z1148⟩,⟨(R u101 Z2007 101),Z6590,(R u101 Z2007 101),(R u101 Z2007 101)⟩,Z2978,Z3852⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4190,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1418 32),Z5430,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2236 u111 111),(R (R Z7215 u21 21) u85 85),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u54 Z3166 54)⟩,⟨⟨Z634,Z4446,Z634,Z634⟩,⟨(R u32 Z1579 32),Z5833,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2471 48),(R (R Z7577 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3439⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4718,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1821,Z6376,Z1821,Z1821⟩,⟨Z2795,Z7792,Z2795,Z2795⟩,Z3684⟩,⟨⟨Z1199,Z5122,Z1199,Z1199⟩,⟨(R u48 Z2045 48),Z6710,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2997,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z3880,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨(R u32 Z1209 32),Z5142,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),Z6897,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3009⟩,⟨⟨(R Z375 u4 4),Z4210,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1426 32),Z5462,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),(R (R (R Z7227 u21 21) u85 85) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨Z646,Z4466,Z646,Z646⟩,⟨(R u96 Z1600 96),Z5852,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2485 112),Z7595,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3452⟩,⟨⟨Z927,Z4734,Z927,Z927⟩,⟨Z1846,(R (R Z6402 u21 21) u85 85),Z1846,Z1846⟩,(R Z2808 u51 51),Z3703⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4014,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1245 96),Z5184,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6976 u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R Z3051 u115 115)⟩,⟨⟨Z475,Z4274,Z475,Z475⟩,⟨Z1476,Z5564,Z1476,Z1476⟩,⟨(R u112 Z2287 112),Z7280,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3255⟩,⟨⟨Z677,Z4538,Z677,Z677⟩,⟨(R u32 Z1638 32),(R (R Z6056 u21 21) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2628,(R (R Z7645 u21 21) u85 85),Z2628,Z2628⟩,Z3506⟩,⟨⟨Z1002,Z4919,Z1002,Z1002⟩,⟨(R u101 Z1899 101),(R (R Z6465 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2839 u115 115),Z3762⟩⟩,⟨⟨⟨Z287,Z4082,Z287,Z287⟩,⟨Z1347,Z5258,Z1347,Z1347⟩,⟨Z2172,Z7103,Z2172,Z2172⟩,Z3101⟩,⟨⟨(R u75 Z544 75),Z4338,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1521 32),Z5713,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),(R (R Z7502 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3326⟩,⟨⟨Z724,Z4606,Z724,Z724⟩,⟨(R u96 Z1657 96),Z6180,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2675 u115 115),(R (R Z7674 u21 21) u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3589⟩,⟨⟨Z1095,Z5057,Z1095,Z1095⟩,⟨(R u101 Z1957 101),(R Z6512 u89 89),(R u101 Z1957 101),(R u101 Z1957 101)⟩,(R u113 Z2930 113),Z3823⟩⟩,⟨⟨⟨Z329,Z4146,Z329,Z329⟩,⟨Z1378,Z5304,Z1378,Z1378⟩,⟨(R Z2214 u11 11),Z7154,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3145⟩,⟨⟨(R u75 Z594 75),Z4402,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1559 96),Z5749,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2409 48),Z7549,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4674,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z6226,Z1770,Z1770⟩,⟨(R u54 Z2748 54),(R Z7715 u89 89),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3641⟩,⟨⟨Z1180,Z5077,Z1180,Z1180⟩,⟨(R u101 Z2016 101),Z6644,(R u101 Z2016 101),(R u101 Z2016 101)⟩,Z2985,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3884,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1216 32),Z5146,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),(R Z6906 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R u68 Z380 68),Z4226,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1440 96),Z5487,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R (R Z7232 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨Z653,Z4482,Z653,Z653⟩,⟨(R u96 Z1604 96),Z5865,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2508 113),Z7621,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3460⟩,⟨⟨(R Z934 u66 66),Z4757,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u68 Z1851 68),Z6428,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2815,Z3716⟩⟩,⟨⟨⟨Z261,Z4034,Z261,Z261⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5192,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,(R (R Z6981 u21 21) u85 85),Z2136,Z2136⟩,Z3056⟩,⟨⟨(R Z482 u9 9),Z4290,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1489,Z5603,Z1489,Z1489⟩,⟨Z2305,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2305,Z2305⟩,(R Z3262 u111 111)⟩,⟨⟨Z694,Z4554,Z694,Z694⟩,⟨(R u96 Z1645 96),Z6092,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2648,(R (R Z7650 u21 21) u85 85),Z2648,Z2648⟩,Z3515⟩,⟨⟨Z1016,Z4926,Z1016,Z1016⟩,⟨(R u101 Z1907 101),(R (R Z6470 u21 21) u85 85),(R u101 Z1907 101),(R u101 Z1907 101)⟩,Z2872,Z3767⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4098,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1351,Z5262,Z1351,Z1351⟩,⟨Z2182,(R (R Z7111 u21 21) u85 85),Z2182,Z2182⟩,Z3108⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4354,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1531 32),Z5727,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),(R (R Z7508 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3335⟩,⟨⟨(R Z745 u11 11),Z4622,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6190 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R Z2679 u115 115),(R (R Z7682 u21 21) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3613⟩,⟨⟨Z1138,Z5061,Z1138,Z1138⟩,⟨Z1996,Z6548,Z1996,Z1996⟩,Z2958,Z3829⟩⟩,⟨⟨⟨Z336,Z4162,Z336,Z336⟩,⟨(R u75 Z1396 75),Z5312,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2223,Z7168,Z2223,Z2223⟩,Z3154⟩,⟨⟨(R u75 Z601 75),Z4418,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1572,Z5785,Z1572,Z1572⟩,⟨(R u48 Z2457 48),(R (R Z7568 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3418⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4690,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6304 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R Z7727 u89 89),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3652⟩,⟨⟨Z1192,Z5097,Z1192,Z1192⟩,⟨Z2030,Z6664,Z2030,Z2030⟩,Z2990,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3978,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1229 96),Z5160,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),(R (R Z6934 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3032⟩,⟨⟨Z389,Z4242,Z389,Z389⟩,⟨(R u96 Z1450 96),Z5503,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),(R Z7238 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3226⟩,⟨⟨Z660,Z4502,Z660,Z660⟩,⟨(R u96 Z1608 96),Z5872,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2519 113),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3465⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4779,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1856,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1856,Z1856⟩,Z2823,Z3735⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4050,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1309,Z5217,Z1309,Z1309⟩,⟨Z2156,(R (R Z7041 u21 21) u85 85),Z2156,Z2156⟩,Z3077⟩,⟨⟨Z498,Z4306,Z498,Z498⟩,⟨(R (R Z1513 u85 85) u89 89),Z5652,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2318,(R (R Z7430 u21 21) u85 85),Z2318,Z2318⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z703,Z4570,Z703,Z703⟩,⟨(R u96 Z1649 96),(R (R Z6122 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7656 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3555⟩,⟨⟨(R u68 Z1023 68),Z4960,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u101 (R Z1922 u97 97) 101),(R (R Z6480 u21 21) u85 85),(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,(R Z2887 u118 118),Z3774⟩⟩,⟨⟨⟨Z300,Z4114,Z300,Z300⟩,⟨(R Z1355 u89 89),Z5266,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2187 u110 110),(R (R Z7116 u21 21) u85 85),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3121⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4370,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1535 32),Z5733,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R Z7513 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3375⟩,⟨⟨(R Z749 u11 11),Z4638,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1749,Z6198,Z1749,Z1749⟩,⟨(R u49 Z2692 49),(R (R Z7686 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3617⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5065,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2002,Z6568,Z2002,Z2002⟩,(R (R Z2970 u50 50) u57 57),Z3842⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4178,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1408 u89 89),Z5390,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2230 75),Z7206,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3158⟩,⟨⟨Z621,Z4434,Z621,Z621⟩,⟨(R u32 Z1576 32),Z5815,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2465 48),(R (R Z7574 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3434⟩,⟨⟨Z883,Z4706,Z883,Z883⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6353 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2787,Z7780,Z2787,Z2787⟩,Z3658⟩,⟨⟨(R Z1196 u85 85),Z5104,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2039 48),Z6672,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2994,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3994,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1238 96),Z5173,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3046 u115 115)⟩,⟨⟨Z403,Z4258,Z403,Z403⟩,⟨(R u96 Z1457 96),Z5537,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),(R Z7245 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3235⟩,⟨⟨(R Z669 u73 73),Z4522,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1629 32),Z5951,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2552 113),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3491⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4903,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u68 Z1860 68),(R (R Z6457 u21 21) u85 85),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2834 u115 115),Z3758⟩⟩,⟨⟨⟨Z277,Z4066,Z277,Z277⟩,⟨Z1317,Z5236,Z1317,Z1317⟩,⟨Z2165,Z7075,Z2165,Z2165⟩,Z3086⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4322,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5704,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2340,Z7451,Z2340,Z2340⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z719 u110 110),Z4586,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u96 Z1653 96),Z6158,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2671,(R (R Z7667 u21 21) u85 85),Z2671,Z2671⟩,Z3561⟩,⟨⟨(R u68 Z1031 68),Z5048,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u54 Z1941 54),(R (R Z6488 u21 21) u85 85),(R u54 Z1941 54),(R u54 Z1941 54)⟩,(R Z2892 u118 118),Z3810⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4130,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1359,Z5287,Z1359,Z1359⟩,⟨Z2201,(R Z7124 u89 89),Z2201,Z2201⟩,Z3133⟩,⟨⟨(R Z588 u11 11),Z4386,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1549 96),Z5744,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2405 48),Z7528,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3393⟩,⟨⟨(R Z774 u111 111),Z4658,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6212,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u54 Z2736 54),(R Z7698 u89 89),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3632⟩,⟨⟨Z1154,Z5069,Z1154,Z1154⟩,⟨Z2009,Z6596,Z2009,Z2009⟩,Z2979,Z3854⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4194,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),Z5436,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2242,Z7217,Z2242,Z2242⟩,(R u54 Z3175 54)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4450,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z5834,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2481 112),(R Z7578 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3445⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4722,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1840 u4 4),Z6380,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2796,Z7796,Z2796,Z2796⟩,Z3688⟩,⟨⟨(R Z1200 u85 85),Z5127,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2047 48),Z6887,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2998,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3881,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1210 32),Z5143,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),Z6899,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3018⟩,⟨⟨Z377,Z4214,Z377,Z377⟩,⟨(R u32 Z1430 32),Z5463,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),(R (R Z7228 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3206 u118 118)⟩,⟨⟨Z647,Z4470,Z647,Z647⟩,⟨(R u96 Z1601 96),Z5859,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z7601,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,Z3454⟩,⟨⟨(R Z930 u66 66),Z4744,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1847,(R (R Z6403 u21 21) u85 85),Z1847,Z1847⟩,(R Z2809 u51 51),Z3704⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4018,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u96 Z1247 96),Z5185,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6978 u21 21) u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3052⟩,⟨⟨Z478,Z4278,Z478,Z478⟩,⟨Z1482,Z5582,Z1482,Z1482⟩,⟨Z2292,Z7287,Z2292,Z2292⟩,(R Z3258 u111 111)⟩,⟨⟨Z678,Z4542,Z678,Z678⟩,⟨(R u32 Z1642 32),Z6074,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2645,(R (R Z7646 u21 21) u85 85),Z2645,Z2645⟩,Z3510⟩,⟨⟨Z1004,Z4922,Z1004,Z1004⟩,⟨(R u101 Z1900 101),(R (R Z6466 u21 21) u85 85),(R u101 Z1900 101),(R u101 Z1900 101)⟩,Z2840,Z3763⟩⟩,⟨⟨⟨Z288,Z4086,Z288,Z288⟩,⟨Z1348,Z5259,Z1348,Z1348⟩,⟨Z2176,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2176,Z2176⟩,Z3103⟩,⟨⟨(R u75 Z545 75),Z4342,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1522 32),Z5715,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),(R (R Z7503 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3328⟩,⟨⟨Z738,Z4610,Z738,Z738⟩,⟨(R u96 Z1658 96),(R (R Z6185 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2676 u115 115),(R (R Z7675 u21 21) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3591⟩,⟨⟨(R u54 Z1114 54),Z5058,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1963,(R Z6524 u89 89),Z1963,Z1963⟩,(R u113 Z2933 113),Z3826⟩⟩,⟨⟨⟨Z330,Z4150,Z330,Z330⟩,⟨(R Z1383 u11 11),Z5305,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2217,Z7155,Z2217,Z2217⟩,Z3147⟩,⟨⟨(R u75 Z595 75),Z4406,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1560 96),Z5750,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2410 48),Z7553,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3412⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4678,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u3 Z1772 3),Z6228,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u54 Z2749 54),(R Z7719 u89 89),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3642⟩,⟨⟨Z1181,Z5083,Z1181,Z1181⟩,⟨(R u101 Z2019 101),Z6648,(R u101 Z2019 101),(R u101 Z2019 101)⟩,Z2986,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3885,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1218 32),Z5147,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),Z6908,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z382,Z4230,Z382,Z382⟩,⟨(R u96 Z1444 96),Z5492,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R (R Z7234 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3211⟩,⟨⟨Z654,Z4486,Z654,Z654⟩,⟨(R u96 Z1605 96),Z5869,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2510 113),Z7627,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3462⟩,⟨⟨Z936,Z4763,Z936,Z936⟩,⟨Z1852,Z6446,Z1852,Z1852⟩,Z2817,Z3718⟩⟩,⟨⟨⟨Z262,Z4038,Z262,Z262⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5197,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2144,(R Z6989 u89 89),Z2144,Z2144⟩,Z3073⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4294,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1490 u21 21),Z5624,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2308,(R (R Z7424 u21 21) u85 85),Z2308,Z2308⟩,Z3264⟩,⟨⟨Z695,Z4558,Z695,Z695⟩,⟨(R u96 Z1646 96),Z6096,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7651 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3528⟩,⟨⟨(R u68 Z1018 68),Z4932,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1912 101),(R (R Z6472 u21 21) u85 85),(R u101 Z1912 101),(R u101 Z1912 101)⟩,Z2873,Z3769⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4102,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1352,Z5263,Z1352,Z1352⟩,⟨(R Z2183 u110 110),(R (R Z7112 u21 21) u85 85),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3109⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4358,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1532 32),Z5728,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3337⟩,⟨⟨(R Z746 u11 11),Z4626,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6192 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2681,(R (R Z7683 u21 21) u85 85),Z2681,Z2681⟩,Z3614⟩,⟨⟨(R Z1142 u85 85),Z5062,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1998 u37 37),Z6558,(R Z1998 u37 37),(R Z1998 u37 37)⟩,Z2959,Z3830⟩⟩,⟨⟨⟨Z340,Z4166,Z340,Z340⟩,⟨(R u75 Z1403 75),Z5368,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2224 75),Z7169,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3155⟩,⟨⟨(R u68 Z605 68),Z4422,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1573 32),Z5788,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2458 48),(R (R Z7569 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3420⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4694,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z6328,Z1796,Z1796⟩,⟨(R u54 (R Z2756 u50 50) 54),Z7735,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3653⟩,⟨⟨Z1193,Z5100,Z1193,Z1193⟩,⟨(R u48 Z2032 48),Z6665,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2991,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3982,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1232 96),Z5163,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2079,(R (R Z6947 u21 21) u85 85),Z2079,Z2079⟩,Z3035⟩,⟨⟨(R u68 Z391 68),Z4246,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1451 96),Z5505,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R Z7239 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3228⟩,⟨⟨(R Z665 u73 73),Z4510,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1624,Z5883,Z1624,Z1624⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R (R Z7636 u21 21) u85 85) u89 89),(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,Z3467⟩,⟨⟨Z967,Z4854,Z967,Z967⟩,⟨(R u68 Z1857 68),(R (R Z6453 u21 21) u85 85),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2827,Z3737⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4054,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1312,Z5221,Z1312,Z1312⟩,⟨Z2159,Z7046,Z2159,Z2159⟩,Z3078⟩,⟨⟨Z501,Z4310,Z501,Z501⟩,⟨(R (R Z1514 u85 85) u89 89),Z5658,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2319 u37 37),(R (R Z7431 u21 21) u85 85),(R Z2319 u37 37),(R Z2319 u37 37)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z705,Z4574,Z705,Z705⟩,⟨(R u96 Z1650 96),(R (R Z6124 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2665,(R (R Z7657 u21 21) u85 85),Z2665,Z2665⟩,Z3557⟩,⟨⟨(R u68 Z1025 68),Z5007,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 (R Z1923 u97 97) 101),(R (R Z6481 u21 21) u85 85),(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,(R Z2888 u118 118),Z3793⟩⟩,⟨⟨⟨Z308,Z4118,Z308,Z308⟩,⟨(R Z1356 u89 89),Z5267,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2188 u110 110),(R (R Z7117 u21 21) u85 85),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R Z3127 u57 57)⟩,⟨⟨Z565,Z4374,Z565,Z565⟩,⟨(R u96 Z1546 96),Z5738,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2402 48),(R Z7516 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3378⟩,⟨⟨(R u75 Z761 75),Z4642,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1752,Z6200,Z1752,Z1752⟩,⟨(R u113 Z2718 113),(R Z7688 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3618⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5066,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u101 Z2004 101),Z6580,(R u101 Z2004 101),(R u101 Z2004 101)⟩,(R (R Z2971 u50 50) u57 57),Z3847⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4182,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1413,Z5414,Z1413,Z1413⟩,⟨(R u75 Z2231 75),Z7208,(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R u54 Z3163 54)⟩,⟨⟨Z622,Z4438,Z622,Z622⟩,⟨(R u32 Z1577 32),Z5816,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2466 48),(R (R Z7575 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3436⟩,⟨⟨Z894,Z4710,Z894,Z894⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6354 u21 21) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2789,Z7783,Z2789,Z2789⟩,Z3660⟩,⟨⟨(R Z1197 u85 85),Z5110,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2041 48),Z6698,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2995,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z4002,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1241 96),Z5176,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6972 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z3047 u115 115)⟩,⟨⟨Z459,Z4262,Z459,Z459⟩,⟨(R u96 Z1458 96),Z5538,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),Z7254,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3236⟩,⟨⟨(R Z670 u73 73),Z4526,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1631 32),Z6032,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2556 113),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3493⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4904,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u68 Z1863 68),(R (R Z6458 u21 21) u85 85),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2835 u115 115),Z3759⟩⟩,⟨⟨⟨Z281,Z4070,Z281,Z281⟩,⟨Z1327,Z5242,Z1327,Z1327⟩,⟨Z2166,(R (R Z7083 u21 21) u85 85),Z2166,Z2166⟩,Z3087⟩,⟨⟨(R Z508 u73 73),Z4326,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5707,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u101 Z2341 101),Z7459,(R u101 Z2341 101),(R u101 Z2341 101)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z720 u110 110),Z4594,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u96 Z1654 96),Z6162,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2672,(R (R Z7669 u21 21) u85 85),Z2672,Z2672⟩,Z3564⟩,⟨⟨(R u68 Z1034 68),Z5053,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u54 Z1943 54),(R (R Z6489 u21 21) u85 85),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u113 Z2921 113),Z3813⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4134,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1360,Z5293,Z1360,Z1360⟩,⟨Z2203,Z7133,Z2203,Z2203⟩,Z3134⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4390,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1556 96),Z5745,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2406 48),Z7533,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3394⟩,⟨⟨Z777,Z4662,Z777,Z777⟩,⟨(R (R Z1762 u66 66) u97 97),Z6218,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u54 Z2742 54),(R Z7699 u89 89),(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3635⟩,⟨⟨Z1167,Z5070,Z1167,Z1167⟩,⟨Z2010,Z6598,Z2010,Z2010⟩,Z2982,Z3855⟩⟩,⟨⟨⟨Z353,Z4198,Z353,Z353⟩,⟨(R u32 Z1420 32),Z5453,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),Z7220,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u54 Z3176 54)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4454,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5837,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2482 112),(R Z7584 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3446⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4726,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1843 u4 4),Z6390,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2797,Z7837,Z2797,Z2797⟩,Z3697⟩,⟨⟨Z1201,Z5133,Z1201,Z1201⟩,⟨(R u48 Z2048 48),Z6888,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2999,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3882,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1212 32),Z5144,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),Z6903,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R Z378 u4 4),Z4218,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1431 32),Z5469,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),(R (R Z7229 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3207 u110 110)⟩,⟨⟨Z648,Z4474,Z648,Z648⟩,⟨(R u96 Z1602 96),Z5862,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7603,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3455⟩,⟨⟨(R Z932 u66 66),Z4748,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u68 Z1848 68),(R (R Z6404 u21 21) u85 85),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2810 u51 51),Z3706⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4022,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1255,Z5186,Z1255,Z1255⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6979 u21 21) u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3054⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4282,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1485,Z5583,Z1485,Z1485⟩,⟨Z2295,(R (R Z7399 u21 21) u85 85),Z2295,Z2295⟩,(R Z3260 u111 111)⟩,⟨⟨Z679,Z4546,Z679,Z679⟩,⟨(R u96 Z1643 96),Z6076,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2646,(R (R Z7648 u21 21) u85 85),Z2646,Z2646⟩,Z3512⟩,⟨⟨(R Z1014 u4 4),Z4923,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1901 101),(R (R Z6468 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u54 Z2841 54),Z3764⟩⟩,⟨⟨⟨Z289,Z4090,Z289,Z289⟩,⟨Z1349,Z5260,Z1349,Z1349⟩,⟨Z2177,(R (R Z7108 u21 21) u85 85),Z2177,Z2177⟩,Z3104⟩,⟨⟨(R u75 Z548 75),Z4346,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1523 32),Z5720,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),(R (R Z7505 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3331⟩,⟨⟨Z739,Z4614,Z739,Z739⟩,⟨Z1712,(R (R Z6186 u21 21) u85 85),Z1712,Z1712⟩,⟨(R Z2677 u115 115),(R (R Z7676 u21 21) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3595⟩,⟨⟨(R Z1116 u21 21),Z5059,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6536,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u113 Z2936 113),Z3827⟩⟩,⟨⟨⟨Z334,Z4154,Z334,Z334⟩,⟨(R Z1385 u11 11),Z5306,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2218,Z7157,Z2218,Z2218⟩,Z3152⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4410,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1561 96),Z5751,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2411 48),Z7561,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3415⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4682,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u3 Z1774 3),(R (R Z6301 u21 21) u85 85),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u54 Z2750 54),(R Z7720 u89 89),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3644⟩,⟨⟨Z1184,Z5089,Z1184,Z1184⟩,⟨Z2022,Z6652,Z2022,Z2022⟩,Z2988,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3886,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1219 32),Z5152,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),Z6914,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3028⟩,⟨⟨(R u68 Z385 68),Z4234,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1445 96),Z5501,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R (R Z7235 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3222⟩,⟨⟨Z658,Z4490,Z658,Z658⟩,⟨(R u96 Z1606 96),Z5870,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2515 113),Z7628,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3463⟩,⟨⟨Z941,Z4773,Z941,Z941⟩,⟨(R u68 Z1853 68),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2821,Z3719⟩⟩,⟨⟨⟨Z263,Z4042,Z263,Z263⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5203,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2145,Z7025,Z2145,Z2145⟩,Z3074⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4298,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1502,Z5636,Z1502,Z1502⟩,⟨Z2311,(R (R Z7425 u21 21) u85 85),Z2311,Z2311⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z697,Z4562,Z697,Z697⟩,⟨(R u96 Z1647 96),Z6112,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7653 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3536⟩,⟨⟨Z1019,Z4934,Z1019,Z1019⟩,⟨(R u101 (R Z1918 u97 97) 101),(R (R Z6477 u21 21) u85 85),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,Z2876,Z3771⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4106,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1353,Z5264,Z1353,Z1353⟩,⟨(R Z2184 u110 110),(R (R Z7114 u21 21) u85 85),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3113⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4362,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5730,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),(R (R Z7510 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3339⟩,⟨⟨(R Z747 u11 11),Z4630,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6194,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u54 (R u49 Z2682 49) 54),(R (R Z7684 u21 21) u85 85),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3615⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5063,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1999 u37 37),Z6560,(R Z1999 u37 37),(R Z1999 u37 37)⟩,Z2962,Z3831⟩⟩,⟨⟨⟨Z341,Z4170,Z341,Z341⟩,⟨(R u75 Z1405 75),Z5381,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2225 75),(R (R Z7203 u21 21) u85 85),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3156⟩,⟨⟨(R u68 Z606 68),Z4426,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u32 Z1574 32),Z5800,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2461 48),(R (R Z7571 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4698,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6336,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7752,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3654⟩,⟨⟨Z1194,Z5101,Z1194,Z1194⟩,⟨(R u48 Z2035 48),Z6668,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2992,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3986,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1235 96),Z5164,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,Z6956,Z2083,Z2083⟩,Z3037⟩,⟨⟨(R u68 Z392 68),Z4250,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1452 96),Z5508,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),(R Z7241 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3233⟩,⟨⟨(R Z666 u73 73),Z4514,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1627 32),Z5887,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2550 113),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3488⟩,⟨⟨(R Z984 u115 115),Z4875,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1858,(R (R Z6454 u21 21) u85 85),Z1858,Z1858⟩,Z2828,Z3741⟩⟩,⟨⟨⟨Z275,Z4058,Z275,Z275⟩,⟨Z1315,Z5224,Z1315,Z1315⟩,⟨Z2162,Z7050,Z2162,Z2162⟩,Z3080⟩,⟨⟨Z504,Z4314,Z504,Z504⟩,⟨(R Z1515 u89 89),Z5661,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u101 Z2338 101),(R (R Z7432 u21 21) u85 85),(R u101 Z2338 101),(R u101 Z2338 101)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z714,Z4578,Z714,Z714⟩,⟨(R u96 Z1651 96),Z6148,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2668,(R (R Z7658 u21 21) u85 85),Z2668,Z2668⟩,Z3559⟩,⟨⟨(R u68 Z1027 68),Z5028,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1924,(R (R Z6484 u21 21) u85 85),Z1924,Z1924⟩,(R Z2890 u118 118),Z3794⟩⟩,⟨⟨⟨Z309,Z4122,Z309,Z309⟩,⟨(R Z1357 u89 89),Z5272,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2189,(R Z7119 u89 89),Z2189,Z2189⟩,(R Z3130 u57 57)⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z4378,(R (R Z586 u4 4) u11 11),(R (R Z586 u4 4) u11 11)⟩,⟨(R u96 Z1547 96),Z5742,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2403 48),(R Z7520 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3380⟩,⟨⟨(R u75 Z762 75),Z4646,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1755,Z6208,Z1755,Z1755⟩,⟨(R u113 (R u101 Z2719 101) 113),(R Z7690 u89 89),(R u113 (R u101 Z2719 101) 113),(R u113 (R u101 Z2719 101) 113)⟩,Z3619⟩,⟨⟨(R Z1147 u118 118),Z5067,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z2006 101),Z6588,(R u101 Z2006 101),(R u101 Z2006 101)⟩,Z2973,Z3848⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4186,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1414 32),Z5417,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2235 75),Z7212,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3165⟩,⟨⟨Z628,Z4442,Z628,Z628⟩,⟨(R u32 Z1578 32),Z5817,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2467 48),(R (R Z7576 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3437⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4714,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1818,(R (R Z6356 u21 21) u85 85),Z1818,Z1818⟩,⟨Z2791,Z7785,Z2791,Z2791⟩,Z3680⟩,⟨⟨(R Z1198 u85 85),Z5116,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2044 48),Z6704,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2996,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z4006,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1242 96),Z5178,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6973 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R Z3049 u115 115)⟩,⟨⟨Z471,Z4266,Z471,Z471⟩,⟨Z1466,Z5540,Z1466,Z1466⟩,⟨(R u112 Z2285 112),Z7261,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3248⟩,⟨⟨Z671,Z4530,Z671,Z671⟩,⟨(R u32 Z1634 32),Z6036,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2557 113),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3495⟩,⟨⟨Z989,Z4910,Z989,Z989⟩,⟨(R u68 Z1864 68),(R (R Z6459 u21 21) u85 85),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2836 u115 115),Z3760⟩⟩,⟨⟨⟨Z282,Z4074,Z282,Z282⟩,⟨Z1329,Z5247,Z1329,Z1329⟩,⟨Z2170,Z7089,Z2170,Z2170⟩,Z3094⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4330,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1519,Z5708,Z1519,Z1519⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7489 u21 21) u85 85),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3318⟩,⟨⟨(R Z721 u110 110),Z4598,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1655 96),Z6166,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2673,(R (R Z7670 u21 21) u85 85),Z2673,Z2673⟩,Z3572⟩,⟨⟨(R u68 Z1035 68),Z5055,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1951 101),(R (R Z6490 u21 21) u85 85),(R u101 Z1951 101),(R u101 Z1951 101)⟩,(R u113 Z2924 113),Z3820⟩⟩,⟨⟨⟨Z320,Z4138,Z320,Z320⟩,⟨Z1371,Z5298,Z1371,Z1371⟩,⟨Z2206,Z7141,Z2206,Z2206⟩,Z3135⟩,⟨⟨(R Z591 u4 4),Z4394,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1557 96),Z5746,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2407 48),Z7536,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4666,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6222,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u54 Z2743 54),(R Z7702 u89 89),(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3637⟩,⟨⟨(R Z1172 u21 21),Z5071,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2013,Z6600,Z2013,Z2013⟩,Z2983,Z3856⟩⟩,⟨⟨⟨Z356,Z4202,Z356,Z356⟩,⟨(R u32 Z1424 32),Z5455,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2247 48),Z7223,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3181⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4458,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z5848,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2483 112),Z7590,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3447⟩,⟨⟨Z920,Z4730,Z920,Z920⟩,⟨(R Z1844 u4 4),Z6392,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2803,Z7838,Z2803,Z2803⟩,Z3699⟩,⟨⟨(R u32 Z1203 32),Z5140,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3005,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30551 ok30551)
