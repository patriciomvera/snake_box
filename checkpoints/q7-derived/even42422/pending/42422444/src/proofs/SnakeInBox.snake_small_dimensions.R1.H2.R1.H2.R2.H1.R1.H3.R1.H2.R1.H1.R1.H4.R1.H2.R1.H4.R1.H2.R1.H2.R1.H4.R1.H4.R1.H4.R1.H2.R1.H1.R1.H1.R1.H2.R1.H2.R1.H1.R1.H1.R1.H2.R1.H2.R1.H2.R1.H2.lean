import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s24181 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 7896026205547059920926) (lf 1204363) (lf 1204363)) (node (lf 16174686377) (lf 130849265975329) (lf 16174686377) (lf 16174686377)) (node (lf 1531274456747122770) (lf 1071934784022609934) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 140204578889967)) (node (node (lf 44533509398537) (lf 8855355984270085161004) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639541) (lf 7305541231908302716936) (lf 8120639541) (lf 8120639541)) (node (lf 6241869907) (lf 891810587452260378) (lf 6241869907) (lf 6241869907)) (lf 3473729)) (node (node (lf 32437673631771) (lf 9372081008709192351820) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 945830696323792904) (lf 17114325179) (lf 17114325179)) (node (lf 106390194915959185433296928) (lf 7305712385186817523750) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 5829873768000938803216)) (node (node (lf 97318121824393) (lf 141296774512654) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 9076689873965052117004) (lf 1679437) (lf 1679437)) (lf 68177774944340) (lf 7600842268271616311320))) (node (node (node (lf 109962438246537) (lf 8855364983772758523934) (lf 109962438246537) (lf 109962438246537)) (node (lf 31339638579237) (lf 891803996489564198) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 891795194289356822) (lf 65426781003847) (lf 65426781003847)) (lf 2105585)) (node (node (lf 1466515) (lf 9371783754641110941742) (lf 1466515) (lf 1466515)) (node (lf 4094124059) (lf 9076437670186895654920) (lf 4094124059) (lf 4094124059)) (node (lf 1126021967399051474) (lf 1108000964973576218) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3359063)) (node (node (lf 34636696870935) (lf 9298276025712291807322) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564857) (lf 639588120685297676) (lf 1564857) (lf 1564857)) (node (lf 8121098313) (lf 9224317884044176670758) (lf 8121098313) (lf 8121098313)) (lf 7526983229984559317008)) (node (node (lf 7315365933) (lf 1157555956185153558) (lf 7315365933) (lf 7315365933)) (node (lf 52232104501263) (lf 6567716508253387145230) (lf 52232104501263) (lf 52232104501263)) (lf 139654621749462) (lf 6641539521041959993372))) (node (node (node (lf 112710479126669) (lf 9371765736944066543656) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 141299190431794) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 8781451902290172985366) (lf 118211661586583) (lf 118211661586583)) (lf 3490073)) (node (node (lf 116560313385106) (lf 9372062982216054931510) (lf 116560313385106) (lf 116560313385106)) (node (lf 137451705696443) (lf 74774038659080) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832804045) (lf 1071947978161569828) (lf 14832804045) (lf 14832804045)) (lf 3506545)) (node (node (lf 270365) (lf 74775447945224) (lf 270365) (lf 270365)) (node (lf 1679561) (lf 945832893064888332) (lf 1679561) (lf 1679561)) (node (lf 1957999) (lf 9224317890641246437426) (lf 1957999) (lf 1957999)) (lf 9371783738148436525072)) (node (node (lf 7449600047) (lf 108856349040666) (lf 7449600047) (lf 7449600047)) (node (lf 5436465225) (lf 747675606019506190) (lf 5436465225) (lf 5436465225)) (lf 69827377979451) (lf 6862972507520915324956))) (node (node (node (lf 96216999387275) (lf 9298239969427482083368) (lf 96216999387275) (lf 96216999387275)) (node (lf 100617327796375) (lf 141303216980076) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401625) (lf 97859890610202) (lf 5973401625) (lf 5973401625)) (lf 3522863)) (node (node (lf 118209782161559) (lf 9371864833728054919240) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091061) (lf 8781397851398063046664) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 1126008766681628708) (lf 14967070935) (lf 14967070935)) (lf 3441023)) (node (node (lf 3624255527) (lf 891801246301208588) (lf 3624255527) (lf 3624255527)) (node (lf 5436416071) (lf 7305658327697637818380) (lf 5436416071) (lf 5436416071)) (node (lf 1144046262788145326) (lf 1108000964973789266) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 6198817661073102192664)) (node (node (lf 3288719401) (lf 91262015537185) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 9224119712466432475150) (lf 16174948497) (lf 16174948497)) (lf 68727329366109) (lf 9298140883638609985564)))) (node (node (node (node (lf 303117) (lf 9297978755151535980574) (lf 303117) (lf 303117)) (node (lf 31889461510195) (lf 7784923169) (lf 31889461510195) (lf 31889461510195)) (node (lf 14564368595) (lf 82465788215318) (lf 14564368595) (lf 14564368595)) (lf 9445881521099734106334)) (node (node (lf 79724190736521) (lf 8855364991469339918380) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639157) (lf 9076428662987640897544) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 97864319909914) (lf 52232909905947) (lf 52232909905947)) (lf 3375433)) (node (node (lf 49480036745243) (lf 9298122896727891165262) (lf 49480036745243) (lf 49480036745243)) (node (lf 12819226783) (lf 1125974681821478920) (lf 12819226783) (lf 12819226783)) (node (lf 2105567) (lf 9076599816266155704358) (lf 2105567) (lf 2105567)) (lf 7379400270195359711248)) (node (node (lf 101166412513416) (lf 88520752578582) (lf 101166412513416) (lf 101166412513416)) (node (lf 12249124504285802504204) (lf 945832895347048460) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 69827109511255) (lf 9371765728147973521432))) (node (node (node (lf 9530605707) (lf 8855419026968287068190) (lf 9530605707) (lf 9530605707)) (node (lf 64324987412517) (lf 91266713174049) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 82471157006358) (lf 65426780905495) (lf 65426780905495)) (lf 3449251)) (node (node (lf 14161436819) (lf 9298239972726016966702) (lf 14161436819) (lf 14161436819)) (node (lf 4228341787) (lf 6124994647185017716744) (lf 4228341787) (lf 4228341787)) (node (lf 6241869909) (lf 135247849947162) (lf 6241869909) (lf 6241869909)) (lf 3359067)) (node (node (lf 52231030431759) (lf 9372081028500401651824) (lf 52231030431759) (lf 52231030431759)) (node (lf 1548473) (lf 6124994649384040972300) (lf 1548473) (lf 1548473)) (node (lf 8053981256) (lf 1107976775718043686) (lf 8053981256) (lf 8053981256)) (lf 8855148803294062952464)) (node (node (lf 12617908397) (lf 141297311449110) (lf 12617908397) (lf 12617908397)) (node (lf 114912858267791) (lf 8781325797102559870990) (lf 114912858267791) (lf 114912858267791)) (lf 139654554370230) (lf 7600770212876601507868))) (node (node (node (lf 918828892453707914) (lf 7600959370658021179432) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633159703) (lf 1157540566243360838) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068439) (lf 8781541974282720559126) (lf 135804653068439) (lf 135804653068439)) (lf 3440925)) (node (node (lf 30238650343447) (lf 8043708259921224646714) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 1125974681820807176) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 891810587452260388) (lf 14832738461) (lf 14832738461)) (lf 3449251)) (node (node (lf 1319069) (lf 1157516372826439688) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 1107962482066145292) (lf 1630279) (lf 1630279)) (node (lf 69826438094895) (lf 9076870038840868192306) (lf 69826438094895) (lf 69826438094895)) (lf 5829873772398985314328)) (node (node (lf 97318524477583) (lf 7248027674) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448785) (lf 78072573624334) (lf 5436448785) (lf 5436448785)) (lf 68177976049722) (lf 7896044218846057807900))) (node (node (node (lf 113811198713999) (lf 8855220876281263800364) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802505322663) (lf 141304022384748) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 130849265975322) (lf 8120901657) (lf 8120901657)) (lf 3473717)) (node (node (lf 819742003801809042) (lf 9372026963314640552008) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341815) (lf 801715507710803976) (lf 4228341815) (lf 4228341815)) (node (lf 14967038159) (lf 1108000964973576228) (lf 14967038159) (lf 14967038159)) (lf 5756068777307456864272)) (node (node (lf 12215189671) (lf 76973061971980) (lf 12215189671) (lf 12215189671)) (node (lf 14027399367) (lf 9076545758776975998988) (lf 14027399367) (lf 14027399367)) (node (lf 7584194641) (lf 1108000964973854802) (lf 7584194641) (lf 7584194641)) (lf 6862900447727854010392)) (node (node (lf 3288702993) (lf 97859890610209) (lf 3288702993) (lf 3288702993)) (node (lf 6040485971) (lf 9076599803072016171022) (lf 6040485971) (lf 6040485971)) (lf 114852675792886373586534460) (lf 7895963155152276619294)))) (node (node (node (node (lf 22541666230281) (lf 8043618172535514284062) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816619602099) (lf 135247849357345) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777877) (lf 945838390623027222) (lf 1777877) (lf 1777877)) (lf 2105473)) (node (node (lf 114908697059465) (lf 8043744281021662281772) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622761) (lf 639585916293333000) (lf 12416622761) (lf 12416622761)) (node (lf 6107586587) (lf 108858899480602) (lf 6107586587) (lf 6107586587)) (lf 3490125)) (node (node (lf 85837127663781805736280076) (lf 9372081009808703979598) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 9224479997138087886856) (lf 516145) (lf 516145)) (node (lf 2105565) (lf 8781541983078813581350) (lf 2105565) (lf 2105565)) (lf 7895909104260166680592)) (node (node (lf 376876) (lf 1157533965952270358) (lf 376876) (lf 376876)) (node (lf 1695823) (lf 76973599457292) (lf 1695823) (lf 1695823)) (lf 69277286588502) (lf 9297996766251510611992))) (node (node (node (lf 42334217707533) (lf 9298239963929923944478) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622771) (lf 91267250044961) (lf 12416622771) (lf 12416622771)) (node (lf 135804250415315) (lf 7305658333195195957270) (lf 135804250415315) (lf 135804250415315)) (lf 3547567)) (node (node (lf 12147990675) (lf 9372026952319524274228) (lf 12147990675) (lf 12147990675)) (node (lf 8254873651) (lf 675614718144200712) (lf 8254873651) (lf 8254873651)) (node (lf 6241820749) (lf 1126030756914511898) (lf 6241820749) (lf 6241820749)) (lf 3473761)) (node (node (lf 122606218043535) (lf 141303216980001) (lf 122606218043535) (lf 122606218043535)) (node (lf 1515697) (lf 675616917167456268) (lf 1515697) (lf 1515697)) (node (lf 68727060930637) (lf 8781541989675883348018) (lf 68727060930637) (lf 68727060930637)) (lf 7527046280379342618640)) (node (node (lf 103365905588364) (lf 2416189466) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405532684431) (lf 801718802353176590) (lf 131405532684431) (lf 131405532684431)) (lf 8121131097) (lf 9150296715071022415900))) (node (node (node (lf 43432789811215) (lf 8855364989270316662824) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107957911) (lf 1157560357452955718) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 945838392368316438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490079)) (node (node (lf 29688827412503) (lf 8855419042361449857082) (lf 29688827412503) (lf 29688827412503)) (node (lf 8389107757) (lf 1071931485487136776) (lf 8389107757) (lf 8389107757)) (node (lf 6376087631) (lf 97864319909924) (lf 6376087631) (lf 6376087631)) (lf 3391869)) (node (node (lf 3020234789) (lf 1157562552315494408) (lf 3020234789) (lf 3020234789)) (node (lf 5771952199) (lf 891789696731217932) (lf 5771952199) (lf 5771952199)) (node (lf 69276682272814) (lf 8781596043866528170054) (lf 69276682272814) (lf 69276682272814)) (lf 6641530511643681980440)) (node (node (lf 131404458746023) (lf 130852689133594) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448525) (lf 1125977980355772430) (lf 14027448525) (lf 14027448525)) (lf 139654890217658) (lf 9297996768450533867548))) (node (node (node (lf 783713206245908618) (lf 7822230229749414133804) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076626847213796245654) (lf 1126030759531855982) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384921) (lf 801731996492808218) (lf 14564384921) (lf 14564384921)) (lf 3522871)) (node (node (lf 963870386419851410) (lf 8855392030659290234956) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309039) (lf 7748524298456525225992) (lf 4228309039) (lf 4228309039)) (node (lf 14966972575) (lf 135247849947172) (lf 14966972575) (lf 14966972575)) (lf 6420151563962208682000)) (node (node (lf 2751782949) (lf 1157562552583929868) (lf 2751782949) (lf 2751782949)) (node (lf 119310502125705) (lf 801717706734059532) (lf 119310502125705) (lf 119310502125705)) (lf 140753663541456) (lf 9371657641756916432920)) (node (node (lf 7583703057) (lf 108860308766756) (lf 7583703057) (lf 7583703057)) (node (lf 120410953375891) (lf 8781541969884674048014) (lf 120410953375891) (lf 120410953375891)) (lf 2089087) (lf 7895981169550786134046)))) (node (node (node (node (lf 110512261177481) (lf 9371783745845017919518) (lf 110512261177481) (lf 110512261177481)) (node (lf 100067639189650) (lf 137449758998564) (lf 100067639189650) (lf 100067639189650)) (node (lf 65426915254355) (lf 1107967979624284182) (lf 65426915254355) (lf 65426915254355)) (lf 1056881)) (node (node (lf 7674638256168252850316) (lf 9372080991117006307372) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 7748272096877392019464) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 1126008766681628698) (lf 138003542139091) (lf 138003542139091)) (lf 3539279)) (node (node (lf 14832607389) (lf 9298239994716249522262) (lf 14832607389) (lf 14832607389)) (node (lf 466977) (lf 7305550241306580729868) (lf 466977) (lf 466977)) (node (lf 1777825) (lf 945847188461338662) (lf 1777825) (lf 1777825)) (lf 6346391609265000529936)) (node (node (lf 3288703013) (lf 82470620110870) (lf 3288703013) (lf 3288703013)) (node (lf 7449731143) (lf 9224479999337111142412) (lf 7449731143) (lf 7449731143)) (lf 140204444672215) (lf 9372080980121890029592))) (node (node (node (lf 112709673787531) (lf 7822194198753371848744) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796951) (lf 945853783786012705) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976631495) (lf 747680009300525078) (lf 122609976631495) (lf 122609976631495)) (lf 3457297)) (node (node (lf 14295670937) (lf 9371864823832450269238) (lf 14295670937) (lf 14295670937)) (node (lf 138001394393267) (lf 747672307484540936) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853205) (lf 801731996492808228) (lf 14832853205) (lf 14832853205)) (lf 3408241)) (node (node (lf 999903581619609742) (lf 1157502079175065608) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105521) (lf 76968230076428) (lf 2105521) (lf 2105521)) (node (lf 68177238007884) (lf 945853785531105330) (lf 68177238007884) (lf 68177238007884)) (lf 9297933711458680799248)) (node (node (lf 7449485359) (lf 91268122460186) (lf 7449485359) (lf 7449485359)) (node (lf 1071971074416623758) (lf 1071934784021938190) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1153058410315055288) (lf 6862963500321660567580))) (node (node (node (lf 42882966880271) (lf 9150566937645734903848) (lf 42882966880271) (lf 42882966880271)) (node (lf 135802102669463) (lf 1157555960211685458) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 82471157596182) (lf 1777753) (lf 1777753)) (lf 3506477)) (node (node (lf 100615582834835) (lf 9298239979323086733370) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107357) (lf 6567788562548890320904) (lf 12685107357) (lf 12685107357)) (node (lf 8523604055) (lf 108858899480612) (lf 8523604055) (lf 8523604055)) (lf 3539325)) (node (node (lf 1368103) (lf 88520081489932) (lf 1368103) (lf 1368103)) (node (lf 13826064583) (lf 76973598867468) (lf 13826064583) (lf 13826064583)) (node (lf 140203773255855) (lf 1126008766681940038) (lf 140203773255855) (lf 140203773255855)) (lf 8043483061248158040088)) (node (node (lf 1071953480082833550) (lf 17247928346) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948557) (lf 747675610717143054) (lf 16174948557) (lf 16174948557)) (lf 2072701) (lf 9371864809538799108124))) (node (node (node (lf 927837191354310794) (lf 9371765739143089799212) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655833) (lf 5239505895649074839560) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 1071947978161569818) (lf 16711885001) (lf 16711885001)) (lf 3522875)) (node (node (lf 10268893321) (lf 9150666036628746534988) (lf 10268893321) (lf 10268893321)) (node (lf 8523341855) (lf 9076689871766028861448) (lf 8523341855) (lf 8523341855)) (node (lf 761889) (lf 1126030756914511908) (lf 761889) (lf 761889)) (lf 7600743184681767469072)) (node (node (lf 3825541157) (lf 88520215789582) (lf 3825541157) (lf 3825541157)) (node (lf 6107553869) (lf 7748524300655548481548) (lf 6107553869) (lf 6107553869)) (lf 68727597867093) (lf 8043555118842196099096)) (node (node (lf 16174686383) (lf 115457378631716) (lf 16174686383) (lf 16174686383)) (node (lf 119861130453138) (lf 8781596013080202592270) (lf 119861130453138) (lf 119861130453138)) (lf 115457138711704186634747998) (lf 7895990176750040891422))))) (node (node (node (node (node (lf 1196170) (lf 8043600158137004769310) (lf 1196170) (lf 1196170)) (node (lf 16174686353) (lf 130852689133604) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230546) (lf 1125977980356362254) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 140204578824415)) (node (node (lf 82209907429036952849072140) (lf 9150503889449974857772) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 7748263089678137262088) (lf 3825541145) (lf 3825541145)) (node (lf 6241869851) (lf 945853783786012698) (lf 6241869851) (lf 6241869851)) (lf 3506497)) (node (node (lf 50029859676187) (lf 8855392031758801862734) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 9076743914961557405704) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 7748434242956652068902) (lf 1827037) (lf 1827037)) (lf 6346382602065745772560)) (node (node (lf 101716168335497) (lf 1157555955648282638) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315529805) (lf 9224263826554996965388) (lf 7315529805) (lf 7315529805)) (lf 68177774944308) (lf 7895990173451506008088))) (node (node (node (lf 109962438312073) (lf 9371873817837565493278) (lf 109962438312073) (lf 109962438312073)) (node (lf 64325255864371) (lf 891803994342080550) (lf 64325255864371) (lf 64325255864371)) (node (lf 47834326425623) (lf 945838390623109142) (lf 47834326425623) (lf 47834326425623)) (lf 3375365)) (node (node (lf 1728659) (lf 8043708253324154880046) (lf 1728659) (lf 1728659)) (node (lf 67624059232283) (lf 9224011622776840503304) (lf 67624059232283) (lf 67624059232283)) (node (lf 137453853442267) (lf 1126015363751493658) (lf 137453853442267) (lf 137453853442267)) (lf 3424599)) (node (node (lf 52228882915351) (lf 9372063002007264231514) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564849) (lf 9076437672385918910476) (lf 1564849) (lf 1564849)) (node (lf 8121098281) (lf 1071947978162143270) (lf 8121098281) (lf 8121098281)) (lf 7822131135164449013776)) (node (node (lf 7315234829) (lf 82471156981782) (lf 7315234829) (lf 7315234829)) (node (lf 61028197523471) (lf 7305586271203111387150) (lf 61028197523471) (lf 61028197523471)) (lf 139654621749430) (lf 6715326497336932417564))) (node (node (node (lf 774704907479523466) (lf 8043618178033072422952) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424633258023) (lf 1157555958064201778) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164759) (lf 9224173760060007530518) (lf 135804116164759) (lf 135804116164759)) (lf 3522841)) (node (node (lf 116560313417874) (lf 9372080996614564446262) (lf 116560313417874) (lf 116560313417874)) (node (lf 137451571470514) (lf 1071931485487054856) (lf 137451571470514) (lf 137451571470514)) (node (lf 16980353237) (lf 91267250044964) (lf 16980353237) (lf 16980353237)) (lf 3539313)) (node (node (lf 270361) (lf 88519813136392) (lf 270361) (lf 270361)) (node (lf 1745097) (lf 76973061914636) (lf 1745097) (lf 1745097)) (node (lf 69826572574799) (lf 1071954575231909938) (lf 69826572574799) (lf 69826572574799)) (lf 9371864802941729341456)) (node (node (lf 7449468943) (lf 115454224113690) (lf 7449468943) (lf 7449468943)) (node (lf 5436465169) (lf 801718802353258510) (lf 5436465169) (lf 5436465169)) (lf 68727731871803) (lf 6863008536317934354460))) (node (node (node (lf 113809185431691) (lf 9372026945722454507560) (lf 113809185431691) (lf 113809185431691)) (node (lf 135801968418983) (lf 17247928428) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 108856349065242) (lf 5973385289) (lf 5973385289)) (lf 3375413)) (node (node (lf 100615985488019) (lf 8855365006862502707272) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992669) (lf 747672312719130632) (lf 12684992669) (lf 12684992669)) (node (lf 14967070927) (lf 115455969345572) (lf 14967070927) (lf 14967070927)) (lf 3473791)) (node (node (lf 100617059377319) (lf 1157533965281181708) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973286983) (lf 7748380185467472363532) (lf 5973286983) (lf 5973286983)) (node (lf 139654017433774) (lf 1126015363751706706) (lf 139654017433774) (lf 139654017433774)) (lf 6346391613663047041048)) (node (node (lf 3288719377) (lf 91270269943844) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 7305712371992677990414) (lf 1728595) (lf 1728595)) (lf 114852675792889672658419772) (lf 9371927859933582409756)))) (node (node (node (node (lf 142938927628296) (lf 9371765731446508404766) (lf 142938927628296) (lf 142938927628296)) (node (lf 3624304691) (lf 10805477412) (lf 3624304691) (lf 3624304691)) (node (lf 14832804051) (lf 747680004065935382) (lf 14832804051) (lf 14832804051)) (lf 9445881521099733975230)) (node (node (lf 97316511015053) (lf 9371873825534146887724) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639145) (lf 9224002615577585745928) (lf 12416639145) (lf 12416639145)) (node (lf 6376087579) (lf 1107983372787269658) (lf 6376087579) (lf 6376087579)) (lf 3408201)) (node (node (lf 49481915809819) (lf 9371909873022863589454) (lf 49481915809819) (lf 49481915809819)) (node (lf 17114325167) (lf 1071931485890396168) (lf 17114325167) (lf 17114325167)) (node (lf 1826977) (lf 9224173768856100552742) (lf 1826977) (lf 1826977)) (lf 7526974222785304559632)) (node (node (lf 828759099802173576) (lf 82465788272662) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027432077) (lf 9076743917160580661260) (lf 14027432077) (lf 14027432077)) (lf 69827109511223) (lf 7600896311467144855576))) (node (node (node (lf 1155085) (lf 9150566932148176764958) (lf 1155085) (lf 1155085)) (node (lf 11363464596172608782372) (lf 91268123033638) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 103367511432038939215151126) (lf 1107967979624366102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3457285)) (node (node (lf 10537345171) (lf 9372026949020989390894) (lf 10537345171) (lf 10537345171)) (node (lf 8254906427) (lf 6567716504954852261896) (lf 8254906427) (lf 8254906427)) (node (lf 6241869901) (lf 137447141638170) (lf 6241869901) (lf 6241869901)) (lf 3375457)) (node (node (lf 86441664369572614550798358) (lf 9372081032898448162936) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 6567716507153875517452) (lf 1548465) (lf 1548465)) (node (lf 8053981224) (lf 1125991174495961126) (lf 8053981224) (lf 8053981224)) (lf 9297870661063897497616)) (node (node (lf 11812577420) (lf 1157560354231730198) (lf 11812577420) (lf 11812577420)) (node (lf 131405666967695) (lf 9076473702282449567758) (lf 131405666967695) (lf 131405666967695)) (lf 8121147509) (lf 7895918118056491204636))) (node (node (node (lf 918828892453732493) (lf 9371846801737359360040) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93694038668630720082395158) (lf 141300532609094) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 891795197376643094) (lf 135804116066455) (lf 135804116066455)) (lf 3490077)) (node (node (lf 47830836387863) (lf 8043744288718243676218) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 801715503818375176) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 945853783786012708) (lf 16980353181) (lf 16980353181)) (lf 3506553)) (node (node (lf 1319065) (lf 1071945231127920648) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 1125976880844062732) (lf 47834058006599) (lf 47834058006599)) (node (lf 69276749652046) (lf 9224443991430813040690) (lf 69276749652046) (lf 69276749652046)) (lf 6198808653873847435288)) (node (node (lf 131403519221927) (lf 10805411866) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965257) (lf 1071934784022020110) (lf 7583965257) (lf 7583965257)) (lf 69277487677498) (lf 8043618171436002656284))) (node (node (node (lf 96217938911371) (lf 9371729710346070769708) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968320663) (lf 141303217029230) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 7784923162) (lf 14564384981) (lf 14564384981)) (lf 3359031)) (node (node (lf 963857191877664914) (lf 9372081006510169096264) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228341807) (lf 8781451894593591590920) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 1126015363751493668) (lf 17114587351) (lf 17114587351)) (lf 5829855753602429288464)) (node (node (lf 12215238823) (lf 141296640294924) (lf 12215238823) (lf 12215238823)) (node (lf 14564270279) (lf 9224119711366920847372) (lf 14564270279) (lf 14564270279)) (node (lf 7584194609) (lf 9224480037820018114642) (lf 7584194609) (lf 7584194609)) (lf 8043492068447412797464)) (node (node (lf 7583703085) (lf 97865192325156) (lf 7583703085) (lf 7583703085)) (node (lf 6040502355) (lf 9224173755661961019406) (lf 6040502355) (lf 6040502355)) (lf 140754468946108) (lf 8043537107742221467678)))) (node (node (node (node (lf 40133852274697) (lf 8855274911780210950174) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816619585683) (lf 135248588226596) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810645) (lf 82470620053526) (lf 1810645) (lf 1810645)) (lf 1056895)) (node (node (lf 97316510998665) (lf 8855419034664868462636) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622745) (lf 6124958618387998687240) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694811) (lf 1071965570347876378) (lf 67626072694811) (lf 67626072694811)) (lf 3359055)) (node (node (lf 10478164998020239958028) (lf 9372026969911710318676) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516129) (lf 5534662810227242549260) (lf 516129) (lf 516129)) (node (lf 1810593) (lf 891803993469665318) (lf 1810593) (lf 1810593)) (lf 8043483056850111528976)) (node (node (lf 475180) (lf 945838390623084566) (lf 475180) (lf 475180)) (node (lf 5436465223) (lf 1107962482066817036) (lf 5436465223) (lf 5436465223)) (lf 69277286588470) (lf 9371783742546483036184))) (node (node (node (lf 5167751181) (lf 9372026940224896368670) (lf 5167751181) (lf 5167751181)) (node (lf 12685058227) (lf 91270270582822) (lf 12685058227) (lf 12685058227)) (node (lf 119311441748119) (lf 7748380190965030502422) (lf 119311441748119) (lf 119311441748119)) (lf 3383707)) (node (node (lf 14295474323) (lf 8043618185729653817398) (lf 14295474323) (lf 14295474323)) (node (lf 67623924949019) (lf 8781325793804024987656) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369941) (lf 135247850012698) (lf 8389369941) (lf 8389369941)) (lf 3490145)) (node (node (lf 855771900802154638) (lf 17247928353) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1515681) (lf 8781325796003048243212) (lf 1515681) (lf 1515681)) (node (lf 68727060930605) (lf 891810590539431986) (lf 68727060930605) (lf 68727060930605)) (lf 7822194185559232315408)) (node (node (lf 1433647) (lf 10804822042) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 891790796242763790) (lf 131406606491791) (lf 131406606491791)) (lf 113643749955258445950812216) (lf 9297870667660967264284))) (node (node (node (lf 43433863553039) (lf 9150512894450206359592) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669491) (lf 1126008766681628705) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076770979996205891734) (lf 8781596017478249103382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522847)) (node (node (lf 47281013456919) (lf 9150566947541339553850) (lf 47281013456919) (lf 47281013456919)) (node (lf 8389107741) (lf 74774575611912) (lf 8389107741) (lf 8389107741)) (node (lf 8523604059) (lf 1107983372787269668) (lf 8523604059) (lf 8523604059)) (lf 3416479)) (node (node (lf 3557105701) (lf 675616912134291468) (lf 3557105701) (lf 3557105701)) (node (lf 5772001351) (lf 945832893064970252) (lf 5772001351) (lf 5772001351)) (node (lf 140203907735759) (lf 945864781184254022) (lf 140203907735759) (lf 140203907735759)) (lf 6862891440528599253016)) (node (node (lf 131403384938639) (lf 130850541649946) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448521) (lf 6567788565847425204238) (lf 14027448521) (lf 14027448521)) (lf 1144052860663316666) (lf 9371783744745506291740))) (node (node (node (lf 927828394321764490) (lf 8043591158634331406380) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9076653869361651826838) (lf 1157562559160598638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 891803990382395418) (lf 14564368585) (lf 14564368585)) (lf 3359035)) (node (node (lf 10330573028833030774806) (lf 9371900864724097204300) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228309023) (lf 891787500258377736) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 137447141638180) (lf 17114587295) (lf 17114587295)) (lf 6641512492847125954576)) (node (node (lf 3288670247) (lf 1157507577135939598) (lf 3288670247) (lf 3288670247)) (node (lf 14027399305) (lf 8781451896792614846476) (lf 14027399305) (lf 14027399305)) (lf 140753663541424) (lf 6862963498122637312024)) (node (node (lf 11879702701) (lf 141300532297764) (lf 11879702701) (lf 11879702701)) (node (lf 119861130461395) (lf 9076689875064563744782) (lf 119861130461395) (lf 119861130461395)) (lf 69827243729007) (lf 8043555122140730982430)))) (node (node (node (node (lf 110512261243017) (lf 8043699237328807100446) (lf 110512261243017) (lf 110512261243017)) (node (lf 102266662445202) (lf 141304022384676) (lf 102266662445202) (lf 102266662445202)) (node (lf 65426915254343) (lf 1125982378402201622) (lf 65426915254343) (lf 65426915254343)) (lf 2105599)) (node (node (lf 7674638256168252850312) (lf 7600896323561772761134) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622809) (lf 639585921125171208) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356819) (lf 115455969345562) (lf 138003676356819) (lf 138003676356819)) (lf 3375445)) (node (node (lf 990895282853224588) (lf 9372026971011221946454) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 401441) (lf 7748272099076415275020) (lf 401441) (lf 401441)) (node (lf 2105553) (lf 8781596026274342125606) (lf 2105553) (lf 2105553)) (lf 6420178585559972954128)) (node (node (lf 7315267629) (lf 88520753250326) (lf 7315267629) (lf 7315267629)) (node (lf 5302181903) (lf 675618011176157198) (lf 5302181903) (lf 5302181903)) (lf 140204444672183) (lf 6198817663272125448220))) (node (node (node (lf 95118293049483) (lf 8855211866882985787432) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508531) (lf 945853789087875122) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804653068499) (lf 7305712376390724501526) (lf 135804653068499) (lf 135804653068499)) (lf 3522833)) (node (node (lf 14295670941) (lf 9371873831031705026614) (lf 14295670941) (lf 14295670941)) (node (lf 138001528610995) (lf 801715503818293256) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853197) (lf 891803990382395428) (lf 14832853197) (lf 14832853197)) (lf 3441009)) (node (node (lf 8191210140627843072142) (lf 639585916092006408) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105505) (lf 747674506507796492) (lf 2105505) (lf 2105505)) (node (lf 68177238007852) (lf 8781596032871411892274) (lf 68177238007852) (lf 68177238007852)) (lf 9371765723749927010320)) (node (node (lf 4228243495) (lf 141298384551962) (lf 4228243495) (lf 4228243495)) (node (lf 1071978771065200782) (lf 78073110413326) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 140754200232120) (lf 7527046286976412385308))) (node (node (node (lf 42884040622095) (lf 9298140890235679752232) (lf 42884040622095) (lf 42884040622095)) (node (lf 105015642841255) (lf 141301337981010) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401685) (lf 9076870023447705403414) (lf 5973401685) (lf 5973401685)) (lf 3359023)) (node (node (lf 118207768879251) (lf 9372026955618059157562) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091067) (lf 7305658325498614562824) (lf 16980091067) (lf 16980091067)) (node (lf 6376054815) (lf 1071965570347876388) (lf 6376054815) (lf 6376054815)) (lf 3359103)) (node (node (lf 30239724216359) (lf 76968230133772) (lf 30239724216359) (lf 30239724216359)) (node (lf 14362935495) (lf 1107962482066227212) (lf 14362935495) (lf 14362935495)) (node (lf 139654084813006) (lf 9076870049835984470086) (lf 139654084813006) (lf 139654084813006)) (lf 8855139800492854706200)) (node (node (lf 1071961176731410574) (lf 141303753916442) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432081) (lf 8781397854696597929998) (lf 14027432081) (lf 14027432081)) (lf 68727732084845) (lf 8043735265026314502172))) (node (node (node (lf 1187857) (lf 7527109346167288709164) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 630578716367486984) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 91267250044954) (lf 14564270233) (lf 14564270233)) (lf 3375425)) (node (node (lf 12416393367) (lf 9298239989218691383372) (lf 12416393367) (lf 12416393367)) (node (lf 12819325111) (lf 9224263824355973709832) (lf 12819325111) (lf 12819325111)) (node (lf 1056857) (lf 135247850012708) (lf 1056857) (lf 1056857)) (lf 7895891089861657165840)) (node (node (lf 2751766537) (lf 141296773922830) (lf 2751766537) (lf 2751766537)) (node (lf 639052) (lf 891789699281633292) (lf 639052) (lf 639052)) (lf 68727597867061) (lf 9371720692151699734552)) (node (node (lf 11879686313) (lf 7248052257) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 945833994858676238) (lf 1744981) (lf 1744981)) (lf 115457138711704186634616894) (lf 7896017198347805163550))))) (node (node (node (node (node (lf 106505) (lf 8855256897381701435422) (lf 106505) (lf 106505)) (node (lf 1466419) (lf 130850541649956) (lf 1466419) (lf 1466419)) (node (lf 1531287651155116117) (lf 9076870019049658892302) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 140204578824383)) (node (node (lf 82209907429036952849072136) (lf 9298077842039919706156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 630578721870413832) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978075) (lf 97863783039002) (lf 67626206978075) (lf 67626206978075)) (lf 3522881)) (node (node (lf 50031738724379) (lf 8043744299713359953998) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 9224317867551502254088) (lf 12819292319) (lf 12819292319)) (node (lf 1827033) (lf 801732000385220646) (lf 1827033) (lf 1827033)) (lf 6420169578360718196752)) (node (node (lf 101166882300070) (lf 141296774578190) (lf 101166882300070) (lf 101166882300070)) (node (lf 7315628109) (lf 945832894810177548) (lf 7315628109) (lf 7315628109)) (lf 65978550091828) (lf 8043564126041450856472))) (node (node (node (lf 900812294652559497) (lf 8043744273325080887326) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 33538661834789) (lf 1157533967026012198) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003799) (lf 82470620135446) (lf 65426781003799) (lf 65426781003799)) (lf 3391749)) (node (node (lf 12013723795) (lf 9298086850338686091310) (lf 12013723795) (lf 12013723795)) (node (lf 4228341811) (lf 675614712641273864) (lf 4228341811) (lf 4228341811)) (node (lf 137453719216338) (lf 130849266565146) (lf 137453719216338) (lf 137453719216338)) (lf 3473751)) (node (node (lf 34636696870927) (lf 9298276037806919712880) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564833) (lf 675616911664529420) (lf 1564833) (lf 1564833)) (node (lf 7583899689) (lf 91267250618406) (lf 7583899689) (lf 7583899689)) (lf 7895918111459421437968)) (node (node (lf 90673421238059478307602444) (lf 88520753315862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929432590) (lf 7748308128972945932302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136356019486902) (lf 6862900449926877265948))) (node (node (node (lf 918820095555379338) (lf 9297996775047603634216) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65424633258007) (lf 1157560356110778418) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653068487) (lf 7748524306153106620438) (lf 135804653068487) (lf 135804653068487)) (lf 3375389)) (node (node (lf 116560313417880) (lf 8043699252721969889338) (lf 116560313417880) (lf 116560313417880)) (node (lf 137451705688242) (lf 74774575529992) (lf 137451705688242) (lf 137451705688242)) (node (lf 14832803997) (lf 1107976775717404708) (lf 14832803997) (lf 14832803997)) (lf 3408249)) (node (node (lf 270353) (lf 141296371269640) (lf 270353) (lf 270353)) (node (lf 1745101) (lf 1071933684510310412) (lf 1745101) (lf 1745101)) (node (lf 69826572574767) (lf 1125997771565662258) (lf 69826572574767) (lf 69826572574767)) (lf 9372026932528314974224)) (node (node (lf 61026049777679) (lf 115457378631706) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 891790796242845710) (lf 5436448841) (lf 5436448841)) (lf 69827243499579) (lf 7379535384781250838556))) (node (node (node (lf 96217938927759) (lf 9372080988917983051816) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968418967) (lf 141303753916524) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901717) (lf 115454224138266) (lf 8120901717) (lf 8120901717)) (lf 3391797)) (node (node (lf 118208171532435) (lf 9150512912042392404040) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 7305712368694143107080) (lf 16980091053) (lf 16980091053)) (node (lf 17114587355) (lf 1071972167417741348) (lf 17114587355) (lf 17114587355)) (lf 3506559)) (node (node (lf 100067236446375) (lf 945844441829752844) (lf 100067236446375) (lf 100067236446375)) (node (lf 4899528713) (lf 747674511205515276) (lf 4899528713) (lf 4899528713)) (node (lf 1974385) (lf 1071972167820623954) (lf 1974385) (lf 1974385)) (lf 6420178589958019465240)) (node (node (lf 7583703087) (lf 91268122460196) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 7748434229762512535566) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792889672658288700) (lf 9372026939125384740892)))) (node (node (node (node (lf 1122313) (lf 7600896314765679738910) (lf 1122313) (lf 1122313)) (node (lf 3892740147) (lf 8657993764) (lf 3892740147) (lf 3892740147)) (node (lf 14832804051) (lf 801723200399687702) (lf 14832804051) (lf 14832804051)) (lf 9445881521099197104318)) (node (node (lf 114908697059469) (lf 9150539918246993887276) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639129) (lf 5534662808028219293704) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195803) (lf 1125997771565187098) (lf 67626341195803) (lf 67626341195803)) (lf 3457353)) (node (node (lf 1286173) (lf 9150666037728258162766) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 9076870015751124008968) (lf 17114325151) (lf 17114325151)) (node (lf 1810649) (lf 7748524314949199642662) (lf 1810649) (lf 1810649)) (lf 7600761199080276983824)) (node (node (lf 101166882300040) (lf 88520752660502) (lf 101166882300040) (lf 101166882300040)) (node (lf 14832738445) (lf 9224317869750525509644) (lf 14832738445) (lf 14832738445)) (lf 66528440148023) (lf 8043618169236979400728))) (node (node (node (lf 24740957921293) (lf 9298140884738121613342) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716799950966136882) (lf 141298385125414) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103367511432038939215052822) (lf 1125982378402283542) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3482023)) (node (node (lf 12147957907) (lf 8043618184630142189620) (lf 12147957907) (lf 12147957907)) (node (lf 67624193450011) (lf 7305586267904576503816) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369947) (lf 130849669234714) (lf 8389369947) (lf 8389369947)) (lf 3408225)) (node (node (lf 86441664369572614550798350) (lf 10805583898) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 7305586270103599759372) (lf 1548449) (lf 1548449)) (node (lf 7516782632) (lf 7748524321546269409330) (lf 7516782632) (lf 7516782632)) (lf 6641602564839673528336)) (node (node (lf 103365905588364) (lf 1125982378402258966) (lf 103365905588364) (lf 103365905588364)) (node (lf 131406606491847) (lf 78067741704206) (lf 131406606491847) (lf 131406606491847)) (lf 8121147481) (lf 8043492070646436053020))) (node (node (node (lf 1171471) (lf 8855355982071061905448) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 1071965573770756166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 9076689879462610255894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359007)) (node (node (lf 47832447000599) (lf 9298122885732774887482) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 891787497707962376) (lf 8389107771) (lf 8389107771)) (node (lf 9298154428528259072156) (lf 97863783039012) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3539321)) (node (node (lf 1319057) (lf 1157555955245629448) (lf 1319057) (lf 1319057)) (node (lf 47284235075655) (lf 747674506507878412) (lf 47284235075655) (lf 47284235075655)) (node (lf 69276749652014) (lf 9224480020227832070194) (lf 69276749652014) (lf 69276749652014)) (lf 6346382606463792283672)) (node (node (lf 131403519221903) (lf 17247862810) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436416017) (lf 78073110495246) (lf 5436416017) (lf 5436416017)) (lf 140204578660539) (lf 8855274910680699322396))) (node (node (node (lf 113810124955787) (lf 7527082324569524437036) (lf 113810124955787) (lf 113810124955787)) (node (lf 7010591510958326464662) (lf 1157560360137310318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 135247849357338) (lf 14564384969) (lf 14564384969)) (lf 3424567)) (node (node (lf 963870386017198226) (lf 8855365009061525962828) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341791) (lf 9076599799773481287688) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 130849266565156) (lf 14967038111) (lf 14967038111)) (lf 6198790635077291409424)) (node (node (lf 1384489) (lf 1157555955514064908) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 7305712370893166362636) (lf 13490512009) (lf 13490512009)) (node (lf 111225898279995991998988336) (lf 137447141703788) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 8855148807692109463576)) (node (node (lf 3288670225) (lf 108856349065249) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 7748524301755060109326) (lf 120410953392339) (lf 120410953392339)) (lf 1153060609606779068) (lf 6862963501421172195358)))) (node (node (node (node (lf 92919001391241) (lf 9150422816960100646942) (lf 92919001391241) (lf 92919001391241)) (node (lf 837769598330101906) (lf 141303753916452) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1761367) (lf 1071939182068449302) (lf 1761367) (lf 1761367)) (lf 1056893)) (node (node (lf 114908697043081) (lf 9372026947921477763116) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622837) (lf 6567680476157833232392) (lf 16711622837) (lf 16711622837)) (node (lf 8255135771) (lf 108859436351514) (lf 8255135771) (lf 8255135771)) (lf 3457359)) (node (node (lf 12684861581) (lf 9298140915524447191126) (lf 12684861581) (lf 12684861581)) (node (lf 1056831) (lf 639588115316588556) (lf 1056831) (lf 1056831)) (node (lf 1777873) (lf 9076689888258703278118) (lf 1777873) (lf 1777873)) (lf 9371648630159615164432)) (node (node (lf 475182) (lf 945844442500841494) (lf 475182) (lf 475182)) (node (lf 7449747535) (lf 1071933684913651724) (lf 7449747535) (lf 7449747535)) (lf 65978684325942) (lf 9371864807339775852568))) (node (node (node (lf 86321394720907) (lf 9298275992726942973982) (lf 86321394720907) (lf 86321394720907)) (node (lf 103366442524850) (lf 91268123099174) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804250415303) (lf 747680008763654166) (lf 135804250415303) (lf 135804250415303)) (lf 3408145)) (node (node (lf 12147990681) (lf 9150422830154240180278) (lf 12147990681) (lf 12147990681)) (node (lf 8254873627) (lf 9076473698983914684424) (lf 8254873627) (lf 8254873627)) (node (lf 8389369933) (lf 137447141703706) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 999887088878010510) (lf 630578716837249032) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 2105529) (lf 675616917704327180) (lf 2105529) (lf 2105529)) (node (lf 62129722466349) (lf 9076689894855773044786) (lf 62129722466349) (lf 62129722466349)) (lf 7895981161854204739600)) (node (node (lf 3288719399) (lf 17247272986) (lf 3288719399) (lf 3288719399)) (node (lf 1071978771065200838) (lf 945833992576516110) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 140754200477912) (lf 9371657643955939688476))) (node (node (node (lf 43433863667727) (lf 8855392010868080934952) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 1157562556476244038) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 945838392905187350) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3408169)) (node (node (lf 47282624118807) (lf 9298140900131284402234) (lf 47282624118807) (lf 47282624118807)) (node (lf 12685107381) (lf 1107960283042971656) (lf 12685107381) (lf 12685107381)) (node (lf 6376087583) (lf 1125997771565187108) (lf 6376087583) (lf 6376087583)) (lf 3441021)) (node (node (lf 3557138469) (lf 725162012774154252) (lf 3557138469) (lf 3557138469)) (node (lf 118211393167559) (lf 76973061996556) (lf 118211393167559) (lf 118211393167559)) (node (lf 140203907735727) (lf 9224317901636362715206) (lf 140203907735727) (lf 140203907735727)) (lf 7526974227183351070744)) (node (node (lf 855780697969049742) (lf 141303216979994) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948559) (lf 7305658328797149446158) (lf 16174948559) (lf 16174948559)) (lf 138555311210682) (lf 8043681221830785957916))) (node (node (node (lf 927837190414786698) (lf 9150395803058917769260) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9076653868811560468630) (lf 141303753916532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 945847186716147738) (lf 16711885013) (lf 16711885013)) (lf 3391803)) (node (node (lf 84628054252200188107210760) (lf 8855419052257054507084) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 8781541966586139164680) (lf 8523341879) (lf 8523341879)) (node (lf 778329) (lf 130849669234724) (lf 778329) (lf 778329)) (lf 6862873421732043227152)) (node (node (lf 2751782921) (lf 88520215707662) (lf 2751782921) (lf 2751782921)) (node (lf 14564270217) (lf 9076599801972504543244) (lf 14564270217) (lf 14564270217)) (lf 1153054011731607728) (lf 7822194189957278826520)) (node (node (lf 11879702697) (lf 115454224138273) (lf 11879702697) (lf 11879702697)) (node (lf 117661972979858) (lf 9224263827654508593166) (lf 117661972979858) (lf 117661972979858)) (lf 69826975227999) (lf 8855211861385427648542)))) (node (node (node (node (lf 92369178460297) (lf 8855355976573503766558) (lf 92369178460297) (lf 92369178460297)) (node (lf 102266796662930) (lf 801731996492808225) (lf 102266796662930) (lf 102266796662930)) (node (lf 48934106488855) (lf 747680004066017302) (lf 48934106488855) (lf 48934106488855)) (lf 2105597)) (node (node (lf 7674638256168252833928) (lf 8043618181331607306286) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 8781289765007005958152) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051474) (lf 1071972167417741338) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3391829)) (node (node (lf 1302559) (lf 9298239996915272777818) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 639588120148426764) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1712289) (lf 945847188998209574) (lf 1712289) (lf 1712289)) (lf 6641539514444890226704)) (node (node (lf 3020201997) (lf 141297311383574) (lf 3020201997) (lf 3020201997)) (node (lf 7449862223) (lf 675618011847245838) (lf 7449862223) (lf 7449862223)) (lf 136905775308983) (lf 6346391615862070296604))) (node (node (node (lf 112710479093899) (lf 9150359772062875484200) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 945853786940391474) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976631447) (lf 7748434234160559046678) (lf 122609976631447) (lf 122609976631447)) (lf 3408153)) (node (node (lf 98966516727954) (lf 9371900852629469298742) (lf 98966516727954) (lf 98966516727954)) (node (lf 104466222637234) (lf 891787497707880456) (lf 104466222637234) (lf 104466222637234)) (node (lf 16980353243) (lf 945847186716147748) (lf 16980353243) (lf 16980353243)) (lf 3457393)) (node (node (lf 1318945) (lf 1157503178686709768) (lf 1318945) (lf 1318945)) (node (lf 9445588753034933305504) (lf 801717702841548812) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 61579966644268) (lf 945853786067976242) (lf 61579966644268) (lf 61579966644268)) (lf 8043618164838932889616)) (node (node (lf 3154436111) (lf 97859890585626) (lf 3154436111) (lf 3154436111)) (node (lf 1071978770998018190) (lf 1107963581577773070) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2056315) (lf 7600833263271384809500))) (node (node (node (lf 42884040736783) (lf 9371927866530652176424) (lf 42884040736783) (lf 42884040736783)) (node (lf 105015642841239) (lf 1157560358258262098) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401673) (lf 9224480004834669281302) (lf 5973401673) (lf 5973401673)) (lf 3457327)) (node (node (lf 100615985504407) (lf 9298276008120105762874) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058221) (lf 7748380183268449107976) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 108859436351524) (lf 6375989279) (lf 6375989279)) (lf 3383707)) (node (node (lf 3087335463) (lf 88520081571852) (lf 3087335463) (lf 3087335463)) (node (lf 14362984647) (lf 1125976880844144652) (lf 14362984647) (lf 14362984647)) (node (lf 139654084812974) (lf 9224480031222948347974) (lf 139654084812974) (lf 139654084812974)) (lf 9297861658262689251352)) (node (node (lf 1071961176664227982) (lf 137449758998554) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948553) (lf 747675611254013966) (lf 16174948553) (lf 16174948553)) (lf 68727732084797) (lf 8855419025868775440412))) (node (node (node (lf 44531361898509) (lf 7600977387255553949740) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825639465) (lf 630578717038575624) (lf 3825639465) (lf 3825639465)) (node (lf 16711884953) (lf 1107976775717404698) (lf 16711884953) (lf 16711884953)) (lf 3408193)) (node (node (lf 14563877001) (lf 9372026965513663807564) (lf 14563877001) (lf 14563877001)) (node (lf 12819325103) (lf 945830695786921992) (lf 12819325103) (lf 12819325103)) (node (lf 729121) (lf 137447141703716) (lf 729121) (lf 729121)) (lf 8043465042451602014224)) (node (node (lf 3825541129) (lf 1157516373229092878) (lf 3825541129) (lf 3825541129)) (node (lf 737356) (lf 8781541968785162420236) (lf 737356) (lf 737356)) (lf 66528305913909) (lf 6862972505321892069400)) (node (node (lf 11879686289) (lf 8657928228) (lf 11879686289) (lf 11879686289)) (node (lf 64327403610195) (lf 9076743918260092289038) (lf 64327403610195) (lf 64327403610195)) (lf 115457138711704186097745982) (lf 6863008537417445982238))))) (node (node (node (node (node (lf 303113) (lf 9150404802561591132190) (lf 303113) (lf 303113)) (node (lf 32439284441139) (lf 141303216980004) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368595) (lf 9224480000436622770190) (lf 14564368595) (lf 14564368595)) (lf 140204310388927)) (node (node (lf 82209907429036952849055752) (lf 9371864818334892130348) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639513) (lf 8781280757807751200776) (lf 8120639513) (lf 8120639513)) (node (lf 6376087635) (lf 1071954575231434778) (lf 6376087635) (lf 6376087635)) (lf 3547567)) (node (node (lf 50031738740763) (lf 9150548944137946316878) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 1107960283043561480) (lf 17114325175) (lf 17114325175)) (node (lf 1827025) (lf 8781451911086266007590) (lf 1827025) (lf 1827025)) (lf 6862891436130552741904)) (node (node (lf 96768366002312) (lf 1157562552718147598) (lf 96768366002312) (lf 96768366002312)) (node (lf 7315496973) (lf 8781596011980690964492) (lf 7315496973) (lf 7315496973)) (lf 2023543) (lf 9297942723055982067736))) (node (node (node (lf 9597722763) (lf 9150548917749667250206) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299827) (lf 945847186716147745) (lf 64325524299827) (lf 64325524299827)) (node (lf 65427317907479) (lf 1071939182068531222) (lf 65427317907479) (lf 65427317907479)) (lf 3416479)) (node (node (lf 14161207443) (lf 9371873826633658515502) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 675614713312362504) (lf 34638576115739) (lf 34638576115739)) (node (lf 137453853434066) (lf 7785512986) (lf 137453853434066) (lf 137453853434066)) (lf 3539287)) (node (node (lf 52231030431771) (lf 9372063014101892137072) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 675616912335618060) (lf 2105535) (lf 2105535)) (node (lf 8120770601) (lf 1071947978564812838) (lf 8120770601) (lf 8120770601)) (lf 8043492064049366286352)) (node (node (lf 103365905588364) (lf 82472030076950) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967751) (lf 675618016679084046) (lf 131405666967751) (lf 131405666967751)) (lf 1144050661371592886) (lf 7379409283991684235292))) (node (node (node (lf 918828891648401546) (lf 9371783751342576058408) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65425170161703) (lf 945864778902454305) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976533143) (lf 891795196839772182) (lf 122609976533143) (lf 122609976533143)) (lf 3391773)) (node (node (lf 1237015) (lf 9371864826031473524794) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 1107960283042889736) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 1125991174495322148) (lf 16980353229) (lf 16980353229)) (lf 3424633)) (node (node (lf 1319071) (lf 747686057956655112) (lf 1319071) (lf 1319071)) (node (lf 14228750536) (lf 76973598785548) (lf 14228750536) (lf 14228750536)) (node (lf 62129856700463) (lf 1071954575634579506) (lf 62129856700463) (lf 62129856700463)) (lf 9372080975723843518480)) (node (node (lf 91277957943850287122137102) (lf 141301337702426) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965261) (lf 945833992576598030) (lf 7583965261) (lf 7583965261)) (lf 69277555056698) (lf 7600896313666168111132))) (node (node (node (lf 113810124972175) (lf 7600842279266732589100) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015642742935) (lf 137449758998636) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 7248052250) (lf 8120901705) (lf 8120901705)) (lf 3424565)) (node (node (lf 118209782210711) (lf 9298239987019668127816) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091037) (lf 7748434226463977652232) (lf 16980091037) (lf 16980091037)) (node (lf 14967070879) (lf 115456506216484) (lf 14967070879) (lf 14967070879)) (lf 3539327)) (node (node (lf 11678318759) (lf 1157540562351046668) (lf 11678318759) (lf 11678318759)) (node (lf 12101460473106039095304) (lf 8781397853597086302220) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7584211053) (lf 9076870056433054236754) (lf 7584211053) (lf 7584211053)) (lf 6641539518842936737816)) (node (node (lf 3288703017) (lf 141298384551972) (lf 3288703017) (lf 3288703017)) (node (lf 5772050515) (lf 801718806245687310) (lf 5772050515) (lf 5772050515)) (lf 114852675792889672121417788) (lf 6715371534432717832222)))) (node (node (node (node (lf 1677860873) (lf 7896044219945569435678) (lf 1677860873) (lf 1677860873)) (node (lf 3892756531) (lf 17247928356) (lf 3892756531) (lf 3892756531)) (node (lf 1745107) (lf 891795194289274902) (lf 1745107) (lf 1745107)) (lf 9445881518900173848766)) (node (node (lf 97316511015049) (lf 9298113870836938735660) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622839) (lf 639585915622244360) (lf 16711622839) (lf 16711622839)) (node (lf 8255135827) (lf 945864778902454298) (lf 8255135827) (lf 8255135827)) (lf 3391821)) (node (node (lf 10478164998020239958042) (lf 9298239990318203011150) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516153) (lf 1125974681821544456) (lf 516153) (lf 516153)) (node (lf 1810641) (lf 891803992932794406) (lf 1810641) (lf 1810641)) (lf 7822122127965194256400)) (node (node (lf 3959808045) (lf 1157516373765963798) (lf 3959808045) (lf 3959808045)) (node (lf 120960239378572) (lf 1071933684510982156) (lf 120960239378572) (lf 120960239378572)) (lf 69826975031351) (lf 8855274908481676066840))) (node (node (node (lf 42333143965709) (lf 9371927861033094037534) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716799950966136868) (lf 1071947978161569825) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119311441748167) (lf 6567788570245471715350) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 14295441555) (lf 9371864822732938641460) (lf 14295441555) (lf 14295441555)) (node (lf 3959840795) (lf 7748308125674411048968) (lf 3959840795) (lf 3959840795)) (node (lf 6241869853) (lf 1108016358136594458) (lf 6241869853) (lf 6241869853)) (lf 3440993)) (node (node (lf 86441664369572614550765582) (lf 17247862817) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105533) (lf 7748308127873434304524) (lf 2105533) (lf 2105533)) (node (lf 8053653544) (lf 891810590002561074) (lf 8053653544) (lf 8053653544)) (lf 6862963493724590800912)) (node (node (lf 12617883788) (lf 1125988427595989014) (lf 12617883788) (lf 12617883788)) (node (lf 122609439662223) (lf 747675606019424270) (lf 122609439662223) (lf 122609439662223)) (lf 8121147449) (lf 8855148809891132719132))) (node (node (node (lf 25840603766799) (lf 9371864816135868874792) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957927) (lf 1157555959406379078) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 9224263832052555104278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408159)) (node (node (lf 47832447049751) (lf 9371909862027747311674) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 945830694041714696) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 1071954575231434788) (lf 6376087639) (lf 6376087639)) (lf 3375485)) (node (node (lf 29140078370853) (lf 1157560353292206088) (lf 29140078370853) (lf 29140078370853)) (node (lf 5235081287) (lf 801717702841630732) (lf 5235081287) (lf 5235081287)) (node (lf 61580100878382) (lf 945864780647383110) (lf 61580100878382) (lf 61580100878382)) (lf 6420169582758764707864)) (node (node (lf 105015105872015) (lf 130849265950746) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 1107963581577854990) (lf 7583965201) (lf 7583965201)) (lf 139654890217690) (lf 9150422815860589019164))) (node (node (node (lf 113811198697611) (lf 7600869300864496861228) (lf 113811198697611) (lf 113811198697611)) (node (lf 9076653869361651925142) (lf 1126030756914511905) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 137447141048346) (lf 16711885015) (lf 16711885015)) (lf 3506487)) (node (node (lf 963870386419859607) (lf 9298086866831360507980) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341883) (lf 9224173752363426136072) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 7785512996) (lf 17114587343) (lf 17114587343)) (lf 6346364587667236257808)) (node (node (lf 22542605918217) (lf 141296640360460) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 7748434228663000907788) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507191877809) (lf 9224480053213180903534) (lf 132507191877809) (lf 132507191877809)) (lf 9297870665461944008728)) (node (node (lf 7583703081) (lf 108862456250404) (lf 7583703081) (lf 7583703081)) (node (lf 118211795902611) (lf 891790798793261070) (lf 118211795902611) (lf 118211795902611)) (lf 140754468700348) (lf 7527046288075924013086)))) (node (node (node (node (lf 110511187435657) (lf 9297996769550045495326) (lf 110511187435657) (lf 110511187435657)) (node (lf 102266796671155) (lf 137447141048353) (lf 102266796671155) (lf 102266796671155)) (node (lf 48934106587207) (lf 82471156924438) (lf 48934106587207) (lf 48934106587207)) (lf 1056889)) (node (node (lf 7674566190327676371080) (lf 9298276000423524368428) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416524441) (lf 7305550239107557474312) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357961242) (lf 1107994367903711258) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490127)) (node (node (lf 14832345229) (lf 9371927891819419615318) (lf 14832345229) (lf 14832345229)) (node (lf 499745) (lf 6567680478356856487948) (lf 499745) (lf 499745)) (node (lf 2105561) (lf 9224263840848648126502) (lf 2105561) (lf 2105561)) (lf 6198817656675055681552)) (node (node (lf 1417261) (lf 1157540563022135318) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 9076870017950147264524) (lf 6375989319) (lf 6375989319)) (lf 69277219209270) (lf 9372026936926361485336))) (node (node (node (lf 95117487743115) (lf 9372080983420424912926) (lf 95117487743115) (lf 95117487743115)) (node (lf 1499191) (lf 141298385190950) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 8781397859094644441110) (lf 135804250415255) (lf 135804250415255)) (lf 3440913)) (node (node (lf 14295474329) (lf 9371846809433940754486) (lf 14295474329) (lf 14295474329)) (node (lf 94905178124558541550665754) (lf 74769206820872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 1126035154961088538) (lf 8389369885) (lf 8389369885)) (lf 3539297)) (node (node (lf 999903581619609750) (lf 725156514947497992) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1450145) (lf 9076473701182937939980) (lf 1450145) (lf 1450145)) (node (lf 68726792233005) (lf 9224263847445717893170) (lf 68726792233005) (lf 68726792233005)) (lf 8043555114444149587984)) (node (node (lf 3288719375) (lf 91262015512602) (lf 3288719375) (lf 3288719375)) (node (lf 999913480378695822) (lf 78072573542414) (lf 999913480378695822) (lf 999913480378695822)) (lf 140754200477880) (lf 6346436651858344083484))) (node (node (node (lf 25290780835855) (lf 8043744278822639026216) (lf 25290780835855) (lf 25290780835855)) (node (lf 135802102669479) (lf 141301337915474) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 9224317875248083648534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424553)) (node (node (lf 87421443301523) (lf 9371927876426256826426) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685107373) (lf 1125974681820889096) (lf 12685107373) (lf 12685107373)) (node (lf 6376054863) (lf 945864778902454308) (lf 6376054863) (lf 6376054863)) (lf 3506557)) (node (node (lf 28590255439909) (lf 1157507577001721868) (lf 28590255439909) (lf 28590255439909)) (node (lf 117661570236615) (lf 1071933684510392332) (lf 117661570236615) (lf 117661570236615)) (node (lf 132507191861423) (lf 1071965570348187718) (lf 132507191861423) (lf 132507191861423)) (lf 7600761203478323494936)) (node (node (lf 1071961176731410598) (lf 10805477402) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448465) (lf 7748380186566983991310) (lf 14027448465) (lf 14027448465)) (lf 139654822838458) (lf 8043699236229295472668))) (node (node (node (lf 927837191354318991) (lf 9297969755648862617644) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655861) (lf 141304022384756) (lf 3825655861) (lf 3825655861)) (node (lf 14564368537) (lf 91266713174042) (lf 14564368537) (lf 14564368537)) (lf 3440955)) (node (node (lf 10330573028833030774792) (lf 9371927886321861476428) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 891787500795248648) (lf 4228243487) (lf 4228243487)) (node (lf 778273) (lf 1108016358136594468) (lf 778273) (lf 778273)) (lf 7526956208386795044880)) (node (node (lf 3288670245) (lf 78067741761550) (lf 3288670245) (lf 3288670245)) (node (lf 972891882211819656) (lf 9224173754562449391628) (lf 972891882211819656) (lf 972891882211819656)) (lf 140753663295664) (lf 7895981166252251250712)) (node (node (lf 11879702673) (lf 115459526115364) (lf 11879702673) (lf 11879702673)) (node (lf 119860996235410) (lf 945833994321805326) (lf 119860996235410) (lf 119860996235410)) (lf 69826975227967) (lf 7600842271570151194654)))) (node (node (node (node (lf 109961364504713) (lf 7896134291938117009438) (lf 109961364504713) (lf 109961364504713)) (node (lf 1482805) (lf 891803990382395425) (lf 1482805) (lf 1482805)) (node (lf 65427317907539) (lf 801723200399769622) (lf 65427317907539) (lf 65427317907539)) (lf 2105593)) (node (node (lf 1237139) (lf 9297996778346138517550) (lf 1237139) (lf 1237139)) (node (lf 4094124083) (lf 639585921662042120) (lf 4094124083) (lf 4094124083)) (node (lf 122060556427474) (lf 115456506216474) (lf 122060556427474) (lf 122060556427474)) (lf 3424597)) (node (node (lf 17044242358287) (lf 9372026973210245202010) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 8781289767206029213708) (lf 1564861) (lf 1564861)) (node (lf 9445732885817342951584) (lf 9076743931454231822374) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 6862900443329807499280)) (node (node (lf 7315234853) (lf 1071945232067444758) (lf 7315234853) (lf 7315234853)) (node (lf 7449731087) (lf 6124994650483552600078) (lf 7449731087) (lf 7449731087)) (lf 140204310192311) (lf 6420178592157042720796))) (node (node (node (lf 95118293082253) (lf 9297933724652820332584) (lf 95118293082253) (lf 95118293082253)) (node (lf 65425170161715) (lf 1157540564901183538) (lf 65425170161715) (lf 65425170161715)) (node (lf 135804116164807) (lf 801723204292198422) (lf 135804116164807) (lf 135804116164807)) (lf 3424537)) (node (node (lf 116558702772370) (lf 9372026953419035902006) (lf 116558702772370) (lf 116558702772370)) (node (lf 1126004373065261234) (lf 945830694041632776) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853149) (lf 91266713174052) (lf 14832853149) (lf 14832853149)) (lf 3482023)) (node (node (lf 270367) (lf 74769005494280) (lf 270367) (lf 270367)) (node (lf 14295867593) (lf 891789696731136012) (lf 14295867593) (lf 14295867593)) (node (lf 68177036410924) (lf 9076743938051301589042) (lf 68177036410924) (lf 68177036410924)) (lf 9297996761853464100880)) (node (node (lf 7449468967) (lf 97865192325146) (lf 7449468967) (lf 7449468967)) (node (lf 5436465229) (lf 1125977980355690510) (lf 5436465229) (lf 5436465229)) (lf 69827377979483) (lf 9297933718055750565916))) (node (node (node (lf 87420906365067) (lf 9150666016837537234984) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802505322675) (lf 1126015363751493665) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901719) (lf 91262015537178) (lf 8120901719) (lf 8120901719)) (lf 3506479)) (node (node (lf 118208171548823) (lf 9372062984415078187066) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 747672312182259720) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 1107994367903711268) (lf 8523603999) (lf 8523603999)) (lf 3408255)) (node (node (lf 3624206375) (lf 141296639705100) (lf 3624206375) (lf 3624206375)) (node (lf 1646665) (lf 6567788564747913576460) (lf 1646665) (lf 1646665)) (node (lf 131957436039342) (lf 115456506429522) (lf 131957436039342) (lf 131957436039342)) (lf 9371648634557661675544)) (node (node (lf 3288719405) (lf 141304022384666) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 9076545759876487626766) (lf 14027399313) (lf 14027399313)) (lf 68727732019261) (lf 9150566931048665137180))) (node (node (node (lf 44531361898505) (lf 8043699245025388494892) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639449) (lf 6567671468958578475016) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 1125991174495322138) (lf 1794139) (lf 1794139)) (lf 3440961)) (node (node (lf 7969822190145161576584) (lf 9372062994310682837068) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325087) (lf 8781596009781667708936) (lf 12819325087) (lf 12819325087)) (node (lf 663585) (lf 1126035154961088548) (lf 663585) (lf 663585)) (lf 9297843639466133225488)) (node (node (lf 89462576903014139050622984) (lf 891790796242821134) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 737358) (lf 891789699818504204) (lf 737358) (lf 737358)) (lf 68727329169461) (lf 7379481339386699038744)) (node (node (lf 11879653521) (lf 17247862820) (lf 11879653521) (lf 11879653521)) (node (lf 64327672045651) (lf 9224317870850037137422) (lf 64327672045651) (lf 64327672045651)) (lf 115457138711701987074490430) (lf 7379517371482252951582))))))
set_option maxRecDepth 524288 in
private def p24181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x117c2c6827b05e6276c52281011b2e236c2d98e010d9a09343188670850b187430d862112520b4c25b833b1be220cc063861f124e18442888509065e0c9c4ec898502060404092891f11b6128c15e85bd1aee08142f28a370d9e098431980690cd609ec125401386720cd41978327002636ea094c61d0c361884494861f0252249a009c02b0026000c19d861d0c361884494861f124e18442888509064e028c05780ad015604dc48988b10fca20cc2598579059e24cc45c89d90c96040c317891f0dae12842de85e480270cec30e861b0c4224a430f89270a120c9c013813b1066004c3f28129816e00f401d891305a222542bc80838a6e298a009c13f004e0034015861d0c361884494861f124e184419c832f064e12dc16988b90c8e189c32a867d071222540098863050a079c18e82f705e60bb4455806911b607546d88159042205fc0a788b08027186c30f8621124e006c00a88e90e8a07a4310861b0c3a24a425b83cd0c22119c0a086ad0a02136c48d867d0c6a0b4c28b8335010e020c006801302521e5c18e8dad04f6038403446418d6a190245cc2d30225210605183f48fb3188430d87d90a4221023ecc6210c361f6447448b786720cd40c648af8c9a1aaa443c11b017d21e631f86c90d5d18e60138df08c5b18b431c464d8dba1932427c2370b2d212e4ce8a41066a0c9c1378a65048a01a2333c66704591e5607c809f01d91cee310861d0c361cec3ca89289083149c43147d98a46212a3cac53511311cee310861b0e751d0e310861f0c36249c431852711d11cee298853711291a3e19a832f046918ee318863a8bc70ce430d861d1202188447e832f0362221c2998e0685a30e2430d861f11fe1874480862111fa0ce419a88870a66148429188e1109e063400680191c0e188430d88fd0e860f3c30e8901110e14cc49782d103d61844015873b010e18d434786270da2178a3c4c1411b711cee30f861b11fe1874480857b0af222bc47980bb01721f643ca8141096e0b4c0898469050e03dc35ec6470da618f235cc62d0d791a3e2de861b0c3a24042888509065e0c9c16084a3118e170c47b468d8d7e1a32034c61b0c4222fc03488b70c3e1484460438986720cbc0d440698c36187c4608621117e18744618341117214c403488bd0af2298a034c51b1c1a003428b83770c36188445f861d11860d0445c8531125e0f1c25a8e0d001a187c460861106720cd419385231082062c0b58879005622ec1c487890d1e189c31a86ad0d721404034873b03e2376404140698c36146c19d8339013601a40328e0890f3186c1a088b91c1a003428d833b0672027443c873a9177186c31088bf0c3a230c1a088b90a623834006851b06760ce400080271be2273404d898110161cec08f8051133a22ec1aa80f08f13186c30f88c108d21e2405780029c1b186c30f88c10c4222fc19c83350a4621040c6861b0c4222fc30f88c10a46210430e88c31c1a006c00c87890e76050c1e78341117212d429888790056021c31a86270d1e0e2243cc61b0c4222fc30e88c30a620ce4197896b006206b443c4e0f810e18dc314863f01ed38360f781f11082006439d4e0b8da61b426ecc56d009a3762333c6670d921b52321c6310c85382645d84dd1015381e4b5819d13fd3816288833b065e046a701c09f026d380619783271aee0afa6ffca61037e28b26feca55073229ca6fdc24102c137e6220835c9bef186c277851e9beb12fc08d4df385fe04e23dfc4af099e375a164cdf3059a0b243df4df38f720b443e84dd79bae044a6f8c3270a1204e20d2c2c9034937562808dd5080937be18181f502c607526f6c14905b20bec19e4deb8606086c6ed4de9814208622bbc62107ba15da6f3c6210aed379633e831c9bc710e41ae4de18ace153a6efc3d31bbe147a6e7cdcf063904d60a381349bbf0dac1db4ddd8c621ada6edc16304d937662a081da8d8f18a43634dd78a02191c36986ac88b712a4267845b07ca14042008dd58d5a374e369869c8d6718bc35985009ba3125408541a5896214d40d24691807a000a32cc505076d06960d283890cb21ad43484dcf8cf6373636e86da9b9712446754dc9845e0c7433286d30cf9371e17d8dc585fa05aa6e1c10d0179370615d825b043936fe4af895d067936f60fd82dd034d286650c8a1b067936ee0a58dad0a2e0cf26dcc113045e19246dbc6c90ccd36d616e82348267051c0994db3898e17ba6d8c2fb057936be05e80c308ee36b207fc14b08f603fa6d6c14b01fd36ae0a382ff026536a630085a89b4f028c00145ff8c2617fa6d2c6d30c8d368e30a86190a75368620783f68d431b743504d8f8dba1a4a488c6210c3a186c4888545121d35de0ac86210c3a186c288850906720c9c6bb8d8f0b9e156c2ae81d500de127c05480029b3f06f40ca4d9d87360dfa6cdc6210c36156a6bcc42106a535de30e861b0ba20a746bb829d1af136660b6852a9b2f15ec1064d95855e36226c9c1bf0321364604f80029b1f187430d832f064e0af42e84d8d838a05826c5c17102bd3626121820e816302c40014d87845208326c2c02700e9360e30f861b087e16826c0c2af041d35fe013808900e935f6054821c9af702940014d799ae6064c0cf8a069aef35cc5304d75804e000a4d0c1bf134135ce0df81949ae30ce419a81630309) (ReplayFast.packedGroup 6 0x97410e82ff01d1178e1e883b68b4f0f7c04c44db81520fe2250c2d30bcd117e2818507071d100e23684e907a6147a1e4c13f077e0154142c501115e04ba13dc615096615fc2f441ef850e11a4280887901e507b61c7834682530db40c640318252187430d861f1256004c291886506720cd40c6836d006104a630e861b0c3e24ac009852111d500c60f6861d0c36187c4958013001a148429188eb10ca07bc00d80190f321d1c1438469079e04a401580130c36187430f892b0a4223ac291886500321d1c00d833b0a220cbc018827b0942221a13dce05018900c6015861d0c360ce4197833f120200c40d3889883df004c30e861b03de07c443280190e8d07b6009861d0c36146c28b8339066a06341bb88650a4a23aa0d8c6b50c95062e1b6802280ff01fc3f187d3020e1ed203fc07f1032040c46b4113820e277a06fc6310ca503661b68020813b004c30f861b11be148c423407f820a04044174069856a064a009c6210c36144419d832f002601a408d87e480fb0db400f40698026187430d86211252187c493851b06760ce419a832f064e01a4063807d013a36ec3a2879700fe0b4401789390022218c4b7857b116236f439d896a80ff146c0098511071d01f630e861b0c4224a416984b70c3e249c006807d1226044c03f879708d2037a03fc1130c3a186c310892905a612dc0a080130c22146c2888339065e0364087864b0c5e1b5c2f481b100fd044e03480c70c42186c288850906760c9c09b88330206247c207849e80fb01a4063861d0c36188449482d3096e187c49386110a22142419d83270af2119403e81371066040c48f84a3093e16f41f185e501af1b5431480d680fb186c30f8621124e119430e89290af20b4c25b8141021e01f432440df82820a1c07b86bd021d035e34f84028177084434740838daa01f6314869f080901a603486270c8e01f4041861b0c42004c19783390362068c44a40838c361884009832f067206c4703889480ff0e3c39d82d080fb186c310861d12520b4c25b8141022501a630d86210282187c493863d00d21e5c234828701e501a603480d9135101a6009861b0c42146c19d833900d21d1407c809c80d3186c30f8621124e02ec48d845f0d5a193c30e8929096e0504009861101060c3c13d806901ba03e441984db0a0204bc03f807d1271020e362861b0c42020c458861f124e02ec48d845f01ae19f430e892905a60504308832f064e0c7406c85b30b1a01a406e883305da236c10882bc81af188430d81ed10c603e445b40bb8c36188433e861d12520b4c0a080130c3e249c308851b06760ce406f80e1106601a413d82f3063a03e404e874503da22dc43140838c36187c31089270c7a020c3cb80bb0c3a186c31089290c3e249c2bd89a90c36187c3108927043e0434009851b06760ce419a80f9013e02743a2802f0bc6035c0c687d881af0cfc06140bb8c36187c310892705021874494857b05a612dc0098339066a255c3c480f9127206340bd886281070a040a0846901e5004e30e861b0c4224a430f89270056004c3cb814308d20a1c06b85a701ae187430d86211252187c49380bb116215ec0418003013e26a206bc61d0c361884494861f124e02ec458857b050a20cc0098797050e11a40158611066a0c9c06380c900d2035c13785870b661b1431386470792062c3f243c9828612dc45c418b8c36187c310892700261e5c14384690c22187449480bb116215ec0638285106603240348335064e035c13785870b661b1431386d10cca0b3c197822d0106000c05989d9122612cc2f285bd0566062a041c61d0c361884494861f124e02ec458857b0105035e310861b00261e5c14288330196246c063861d1252187c49380bb116215ec06b85170a1207a422880a90006370c3f28083807600f444a808305a107a630f861b04c6168a05dc68f0c36187c310892700261e5c1438469028600ac30e8929014202ec00180270c6603dc31e863f0c4e18a4323863711721f9401d8035007a22543a282d103d20f2404346338c42186c28d833b06720cd4006818d0136218c00887448177187430d8621125212dc25987e50176244a15fc6c90c7d0a1615f82850005169e3f284b711721af407943cd8cfe0c7215fc33b0c710a16284833b064e380a0c5c2bf11b5035e06b8d910c42186c19d8339064e009c1e681d51be222ac419804f0e8a00e401b82d10e76062c51640d78c361884009879701ae0a141e680030c42186c284833b066a0c9c050813704da20cc064806889430cd419780a104690f3630e861b0c4224a42888509065e0c9c013897d1aee0b04251898711b6170c48f428581ae186c310850906760c9c026813b1066047c0c589ba81af035c4c786210c36062c4b98285115626841d88560850b263c0c589730c36188419c832703ae0ec42ad418b8c42186c19c8327009a062a06bc98f0c42186c19c832701ae25cc0c5c1d50315035e4c782850366035c0098089003a05b40ae4285931e186c31088ab0aba26820c5c1bd115504a60a18e0e81b718fc364863681af146c28b8339066a062c1bb87428027004c06b86210c36000c01381290fca0a1406cc61d0c361884494861f124e15e42bd8913017222c206bc0c70c42186c30e89290c3e249c30880d70156036c06c80a510661f9448d80690b4e)) (q (ReplayFast.packedGroup 6 0x100e2018523059a14ea33cc29d0b7a087c1638679043602941ae8c0b0d6f0e4442e4679943a0d741c8837f06f612442408383056e19e4280423b89220faa0dbc23b0d7e06dc35b8194836f06dc364c3eb0d73124463b44ab87360d4a0dbc1b3145228ac69184150842106420f858d1a1e19ec1c883b106b60dfc1bd8bd906be12ac0db8529078e15b435c86ac8d7f083c35bc2af18ed1a2e2cb83eb0be20ee623f85d68477067c11d8190847f03e40c5423b877208ec11f8245033e06cc0c98da3053a081c14f815703c2001c34583eb08fe121c35b84030b211ade6d185bd0be217f441786e7145e214a201cda30a4616ac2d684030a791a2e11b84150842106420f858d0d161a2456d879518611a2620a867b07221a221dcc19f0772064235ac1411bad1ac60a087be834b07ac0d241ef828607ba357c28b1bd517a605285e88943185425046878516376a088c1410221043e0a0810e8bf7184c2fd45fd8c2617f22fcc6130bf116ce30b85b2810f051404340f7828603da079c14301e503d60a180f48bcb18542f245e78c2a179a2b6c6190ad919e634386788cc31a1c33046978d6a1a5a328c6b50ca1002e35f800a8cbb1afc32e46a38d921a8a336c6c90cd9189636986248ceb1b4c33a46a98dba1aa2280c6b70a011ab635885008d571abc28046838d5a1402340c6ab0a010c76341831c8c571a0418e400b8c56002a312c625001504ae09f812a825b04fc0964085828a0212097c13f025d178e27185e28c4f186c3134629829a18a22d3c14d0b4d09ee167827a90cf05246fa4865828e37ca431c61d1b651a761488db48d2718dc4884097829a025a04dc14d013502660a680988237052408d413b828e04ea09bc147026d15d631085748ae718842b945718c4215c22f7c61d0bdd16ee30f85ba8c1f186c30745b98c3e16e22dbc61f0b6d16d630f85b48273051c09c460d8c361832305c61b0c15182630d86088bdb18742f645eb8c3a17aa345cc370f2a2b82344c37f06f60f942c284028cf7157c1ab856506be14a232bc6c90cad100e1c2867a8773083c14f82a5055e082c11082290772083c1578c7887730a740d9819f077a105420f84210832100c1dc847f090220bc2f885930c2e2f740db867b0a7a0dec342c5650722157a33dc383146219ce18e85011bba1a121dcc1b306fa0dfc1dc838307221a74369800702a61a2c1b3852d0cc715942af4403903231ca1dec59707d617c423f882e83770ef40dd8ccd1a7205c40af8237049230fc0038ae90f2a10541e5c3eb092232120ddc1bb147628fc6658171033e06446c58157036606f411b82490012001c10f8be5187a2dbc2018ae6837706ec1e58623833e06421e5c9e913d606440ca819b03420584123823d063a19ec34286dd0d0e19cc35b82b709220fac1f4837d083e106425883830a0106ee0dd81bd0c46067c0c98d8b047a056c0ab80070795100e04f80f9004e02243ca80bd00ea007c08b840287970b1c1e583eb090e124415b86790ce61a1c36e86e70cc608b42d5852b0b2218642fe43cb883e108420c858d0a5e14ac1e583670d121b743498673074a0adc42ec49106fd188e0de8ccf1786188c1f5849118c11b6e2f8847f090e175c2fe829d0db6064c36e81a110ab19ec18e4623882a108440c8cc8877b0ef4428862290a70c74343868490a3090c6c546239b120abc63343bd84860ef43118d89055e3192311c2431b12188c0c781609093009c04480468c473624157829d04860ef463481910366188c23f882f0be2164c0af8523108f14ec419c5d90ba920be2e985d90a76208e2b2855c8c4706f41f5837d06fe107c21083bf070e0e9434986dd0c46057c0ba800a90330ec41ae43bd82be054c10543b986fa0fac1f48385083210120eec3bd0a0e0ee20ecc1d9064607723f2c11f0fed196e36e865a8fc717cc2e547d982e21ee23e9ca4f14a229543c485f300251ee611481568f6b10a41a94789949e159c52546a58b56165234ac6950d7e1a92332c6210cca1e24293852311c51e26310861f121a149447247258f1229b2029c05300aa1c92332c6210c3e19923ccc29d1b3d1e5e2df8a768f13293c2108a588e8b123c24a89c68e87187c30d80131246148c42e46d78a22142425146d18c421874009891d0b822342367c57910a91b162ed85c88d7b187430d8909121616fc48246498c3a186c3248635119e16fc466469f8a620b42324c61d0c361924465467f8cfe1af4528467f8d3e19fa35eca49084a264234fc4210852265a347c39103661582323c6210c3e1874323467f94ba108c4d5467d846e083a338c42107d519ae30e861b114e22942df837e8ccb214442985211091194e120820e8c9717cc2a84649922a170448b4647924a218429388e68c6b17142e180308c6729841cc8a4a8c6321a42a18866867721ec3dc802f0e5d044e19c804d064e076c2888509065e0b0425181130676226c46481c30c690cee288850909460cec0268df1073e18d440880551139044e288850909460cec0268df10c3a186c31981c3073e18c445388a511461704089463f8346064a31ec96d070e298231cc971070e29a231bc5490a8e004a31ac9d5092a29ca319c9d5056a29ca318c6210c36208c41085450fed18be16886210c3a23b42a1887d0a6623ba314c1fd0131189e272860e8bd3) (q (ReplayFast.packedGroup 6 0x107e2b3854d06fa065429c85f108fe0a742ec85d2872b10844f889ed083e10641b342a186d20d6211ec23d037e065414e82a106fa11fc2b385390a9a17642f885d2854306fc0c8853512e2153a11ec1bf0ace15342c78160836f06dc47b823d036e15aa11ec1b7140228141f185bd082a1064212841f184e06ec052867916ae35d46348bcb092206f46cf837d02ba05840c882a1070a0e0c0f3823c836f067c0c881bf07c616f40d0c9270375066e0e1819082fb06dc0be8cbb084208ec62f417d919a06dc660868d0692233466089a113ca27842b385f70d5a12d41b3819b03420dec1be8395090205f24d0c487073a0dfa356c5ad0a52118c1f3468d869227944f08419083e1a341b3c567096a17dc0cd81a106cd1a361be849118bd0d9e1c283668bef07042fb854c896b159c0c981910a7614f417581b9096a0b341b3c38302fb19cc35685af0d1a14a4295817d06cd265e1cc8352910f001c56d41b7910e06da4c8c37b0a8e14f20dbc1b7033e064c14e83eb08fe159c4234909833e2422443c41f084a10642108991033e064c14e888704a1264620a835d06b60e441b6837f0922263e0038ab8930f06f44c0c24902c125f63378cc88ca3194418e48e591ca0d4a4b9c39111c524be0de8160848f24bc1be423d848e08f4339497186f20faa4b7c46f0b71255e114820a919b15040db854107c616f446681ba925f124463148cd924e248c466823b125d24ce2ca852702bd24be6358b390b56165411b8249181202946ba821d0f322eb2466c9271246108446683bd16a202946ba8bc5125706f46cf816112530a7411b821c924f05c410bc19f1b16055c0c98237043e0a7410b48cd882a0d6c1ae835f07220dfc1bd849107ca19ec63580071199248e0d183871213242448dc47f06f9245e0de8190922b16542c882f58c260bd443485fc92270224010491181f2008a485c36506a124260c9853f053a20ca474c59511d2241611b890182da05a22c2c5ab0b0923fe15c821a91fb0a2c13743b9853a0ee2477c6030ab515a614e8192854b0a942b488ef11ef336c210856a91e70d7c1a848ef8ad215ac20a835d07220dfc2488c688ad708ec63445698b7a067c6d18193032206cc175856911de05ac11b856a91df06cc210842518921a6e0b582611a620abc649456982d6059c11b816d02ae0b1c2b4856b8b2e16541f383eb0b5616b42438481080a17f46e6869a8ad3105420c841f06b60d741af83910a5e14b41bf85af0ad615a42488481139e19ca475c36d1179236e66484ab1785233e5d684ab18c50ef6210842518410a9646782a504760ef447381b3032a1efc11b816902da236c474c5910a5617c42b285350806156a473c16b02ce08dc2cb85f10ac6157439dc3d50e750ef615283bc91cb0e442cb88e38be2158a470c595046e05a40b6852f0a560d7c29a840306b1235e29585330b051cee1008de68aaf064c0c8829d0366235a152c8cf084210942ab8c21054a06cc0ca829d18c60abc44d8cc8854b233c21085570e7606840cd89ed084a30844f8816b02ce08dc130816d1992237c105820f0b5616bc1528dc88e7706440d9816b02ce08dc0b688df0b5633722abc415119e0d6c1ae835f07220e9c1d6837f06f612441f288e1032e14d429b85290a5a16ac2c4816d0e76059c2ac8557122624a423984c31416147a470c19303220a740d9816b0da608dc2f8859311b716ac63548cf919e067c1de48d78da605ac427c5f1109d233e0cf8193032206cc20a8421084a233c0b58167046e05b446f85ab11ae236a46fc5930a5617c441148db9a66098462548d7855e1ee464a48cf800e0d6c1ae816706be0e440b6852f06fe16ac24888cd86da2b121dec19303220a740d983bd119308dc0b5423f847e05aa463c237040e05940b68156918708ec460c37f117f105436448bd8922097612e835891770db41a348b982da059a45bc1d302cd1a160c8837b0a7a06cc34248b1836605aa457c35f07220d62331c1b30cc522ae1c088a787f60d1a451c26102d5226e0528261043922660b688958366059a443cc7314461244157837d06fe042c0ca838510fb0bdc1e4487981f202fa434c6b30dc91efe14e868a8dbb197431546db8b2214a42f885650ab51b261c8835c8d73068c1c3853e8cf716ac2c085310a5106de0db8c5f092208ec1bf841508420e441ae8cba8cf30e1c33bc35d08070e441bd424b8afe08320f0c38706f506de0db81e10d9108fe11b868a83c310542108d0f06ba0e4435c837e836f06dc0cf823f0322064c6d181b305e2092c11d81e118f108b6292853c83c30a740d985bd0da607842f8859083c308ec2d585af045a16bc0ab81e107d6121c201422d858e0adc33b8db70459092e14e823708421064212841f0b1a09441258d07186e19be052821c8497105433d83910cf20dfc1bd815709020f941c181790b0a28c4359866f049508fe0cf81b70322064c0d9829d047e08ec1de8c788da720bc35fc5630d1311fc12ec39106fd08fe0cf8193053a108421282510d1230dc68380a50436087c0ab800702da08fc5704251944a28846188d01014a087410d825d04a2087c0ab8009000e05b45b08adb046603e419e809300391a2620f8425083210540cf819103260bac0d98da30b7a19e40ab81e102f2100c33d85930d120e4418b86db06fd) (ReplayFast.packedGroup 6 0x25f20ddc08b02fa339434281bb16a51a160d183870d0906ee045868900b605f466b88870b7a06ec67380a50b56308c12484290b29221e6ba8c65178e06f41cd8d9d1b3e211e083805c8db706cc47246d39aea2d4a344c05b011632ec0be8cbd0c0a248c5a6868908fe0fe41fb841507f6330c2d585810b2217642f885ce8d1336746ba8bc08c0b029c0548c5f183a32e4301c2451b0115ae5e389871845016e423808b00b501e634483f880b701e402d860306b237e41b68c270ad62b42301ca0714060e441bd83810cb501ee0d988e280b7248c6bb805b06f60e441ac8df906da180c1a0807a8c072c9c53e856b849203960ba815e80f7079432d405b9aee0e04072835906b60e44220856b037a05740b0805b02da05d4124807b01b22a9a2b5c359076225e441740e586be0db4072835d082a1b6c2d5856b0a6a14b40ba8ad28ad7064c0c8829d03661b4c2f8855f0aca165c0ad852c81cb0e441aa837f08fe15aa03cc17d19ca01e41bd839106b20d741af84150db616ac673407982fa0e1c5a9838119ca339c2d580790a6a14dc294858106be229a03cc19303220a740d981bd0da62f1c30186050762009c6ba807906ba039409b48478116211c660484f814608fa423c17d197a211c443837b07220d641ae835f082a213c36d488793c6279c1c08535105e0d7c294884f8b56330a417c359075a20ba423c17d197a279c4f1819303221a1414e81b307021b4c301882f06be0dac1b482510ad6330c20a83550b561b6a417c34706b2102c20383a70a3d196e051840f10820fdc1a3842f06d209421f9c40f10820d1c1fb84e106ea1152123c39b1b3a0d4c0dbc47f082a0fe20d0c4151081022e0db808b0342001c123800907e611fc24c849b06fa35dc1c0840f068e21041af841508da0d445268af506e6147a1f9c19f032206f42c3819f032206cc0c9829d1212175c2ea8381069a0fcc20585ef063e0b9c172860f09d613cc1fc800100f2012458f43f387ee0fcc05384eb068e16be2368454869b13bc30783b5063e143c2f74247833e06440c9829d1212248c1c08d770366091c23f837f0722157c427857707ba0cdc128840708da2102123c5d50bb214ec2b28d770366161c2af884f07220d7c2b583d3082a11b41a6824703ca25820d0c08b036e067c0c9819103660684688800715c216bc20783f708fe0df41bf8d9d070e0e445ed8d7f16cd16be0548c79055e341a128c4990936147a123c5d70ad613ac22a851f014e08fe20583f6834306dc045890907020684427422587c215bc010801f052e06120f2c337065a05240a681a9009506860cf819303220bac0d9829d0342366c2af85630aca15dc1ee86030a760cdc10185d90baa11fc24c851f06ea101c2368887131e0fd46ce82af000202a403a8bd283430d7c0d98da30b0e0e441e9837f08fe20bc2ea85f10c0617641db853b009a07940e3865b0ad61054236834d0b22115450f85af0a46031c42a8157044a0942045c1b702fa08fc2de81a11a1a067c0c98191053a1a141c0838716c6022c33b834707f634742c085d90baa17442098603093d022e0d9835f069e0e441cd855f17ae15dc0458d84836f06dc123823f087211040cf858703260a7442388f706da0d641c8837b06fe0e0423f83470816175c2ea85ef063e183a47bc007156623361248d8a908f001c57086b586da0d641c888cc848f06dc12386b506b211b46cd819f0326064414e81b30abe158c2b2857707ba17c430183370a3e23dc24c884691ef11b40be85bd0b0e11442cb82370cde06ec1b688e1800e2b7235ac35507221ad4466c37b0702213e20783468d6b067c0c881b303260a740be85bd0da617c42c881a10cef16ac68e41b786b60d741c8824706fe11fc0db868d047d06de1c8837f08fe067c0c881b303260a7441785f10b220a740be85ab036d091e20a8677082a0d74123835a88b731d41578d02848f0e441bf819f1b46105422d82468d1b028c1fc445b88fe0d7c20a845b0ad70d0c1f9445b870605f42de81a1144e116c33d4247833e064c14e819102fa06dc1b68007161508fe0be85bd0342346a0dbc39106fe11fc0d9819f0da60eb41d8861b036e001c0de836d153d06de5198d1d07e6102c6ef417d847e06dc2b582470d1a05f41bd841f0a9206cc46485968d1b08fc0db856b048e05f4240853507020f9c1f583fb06f2153c0d9816702da0a942fbc35f068d15ae2b5817d036e0dec1c8835906be159c20f88990a5915ae2b5817d036e08fc24089a10bee14d434646ad8b562382346c3eb06f2153c0d9816b0cf308dc35245f7869212d42d688e0890306440c981b3053a05ac11b85970be215242a2848106fd15ae20a835d07220dec0be841506b60d7c1ae8391036e15ac29a854b0b1214a22b5c41506b60d7c0c881b302ce05b415244b5941228341b3441986fa06440c9853f08fe06cc14e85d902d6213c2e9423f82fa08fc0db43c9813e35d211fc19f0322064c14e81b3047e067c0c88991033e064c0c881b302ce05b40ab82c7084a10642108009053a12d40e08da313420e141c186b50ad6124408483c906fd15ae4e08366896b06cc0b3816b02da08dc1ca84150b2e0fac2f88545090311fc2e985d90a750e561ad835f054b159c296423d848a255a0dbc2a502fb23340be823d036d091e2108395048d)))) (q (q (ReplayFast.packedGroup 6 0xd421cac3d506b109766e785fc844b35fc5a2417d86be10541ad408d882a0d4a02dc05b011a05f4112825d0322068c1ca837b0a6a153a1cac399073e0e5212ec05b011a05f411281c304ba0dec4c8839903460e565e28b511aea029c05486c884bb05f4051838700b6070c046817d044a09746ba83ef16a109761f78bc4811b016c12e841f00b609740c8808d0692089429a854f07220e741ac835d06be105429486ad0b5a12d212ec05b011a06cc0b5823704ba0dec1c8854906ba0d9e20a859684bb023402d81b302ce05b41a482250ace0a94295835f08ce16ac1ac83910a9617d425a408d80b6023420f805b011a06440d1817d044a14d42a7854d07220e74309825d06ce029c05489810cf50d9e112817d0702116c4af895b12ba016c1a4836708b20a841ca445b86b207941b583691aee0e56474840b110d097602d808d032214d42a7839f02fa08945e0860504b9023602d817d044a06cc0df81c31782279c4f1860504ba0dec1be8991072211fc0d183f7169a102c2038d85011a221a12ec3871aea2d320bec22500b605f412e8cd707320dec3da838718462d4c2b3854f03860f245e3425d80b608940be834913ea27e412e8567083e153c1c8839d06b20d9c1af85ad0a51097602d822502fa097465e834913ea27e40d9816702d605b411b8395082a16542cb85490bea0dec2d6836684bb08940be805b037e06440d18b53032a0a7412e8bc71aea0584121834d8142332a12ec04d1b1a15ac11b82430cde332a112c22500b60974051819f03220d3424084150837103c1fa434d833e26441c381c3037e0d341f7c39906fe11fc1fc8415132d0d365ea8d7516c10976112805b033e06440df81b30326161c12e80a701520fbc1a6841982ce05ac145826f064606321a6c00706990fbe1b6855707de0d6a1a6cab9055e2b6212ec19f032226441c081bf04ba120420a807980f20d7212ec007081e0fdc1fa8557068e12642178949128e0da44434225844a016c0cf8191037e064c0be825d08320d340cf81930142323c1578d2c883334341cc87b51866029422d425d80b6067c0c88991070e070c0df81b302fa09745eb8b6311c2159c1b680890cee3664010422580b6067c0c88991070e070c0df817d0832089434d834d87320dfc23f819f032226441c18387070206cc0c9829d1b4615042c3848102ce106c0b68157069e0b1c1af86b1068e17542eb84c30bde0b9c1a682e50f791a6e5f686859aea2de220cc05b033e06444c88387038606fc0d9817d044a09762408167082a05b41ca422597ae06de6ba8b6280b71a1434d8225105e1a6c342825d19b6089402d8247179635d45ab81a3070e10640db837c84bb1a1434d822504ba20be05380a918d2309c3018cce84bb281c501840f07ee23a423f836904b91b263648c208d0b089405186848d93318c3018cc88d0b0894207805b044a1a6c342858707ee0fd423f841506fa239c1c081b303a6065414e83f5082a233c2d782af1136236a342c2250d0a1a6c36480a312111b262058407068a0d0c364835911ee20ba484c8e307ee11fc1be837f07020e446cd88e911ef07944ae48e987ee0fd4217825091c70e9c150488784a2147c21c83f88d37221c112805b11c6028c207819f032206cc0c9858707ea105420c83810b5e0d1c479869a91c7221c0cf822500b6001c00481910366059c0b68157043e103c2ab894d12962a1c051865b0d22030a46fc5d50ba20c1c31348d78bae173c16d85ee918f0b842f746c988fe0fb4364837e914f238c02245af87ee0fd41a3849b0b5d221e02d8225033e06440d988e70343103c0d0482f874e20bc6fb861d0b9d1b6e054821a844b016c0be822519ca05f467385ab110e06cc0e9819503222f1c47484150db6335c1cd8d9d00ba041c63246db86ba0d6c1c8835f06f614d42944225844a35940cf81910366064c14e86db1a76059c050816d04361a2610f8156844b067c112819103661a242d5888782ce05ac0b6823711bd1b6e11488c704151a260cf81910366064c14e88e70852315444d8c9f055e34f2112c19f044a1a2423f85ab03220dfc0d983910abe15946cc81668d1308940cf85ab0326064414e81b30bae05ac2f882370b25155e1b68359072209d61bd827187020d1a112c19f1aa6155c0038415160206ee1b6835a811709d4190827080b706ec344808b044a016c05380a918d2309c4538cce80b70894045805b19b6091c5e589231aea2d5a112c68901160894443467b9812365460f422581461a141238225162a19ec36d823704862d3c10e8219053a087c46b8b588db725746bb815f0db605b40ba841514fa0fd41fc8021080e0244128467b86be0d4420a83f507f20fec23f8b590cf60df2112c247044a08dc12188f7043a08646ba829d043e2f3446bc193032a16ac0ad88d691ef35d45e1422591ee35dc0b0815f0db606cc0ba841507ea0fe41fd840708fe0df41bf838107220d2c0f2855f0cf609441128ad28db71b6c0b048f786be0d4420a834307e9239602281f311c70b8c0d448a784923602443c68900b6022c051868516a2229c4438c210492057c0b0816d02ea06f456689131789229e4f78d770b0e221c610824902be05840ba81b3037a2b345e2837506e635fc12883b308aa0fe2443c8871aea2f12443c1bd1b3e058414e82370486) (q (ReplayFast.packedGroup 6 0xed6028837a8673022400f43358a5e24142ca432f82ea0572193c37f0722216c1ae42d1832614dc2e441e9856a0652094c2410415044e46a81010fc1004e30d86210026156c1c8855d03661b4408989210321044e30d86210026156c1c880bb139a26d40cf868e817712541bf409d892a0df2009c09d00260d0430e861b0a36145c288850906720cd41978327031a061400c801b035204a41da834302262374424804703b600040b580c1046a02ec0f482610ba20fcc227867f0fa6128c490864907321af2089c51b013a004c0948509076a0cbc19c81a9066a063400c83410c3a186c1688849008e0fc40008a4f11b23674435811285a3146c04e81290a120ed4197833903520d042fc851b0a120ed453082d114d504a6009809d066a0ce409443f18a36142419c83270776076c318409d8026146c284809d13fe281c507861106b20e441dd89ff06720cd4197832706f60e041c38dbf004e251a04ec09d07e2067c53043f1813a004c19c8335031a067c4e683f106b218cc1bf88a9092a24821f8c51b0a120e441da837f07e2155a04ec41b013a298c467838113b20d1c1fd840f14b60e2624883e8813b004c0b68157043e00243dc849d071202744b5449d813a29021c4c0130a36142405082191aea0e246b883bb0c61106e009816d02ae087c53587b9148602842b4821a87e3186c30e847f0b9e29a42078744813b159c29580318af614ea009c41b0c5e004c1f8849d0c42187c30e861b121e00c42d083550c8d00c630e862100260fc4487849d0c3a1884430861f124a00c4323836d06aa24642c48a1502f6253a009c6350026127404e86370c7222a453b46398be616fc53a8d831106296a31bc09d08360fc431a85db115237840d98a1b07e2127420d86210a36142419c832f0352248429e80071076222431c89510776251406c4635883618be2b3809c87e3127420d809d072218dc1f8862f06820d621f8c6370722127420d863506ba0d641a0834306da199433583f10c7919ae310861d0c360ce419785cf0cd60de429b81a9112519ae00986210dae1e5c47a463d8c420e246ba863d11ba0e1c44046658c42213429b8389107518d631b809d073e0e4424e86210c3e25ec4c2835906860db431a893c8c6f027431b8391093a106c310861d06720c9c01888850a8621841ae835906820db447d838706f224741f880030c7a009c0ed463d92be05ec49c43f18a2214241f8849e8c6b05ec367885e8c5f150c34f449d8836027431e832f067206a428d8509076a106c04e849d11161a4c29b862f0682199224ec41b1bc2027220dc09d0a36142419c832708360ed4319849d0da229a4335897d03ae08dc3258a6503d22534520449d8366059c6ff441b813a106c4548a688837027431a8a650a2214242de85f311da23c420d849d0e85106e31a8a650be6106c05480a7109523c624a89cc91db027431a8a650be610542cb823711da123c52b8441133a0924516897d02cd23b653285f3082a165c11b87e3053a0fac52b84411afa212a31ac61f0c3616846c1841514ae18d44b28a689153187430d85cf0ba211fc14e89668daf188430f88f90af223c204eca61140e067c50388a914e615a436b809c9153186c530861d0ba2229614e87fc910b00c4310861d11522292441c61b0c3e216c2d048698426000a3fec19f03251e2621283ea819b203c3fe80cd0ed11c960d480428c23184431ec3990c6e188c4f946118a82146c28483b50ace188430f861d06720cbc487890d0af2240c6f081b3035218c41a2853711d917e644581908bc30e041bd45b187360d3a168c2d10e4a0e1c4b142d186720cbc0d682d107321e2431742d186720cbc0d6861f0c3a18444b6863d12620dec0d182d107260e5c44288830bb617842d585b110d217e23c4c6210c3a159c1cc890f0a6e260c6f047258c4218743c48a4f11f623b42ed8637083e37f2324c5090a2e1134392864914e5260e19c832f0352222a31ac61d0c361444284863492bb09142ca492186720cd4197832714d2067c50c48dd9c0e067c0d1895e91b335d44c140df81be140242dc41507d51a3e4ae86210c360644347837e8da3187430d86d0908b05c40ae46d18b9e11fc1bf4635893e173a04ec6d1013a18d43a146d18c42187c30e86d10c6a16fc46c88dd0a462112368c61d0da22484291885b0b82210a490c61f0c3a24842e088d292fb0ce4193816903ad25e62d5859092e3047c02e4967832a18dc1bf4161837e05824b2c48f07d522a62a188a892bb18d40c9494d8562083a4a5c5ab0a5d18c6310861b0c61252615f80f690d711fc2e74631911618c4435488b8c6e188430d88890a8a222a4a2c08902ce25244a2817513cd25260bd81711291251e19c8335031a022400f8045122702ac001490982360b7c06048f7898a0b6408d44b98972128a473c2e3035923860ec81db03ea05a246dc3090271233e2b3853c919317c42a548878b5614aa417c1b3119119ee0d9818f0cf51ef60508d028d932cec0138bae8d6306fc0ae46ad9c16379234dc39f0cfb070c6f0467b8cfa05aa33bc47f0cdf028c6d046058492057a2fac245041d07ce16e81f3067912d62ec84b48b5b175c2e884bd118d15ae4b3896506791536121820a896b16ac2c14481872235fa233c0a11879116e0508d2c88b303e400f439d8842) (ReplayFast.packedGroup 6 0xa0e28c8147050618cc3f5442b8a320ccc37385fb0b0e16e2187c519066616642dc42a9828e052417482ef10060c5403f40f5828e0334080814d0e4e09fc008813d02920cb428980f505520c3c13c8287100620ac0978829079e0c5403f842b0b0e167441284d90bf61b9435985ef093910ae28c83330b710c5628c83330b3616e2154c2a906290fce19685130bdd0f0e28e83370aaa15d218ac0cd020205340a38727062a03ce0f880f2862b03340808147027a03d4165812f1052214c36c832d0a2617bc06681010022051c0a4832d066e127441684a1054714cc0d483f081eb051c30c80f3825e20a2066c149065a144c06685ef0fc103360a381490f5a0bb413f82cd01021f7c14388330c2a05240a68713028e1eb4008850b027a147419b832514ce0334305807f09be379c3ee81f10ace0972066c5870022299c30a8149029a1c4c0a3813d0a3a0cdc6f387dd03e2148429888530faa0fcc36688a9067e1f6a040c519066616ea008c50b064a16f4008860b01e6166c2cc8081056a051c0a580ef0a260cb42de85ed1022235446588b3019e266c2ed89a4810316f428583250c16161c3068513065a17b40a3813d02961214249848d05460ab428486150102040c18a80cd101e118435586a30855020630a8147029603bc0a6813d02921e9438387c30f92032413c82f308c210ac4cd86a70d42177c32188550d02020407a42a3828e05241e140f38022144c19685bd0bda051c0a480f305460f0e08381050b861eca151c5bd0a160c9430585870c1a05340a4856d0546144418a81030e0e0f3c1e187cd0aa61f1a288c2ad08d20a1c289832d0b7a17b42848615091a12140a6813d0292147419b86b30d96379c2d985dd0ce61444081870703e21f32288c14d028e1c7c0f888128547144c19685bd0bda1424156850b064a18342a0860b0b0e1444151456d828e052440a81030f9d14260a381490a1114460a68149062a040c17b87070f820f3c2aa87cc862b05340a3871f079e0f0c409855310190ab60a3814902961d4c081876885470c441878315091a12140a3813d0292147419b84690d661b2c3608de70b66176c2b6881302061f32079c5bd0a160c94008860d0a82182c2c38513065a17b40a68147027a147419b814b1bce18b415188110e7a23543c688d311a21854169828708d207c41e785110c86214c09080f2854705340a3813d05460ab413f8101105620b439385c1105118b60a6813d0292052c3e587e10fbe1c4c3ac87dd05460ab42e0c615050e11a40f883cf10a6144636686c30b66176c2b6449d820212dc416427f828e05240a5876b02021d62008c513065a16f42f6814d028e052428e833700fe144446c873d002209fc0f8854484ff05243e58513065a16f42f688d5096e0b4c0a3881109be0be4309813d0a3a0cdc13f88530dce17fc2c3849d0a8b379c468449d827a052c3c6814d0e7a146419983cf0ce611a42dc88d284ff052c3c68519050e09fc46988a1115904be28e83371bcd0046289832d0b7a17b40a3814900fe144446c87cb11aa0b4c40884df05f2053439e86130a3a0cdc2a0857511a215140f883cf093a052c3c6814d0e7a051c408813d066e0c940eb81db009a04bc45981631086004414180850c5a18aa097c0c904f219440974511828e05242e285c10a2123660a381490b7e142628488168cff25641c389ca852b098c6f482630c02168c14a82630c02168c33f8da88e4b0cdc1968149029a1c92462c141028a04fc38080170f4d22fe270844e81a7050c09f842301a522a623285790b65228614a85ba913f09ac34f489d86b60f4c1ae488b823e0342444c2bb04be35f2442c14d029201122adc6010ab5220e0a6814b003d22060a6814700e521ae2ed853e857f03cc15f83cc90c3060c3ce80248a0b0a441448168835f124c1f541ab83560cac0d744578046007423683df0679036e143846901ea036c042445388ae1414229485f88da113242dc04f05ee04ba17fc0a910be08746d582ff027210f442d485f81520c14073813910b7139c1fc484d88e611ac1ad484b894a128c2718de2907716a42d184350b75206e281850f07751fce18384eb0b3e183a1cac577072a379a3f6c46f0b691f5e133816a8fa70f7c04d457187aa15c23cec28d02d11e5e1ac835d08da11423a2c30d09e604e23a1c55b0e77158c36bc1f91bcd1b4623584548d9f0f742ba46bd88f216ea34fc1d302d51a4e22580ec8d1f168c2d4867f88de16ea335c29701d11996247837e81cf0c1407384ed0275196e1cf837e8c930f742b8464789da04d231ec6010b4118e62ae85630e76059a31bc2ff09ce04da2c6c3510b1a057a0f5c53303d518d6053844307e918ce14c85ba84ef0ba413b8de485030a042bd85b283d707ac2b6462189d61882318c0770c5f13b40738305026d1886183859f0c15187e225835c8c3b13b4432461b88fa16ea308c0fd06ea007a260c4bb09820fda024c049008a07f404d45f98a1a045c20680c3017e0a4c6d641f380ba22fc06a4013802607ca2b4c0130cb5155e00988e884a3004c128451f802637b228dc0131bbd0cf6009851e858b004c19e42c385860c7c1624517833e1ee2288c1131059142608187d0893b227c45085bf1139084e1098db0883737342fe43f38fae206c08088c487e31e743f981050fd9))) (q (ReplayFast.packedGroup 6 0x18046d481690b4610dc31940f784c203da143c1bf13010a160df8844850702a410c4281856a35ca13fc42f06b509e621083e684ef09040b041f188460f9a0f7c2290a9906c6053843308120fd20d6c84107ee138422a41a5845204a20c4c5f10b95061e24783e8825f0ac46c3412b855e361a093c3910366158a092cdad01fe11c41ab4123878e0692090c2c704ed021614c808482270624198818682230c0c34340c9814a0322040c3010101043e14d861a820b02a41fa41038b1a14ba080c323066209b207bc0a5043103d625385030949036e00080f90f2a187407440cd88520d42065c26b02d503261328218810b11d42dd40818b9a1394306407f88960d6a028c5ab0669011621f83f88087028410e40118be6165a007c00f139600440cf89b280230cb419b81a9002100be01785c30b7e1d02017c73f0b8a1d1a016c59f04dd0046022802b005e003c0a480110a32142c0a6814b00961bbc39787370e060e0417684d5008612bc16581110b7a191432686a9025a04ac24b802d018e032c1f189d10e6a175c3008450808b00bc00789cb029a0cb428e8513066e25640d681a3071e19fc3984043829a0cb428985ed13ba170c39c402f801e00440178381029a052433f804b032e01140138975009e0642017c149001e272c008814d005e065c0d1895900fe010a017c00f002214742898051071e0ed4017897480a3003c0a48011065a0cdc04081ad0f7621fc43d84af09aa0bb416583b5025a01443274081910a01fe01383b512e900461f98010805f009c2018880805b0e7c1bd40118baa003c4ee89cb0022176c4eb4011828e003c4e589dd0a260cb42f6807f002224b44168817095e1714165883701020aac0a3814d0e5607c409e831d03620444016802f0a7d02060a581470ede09e41438809062a20d203fc3370a3a051c289832d00fe17b400789dd1bce204c41485c3106101fe419851d066e379c289832d028e17bc41840519b4a043a008c149028e00441f987b28023051c0a487ad0f4a003c2ec85c30baa2772007c519066605340a3813d02920cb4289814b002203340288107020a1d24380812f0f5e18641e7808101921504007807f0bae0bbc2f685fd0f663734256868108d216ec3d8400f819a0144083810501b603240408149029a051c380812f0f5e0f3c0f8861902961d240088519066604f41968513066e003c2c386010bda299c3d984ad059a14cc35586b307e21b1c2dd87b1050e148c140831d0f361e84174869d0f46098c0c2400f8292051c0a587490a320ccc19685130b721ec4143800f01ea12b404240f581b605240a681470e020f3c30c814b0e9204f44a486aa801f05240a681470e02052c007874881e7382c2f340c9829203340288107028e041409787af00220cb428985ef0206032206dc149028e052c3a4846108d21eac18787b0810303340a481470a160cb4289832509a601fc0808149019a01440828107028e0cb42898081059a02162f787b2810301440668107020a051c0a484d300fe13443d485590f3e0bac0a58749099e1eac18787b1050e13d40a68701025e1ebc0f886190a3204f428e831d0a4219043d3835506ee003407b4051829a051c28e833700a21c7c06d8147029a014438f80cd055a05243d280810ada0a1c2348085095e04f4079807f09a603d428040f3810a033415680810ada11a40a3814900a21e94257813d01e61404143814d0e3e03d6007864301ed03ce066814702920144008832d0a260cdc268880d01e6204c07a85ed14ce0a8c28440f5865a144c07a41038a160cb428983250203183407ac5ef0ba903ce28e83370aa615d2042c14700a2147419b86190109036e1e780859bce204a028c513065a02142f680510bad02160428149019a040c09787cd00a20044064c5d314ce159c5384085829a052406681030e0e04bc3e683cf028e014403f861301b6135415680110a320ccc09e832d0a2615042fe86e50bae17b428484ad0d6611a42dd856c80a3052406681030a3a0cdc0288de70f99014606d8149019a040c15680110a320ccc0a3814b00a20214079856d062a0c3c3e180ef019226bc30085b881e715040a6814902061c1c3e0804f079e07c430c84d5055a04f423480f30d661a0432f864d038e216c29180c902bd021606681030109014606d80cd02060144042c0850ada03cc06682ad08d20a1c0a6814902061c1c1e781f10c32036c26a813d065a144c19b86730bde06a416440858292040c156814702960c5418787c301de03244cd8567133d01460a6814902061c1c1e7861909aa0ab409e85410ab21f1c02880f3010a15b418a830f0f861f24064846105090216234808481e705241968513095a17bc3e84085829a052438383cf03e2186428c813d0a3a1a042808d8f0c760e940428521069200341bb87c481b705340a480cd02061c1c156814706220be4092812105ee0bcc03f87c10f860f0c18a87cd0ada0f3c00780da819b033428e83370a8a052c066878d0102234c07a81490f96053439e8147102204f4196851301e607c4234828705a604040938123057d040616984b7079e07c423482870ce604840f740f5819a147419b86190a8903ce2f78112819b00440a68147027a052413f80cd02020b2c39380f509ea13ec2308469104a20ac154830f00fe10ac14180f310a5) (q (ReplayFast.packedGroup 6 0xbdc096431d85120c72262c421048624cc1ce425384a608c410c40bd817a0304262811a8ed71d1c637848f18c91d1e24a8dca877b0ef42118cde8e831d04690849518e91d06247849118fd1cfe05483f681df18d42218265019202e4077473b814a0bca39acc2719ee10a466d473184c616a2383cbcd1852047c635470398ce176c635460d88a61144236835880e301c4306807484fb0b1c13e46e7884a3392372c4c9023509f613e88548dbb03e40754203840602620fcc30303f20b1223cc4790b691b661d688ee8d9b18f40f18da88d9708dc3ca46c7837a070c68d46c385622b22360c4dd10f90f3e23583ce8bf3028c2fc46b3873611a226ac4d50ba11aae050809f18751aa604f8c20839f09a40e7816a81a304fc0a180d08d4f108c4cb46a387322172350c3991af1026e0ff809a8d3b13ac304468b813e2e7a343c243125d07ce08f81f28d0306fc652467f823e042a335c48f0cd519ee0b7815e8cd723044b2464d8146328a31dc0a3194118b60508c8a8c33027c552461798360294646461581423182298c3910a61021e05080868bbf112c40c4577889616922b9c4911185095612a82ca8a9f0e442a7410d855e15ba024c10d009115be0e181948a671d0c24284eb08a1146645782a4875f0ebc1d4833c8a030e7c6a844d5897a127a257c445075a0d72039c8190762111403944ad81423322254c0a11901129e40c83b103a61a7c45b84a70a6618c2253c8190762074c34f88b70c6200641ac449d855e35ca1b8c43506e20d6a245c30303a9121e2d5842512b9120e21283e6883b09046c643cb855e144433d8194820f10d41ad40d381420f2a02ec10700ba028406984d4820f017408380a101a60f2e0518d38820f0174050842301a60f2a02ec0a100ba034c28c805d01a6041c0518cca870715cc324820304020082083c05d01a610dc630405d80ba121c050805d01a6041c248837f1b3a0df4004800707220e0404f8b2b155612745d0410781a6021e04f8c0c80bb0284051805d01a6129c0038009020e031c5f28b6f15ce0224308819f010d078e14785ba810f02240698349000206440c981b3056a35fc0388d4109e2016c09b844f1a7e0c1418685a880bb028c08380d3094e12a400380091472016608f839b1b3a0dec241848b070612ac02c805d083a078c043863b0a0112a60518a3c894f10dc083c0d3020e034c2118009000e067c59e8abb08d212ac0c88391091a2ec2243c0d307b1119e31680a7015230321ecc0a308cd041e05185b281a7041c06983d90c81101620a84aa87b3041c06983d901460abc2888195041e19ec32643d98146041c0698c6482530e04424410781a604a408384ae8253034c083812909220fa41be837f07f60e041c8839904760d1c21084ad094e177c04f8c2b185a08b62ad84850ade15da094c129020f10dc069842307ce0fec234842b132e0fac1c8835f091e0d1c1f58c6918de041c636819987b21212094c50901a7034c09484df025612da094c199025604a20ccc1290452034c10582370a2e05b40b88169013e302a094c0d30ca213d4248837f06fa0fa41c98397070a08ec20b84051ba6027c4d189a70d05034e0698129033204ac32141998146357a069c43701a604a463b81a5194d034e21b8129194e08a42118d8707ce082c174829f07fe0ff411b823901a60fac234816b02d2121c1c981b302da06440cc86730c32185c29541298ada12a4114820b046e04a4116851702da05a4268c0a318e908b6211842b07d611a41bc819f045a1ee2254c0a3033e12a42888c9e8953108c25486190c2a14e41f5837908d112a621183e701a60fac215846909a212a41b183611ba9194604f80a318a9193e15881948c9b090465e449d893a35fa30dc0a30c35190605186408c8b028c67146438146326a1ecc3d90ab5190604f8c2288cf027c233462d98220294641461b813e3042306c4f1026d02361c8808c8bf7028c69e45f78c02175a2f6c2270db9179e0e986388bbf124c15986c48bbb00742d380228b83180431c45b38142320a2cdc2b505a116660de8dfa8b2f06cc065458d872223222b6c19f0a2115460d989808a9b05c427d454582d60a2c0b3453383fe134a298c5f10aa114761c884688a33027c60f4511855e064a284c09f181113ee120815e89eb027c60b4107848a17d406a829d020e1a2c63744df813e304a26ac09f187d134e0b3816b05160632267c0a319c912de04f8c58895f027c61244ad813e309a253c09f18511296135816889430e042fb449d811200044728848892f07dc1624073800201ca246c1b31afd1216300873b0ab511a6211835288c3074c6bf4073811235fc0398309026d10de211823a8857108c1a8440d849e05aa204c5030a1a113a1e3c3c7017d100e27184b887e712441be42dd85ba06a21f8c23505be02fa1e7c47108da02fc01a801e878f0a4c2388dac8787045c05f43b58a2a11521abc59f0bae173c16d8db0866b0c2c2d1431d85f60b1218ac55902d623f40b3431186de007a137c31f06560ca4137818d02d10c3e2d5895c81f703e407d80e102d20be60b581f503190bce12a866b02d10bb66d88dc505790b3630085ce8597060c0b442c997720e645d942bf8146103408b80c2855b052c0a480bc855717c42e342a381520a8a154c0a10547098c10c429984d6) (ReplayFast.packedGroup 6 0x1d4c4328db109e613c4108875f0ac21d5c3a88543029e280201ac1410286051400586e9027e1d24071800d00060c1401c81390eaa139c278875906f21d5a017c1430282002c09f874901c6003400181450dd2008c0ff8def0e9e063c3a988650a0e139c27880990eb21d5c01c83790ea900360a0814300160514374813f0e92017c3d0800b0282050c09f8749028a1ba4032874f00be00343a6818f0ea621a40a0814300160514374813f0e9201943a7800d0e9a063c3a98305011e04f401782c505b618dc09b82c309e6173a017c1410286002c0a286e9027e1d24032874f001a1d340c78753065236c40a08143001600343a681450dd204fc3a480650e9e063c3a9805f10d100360a08143028a002c3748089001a0ca4020400d8282050c005813f0e920c140a286e9011e04f416282d705ca04dc0a08143027e1d240a286e900ce1d5c032874f09ce13cc2eb875f05ee158c2a48a6e8017050c0058305005e00d4006800101c61e9c09b862f0266140c27984f102360ca417182d905ce028405180b30ba609b4039803f0ef21dcc3bb87750ef60f942e28a5e80e700740b18074807f00bc005800d060a038c09b850302360ca405084f10c5e0d7400087a709e60b6417385d30656141c0998035028601941f08563003215d401f818f0f0a1dfc3c087870f060d2c2e18a52807f174c0a1877d0f1a1e2c3c8878f0f26151c2df8a6e801b002c182802f001a0b7c09e8289058a00fc04781390a06046a01fc03500160b7c0a18145007e0c1409e8289058a02d43ae8082807f08443cf400d806a00bc00584f906360c6418b8143028a0034039803f02b202dc16c82e7016202f409186f30dde1bd404186ed0dfe07ac035814f0f4e05fc37e86550b8603ca091c1d7016102f605880b705b200fc03980350016050c0a281630156020a058c0b705b20cac0398035005e002c1828143028a02c46f78122816300d401785dc807f00d401780bd034e02c4039803500160c140a1814505b200fc0eb808300d636420ebc0ab0015069e0398035005e002c1828143028a02dc19582d90916048e04181118132141c09c40b7806a00bc05e40b583ea0072058c035005e002c198828b0bba0074055c05f0005020e37886ef031e1bd2039c035005e002c182813d05c61d74020c331034d00d6005830501ba00bc09b8503016a046c16c82e705c602dc273813d006a01040a2872d0e6e1ccc39785fd0e7101060f589fb033a25a201fc21b04d900d605580dd051a0c1400a8133011e0194162851f05be048a017c00b005e02ac06e83051aea04ca017c00b060a050c09e8145006a0224013801d05161e9c00186fd01c618bc09b86fb09e613c46bf81f50222058c162851f015209cc0eb82e700e60b3401789ad14a6108c52f4035801600fc01a87a2807f002c1828143027a05143d2801d0dde37bc378818f0dea0b6410981390006139c278803d0dfa1be41bc86f680770c0c24b400b8076244c020800b0286051409f86eb0ec600fc04788e6808300ec058803b0016050c0a2813f0082022448986ea8083010401d8912808300ec09f814300821da40c787650ece000c6c880a102221ecc3b0404185b2084c372403b8016050c09e8145027e0004013803b00821bac04780610eca063c3b482d9063a1b92020c00b0106009c0488017008202dc1a3412384360f82041c03b0016009c0008145027e020c16c82e705be1cac09181eb833e068c4ad4123827e051438f818f0e361c7418c831701f202dc35787230e2e15fc13d814f0daa36dc117408389fa13e40a2813f023602d405b84c909961c7439187210e5614dc2bf808304f500ee00580270286051409f803b0dd61c6417186288077002c013808f11ce002c0488027028604fc3b180170076010626480b703d900ee09f81430ec6002c01382370fde034407c8953070e2662005c1eb0016005c05b803b006a0d1c1ed80410656026201dc91303d5002e0058145027e00ec38c81eb046e03e405a80b7024637bc38d818f0e3e0b6408d81f909921c82091c13f028a1c7438c81430e2e053c4d889771116262a005c145027e07ac0058721007a244a005c13f028a048c38f82fb05b20af4108820503d600ec015800d016e002c0fcc38100360d1a005c13f028a1c7438c8319062e1c5c0a7822b001619a2091c03b0056051409f871903d60a3409e818f0e3637bc38b80b5016e045438e872303f2053c0918728807707ac17185550c5200ec489462989f20c6418b8145027e219c08d80b5016e1c9c265871d0e461cac2bf85fd0e3e0bec16082bd0b7a081433385e48bfb15fc27e84f9062e170c04185e483d7050c0a2813f0dd607ac2aac2e3007e18a4287811a83d7051409f81430dd613fc18d8319062613dc09e800d0ec61eb43b4818f0eca37bc18181f703b607543b0854102b21eec16282e705be1dbc3b3814f02fe195c4d886e10d760ad42fe81eb0ee215543b647bb827e050c3b18289049e1d9c3d9c14f13620abc4f447ad827e050c0a286eb05f60b6410982bd04221b9401a80028c5300fc31446e591ee0302020c0410dc91e9e18284e70f4204da3d2c01d05161d723d1c30502661e86071800287c3059c136420387c2080a3aec2e3058a07ec3ae479f85b236c23aec1fd00390bde0a181410eb21d742df875e825b))))) (q (q (q (ReplayFast.packedGroup 6 0x97218dc3c509620c6a20dc2290b0509f630982ef083609f2285c0a704c213fe265821889fb141c28a844e89f307146f044f7814e0eba279c283099710ac6be44979132378223ec2e10bd510ae16a8dc7012610aa23bc23311fd115e1fc83f7089b10e42058144885714140a1424b8bb2180416685d108fe0a7412583e881670d6c0598358882303e40744273875a09ca201c4130181046608c814288031e6410d43f38482360208ac1151b5d0c1e30382690d1d07460e88639060e05aa1d1c39b0cf90bde1588192858f0e8c6f042a98a2a1962055c2530552098c055821d05ee05aa15bc43f00f104861638207024219d415b43f189c60f440a2431f839205920eac31f065607521f2c21111bd0f8612180e487b7131c166430981820a241ee42df84d6032c46d80f084cf1f5c133830901d10a461fa80fb81f6030405f850507b508d607c83f707ea030405f843d05be12fc11a829102fd0f761f880c087b70b7c11a433186560cc411a43c187320d3a042c443010a18d21d7c44100f10e9e1cd837a874b242405f436788e202fa162c0f9058a03da1a2c38710d50cfe2b1835d0be20d9a189c1f70fa50c361868312867b0804145814285cf0b9c06143378c021572035c06b10c908fe236836d10be11540538499047d00fe1e0803e86670aec2eb83070439076e18f832b03b50cb627183ba864b1a7c0e9859f0c7100be0178c6e863b0804367431b88c6375218cc4e702710c5e1098b390346319a189c4f3026d0a6e23e829b0b7100fe26b803e860b0c1466c81a316a10c160cf819d16f50c0e1e8838e81af035c2f24301995e30541248c7885f71b1c5eb42f785aa0bf40a142e5891e0df2171c20d07d215fc2e442c58a0a027c1308233016203a2156c5cb00f60652146c4ed089909ee27680e908a509ce1d381448037006c09c4251833a2d92117c22f16ee0abc5a5422f856a0ac459e422b993e123c65a4213833a067c5a1420389ce13b426d41fd813e1b720c1c1810306050a0fcc3f508060fe20f5cca30562320a0f2c2b5055e21746a041d787a60f742ad403b843a08646e382d50285003e007803a817b003c05e40b1801e02c20d3c00f075d05fe00784568027003c009414f801e15a20a6c00f0aad052e00782508293003c6fb4147801e146a0a2c00f0679050e00782c4828316b410d408584d605a404285a48277099410e4111873202ea007c00f02920794392814b00020d1405f400f801e0ccc0a6832d066e0c940a581410012001c49b814300fa220c2b5813b02210506199814d065a0cdc192814b1b7e00144a1807d0222050c4fb800f110604ee1af842a81c70674288400f801e05044aa8725029a0524071804b000226241c083f3027626520a1c0a3027505060078009131904fe2078840827b05c40ab411192c200244f740dd873e2172007c111014a03740078147029603a410882ac81bb142c289849f014e051c0a4814b01b904ee0a4814b081e02fa091c40f0c690446199832d013e08d415640f3837a0572073c38706f9038e19683370351037607583ed017d03461d18352817b1044209833c816f0c0416040b58a1e0dda059c4e908a102c6049816b06120b12057c4db0e7e11ac27484548157098c04940958bd617bc24c84c30e7d024e0b481f502d5020e0c081c902cd01d6307862709d6136a039c47108ee0fd2033c5a30e62010623788a080730ad4017c2b118c1006e18280ed026900560068d55092a323a006c491091e3262005c1450282002c006828d005e00e418280dd002a09b405080ab0082006c001870900d601b4318870d06ba04dc388834b09ce270426d87130922291a020c039060a003414680dd005e005413680a1028a002c0a080ab04e6161c27e84f9062613dc001802100d601b402087050c621c3409b81bf0e22139c27987130e2a17fc36f8dd306f21c2c19f870f07ca100202bc471089d0056006803901ba0c14017828d00ae019c00a806507c1019e006803901ba05140a0800b060a019c00180af046e1c3c051862f026e1c44273871307ca03444c9406780ae0564006803901ba0c14017804d051a002c27f831b062613dc0a0814500d601b402f870507c21c3431781370e22006c27987090e2a0d2c2a483a5038e198434c405780160034017803902b20374050800300830c1402684ff06360c4c27b8141028a01ac036805f0e0a18bc09b87110e1a139c27984db0e2a15240e3865f0cba1a5c37183a50bfe10842148992807f0d2c1d24039827e0504005800d005e23140a28701012200543cd85250f5e023c6f3403580ba000a017c00d001605040a2813f005e00d438088c5002a080c3cd85250f5d00be006802f00720c1406e84f1027500e6006800b0282051409f8701118a005404a80930f3614946f387ae805f0034005802f118a00e40a0813f001600340a2803f005e1eac00a879b051a149c3d8859d12dd00fe38080e70e2100e620a835d001a002c0a0813f006a23143d4834b12fe00340a2800b027e0504380801500ae06cc0de8167143d00d6006802f860a0374099400d8016050c0a0813f0e920c140068133001600340a08143027e1d2418281450dd2038c001802f0e9a07f401b8110805f050c0a0800b027e1d2400681450dd200bc00c83df0e9600d410180990eb60cac0fb874f031e) (q (ReplayFast.packedGroup 6 0x42412288011016162440341099bf63312062c8e3020e1b340a28355068e12cc1ed4051818e081409a8011000201440628109066e07542df4109840a031c045880501a709041228cc4818b0004028853303a20b6406283150bae17ac2e740c58002014416c88e30db202f429980190966127c25e8347103a20c41b68537083209bc3fa81cb0351014607a876b1051004600880510002028c1e58c6480230314028801101a6006426f8567092e15f42bf83fb0a52128428d40d3820e00642b381fb046e095c06985bb07d610541ae858d0b41034e0008019041e0a74069894d19f9034e23f85670baa175c2ec85f10a360de42a54011840a000400c80c500a20a9c0698cfb048a004410787bf19f9034e00c820500a20314153810901a50a9e063841506ba06ec1c885c9083104260628051003208dc0b4816d09be159c24b857d0a55034e0008019018a01440698a111426137c2b38497044e088c2be857f041e0ffc1fe8c6d0a76146c15383eb0a5614a424481e7078a19ca069c48312ba15f410540c58002133c2b9800118d10146000805118d2000413b8c5e80a3028c02880010ae6127465e4051800215cc67240198002319c322805d0ae63362000c0a101a6000400c805d1a5e067c02889171a010146000801900ba034c697819f033634c425480511a6a34bc0cf862300d206cc2e08d3680a3034c02680010032017435580c70952028c6968d2f033e34cc0cd8d3103a204cc08f85870b561094229882700a211e406240d38002006402e80d3014234bc6998be31a02067c35580c7000e2b9418981911a6206cc2b381670a7605b40ab857b0a55034e0b880010032017425480a101462f8c696800702ba2b9400481b316da1adc6bf40c587ce0fec1a383810a7a14fc292857f02ad000605080070002006455d836d037610541ac8391014618a42d9407183fe01c2056c00715d1000600c80a30002001c2b98ae68093001c54a4001800200641b680a3009222f45f2404980320db4069819f01460d641c881bb09d216941d484350ae202f41a384b3005a069c26484c7071a06ac024810f015a03142fd85670922224a062c0c5021222342bf8896821315f42bd888e818b21dc43a857910e101260cf8023018a05b4344402d8a1a11c419c81ec800300640698019033e00041ec80c7000e066c0518d3b15ce06ec31181b3037a1ef40e8863902d615140164001813e124400c88bd06820da41b68001000e2aaa000c04d0002047c084804907bd146621286a487bf001c0048a7e820f0dac08341358c8e04d4278835c852f0a5c3ce40d38ae6034a023c491092a350200cc019008e0f7c02e8c95000e18bc56244d383b6134a26fc20b046e07ee0b58169036605b428c8de08033189c11481fb0c2600620fdc1fb0c4e17fc114804709be190c652820b090e001c11b8ca9158205ac165836d036620ec2988358808f0f2c0fd401983f6129c00c80468c4f07ec02e85ff079632422ffc2290bfe07ea189c1d303a20224004854283f7189c0b883130a2e07ea313c6270c6d1926159810a8c6f01740fd86318ada31ca313c62709a2001c55c862f86da0d641c881bb082a18a61f388ab06f5189e2b681fa8bfb02f40a2859f871a0d1a25bc41503750c4e02e83131a26028c63d8d1d117a0db40038ae286270c4c2a684f487bf028c64f431386260fcc328431387e6017404f8573189507ee0fd8d250a9a12da0fdc1fb025631da0fdc1a51b0e0abc26f40478c1a137c32184871951006609580a30002081416c80f50452238c0fd835906ba1d0c1a0836d0032167c0e5831302d206341ef8505008e084c437886d06f221ca0fdc12b11c612bc05e839103f60d5413a41fb83760d6c1b580190ab217f42d44019868200040b384d3003207ec0048047000e29ea309c2af04190b6647184af017a028c2df848505da0b5416c82db018a0b3408784b30c7a0d541a345718c9215c41ac460f86421a3a306c2290bff082c11b89010a2d0bde0cf82f68bfb168412b85ba8bd70b6c176453386b20d7423685eb0c1a075c29945eb8a0e14ca2eec5a5076208b22e4c1b31bc117160cf819a892f0f9c20a835b06ba0d7c1c884970549170e0d185268b7f12bc30084d50bed0f1e1e380c28523103c148442b88560872081c36502ea040a289c00101d912ee25d845f0945140e28a8512847f140c11f406784c6019a1dec0c707790f3e00083ce8b730284055430389760c0a129c0a104a516961d8835888ef028423b43f189760fc209dc0a502750f7e0d581fb114d00661ef801901351676052826101d915d60d981e88ad70abc0ca44eb89d213ac2b14097812e007a1eac3d50ac515a61218245186d0d9e2358366886b321c42e8d3a82ff2f2c5ed8ba9119a301204cc4350289025e0a284710132025c0ff817e85fb067c5a942e997e6016c5f7412185d204820eac2fd03aa0af22adc3d700410c2e18582fd0ba1138e25d84e1028912ce25d84e3093d035e25980d68423084416a8db08aaf02a4132813b088602042d444cb8546098c26545558c0202da2a4c4e108aa1434251426984d2095c0a143c7878e0fd22a1cb3f16da2dec2b68b508a730e7c423865a8a4f0e1c467451b8ace14e2044c027011201c2289c3750c2203f404c818100450b9e1a384c7118e0b9c431425d8c26) (ReplayFast.packedGroup 6 0xd3c1e08391073631a45d6869f01a2317a263c39b18d2227c5d644b5981208dc12c826b04ca317c0af80e502da2adc28480f912220f741af83fb096a061c63744bd88421a9225ac3c1069e0e741a88c69072231b420a813489672eb4256cd7516710e9e6338c6b095a00041f28bad07360e9c2558d9d069e0e0420a847f06be0fe41a38c650ed604b42108c6c895b2ce418b838710d631bc1be853f00b611fc2ec82cd18d911d620a842307ea3192163c375058d0a0e1a88353132e0d7c1c88c69068e0664028427184e21054141843100020fdc1a8835f068e138c1c584ba850731bc636841518d61c0c2d585830d4a087c11b824305063182138c41508ea09c46308c6d04861a946354271886200041fb847f02960df41b9827088eb105439f80a908fe319c2558bad1aea039c59c445d82ea110c27d8c08825b180431e847503c5015602a812c807b132401e811a885b0004061434b80122df201fc45d09ae0d2c01f8695085912a6277860881d70e6c5de401b803603aa24bc3910cc9124e10184b883c716840f185a889170f5c05e4457831a0c84470444195ba05c456743d3889603c20a4c3d302910f960008d7486ab103c09f834706da031420780a3087211041a3836906aa115c1f28144885715042154489815201e2239c47308da0412241c0bd068d11e61b5884d068d11be0138da688d711ac15782b51a6d11ae64082b1193110d605180c2885706fc17d43f387e60bf60d182fc87e72e140ce8ce2805b11b4235802c8107028c04143e5897e020a1edc40b0b3d08066f386d70402059a1e8c19f122d07de1b481f7068d0266222809885ab35842b38d66858f0dcc0a242a198762f8c08f8c8083ef0f4415041c98932213a0d6c05b062905f60a2814b087a0fe20b1c2b50926172a041c0c3010602fa0aac21d0432155445085a2824b087416a821881a30cbc33181750a59020e149812480d7252c0be86a480430554106400f801e00ec12d81a904660082030c19f02ad008601d826302ce05b411b8001043623fc14e802116b62d745ac810100d617cc5ab40218ffa0c52007c03b049e0004007821b01a2020c28f81630002000c030802081a3000405cc0290005008606183430041003e00080030076058c0d98263049e096c13f800103ee02e407e8233001e050c0e581c901b206b401d8263046e09fc18a83e5058e2cd45c48b9516422dfc21280d0858f0c541f283db165a2ccc1638b1287cb2e045cb82c716450f6e352842508522de2020c001043a08642e68040862b0c4c5aa4023862a008a1b7c36f0ab60d621e2c00100f10c8e132831e86270ea45a183130ae62e12189c3a9069200041898079056e10545c988cd06462d92079c17101e50cfe2a8833e875300741d4806d078a098c5c943c5807601b21d4cb7b064e00745c88b8500da10841bc4327864e00745c8806d04fe2cc45bd8b9308520de633c803a864f0074265806d864e2dc200ec01d16c901ae08085f11046221a00ec01d1b15017e0058934803b2d9411b801d04922e4c000832716e2086410e82d5053a08c434785551ae62e3a00ec289064e00045b88b7b1662087410c82d5000e2a1407c87950822036c11885e909da01ac036805f02860e5400e820106be0f042af8b8e864f0c9c1bc439581f2116401181ff00be0614190813886f32e446c38b54864f0abc5a1432397221a94187823700762dc215bc001056d0c7e0008693021e15da18ac0fd01650c4e59884f716f507de011801d00c207dc2d340958bee0b3415c809485c310840d742d983020c7a15ec39b1af10a9e1588d9e851f108c06a42898002000a13fc26100750326064826500b909b61c5834684af087c25a83e483ab10ac10c41d188e2138a038c32300e106a60c18166826b121428a86cc820316ac2c9403b8126000401d8505043101763008da9008301042d1401987321ed2008c21d0baa086c17082890285000600880010c82017435485730a11004600880010c2a006405080a30ae6332a069c2b50cfd03161b5827e805f05d435840198022000402e84ac8023000402e801118c60174000801100320fcc65d401980ba004400083cb18c5004605180c50022238c01783b10e8617c42d2836d094e031c00c80010a66034c2ed82b10b8d034e6638ad704820392062c011005e0ec425380c70002330c120894d19fa028c299402f8146004410280c7000200bc38380c50202319424380d305b21dac19340c5805e000406281010002317c637810984822532062c02f018e00444718019000214cc1d680bd018a0144080c11f0ae62f1a028c05b18d900be063813500220814000810100a20e54191832b057a00bc29983ad0aa613542eb4101840a004400c8001005e0b6402d80d2805f081407a876b05862044157802e81a733a42b98c6c80a30144063813500220004080855d02120cdc0698205018e022c0d4835b01661ffc2378521100d06a61b684790226201c29187e68213081406380f50ed607440d482410c0e200c136828f051620ac29187ea8203031c10281350002042407a876b03a209044018101091507463b58c5f0c92331a0d4c205018e022c0698802821306cc0638205026a004447180010a661b642ac80bd018a042424f84bd03aa1742084c205018e022c2e785d705b6218c1a3847906aa))) (q (ReplayFast.packedGroup 6 0x16f40b8815d02421a040b882850a2e32b203fc0870b7a0114040812900fe09640008171067213c428b812080ff021c0228081025201fc0dd800108960ce414284ac80ff05c405b807f000e0d7c56082a5158504a66308c6718d604a463482590496000460486b904822ce449784fa8253319c0df8d930d360cbc20f8197062e2eb40948ab6824326fc4de8121190904961588842816f133c2a68aa5005e3052040c045010e02040d280cf02e202840af8237043a049412980b70d1d069600081a504e205c40af823700ba0862138c3a718c506d61168346834b06940b8815d001206fc29081b4834b318c6338c69037e06261cc8de081030204317804482470004001844506e20db406c836f00c602641dd8413068e0b9c1f882cc8103021c02281130102033c09180071592362c247823704a6010c0c4868e819f0a0c631408187c6020409180f5064605c4129800715922a946c5848f046e0fac41d80cf061a1faa091c5bd000e250449f8121158102061f18ab702ea02043b58c6f02be08dc1298043031220ea040c15d037a06fc5d685dd18d101160408045024631946478c8302e2057c11b82411822186c0038abf0f2a364420a88f30aa1048e0228081010e048c1d782710816069405184c0881718d422180a7081509c663180a3081e09c41fa43af81460eba205c40b080e0fe429184a2875f103c337863507ea0f1c21d83ae83430684485412382460aae207866f08fe126c24c82c7068e0e041be4123810e011404080a30556048c0d2840f07ea10544858570834b320464a81a5181d0aae6308c6318ce2adc22e84b307ea04b463440458102021c15580451906327c0d28c11089606ec2ac4045810e1494000843f008a0fd42038523097114960438475887e03141ad889d06ba078c0a5884f02910aae15b8c648103021c23a8081193e05c42928ca302be326c11b85db04a6010c347829d055514964e289c30b7a048464d4081810e05c405482850a4a124c0548081024a10c40aa4525801203cc5a28d751771148e27281e28983103c3378841082a10ec1a884a306be13041a345218b7a273c4e9812089f30eac0cc447598ca02a40778c09056e318c207884108ea09c44858ab689670e6427c81e1096513be1688ca6899f001c55d415b9956323465a85170c46056c4ab44c580120c7e18f8bbe83130a740c444ad990e069460a431f9aea2d2a0dacb4312561422090c171033e05740af81b5027a04840c94259889601fc18f863d04b21af219cc00901e62d1c6ba8bba860311fc16640ef888603ba043c08718fa0ce463a830118fe13142bb84ac898b263c62f44ad8a5231ca180c08706010ce60438c7d18be0c0463f8c7b0b561554638841b0bb631da180cc7700b631f2043c339010e0c041f0cc6d191632dc0978cb286030ce40438cb718da15546508007158e15dc64b8d8b046e157460c810388462592043c339095a13bc1f180f50602149408181710c0a123c1f08523010e07bc2628c94810f32240438c0d129612de6c8835f0aa10f861f081ef12ca12dc56243e19576021c2678c0c820705c4292810307c232244a5835f0a41149664681ef19690c0619c84ef07c603d42568525000e156c247852302e218141f1815f02ba08dc0d9855d182e303c44385ab1af2108435085650b220e4418085f10ac115760508d7b08221e542a8846d0519148e0898abd158a362c21081710a4625e22adc205159232641ce88cd06be185c60d8d7b0aa306142ae4525895a0ce427785510142156c292857786da1482292c0090a49156e564836d0516233460d4551800e12b2277c4ad0ab615442bb81031b16090c27782351575040e33d8243020632022bbc4f709de19ec35a857195762b140d28aa48ab712b419c82050aaa327c0b8894b0c0a0d7c60884670ab6323c0af8365046e2afc6bd855d88221e5427683948ab70a2c2acc007157d15562a980a9081e19bc0828549086610f4251850f098212fc1a3887906ed154e0548355081e19bc26081050872128a2a8cc9f03de320a256c33918de12b4335854b98c61a841d38c68895b0ce463284ad18c2090c635853783421a92256cc6f015224ac5d68c670e061ae4256433980a20ce40b88cb3195200245a485370a2e322a29bc0a11aea03cc5de433980a214c40b8894b0c0a0d7c29b805b182603cc00480f9176e0ce45a1453d800e2b1229bc00700b62b02298c05b194d01460288c668a5310844b245218a420d6a292ca7b1aea03cc54745238b16163c42c87ed10ad148620a89648a3f1cfc2a481048a3732046068019190d14266ba8bb689f735d45d644f1994e304c0d28c8489df090c1248c0c89cf2ecc6ba8b3e89af016c64244d580b63242224c39b17610f4e02d8c9a866b2ec46ba8b3c85bf016c633426782d6027c30f844b07a6000c03784f105bd03a66c880f90f2a027c013826701d2112409c426984d2050c19a816a899f0db414544c98842242a249c23702bd061622c818512210a2e22c8911092606160ff828b0309124e00187950822111c1ca408189b604146be85a909ca020430084b881df136c082855704ca03bc6d48492896b139c0fe4235814e103c11a43af897e128a1a7c0a9075d0a0e1a7896507ce31bc1fd828318cd0d3e20a8423181212d41a78795156d0d3e21184b506ca) (q (ReplayFast.packedGroup 6 0x6cc125802300a203ac04180f101f6001c090864f04d600240748b4a82432b24332839907362b0c44f8a8e81f7193c64c40f183d60652041c0eb0046092c0638083191a320433280870736321c44f8bb081d7029405540839906119c0554051849631bc6328c630cca0e6426340238496032c0d982990046014400380830c4609ac00480e91685020e5608189158501463118c908047318c633818918d10036011800d00a20f8203fc2b1004101460288023001a0b0c022807f07c603d404180eb08a603ec0978421057a03c400084c481e30ac424788ca81d7008c006805100fe011404183e301d603c41b6829f037503c620c81b302420652075cc8d049a3032041c3e30ed61e24604407f80460034028804501e2020c07d807f056217d40758c1681f73204606842906a20d9428d835309562aec1c88bb103a635fc0048b3c8107008c006805101e2020c07d8c9f03d6361a07dc03d0089020e0228c83007b028c1aa86b5081e000c1c0826f007a0dec1c8808281e331846378c0901cb09144a64051801a008c0288c8b196e0ac4072848f05ca0b4465440e5801a01440228291194101460288045001a008c07280f101f604a424782b105ca03ac2774129813e3264109812881f732346448c81010e12f415e8c87046e1a7c5d840f187c631846378c6b00721dac17140e58046003402280e501e20a4465180eb193d03c61488c8281d708a4158864f105e0822072cc6f18d6319401c8195036605ac11b853680a3003401183e1008a0034011805101d6007c0948665115e0392075c3e300460034637876b18d600e43628c6680a3008c006805109ee07ac6418d87193d014627b8c64801b008c102805101e200346368c97196e199400480eb169218b46ba400d808a152c13f80a1001a108415e8965098900360068789181d03c60288023008a03ec0788ca081f70144011804501f603c464780a104fe304421484ab176a35d40048b4081f70144011804518ca03c6207815a80a3008c0288cb70aa632842bb8c6d000e2b1a028c04500a20f8c07880a1000600ec13f8237047a0db40dd80fb016508f60038ac50a322a92078c04518d600ec13f82370a323022028c02300a2154c6518c9b193e067c2ed85ab0a7e0e042c0800707f622ec55f40518aa63192011c04500a2008c078823d18da322c654860d19650a0e4588622847b0a0c16f805b192208f404f8009057a14241d4421384aa03e413c83fb07b903c6028802307c603c40228213158e0db40dd801f053f0004059800301f7143428a8479079e0e3a00fc36d06b206ec04f80f9003e03ec223848a8427001c63640f180a2008c14180f10426109412282ea81e3008c14182df0a6208a4022809f000616ac2c28d870416106c1fd829d046e176407d816b0baa0c2c1ae80f100de0c62072c53d01ca255c11b816902da252a072cabb00f316ac0bd852e80470144022820504fe008c03c8c6d192e30643168009169235d4075846880f30144022827f004616f41098531084a016c64889c908d209e41cc8393072e0ffc1fe85ab1229008e022805107c601e4636827f014211dc6e08007158e0db40c1802280f309fc109842501420bac11b81d480a301140288079053e03941488283047a31b40048b490c76001c207866f158e16bc1fa8003079e0e2c271423d85be084c11e85308523029c14840e5853e02a46e080e518da32a4311800708ee06cc0d48ac681cb02a413f821308520394175421380b6304a03cc05109aa325a028c29f00a20a941098283065e14c41868229082a082c03c81bb000e091430c432f800e1ad4563430d8a62016c1878c1284270114028829f018a02a424484ff082a08dc109830d05d632bc18bc8e3089a0532186c2eb19521a6c5de4213894e35d4109830d195e016c652430d85d632a42938b4885d71a9429842e798321a9460b42a589ee0a7e1e98ca08507135c645426784d603a2126c48f0f11092e1358266804300840c941a5905e06520cbc3e5167105e63278177905e25320adc50b0a3d04be607846b0be904962d58cb481cb08dc27f40b78366065203fc07f1919020665282f7196101fe65a823d18350116022808118fe01fc62f866b18e60b94332839107362ebc63b8387000e188c59d848d1571021e1cc8664810301140438c7700fe317c4dc89b70b0e067c63d808118e6001c3118193157206cc175829d016e31c44ab8517053e05e40bb83cd0c5619b432e824d0846265c25581c6816f04ec605842308d200242558391167635fc5d74081808a021c62f8c770012001c55c81bb06da0004001844506b21b241c8869b06fe31e423f88e3059a02f4173407f808a317c0438c7500fe31cc0048b3b09a2103c6ba8841080a2eba03fc43f0376263a022c04507c6021c040807f01ea02dc067817101ca04942a6815b12ca10540978c170d96057a0adccb502ba361c0c787b8824b05c4646848f02ba06cc079800906fe2ec42408b3c81cb05c408984cf0252123c1618124816f011403f808101ca02da094c00715910396072857702b50396267854d01ca361c090c0070d85039627a8338816f021c022808100fe31846378577156e03941208c09092e187a03fc0450102021c03f80cf02e202dc0468c81192a145c648408d8c02057c0ae8237036636a40468562816f) (ReplayFast.packedGroup 6 0xfc19180091aea2e2c02d8312845735d45c34229803a311400e803f00120f245bc42199aea2db2093cd75165503a6157800c803b0004104801c804305c4010401d803a00fc004812701d205c435886051aea2dd40468b7281d335d40048b6d07be0db42d280e8824f0074093803f1aea05c41098009050a057c5be82370492086402e8b80824f10dc006411d8476003200ec00902e208a408e8285007e05646ba8b73003a02345ba411d82e200fc0068491050a04746ba800902b200745998127166d047600682850922001c004803f02b235d400e811d15120324543411d801a05c4115813b04ca0a74208811d021508ae1a483e302b2124c2ae401d8692016c00e4229842606e60038009007e08946ba81710d622df45b680c9037108966ba8b2c837305646ba8d9117022a045bf855102e206e2110c4910019084e2b9800c8413036c00641fd9aea2dba0fdcc3f07922dc20c7c05b160500d6013803482bb35d45404021804205740af8207031e04f20fbc00914f100fe01f800c83df180435f85f6839f300402d8c0482ff0e641bf417d81422f8a091c421047500fe000800702fa0d24079803f02b2048c004840f0cde033c1fa817f039e10c40a581eb83ae0d1c2f18198839f19bc24d840f07ea07242d78455068214541b3869103d905fe54e8b1f032e05fa09cc199068d048e079803f024604e454a840f0c6a2a7c0f78aa0824700fc0e481b100ce03cc17f80ef0012048c5508a9f02e229e4207826d03730d7c4a5417d800e03cc01f800902fa2a5c0a78a7882fb03cc01f80510012056458c81c90cde065c24d8bf3058e05bc4668ba2829f103c0a7838b0299058630083d5066d04e60e481590362019c1b9816e824705640fe816f087a0b1a028c40f00a103ee2d686da807f03cc01f8161000e03cc01f8a9900122c6c091817101f6057c5fc8237043204e402e8ba504922ff2091c15906da000c145828517f2048c0be403f81e6001c01f8491153e05c41be837f07d21ac41c0839107f62a741a3835f045a252c550403f81e606e4248837f07220e6421b823b082a108401f8171108a362c29681b3046e15943ca855f175107061be837f07d20efc1cb84b106360d4420b8dd4837303cc24888eb02e22fbc02d828517e62fc4093c601024d06860dd83ad079e17f209cc0030f2a104401483cf0e8a13b409c860f0519062611b892e82ab1b341548134819704ec0658002824f0dfc093815c82470dc41b681bb0b7e0d6415d82b9024605546f7833d066d05f60dd8177879e02ca0b7c5511b2105865f2812b17f5056e0ac816f088104be3438ce881fb1b34096850d01fa0e9207dc1bf01f50486000892a81f70584494819481e3097c15d804281d30a145b940db855e0082065c26501b5020e0048b1a804b217c012408186ca0f02033c0a702f901460fb814c808b0d6405984e90a2a0eea011c39b01950036022800d0046020c033808101d204bc07880510242040c078812102ee03ea090cc990242073c0e98007159200240448b4a825f01fc6518c9900121934337831f08fe3672078c07f183503a604080670106008c006804501d203c42dc8c8d19021a9c64386650012001c1c8839b167a2aec2308bb082431acc5df4051800e0142078cc0d1836303c1318665010e0e6c60a869f173503a6040800d008a03a46408c830146103c33780cf07ea11fc64383251b3a2ec2074c083001a011426582630506326a040c06701060034022810701d203c41f180f5000e020425784a711c60514090836d0002000c0148129871a120a090c00914f6045c1c680bd099a11f4216408187c604a41b68359024202041c8837f045608a426f412982f22b22078c2b719460bdc64d40e98b72323407480070aee2aea074c2b71905019e0418023001a011403380f101d2001c02886010bce04bc6488c130d662eda028c129033e188c0d9815b00a2324c561846907220e6c1648009044901460d9869b13220e1c3538abd1766014459f415b982a2a9434d85271736014459241299922304c3538ca481d30f8c10285bd020e03a4003812102520db40dd800106b2000c1c8837f08fe0d5c0b4816b01260b2c319806f03b609a2094c19f128224fc561856703f6233c11b83850a76188c4ab820b059e17940e081b904421ab2090c62f158103c6033800d010601140788c9b0c1a327a078c0f1000e0484094815b0311065e20788410cde10ec218849902960b1c1364189800e0aac0678ac282530484094815b8c0204be31c81b30c4504a60cf8c930336149c05184e68243324456080cf194a18046538229041608dc165868e81e3081423a8c9b033e03a464e819b176a00046ba85271681033e1cc80cb8cee0dfa033c00d0106008c02280670b7230340658c810846033c30085e7089211a2067c997190d032e642819f07c603a4643819b0002149c19a4067801a011403385b91905019e0068083008a019c00382ab1575019e13182a31afa019c2e6866e8107003402285b918c2020c0bc8c6e8107008c022800d010631940678045001a008c2dc808318ca319c0748c69019618bc55b40e98c0216fc471874305da0b6c1c8830106fd032e34d8bad000a065a041cc6708ea318c0d08ab704e231a41cc869b031207845d681b3167201460e780888047003402280cb010a)))) (q (q (ReplayFast.packedGroup 6 0x14615786c7032900f627b82b7007a02a40288d750d6a0d5433780d70975023e0d1834481170ad431f407b833e01a2036c69d09520d7201ec03d00da01ec0458c2f0212310c02883b1011e3032084c01d183d022e03d806d00a20ec4093808b1916023c6a6408b807a01b402883b100f6049c0458c711a16023e15a84950559022e1d88249067d01ee036808f029e04240288819082a0ec40458c5d18320acc24a864f00f6172a084c125029e09040478108824b01b40a7808f00a2206420a82411b1225342ca82af02490426107894d055e32da047c12700d9022e1218d89055e0b9a036c03d00da022c04782c3021206e46208d49190e352c6a382490b560ad40af88b502da05d414d818b15d506e60dc8287181a0a0462141b999160a046a641099a0e342463880c91a15023e036803d011e341c00e8cce811f01b401e808f003a307c01e806d011e00741438cd2811f342402d8d0480db053c01e808f00da06e462d81091add06e62b481c480db053c047801d19ee16f46ca89cf00da32b2047c14f037e023c13b856b1831053e01e814f181630e41578d871839053e01e814f037231f469482af1b0e33120a7c6b501af053c06b41c5929a36241578cb083730914301894d18fd06960d2820e829b0a5c6d640b7816e053205cc19d00d1024e049845702d1014602880a9017201440a7855280d7047c06a405180a201aa06bc0a30392103c337884101ae0e942178867065236b20a7c0a3029d03962f785d2818b0f2c006406b856e13dc35a806b01ca03141aa85f90716212c0a284390d190396072810d800e07da072ca91000a2c52035c06b01ca307c00386b51555039608680e5054e30b2072c00710a20392086c209183a05e461640e58d6a2ad2035c06b01ca04340798ccf19a607144c0410d8a9a042420e8cf881cb01ac072810d1972333c66a8cd3073e192c66881b302990436072806b000e1ad40868aea81cb01ac072410d873e17841aa40e58412039467c810d00190396006811f05663742035c06b0b3203946698cd104921a940af841502ea06ec56540e5800e03940fa88cd15d901ae03581b9197233546698cd1029a06cc01c81948373001c07281f506aa0e04006809d15dd039635a83de80d715040dc80e5198e285c67f8cfd048a01ac0a6830f0202083c10581b3084e09f40f3819081cb039466281cd03ea10642ba800c839b00a46d341b9800e002403f81b903ea2c4412281cc83eb0db4062835907b609ca0e6c957161d06e635a8a8a83630acc10741a98656134a0ccc143039606a20b9c21b04ae08720a6c16b02ce08dc0b6806a82832f3c02d8bc8824f238c00083c5024e0532096c12d108104be1c880ba81970294065401186660042038c1f500e101460518050824f101c226402d8a2a00b202ac4dd00a903f604f841081e30c8418340d781460f1a064c495056a1f8a02ec2af1b3d008600e805d19ca00845e381c5001a14e46b94021803a01746728021000235d45a981bf000a2b3c1b68ce306b2159c2a740c1959e00145a9406d8486082c10786a50202057c113822305de13640b9825c80bb008400e805d199601b45e3812f003a09642cc8c2280db007401088190762169420a806d045a33a2036c01d00ba332c12186a519cd01760108001003a338c02d8ce90c0217740a08bc70802084402e4021803a0084665806d19ca1274006406d803a0084665806d19d2023e121808d9b020032036c01d0042332c0008ce300da335c5e3840502a901b66ba82fd00af14440064021803a335c0108ce5073200740df8de119c5008600e8021007f33a401ac05b19c5008600e80010c0203240a0829d05760ae46cf8bc704a6050c34781cd0422158c1d983ab017a030408780570c7900760108001007e035c00e80350392103c33780cf093635d400483df00da2dcc163834700b60c0c0cc8b74806b08ac00ec0d70692023401f801d001205c46ba840f039211dc08d8327086a087c030401d807e00d401f801d0012001c23b8349018e2a0c4668b8b01e2094c0a1808f0c220a145c381cd01fa13ac22740d7807e035c093800900a20862093c22b01af023406380d700a200fc004800708ee35d40e4811b1502103c33780bf07ea126c0398285058e11540a28b7d09f20d1a06bc01d007e002400386851aea2a0c1b685a5050a2e1a046c01d07b2023406b803f0012049a06bc225011a002401f83c9081e01b431a805b16e9023611281b9007e035c0b88009050a0724207866f0936001c0d88ab31562016c0468ab4836335d4163825f166207b41a3805b0756066459b40d7844a00fc0dc8349003a16f40ac80ef02e200246ba8477039206c4207811b0b6a0c9c2f78879033e06ac089883d107e1edc41c84650af20b4c06b4225844a08ae00e803f045300240fe4225803a00fc11280091aea2cba112c01d007e05641428171001208ac0038d75150605bc064835f1712252c5c541b9803a0f6401f8285045208940dc84f71882169440c846d062d089601f8225047a0024125825f9aea2cca125c5a5103211cc18b423d869e089601f823d0012089211ec03f02b203bc0b8800907922dfc5c08007129612dc5404229850a007401f82291a5a30f469d81710bbe169469f835f129634f2114c03f050a08a400e823d18a60ec4299423d803a) (q (ReplayFast.packedGroup 6 0x1c0c740ed811a009c01281e719c616e40b7408d84260092026c0bd080602fc2828118807f00240038a82804b03b40268025004e00040468295007d03b602680a1004a01340f2808d9aea04740048b84804b03b401240578202312a012c08d009a02ac02b8027001a00240128131034608ea012cdc1113603dc15c8007004a0572098cc4d00b6311a097c05b1aad023604680ed81420132032c4770331009613080ab05b2060c0a1816505261cec076813100ca0092046c04d0156015c04c8009011a04760cf87fd053a064410d81b3043e22e4030409988420472046cd751725015e026802700ae02840558cdf010f016c66c4057804e013400c869f04b609fc14a88b703a6049c00c8477067a14742af404d80020132028c89503210136043804d0452332a026c04d0d3e08dc046404d810e013469d8d2d1a720e64028404d810e0794026809900ad021e0628027010e074c09781631aea00245b8416380b6074c6ba85c100122dd2097c5c10113333402d8cd2810f0314043800d011204560048218811335d424886a31a86039c5b9408780323322037c00715f101b62b98c6e804f000404380271aea129c044800d00de02ac03680f5034e00245c381b9171501be00680e3056a035c0378b6e81c7035c6a04089810e003407a8027094e33ac0f38ce5015601b40dc8ce8804f021c006808901c604540e9869f04c222dc206825b004e04bc0048b78825f021c006808901c602ac08a81d30d3e098445b840d04b6009c0d382b508a603d4026849500122e2c597842911960b0416b8099112104560978d75022904be6ba81a681c7038c6ba869f034e08dc15a8009041e2dba071cd7501c6045615a811516f218fc6a74115817204445c340e3971a038c6a04089810e003467581e503a61a7c45b8545046e0ad4044826104b6009c5a9863f19c5022667582b5041e332a038c12f0559009e013808900e2050c1198114810f084c0c58175001a021c0558d750302074c0b141a3884a068a0b1c1630cc906060c080091705060609180091731021e0558d75030202ac15a8087036201bc5c041b1801203245be4087815600241708087172d06060c084911aba1e2413f8c4e83031244091818082eb062c055876b036205d40fa416392e6058a0bac00d015635d415a81fd0d3e0984081817483eb0034055801919b6032466f41b199fe19c4670418b842607d40c58d7503ee003434f82370362082c108c00916d9082e004820b113e040c595420b85c22dd20fbc18b1aea07d400682b501b607dc5b6863f1a5d07de004811116e507d60c58d75001a036c0d7c00916ed062e1098d75031607d4105869f113e08dc00681f7035e108c0bc8c1e8417006423581fd96a218fc66c41f5831600e43b581f50d3e003411b81f705c2083c66941f7929a33220fac01919b61f8c66f418b99c231bc00c869f0476062c210826b19fd079e06b8cca83cb006466b41c58032336a0dcc495056a17cc05d81950722151c0d98359123e0c740b341a780122e320d1cd751701062e21b8c2c830305fc6b74175985a0b84615416f80b633a2093cc2b00b63092053c2610126228a017c0a7005d03ee2348c2a81df1cfc36884da803305d4051817500320d240c5818101de309c0068127198203ec6ba81dd17960bfc0ec839b023e06f43fb40fb99ea2d5c207884119da0e1c0d1863f10d60a7467c8d7d0fe603ea093ccf50692132c67b873506f103be0ba80190316060413f8181198203bc6ba812681df03bc20780f9108205bc2aa823f074906066678235184e003415781a50301062e0ba801915a200145ab840f108235d420a84ab179506063298cc082eb000400c8ce518d212440c08ce518d212446ba8b5702ea0df20c0cd9d179505d61c38cec8033033c00c402f88860fe200cc18100320034351834c80330e640c0802f02ea332c0068019197a02ec0c54019815633a416280191845067607e828d0f2900be0c0817519962b3c0ce802f1979067613f8c23003202ac6744181819e06020c5c02119d506060ba8399018a32f4010814e82eb0e640afc22106fd053e3b5837e829b176c29d412999fe0ad4636412792562f2a092c0a90886155c1fc4113838625c2087c14d052e09ac17c84a4821319ac2b98ac881c3084c06b40d98d82042a06bc205003e00f400680c501ae0abc65e8acf022600840ba874701ea0b0c42140d7807a081400f800d000e15b457e4099833e0fcc6ba8bf680c70db401e81bb00c60d6200fc01f0019025e2f8874280c713a4059851500c501f60ce819a80df06740c9406388e2143404b402986da00f41ad8359000213a4016800308a201bc031816b01c201f200fc8eb007a007c06b8d3906da332c2d28be500520f446814029807a0db400f835911c60d6c06b8d390002000c2d2802909d20e4404c803d1a7a34fc05b805b03c9035e1b6801f06b2238c000800306b613a42d2803d0052035c1578d89013233a46c38d6881af00f41e580d7197902660948098803f00f400f8d3b007a332c01e836d00020d6469c83910b8a2f94028c1e103f9007e028801e81af04ac68e405186da0d6c1ac802d0722069c2098274803f00f400f82af00a206542158bf8803f00f41b6835b06b213a41dd851507ae0c4400f80d910c2043c059818104d2076c0b582371b01) (ReplayFast.packedGroup 6 0x11c00680a9007a004c0558d5a8027004c24a865a802702a401e8012808f004400a801f0b0e155200ac01f002202a46e08047015600f46ad80750029011e0548dc10b0e01d400a803d025d00560e1865b07720652009c0ab1ab90046008801f00a6015c00985b9058a00345fe8ba517f610a44cb86a517f208dc032816b0aea2ffa009c01f0b72004402b8053003e005403282c5001a004c0148c56802b015c029801f008e0b1400680130029011e0298057003e02846e08349058a077400681330706013c08f804707360b54410405780a6007c03685b9003e015c032801f058a026460381031755015e00681230d463012029c007003e014c54c8afd00fa2c0c131805680fb12ac13f8429155d014e003801f00a601f454e808d154203ac14a8a8d02062a8a046c93b08420e7413c8463153e0ffc1a9896512f21a941b0839705e901f63508aa101d61a9c5464057914a010a029c0a7003e001c13f82bd0d662ad2027cc510b8a314a023c4290955005662b811118a5004e1cd80290f6a35aa008c011003e16e4003801f040a004c5f6845b15e20b146478c45008e01146aa801501a5011e5f68d510122044a009c007003e004c023804f00a62fcc6ae848f058a00340698c4c80a7007c0098007008e013c162801507d20dfc1be83fb00760e441c083eb046e0d1c2128373012e015a027caf915f609fc1268aac808f0004022803781e22be2009c01f001208140568013006e05f45f98bf117ea03242734037858a0034027808c8027007c0568009040a004c0be8bf3058a139c24887891745004e00f807d015a077405082c5000611dc6e08453001a04cc0c1808d023e011c3f4881f02a2054c3f887fb006e08c400980530ff101f605681dd00122c645be8b810a060b1403e839f0b6a114c59685ab084a241a056c00715f22a5c57a80ed014202b414e817315ed019600080459b82075412780648023001c00f85b900c600441098a988023007c2dc8063000e011400880bb16062c1455f82b5016e2c02008c01f0b72018c0038011031e2bf2031c27f00c5029645180a504c2072c0b4818d052e1414179859d0c3a085205dc0070211004600f88e30b72001c000801104fe00ec1008237049e1b643cb80bb0166016c55840bb91c6001c0048a89017a003445e80ff0786051a022c01f0b72001c05d8079008a024c5578aff046e070c0f9800c8177007c2dc8079008a024c11b8007017602cc559869b156102ee58685c5160d02ce21280d5023e0032031c06306da06ec0bb82888023238c10086d9000207541278dc104fe0db40cc80b306560ae4286849f002101161b68045037502c60038aa0814f16e400f4079803e029c45182610596076c05880fc809f08ec023c0dd084a356a00fc047018a007c5e18023008e03145e18ccb003e0e6c027866519a9013e00f8047018a2f0c665801906920af40808cd28093180402783f6808f007c06280470092002458b8bb1069202ec5f2807917d60ad43fe8be681772ec424883eb17ce10dc21086231742165c5f44047808e008c00f4047803e0e6c104800d017616c41bd837f06be0e0423f83471a72104c1d18d3b008e34e402d88d70c0234fa05dc06d003d026e210839d04f212f46bc897906c60d841ff83a105e901e66d3840f0cde065c11a884109360f3c22a406d8736057a027c2cd0986235a024c209000e2aec54a801f0092008c57340498736124435982bd02fe2aac5768aeb053202ec577403986ca01e2014c39b0175007e0248029003e33240bc8ce0803f01b4014803d1996012466a848f1786007c00680f5058600e445e810b03d20da402781b30e7a026c0b3406d82f200f4014804900da33aa014c029018a041c0038ae4820f00a4062804908d634dc6408495021e08d4083410f809200a40628d371a5a001c572848f01ea11ac161800916da043c12a82671a6616dc69a85ab11a5043e2478c81020f0a8408540ad802a196a026c47b06ed00a6070804d003e00f4014404d8cd60384024801f000e2bba024c049018a332401e82131995012602480c51a5e0124062804d1a5a2f8c0cf819b1a62016c69a8155087610c40e4840f0cde07ac0a2404d8092031469783e3009203145f1819f0336016c69881011a690126062804d003e0122026c0ad018a001c00f8ae90d362bac000804c815b031400f80ad00b6001c57641018c020a640aa840909fa235c24282a9117d03c602d8af281db15bc57a407d80fa2dfa049c09302d501364718107095e170424280f104e6043c0e5804c812314045f6408d81ba3122044c025014600940388089010203140468d75019e2dca046c07101120204004801881130094051802500e20224207832507e902266ba8025018a00640678101190d02060e985c080e300940518d75018a01c40448009035a2dd2033c1c900ce024422c4071804a028c0628025007a01c408a8cc880e303140768081001a35d40d782b500e1020607680c5004a00340408d75001a0234080cd4b01722dca046c00d007a0e640888d4d046a0232040c0810222001c57540819a96020457740ed818a335401c8d75169e18fc6664071892a01c2046cd370f6a310a013cd7506290096012808d01da035c01385b9003e00a60038ae6804f0094046802901da009c07bc00715f9009e01380250052))) (q (ReplayFast.packedGroup 6 0x5e00e8012802b005405180271aea005c00a840f0e7e041425d834706be003420a847f007a00cc1a88ce100ba3362019c015081e005c39f84bb068e028c08284e1094612fc061821f06be105423f803d0065009e00a840f002e1cfc082804b004e13841ed84a2804f004c00a8017081e041420a803d06be0d4449380268097073400a4017802a028c0258d75002a005c09f840f007a0ebc02b843d086619bc25d84a3016a0d1a026c34703da117c1da4017802a018c00a840f0096028c6ba803d07ea19bc20a843b0976128c1a384bf06be02fc00b835103560b0c23583050676150a019c3510065012e00a804b0a1e141c251866e8097012c00a8013081e028c02680bf00ea045c03583f50cde10f4251406b875e015e01e866f0a9204fa025c015081e012c1b983470702246c337404b802a04fc01e81cd00ae103c0518431087619bc2718145068e12fc15f80bf06620b7400b804a80c704fc01e8057846a1524337404d881e00f4026813f068e0744337403386fa05c409e852d006614d45bd403f872a061407e402781e62fba00ac063002a009c01f80571a7201fc6b14057801203cc02b807f17ce07ec0818d2e80af35146b6812b195500fe0cf83d11b1604f400487fd040e00fc0358bea807f0f94117402780c6005401f89270142056400480f31b1608dc0138c0300da032c2ae403f80ae018c01f800715ce01fc582403f80ae0054031803f033e001c03880690ffa0ac455d407195de1f645874057802a018c02b80f702b6085a02bc927007f00fc02b81030cca0e6c0038a9b156200241e48a8480af001c584403f800e2bca00ac03f00c6084c038801500ad01c606b8d38802b067c00a403f80e2018c10983f3007e0db403c85a51b2600245c34079922e020a03ac07501e6002458e407587a20432038c0a11aea018c109807101e62fda038c213014235d40318071000601bc0cf83d11b262fe2038c3d1000e2a62037c36d11c606841ac406d97ee2fbc0818ba680c7018c036806f19c63094081866b19b101be03680630ed6003406389fd19c633bc15a8187013a19940ca83ff07fa0362036c06319e501ae0348bb080c701ac009800100c6339c2ed86b90da5018e247806280d7004c0008d7516ba1dac0734063801a01762cd837c80af00f4071403f807e0302029c03d01dd013e01e80ae808f007c65e403781120012012c0710009007e01280048027004c00f8bc7007a2f1420788410cde105423f835109420df200fc013003e00dc5e280190282055420a823b175900de009804e803f004c5e68bd11792004c24786c5056a2eb2009c01f006e001465e8021003e00dc6758037003e00140098cbc806f011c0028037042632ea023c03704260484664805d18c501161bf837d07d20e441c083fb036901061828d92806f00dc00f800500da008465e4037803e0e6c0a74013837a004a00fc03d000a008c65d83e3003e011466f80371992103c31a8599006900de01e8023000a32ec00f804519be06f402081d9006d010601e8023003e001465d804519be055404a81890081011601e8086803f008c01e8ce1000a32ec0de801f0c9e332200fc03d0046001400f8cba807723cc1a34037803200f466d839f03ba0f8c0928889006a04cc3f28c62803f02a40de864f12563322002c01f006e16e40024037803e132c01b801117922f3c02d803700222eb45e882b5006e00445e88bad179212543628bcc806f00dc0538004806f007c28580a9002200dc1f18247006900de00f84cb007a004401b8cd9007a337c02d803d18c6047c67082b51ba100d6611803d18410016008801f000a2f1c01a8bd100762f14081827f173900ee008800500a62f1a01ac0110281001600880050069004e0ca82b518c9001600880050026337c00f839b04fe03ea009c0050026004400f803b008a015c00f8011058a011a02bc01f0022004c002803b014a0af46104047984230241708c2c808b15042de827f185230844c5809a8077001400883bd018e004400f803b046e03542ca85ab0e0d00160088005006b33a401a801119d6007c00680470089001602b801f0022001413f8c2a800b004402b800d09220014094867e800b031c008801300ae007c0318ad511c600040ea8201049e001436c88bd01fe2d6c3cb814706860f0a02bc01f0022028402b806b04fe19ac616406b84fe049a02bc1d5046e02ca009c01100262f1c00c8bc500a70044027c5731759011613f8c228027004400f804500c6004a022c01918c6336c0e18cdd0032028466f8195053a0ad40b98ce0802700440068079012606a411b804f06ba0d6c44e881b065a0dac0a480450026014c3738cf680a715bc14e80e50ed6196a027c415008b01ac009cc2701ba308a008c01f0022132c009801f0aaa0042009c01f0022013c00980450162016c0038a9a809f007c0088555003e0044009804f01520fbc0e7404f807a0ba2022c0a90089004e0098011006f007c0548246801f003c5434013803e0044265801f0022142c01e8013189a311c0cf805b189e0056034800c8027007c00880a90156007c0088013002a155401e80a9008a01ba00ac01f0022004c00a803d006e35640068047892a034a01bc01f0022067c3fe829d0c461b6c0d9821f1172055a00ac0a9007a161c0228007006d004e008801f002a) (q (ReplayFast.packedGroup 6 0x1c60e800d079212445a680e7197d001e000800513c2279402384230206017401383e708d232fc48583ff07fa0e5c1c989230c4a1a0a001c007001e002c001800916ca00341f2849100e1001e0058003000e18bc56f400b80023464001c00b0006084c007400b833e064400580011a360bec2e1806e80170004001800f000e2b741b6804106b22d8c1c881e080070d24008800b033e005c1e4800303260a7409d839b001a00040cf806900ba016c42e8d1e802f0d24008800b00020d240cf8193053a002409d8b6300322da415e8002801700041a48011033e368c3118193053a009c0058043000e002411b805f16c62ca4147846903e210dc02a84dd07260ff41ff80de80170d240088001033e064c14e8da30086001c006800b15ba10dc554400b800200ac1f2800b00060e6c02c885d1865004600880010412340a008c2090012003c5af8c7109220f946ce8010801f000400a8017003e003c0048044801f0054000801f1a1e005c1f28011001a000400f8d0d092200cc34d837f07d601746888391082a04d400740178002015a007c017002a0064007805b1a1d003e02e800f18e500660008015003e006465d83e500122d8200cc001003e005400c8099198a00240244019802a000400c80051a3e016c68c401987ca000400f8047001a2d8c05c805c802f005468a400f8006004c014807b1a1d001600f8001802a003c00280010075003e00780070012001401e8d0f16c22b6c639856d005e005c68a805b0aa9005e207803d000a003c6878c730ada00bc39f847f0002000c00d81971862034c02e400f8026000600a846f000a00045b28009197d0006002846f001e005c02e805b0002331200bc005169a023c013400f800a11bc00b800d001e01a402e400f800a016c237800112462da2000c00f000200740964005809a006401b8005004202140118019007a34bc5b680251a6e022c6404025804202040074021804a0066279825b001e142c2658073000a22dc0e98021009e01dc0ff80191bce1584310860b09ca1a32010c00f000a13cc285824f00ca0f940e4847700ce046c20780628033143c28384a300a5003e00a800f007a00d40188019002a00f40078567007200b401f819f02f6053456d805d033600240258b61032e008201cc03d001e0134182801902da0142018c015007a003c0184019802a00f400780190063343c66c804d00122dea00cc019002a00f40078031006b34440e2804d069500c600a803d0062009c66e804d00122dfa018c5670a5600f44438031007e132c66f4031833e00c40304019807a003c01a8d570032343c0df884519b100d601e800f006a34c40118291002a344201ac00f003201d401a800f007d00d601e856d033e00240cd806c8033003c00c82910045006601e8cc9009a0842007c0cf0032003c00a8009006a2d9a007c019006e01342658009172e2e5401c800e80230044001404f809e01aa033c0671b5901361f28004808b00545b0402381d206940118015007a32ec00a8023007a18c4687403587ca00ea011c035008a01342a08035004e008c00682af01b614440ca820f041a27944f081df05e2071c11c85ec809b082400c404581d2194a01ac015040a011401b803d07c600d4026856d18150116022803d0796303a022c015008900fe1f18015007d01d601e802e809f00f42a4804e80e7080c09b40719b3a000a024c3e516d10006000804880df00040db406d8002139a035c00103f1019e000807280c7000405f405d998e018c68b805d00060f940048b6a80c731fc01e85731a41017601187411b39015e00f8cba806b307401b8034809b30d401b8c46807f011c01e8cba803b0fb400e403b8002091c001402f802a3402013ccc3007634a4692819f005e349c3fe829d032206cc0f780271a5500ee63d8d25033e01a402d8d2a805f00bc689802d1a3a15cc63d402f98f600b468e8a35146212440e0402d807a033c6894027856a31ea00bc19f04a1000e01d802f17aa00fc00b8bd7004e2f842478baf0692000c00b8bd707d610dc1c48001082a2e7c1fd879501f2032c18440278692000c016802703662f643118012805b005c5eb802d17b500fe0268a92805f004c02b80071525000e5ef8bd500062a4c00b84c917ad000e00b8bd717be2f5425e823700062f5400b835f06ea06740174003802e2f5c5ea8bdf097a08dc5ec8003090e2f4c02188a50025000e00b8b9f0d1600fc0014057802e18bc5eb404d800e004a025c015000a005a01dc005002a2f7200bc0a30026005c5f08bdd007a2f545ec819f081e0fd44358415070200ea00bc0050026005c00382ab152500fe07c803f030a09ec289404581c230c2020c06f051100be5ef80cd173d00b63518bae8037027c07c802d088600bc24d801a80670ad424a82d1013900b60178635088612d425c40278c0205842b182a9076e13a40f140218cde126c0e4840f1082028c01e8d75058e00b4033804c803b10c40a583ab03ae04e200ac015003a0084337849b08fe103c42084150392028c01e837f06fa0e441c0834706be0b1c1a88acd008203440e24021802a009c00685730041009e00a801d004e335c0008015003a336402d8cdf008200cc0e24041802635d40204027804e0f9400a8021003a0064019809916b6248c6784033801a12440224027802a) (ReplayFast.packedGroup 0 0x540028003002a00040238213000200140238013001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24181 : (runProg 6 (evenMask 217) (s24181,get4 s24181 0) p24181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h34 h37 h50 h51 h52 h53 h57 h66 h67 h74 h77 h85 h98 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s24181 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5252,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1245 96),(R Z6385 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z7163 u118 118),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z3248⟩,⟨⟨Z372,Z5477,Z372,Z372⟩,⟨(R u32 Z1426 32),Z6722,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u37 Z2300 37),(R Z7435 u77 77),(R u37 Z2300 37),(R u37 Z2300 37)⟩,Z3617⟩,⟨⟨Z621,Z5816,Z621,Z621⟩,⟨(R u96 Z1602 96),(R Z6866 u122 122),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2471 48),Z7579,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4751⟩,⟨⟨Z1021,(R Z6152 u118 118),Z1021,Z1021⟩,⟨Z1924,Z7007,Z1924,Z1924⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z4971⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5288,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1309,Z6414,Z1309,Z1309⟩,⟨Z2203,(R Z7311 u82 82),Z2203,Z2203⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5541,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u21 Z1474 21),Z6746,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2344 u77 77),(R Z7472 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3716⟩,⟨⟨Z736,Z5866,Z736,Z736⟩,⟨(R u96 Z1644 96),(R Z6898 u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u52 Z2645 52),Z7617,(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z4775⟩,⟨⟨(R u21 Z1104 21),Z6280,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1995,Z7057,Z1995,Z1995⟩,(R (R Z3046 u115 115) u121 121),Z5060⟩⟩,⟨⟨⟨Z288,Z5362,Z288,Z288⟩,⟨Z1374,(R Z6516 u118 118),Z1374,Z1374⟩,⟨Z2230,Z7349,Z2230,Z2230⟩,Z3437⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5706,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R Z6788 u77 77) u118 118),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2385 112),(R Z7497 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3831⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5971 u77 77),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R Z6939 u77 77),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨Z2787,Z7717,Z2787,Z2787⟩,Z4858⟩,⟨⟨(R u21 Z1163 21),(R Z6313 u77 77),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2035 48),(R Z7082 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3109,Z5104⟩⟩,⟨⟨⟨Z329,Z5413,Z329,Z329⟩,⟨Z1400,(R Z6676 u118 118),Z1400,Z1400⟩,⟨(R u48 Z2249 48),(R (R Z7400 u77 77) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3543⟩,⟨⟨Z548,Z5760,Z548,Z548⟩,⟨(R u96 Z1558 96),Z6814,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2428 112),(R Z7538 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3883⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6066,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u52 Z1824 52),Z6962,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2838 u115 115),(R Z7825 u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4921⟩,⟨⟨(R u32 Z1206 32),(R Z6349 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2076 112),Z7106,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3175,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5256,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R Z6389 u82 82) u122 122),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u74 Z2166 74),(R (R Z7293 u77 77) u82 82),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3258⟩,⟨⟨Z380,Z5484,Z380,Z380⟩,⟨(R u96 Z1440 96),Z6729,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2308,(R (R Z7441 u77 77) u122 122),Z2308,Z2308⟩,Z3652⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5826,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1606 96),(R Z6877 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2475 112),Z7586,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4758⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R Z6234 u77 77),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z1950 u34 34),(R Z7019 u122 122),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3005,Z5001⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z5303,(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1316,(R Z6429 u118 118),Z1316,Z1316⟩,⟨Z2209,(R (R Z7317 u82 82) u122 122),Z2209,Z2209⟩,Z3333⟩,⟨⟨(R u65 Z452 65),Z5582,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u21 Z1480 21),Z6766,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2349 48),(R (R Z7481 u77 77) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3733⟩,⟨⟨Z744,Z5871,Z744,Z744⟩,⟨(R u96 Z1648 96),Z6919,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R u52 (R (R Z2649 u50 50) u51 51) 52) u180 180),(R Z7630 u122 122),(R (R u52 (R (R Z2649 u50 50) u51 51) 52) u180 180),(R (R u52 (R (R Z2649 u50 50) u51 51) 52) u180 180)⟩,Z4780⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z6284 u122 122),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2010,Z7064,Z2010,Z2010⟩,(R (R Z3051 u115 115) u121 121),Z5065⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5374,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1380,Z6576,Z1380,Z1380⟩,⟨Z2234,Z7366,Z2234,Z2234⟩,Z3454⟩,⟨⟨Z518,Z5727,Z518,Z518⟩,⟨(R u32 Z1521 32),(R Z6792 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2389 112),(R Z7513 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3861⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5980,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,(R Z6944 u77 77),Z1765,Z1765⟩,⟨Z2807,Z7728,Z2807,Z2807⟩,Z4904⟩,⟨⟨Z1180,(R (R Z6329 u77 77) u118 118),Z1180,Z1180⟩,⟨(R u48 Z2045 48),(R (R Z7090 u82 82) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5142⟩⟩,⟨⟨⟨Z336,Z5427,Z336,Z336⟩,⟨Z1404,(R Z6688 u118 118),Z1404,Z1404⟩,⟨(R u48 Z2261 48),(R (R Z7407 u77 77) u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3568⟩,⟨⟨(R Z559 u67 67),Z5785,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1573 32),(R Z6834 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2432 112),(R Z7550 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4733⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6081 u118 118),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u98 Z1845 98),Z6969,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u52 Z2852 52),(R Z7830 u122 122),(R u52 Z2852 52),(R u52 Z2852 52)⟩,Z4926⟩,⟨⟨(R u32 Z1215 32),(R Z6357 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7126,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3184,Z5202⟩⟩⟩,⟨⟨⟨⟨Z158,Z5263,Z158,Z158⟩,⟨Z1281,(R Z6393 u82 82),Z1281,Z1281⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z7300 u77 77),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,Z3264⟩,⟨⟨Z386,Z5494,Z386,Z386⟩,⟨(R u96 Z1450 96),(R Z6734 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u37 Z2313 37),(R (R Z7456 u77 77) u118 118),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3677⟩,⟨⟨Z695,Z5837,Z695,Z695⟩,⟨(R u32 Z1629 32),Z6883,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2479 112),Z7601,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4762⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z6260,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1977,(R (R Z7028 u118 118) u122 122),Z1977,Z1977⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5010⟩⟩,⟨⟨⟨Z263,Z5308,Z263,Z263⟩,⟨(R u74 Z1336 74),(R Z6437 u122 122),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2218,Z7323,Z2218,Z2218⟩,Z3339⟩,⟨⟨(R u74 Z491 74),Z5649,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u21 Z1484 21),(R Z6774 u118 118),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2359 48),(R Z7485 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3761⟩,⟨⟨Z768,Z5938,Z768,Z768⟩,⟨(R u96 Z1652 96),(R Z6927 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2748,Z7701,Z2748,Z2748⟩,Z4804⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R Z6293 u77 77) u82 82),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2022,(R Z7071 u77 77),Z2022,Z2022⟩,(R u52 Z3066 52),Z5070⟩⟩,⟨⟨⟨Z309,Z5393,Z309,Z309⟩,⟨Z1389,Z6596,Z1389,Z1389⟩,⟨Z2238,(R Z7378 u118 118),Z2238,Z2238⟩,Z3465⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5743,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1534 32),(R Z6802 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2403 48),(R (R Z7519 u82 82) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3874⟩,⟨⟨(R u2 Z895 2),Z6028,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6950 u82 82),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7778,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4908⟩,⟨⟨Z1192,(R Z6334 u77 77),Z1192,Z1192⟩,⟨(R u112 Z2058 112),(R Z7094 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3153 u117 117) u121 121),Z5146⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5436,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1410,Z6698,Z1410,Z1410⟩,⟨(R u112 Z2275 112),(R Z7412 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3579⟩,⟨⟨(R Z564 u67 67),Z5798,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1577 32),Z6849,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2436 112),(R (R Z7559 u82 82) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4737⟩,⟨⟨(R u52 Z993 52),Z6100,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1853,(R Z6987 u118 118),Z1853,Z1853⟩,(R (R Z2887 u116 116) u118 118),Z4936⟩,⟨⟨(R u32 Z1221 32),(R Z6367 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2122,Z7141,Z2122,Z2122⟩,Z3211,Z5216⟩⟩⟩,⟨⟨⟨⟨Z186,Z5267,Z186,Z186⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z6398 u82 82),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2192,(R Z7305 u77 77),Z2192,Z2192⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z403,Z5508,Z403,Z403⟩,⟨(R u96 Z1457 96),Z6741,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2327,(R Z7460 u77 77),Z2327,Z2327⟩,Z3688⟩,⟨⟨(R u74 Z716 74),Z5858,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1637 32),Z6892,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2483 112),(R Z7613 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4769⟩,⟨⟨(R u21 Z1096 21),(R Z6273 u118 118),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1989 37),Z7036,(R u37 Z1989 37),(R u37 Z1989 37)⟩,Z3031,Z5056⟩⟩,⟨⟨⟨Z277,Z5320,Z277,Z277⟩,⟨Z1363,Z6505,Z1363,Z1363⟩,⟨Z2226,(R Z7329 u122 122),Z2226,Z2226⟩,Z3395⟩,⟨⟨(R u74 Z501 74),Z5679,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1499,(R Z6780 u77 77),Z1499,Z1499⟩,⟨(R u112 Z2375 112),(R Z7490 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3827⟩,⟨⟨(R Z774 u77 77),Z5956,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1656 96),(R (R Z6932 u77 77) u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7713 u118 118),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4811⟩,⟨⟨(R u21 Z1152 21),(R Z6299 u77 77),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2026 u101 101),(R Z7078 u77 77),(R Z2026 u101 101),(R Z2026 u101 101)⟩,(R Z3101 u122 122),Z5091⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5409,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1396,Z6640,Z1396,Z1396⟩,⟨Z2242,(R (R Z7389 u118 118) u122 122),Z2242,Z2242⟩,Z3533⟩,⟨⟨Z541,Z5748,Z541,Z541⟩,⟨(R u96 Z1548 96),Z6807,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2407 48),(R (R Z7534 u82 82) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3879⟩,⟨⟨Z936,(R Z6042 u77 77),Z936,Z936⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6956 u82 82) u122 122),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2833,(R Z7790 u118 118),Z2833,Z2833⟩,Z4916⟩,⟨⟨(R Z1197 u85 85),(R (R Z6340 u77 77) u122 122),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2070 112),(R Z7102 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3158,Z5164⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5453,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),Z6713,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R Z7419 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3596⟩,⟨⟨(R u74 Z593 74),Z5811,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1582 32),Z6854,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2464 48),(R Z7563 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z4743⟩,⟨⟨(R u52 Z1004 52),(R Z6114 u82 82),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1873 37),Z7002,(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2958,Z4961⟩,⟨⟨(R u96 Z1236 96),(R Z6375 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2135 u97 97) u121 121),Z7154,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3232,Z5229⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5253,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1247 96),(R Z6386 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2159 u10 10),(R Z7166 u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3251⟩,⟨⟨Z377,Z5478,Z377,Z377⟩,⟨(R u32 Z1430 32),Z6724,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u37 Z2304 37),(R Z7437 u77 77),(R u37 Z2304 37),(R u37 Z2304 37)⟩,Z3618⟩,⟨⟨Z622,Z5819,Z622,Z622⟩,⟨(R u96 Z1603 96),Z6867,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2472 112),Z7581,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4753⟩,⟨⟨Z1023,Z6156,Z1023,Z1023⟩,⟨(R u37 Z1927 37),Z7008,(R u37 Z1927 37),(R u37 Z1927 37)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z4973⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5291,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1311,Z6415,Z1311,Z1311⟩,⟨Z2204,(R Z7313 u82 82),Z2204,Z2204⟩,Z3329⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5561,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1476,Z6747,Z1476,Z1476⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7473 u77 77),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3719⟩,⟨⟨Z737,Z5867,Z737,Z737⟩,⟨(R u96 Z1645 96),Z6899,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u52 Z2646 52),(R Z7623 u118 118),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z4777⟩,⟨⟨(R u21 Z1105 21),(R Z6281 u122 122),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1996,Z7059,Z1996,Z1996⟩,(R (R Z3047 u115 115) u121 121),Z5061⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5368,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1375,Z6520,Z1375,Z1375⟩,⟨Z2231,Z7352,Z2231,Z2231⟩,Z3439⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5707,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R (R Z1517 u77 77) u85 85),(R Z6789 u77 77),(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u112 Z2386 112),(R (R Z7498 u82 82) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3832⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5974 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u114 (R u98 Z1752 98) 114),(R (R Z6941 u77 77) u118 118),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨Z2795,(R Z7723 u118 118),Z2795,Z2795⟩,Z4875⟩,⟨⟨(R u21 Z1164 21),(R Z6321 u77 77),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2039 48),(R Z7084 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3115,Z5127⟩⟩,⟨⟨⟨Z330,Z5414,Z330,Z330⟩,⟨Z1401,(R (R Z6680 u118 118) u122 122),Z1401,Z1401⟩,⟨(R u48 Z2253 48),(R (R Z7402 u77 77) u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3563⟩,⟨⟨Z550,Z5764,Z550,Z550⟩,⟨(R u96 Z1559 96),(R Z6815 u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2429 112),(R (R Z7547 u82 82) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3884⟩,⟨⟨Z967,Z6068,Z967,Z967⟩,⟨(R u52 Z1826 52),Z6964,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7826 u118 118),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z4922⟩,⟨⟨(R u32 Z1209 32),(R Z6350 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,Z7119,Z2083,Z2083⟩,Z3180,Z5186⟩⟩⟩,⟨⟨⟨⟨(R (R (R u2 Z61 2) u10 10) u34 34),Z5257,(R (R (R u2 Z61 2) u10 10) u34 34),(R (R (R u2 Z61 2) u10 10) u34 34)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z6390 u82 82) u122 122),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u98 Z2167 98),(R Z7294 u77 77),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3260⟩,⟨⟨Z382,Z5487,Z382,Z382⟩,⟨(R u96 Z1444 96),Z6730,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u37 Z2310 37),(R Z7442 u77 77),(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3653⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5827,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1607 96),(R Z6878 u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2476 112),Z7587,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4759⟩,⟨⟨(R Z1040 u116 116),(R Z6237 u82 82),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 Z1963 98),Z7020,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3006,Z5004⟩⟩,⟨⟨⟨Z247,Z5304,Z247,Z247⟩,⟨(R Z1328 u10 10),(R Z6431 u118 118),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2212,(R Z7318 u82 82),Z2212,Z2212⟩,Z3334⟩,⟨⟨(R u74 Z486 74),Z5583,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u21 Z1481 21),Z6768,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2350 48),(R (R Z7482 u77 77) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3758⟩,⟨⟨Z747,Z5872,Z747,Z747⟩,⟨(R u96 Z1649 96),Z6921,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u52 (R (R Z2650 u50 50) u51 51) 52) u180 180),(R Z7631 u122 122),(R (R u52 (R (R Z2650 u50 50) u51 51) 52) u180 180),(R (R u52 (R (R Z2650 u50 50) u51 51) 52) u180 180)⟩,Z4782⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z6288,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2013,Z7066,Z2013,Z2013⟩,(R u52 Z3054 52),Z5067⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5381,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1381,(R Z6584 u118 118),Z1381,Z1381⟩,⟨Z2235,(R Z7367 u122 122),Z2235,Z2235⟩,Z3456⟩,⟨⟨Z519,Z5738,Z519,Z519⟩,⟨(R u32 Z1522 32),(R Z6795 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2390 112),(R Z7515 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3863⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6014,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,(R Z6945 u77 77),Z1770,Z1770⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7729,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4905⟩,⟨⟨Z1181,(R (R Z6330 u77 77) u118 118),Z1181,Z1181⟩,⟨(R u48 Z2047 48),(R Z7091 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5143⟩⟩,⟨⟨⟨Z340,Z5430,Z340,Z340⟩,⟨Z1406,(R Z6692 u122 122),Z1406,Z1406⟩,⟨(R u112 Z2269 112),(R (R (R Z7408 u77 77) u82 82) u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3572⟩,⟨⟨(R Z560 u67 67),Z5788,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1574 32),Z6835,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2433 112),(R Z7551 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4734⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6084 u118 118),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u98 Z1846 98),Z6970,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u52 Z2853 52),Z7832,(R u52 Z2853 52),(R u52 Z2853 52)⟩,Z4932⟩,⟨⟨(R u32 Z1216 32),(R Z6359 u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7127,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R (R Z3206 u118 118) u122 122),Z5203⟩⟩⟩,⟨⟨⟨⟨Z159,Z5264,Z159,Z159⟩,⟨Z1292,(R Z6395 u82 82),Z1292,Z1292⟩,⟨(R u98 (R u74 Z2180 74) 98),(R (R Z7302 u77 77) u118 118),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z391,Z5499,Z391,Z391⟩,⟨(R u96 Z1451 96),Z6735,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2314,(R Z7457 u77 77),Z2314,Z2314⟩,Z3680⟩,⟨⟨(R Z697 u10 10),Z5849,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1630 32),Z6885,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2480 112),(R Z7602 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4763⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z6265,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u37 Z1978 37),(R Z7029 u118 118),(R u37 Z1978 37),(R u37 Z1978 37)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5011⟩⟩,⟨⟨⟨(R u2 Z266 2),Z5309,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R u74 Z1339 74),(R Z6438 u122 122),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2219,Z7325,Z2219,Z2219⟩,Z3341⟩,⟨⟨(R u74 Z492 74),Z5658,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1485,Z6775,Z1485,Z1485⟩,⟨(R u48 Z2360 48),(R (R Z7486 u77 77) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3762⟩,⟨⟨(R Z771 u77 77),(R Z5942 u122 122),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1653 96),Z6928,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2749,(R Z7702 u122 122),Z2749,Z2749⟩,Z4806⟩,⟨⟨Z1148,(R (R Z6294 u77 77) u82 82),Z1148,Z1148⟩,⟨Z2023,(R Z7073 u77 77),Z2023,Z2023⟩,Z3075,Z5071⟩⟩,⟨⟨⟨Z310,Z5394,Z310,Z310⟩,⟨Z1390,Z6597,Z1390,Z1390⟩,⟨Z2239,Z7379,Z2239,Z2239⟩,Z3467⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5744,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1535 32),(R (R Z6803 u82 82) u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2404 48),(R Z7520 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3875⟩,⟨⟨(R u2 Z897 2),Z6037,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6952 u82 82),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2821,(R Z7779 u122 122),Z2821,Z2821⟩,Z4910⟩,⟨⟨Z1193,(R Z6335 u77 77),Z1193,Z1193⟩,⟨(R u112 Z2061 112),Z7096,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3155 u117 117),Z5147⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5438,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1411,Z6700,Z1411,Z1411⟩,⟨(R u112 Z2279 112),(R Z7414 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3589⟩,⟨⟨(R Z588 u10 10),Z5801,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1578 32),(R Z6851 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2437 112),(R (R Z7560 u82 82) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4738⟩,⟨⟨(R u52 Z996 52),Z6108,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u98 Z1857 98),Z6988,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R Z2888 u116 116) u118 118),Z4955⟩,⟨⟨(R u96 Z1229 96),(R Z6368 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z7143,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3222,Z5217⟩⟩⟩,⟨⟨⟨⟨Z187,Z5280,Z187,Z187⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z6400 u82 82),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2197,(R Z7306 u77 77),Z2197,Z2197⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z404,Z5534,Z404,Z404⟩,⟨(R u96 Z1458 96),(R Z6743 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2333,(R (R Z7469 u77 77) u118 118),Z2333,Z2333⟩,Z3707⟩,⟨⟨(R Z721 u77 77),Z5859,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1639 32),Z6894,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2484 112),Z7614,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4770⟩,⟨⟨(R u21 Z1099 21),(R Z6274 u118 118),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1990 37),(R Z7053 u77 77),(R u37 Z1990 37),(R u37 Z1990 37)⟩,Z3032,Z5057⟩⟩,⟨⟨⟨Z281,Z5323,Z281,Z281⟩,⟨Z1364,Z6506,Z1364,Z1364⟩,⟨Z2227,Z7344,Z2227,Z2227⟩,Z3399⟩,⟨⟨(R u74 Z504 74),Z5686,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1505,(R Z6782 u77 77),Z1505,Z1505⟩,⟨(R u112 Z2376 112),(R Z7492 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3828⟩,⟨⟨Z775,Z5957,Z775,Z775⟩,⟨(R u96 Z1657 96),(R Z6933 u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7714,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4848⟩,⟨⟨(R u21 Z1159 21),(R Z6300 u77 77),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z2027 u101 101),(R (R Z7079 u77 77) u122 122),(R Z2027 u101 101),(R Z2027 u101 101)⟩,(R (R Z3104 u116 116) u122 122),Z5093⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5410,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1397,(R Z6644 u122 122),Z1397,Z1397⟩,⟨(R u48 Z2243 48),Z7393,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3536⟩,⟨⟨Z542,Z5749,Z542,Z542⟩,⟨(R u96 Z1549 96),Z6809,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2408 48),(R Z7535 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3880⟩,⟨⟨Z941,(R Z6045 u82 82),Z941,Z941⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6957 u82 82),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2834 u115 115) u117 117),Z7792,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z4917⟩,⟨⟨(R Z1198 u85 85),(R Z6344 u77 77),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2071 112),Z7103,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3163,Z5173⟩⟩,⟨⟨⟨Z353,Z5455,Z353,Z353⟩,⟨(R u32 Z1420 32),(R Z6716 u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2286 112),(R (R Z7420 u77 77) u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3614⟩,⟨⟨(R u74 Z594 74),Z5812,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1599 96),Z6855,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2466 48),(R (R Z7564 u82 82) u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4745⟩,⟨⟨(R u52 Z1005 52),(R Z6116 u82 82),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R Z7004 u118 118),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,Z2959,Z4965⟩,⟨⟨(R u96 Z1238 96),(R (R Z6381 u82 82) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,(R Z7155 u122 122),Z2136,Z2136⟩,Z3234,Z5241⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5254,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1254,(R Z6387 u82 82),Z1254,Z1254⟩,⟨(R (R Z2162 u10 10) u34 34),Z7168,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3252⟩,⟨⟨Z378,Z5479,Z378,Z378⟩,⟨(R u32 Z1431 32),(R Z6726 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2305,(R (R Z7439 u77 77) u118 118),Z2305,Z2305⟩,Z3619⟩,⟨⟨Z628,Z5823,Z628,Z628⟩,⟨(R u96 Z1604 96),Z6868,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2473 112),(R Z7583 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4754⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z6160 u122 122),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 Z1932 37),(R Z7017 u118 118),(R u37 Z1932 37),(R u37 Z1932 37)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z4974⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5298,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1312,Z6416,Z1312,Z1312⟩,⟨Z2205,(R (R Z7315 u82 82) u118 118),Z2205,Z2205⟩,Z3330⟩,⟨⟨(R u65 Z446 65),Z5564,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u21 Z1477 21),(R Z6764 u77 77),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z7479 u77 77) u118 118),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3721⟩,⟨⟨Z738,Z5869,Z738,Z738⟩,⟨(R u96 Z1646 96),(R Z6917 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u52 Z2647 52),(R (R Z7624 u118 118) u122 122),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z4778⟩,⟨⟨Z1121,(R Z6282 u122 122),Z1121,Z1121⟩,⟨Z2002,Z7061,Z2002,Z2002⟩,(R (R Z3049 u115 115) u121 121),Z5062⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5371,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1376,Z6528,Z1376,Z1376⟩,⟨Z2232,Z7363,Z2232,Z2232⟩,Z3451⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5720,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R Z1518 u77 77) u85 85),(R (R Z6790 u77 77) u122 122),(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u112 Z2387 112),(R Z7499 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3859⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5976 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u114 (R u98 Z1755 98) 114),(R Z6942 u77 77),(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2796,(R Z7726 u118 118),Z2796,Z2796⟩,Z4900⟩,⟨⟨Z1167,(R Z6323 u77 77),Z1167,Z1167⟩,⟨(R u48 Z2041 48),(R Z7086 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3121,Z5138⟩⟩,⟨⟨⟨Z334,Z5417,Z334,Z334⟩,⟨Z1402,(R Z6684 u118 118),Z1402,Z1402⟩,⟨(R u48 Z2254 48),(R (R Z7404 u77 77) u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3564⟩,⟨⟨Z551,Z5765,Z551,Z551⟩,⟨(R u96 Z1560 96),Z6830,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2430 112),(R Z7548 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3885⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6074,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u52 Z1828 52),(R Z6966 u118 118),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2840,(R Z7827 u122 122),Z2840,Z2840⟩,Z4923⟩,⟨⟨(R u32 Z1210 32),(R Z6351 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,Z7121,Z2084,Z2084⟩,Z3181,Z5189⟩⟩⟩,⟨⟨⟨⟨Z141,Z5260,Z141,Z141⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z6391 u82 82) u122 122),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u74 Z2169 74),(R Z7296 u77 77),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3261⟩,⟨⟨Z383,Z5491,Z383,Z383⟩,⟨(R u96 Z1445 96),Z6732,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2311,(R Z7443 u77 77),Z2311,Z2311⟩,Z3656⟩,⟨⟨Z671,Z5832,Z671,Z671⟩,⟨(R u96 Z1608 96),Z6879,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2477 112),Z7598,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4760⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z6238 u82 82),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u98 Z1968 98),Z7021,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3009,Z5007⟩⟩,⟨⟨⟨Z261,Z5305,Z261,Z261⟩,⟨(R Z1330 u10 10),(R Z6432 u118 118),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2214,(R Z7319 u82 82),Z2214,Z2214⟩,Z3335⟩,⟨⟨(R u74 Z488 74),Z5603,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1482,Z6770,Z1482,Z1482⟩,⟨(R u48 Z2351 48),(R (R Z7483 u77 77) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3759⟩,⟨⟨Z748,(R Z5895 u77 77),Z748,Z748⟩,⟨(R u96 Z1650 96),Z6923,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u180 180),Z7698,(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u180 180),(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u180 180)⟩,Z4800⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6289,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2020,(R (R Z7068 u77 77) u82 82),Z2020,Z2020⟩,(R u52 Z3060 52),Z5068⟩⟩,⟨⟨⟨Z300,Z5386,Z300,Z300⟩,⟨Z1385,Z6586,Z1385,Z1385⟩,⟨Z2236,Z7368,Z2236,Z2236⟩,Z3460⟩,⟨⟨Z522,Z5741,Z522,Z522⟩,⟨(R u32 Z1523 32),(R Z6797 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2399,(R (R Z7517 u82 82) u118 118),Z2399,Z2399⟩,Z3864⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6016,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6946 u82 82),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7732,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4906⟩,⟨⟨Z1184,(R (R Z6332 u77 77) u118 118),Z1184,Z1184⟩,⟨(R u48 Z2048 48),(R (R Z7092 u82 82) u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3147,Z5144⟩⟩,⟨⟨⟨Z341,Z5434,Z341,Z341⟩,⟨Z1407,Z6696,Z1407,Z1407⟩,⟨(R u112 Z2273 112),(R (R Z7409 u77 77) u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3575⟩,⟨⟨(R Z562 u67 67),Z5792,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1575 32),Z6837,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2434 112),(R (R Z7557 u82 82) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4735⟩,⟨⟨Z989,Z6088,Z989,Z989⟩,⟨(R u98 Z1848 98),Z6983,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2864,(R (R Z7847 u118 118) u122 122),Z2864,Z2864⟩,Z4933⟩,⟨⟨(R u32 Z1218 32),(R Z6365 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,Z7138,Z2110,Z2110⟩,(R Z3207 u122 122),Z5211⟩⟩⟩,⟨⟨⟨⟨Z184,Z5265,Z184,Z184⟩,⟨(R Z1301 u81 81),(R Z6396 u82 82),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2189,(R Z7303 u77 77),Z2189,Z2189⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z392,Z5505,Z392,Z392⟩,⟨(R u96 Z1452 96),Z6737,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u37 Z2315 37),(R (R Z7458 u77 77) u122 122),(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3684⟩,⟨⟨(R u74 Z714 74),Z5855,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1631 32),(R Z6887 u82 82),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2481 112),Z7603,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4767⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z6266,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u37 Z1980 37),(R Z7031 u122 122),(R u37 Z1980 37),(R u37 Z1980 37)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5028⟩⟩,⟨⟨⟨Z275,Z5310,Z275,Z275⟩,⟨(R (R Z1355 u82 82) u122 122),(R Z6439 u122 122),(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨Z2223,(R Z7327 u118 118),Z2223,Z2223⟩,Z3393⟩,⟨⟨(R u74 Z497 74),Z5660,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u21 Z1486 21),Z6777,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2362 48),(R (R Z7487 u77 77) u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3763⟩,⟨⟨(R Z772 u77 77),Z5953,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1654 96),(R Z6929 u122 122),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2750,Z7703,Z2750,Z2750⟩,Z4807⟩,⟨⟨(R u21 Z1149 21),(R (R Z6296 u77 77) u82 82),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2024 u101 101),(R Z7075 u77 77),(R Z2024 u101 101),(R Z2024 u101 101)⟩,(R (R Z3099 u116 116) u122 122),Z5072⟩⟩,⟨⟨⟨Z320,Z5399,Z320,Z320⟩,⟨Z1394,Z6600,Z1394,Z1394⟩,⟨Z2240,(R Z7380 u122 122),Z2240,Z2240⟩,Z3509⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5745,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1546 96),(R Z6804 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2405 48),(R Z7521 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3876⟩,⟨⟨(R u2 Z900 2),Z6038,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1796,(R (R Z6954 u82 82) u118 118),Z1796,Z1796⟩,⟨Z2822,Z7781,Z2822,Z2822⟩,Z4912⟩,⟨⟨(R Z1195 u85 85),(R Z6336 u77 77),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2064 112),Z7098,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3156 u117 117) u121 121),Z5152⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5440,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1412,(R Z6704 u122 122),Z1412,Z1412⟩,⟨(R u112 Z2280 112),(R Z7416 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3591⟩,⟨⟨Z590,Z5807,Z590,Z590⟩,⟨(R u32 Z1579 32),Z6852,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2457 48),(R (R Z7561 u82 82) u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4740⟩,⟨⟨(R u52 Z999 52),(R Z6110 u77 77),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u98 Z1859 98),Z6990,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R Z2890 u118 118),Z4959⟩,⟨⟨(R u96 Z1232 96),(R Z6373 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7144,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3228,Z5218⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5281,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1306 u81 81) u121 121),Z6405,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2198,(R Z7307 u82 82),Z2198,Z2198⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z405,Z5537,Z405,Z405⟩,⟨Z1466,Z6744,Z1466,Z1466⟩,⟨(R Z2342 u101 101),(R Z7470 u77 77),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3708⟩,⟨⟨Z724,Z5864,Z724,Z724⟩,⟨(R u32 Z1642 32),(R Z6896 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2485 112),(R Z7615 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4771⟩,⟨⟨(R u21 Z1101 21),(R Z6276 u118 118),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1991 37),(R Z7054 u82 82),(R u37 Z1991 37),(R u37 Z1991 37)⟩,Z3035,Z5058⟩⟩,⟨⟨⟨Z282,Z5324,Z282,Z282⟩,⟨Z1369,Z6507,Z1369,Z1369⟩,⟨Z2228,Z7346,Z2228,Z2228⟩,Z3433⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5692,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R (R Z1513 u77 77) u85 85),(R Z6784 u77 77),(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u112 Z2377 112),(R Z7494 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3829⟩,⟨⟨Z777,Z5960,Z777,Z777⟩,⟨(R u96 Z1658 96),(R Z6935 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7715 u122 122),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4854⟩,⟨⟨(R u21 Z1160 21),(R Z6305 u77 77),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2029 u101 101),(R Z7080 u77 77),(R Z2029 u101 101),(R Z2029 u101 101)⟩,Z3105,Z5094⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5411,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1398,Z6648,Z1398,Z1398⟩,⟨(R u48 Z2247 48),Z7397,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3540⟩,⟨⟨Z544,Z5750,Z544,Z544⟩,⟨(R u96 Z1556 96),Z6811,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2410 48),(R (R Z7536 u82 82) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3881⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6046 u82 82),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6958 u82 82),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2835 u115 115) u117 117),Z7796,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4919⟩,⟨⟨(R Z1200 u85 85),(R Z6346 u77 77),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2073 112),(R Z7104 u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3165,Z5183⟩⟩,⟨⟨⟨Z357,Z5473,Z357,Z357⟩,⟨(R u32 Z1424 32),(R Z6717 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2287 112),(R Z7421 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3615⟩,⟨⟨(R u74 Z606 74),Z5813,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1600 96),(R Z6864 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2467 48),(R (R Z7565 u82 82) u122 122),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z4746⟩,⟨⟨(R u52 Z1009 52),Z6120,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),Z7005,(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,Z2962,Z4968⟩,⟨⟨(R u96 Z1241 96),(R (R Z6383 u82 82) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2139,Z7156,Z2139,Z2139⟩,Z3235,Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5255,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1255,(R Z6388 u82 82),Z1255,Z1255⟩,⟨(R u98 Z2164 98),Z7172,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3255⟩,⟨⟨Z379,Z5480,Z379,Z379⟩,⟨(R u32 Z1432 32),Z6727,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u37 Z2306 37),(R Z7440 u77 77),(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3620⟩,⟨⟨Z634,Z5825,Z634,Z634⟩,⟨(R u96 Z1605 96),(R Z6876 u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2474 112),Z7584,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4757⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z6168,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 Z1934 37),Z7018,(R u37 Z1934 37),(R u37 Z1934 37)⟩,Z2999,Z4977⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5300,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1314,Z6421,Z1314,Z1314⟩,⟨Z2208,(R Z7316 u82 82),Z2208,Z2208⟩,Z3331⟩,⟨⟨(R u65 Z447 65),Z5565,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,(R Z6765 u82 82),Z1478,Z1478⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R (R Z7480 u77 77) u118 118) u122 122),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3724⟩,⟨⟨Z740,Z5870,Z740,Z740⟩,⟨(R u96 Z1647 96),(R Z6918 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u52 Z2648 52),(R Z7627 u122 122),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z4779⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6283 u122 122),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2009,(R Z7063 u118 118),Z2009,Z2009⟩,(R Z3050 u115 115),Z5063⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5372,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1378,Z6573,Z1378,Z1378⟩,⟨Z2233,(R Z7365 u118 118),Z2233,Z2233⟩,Z3452⟩,⟨⟨Z512,Z5724,Z512,Z512⟩,⟨(R u32 Z1520 32),(R Z6791 u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2388 112),(R Z7500 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3860⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5978,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z6943 u77 77) u122 122),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2797,(R Z7727 u122 122),Z2797,Z2797⟩,Z4903⟩,⟨⟨Z1173,(R Z6324 u77 77),Z1173,Z1173⟩,⟨(R u48 Z2044 48),(R Z7088 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5140⟩⟩,⟨⟨⟨Z335,Z5423,Z335,Z335⟩,⟨Z1403,(R Z6686 u118 118),Z1403,Z1403⟩,⟨(R u48 Z2259 48),(R (R (R Z7406 u77 77) u82 82) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3566⟩,⟨⟨Z557,Z5784,Z557,Z557⟩,⟨(R u96 Z1561 96),Z6832,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2431 112),(R (R Z7549 u82 82) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3886⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6076,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1840 u34 34),Z6967,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u52 Z2841 52),Z7828,(R u52 Z2841 52),(R u52 Z2841 52)⟩,Z4924⟩,⟨⟨(R u32 Z1212 32),(R Z6352 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7123 u118 118),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3182,Z5196⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z5262,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z6392 u82 82) u122 122),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R Z7298 u77 77),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3262⟩,⟨⟨Z385,Z5492,Z385,Z385⟩,⟨(R u96 Z1446 96),(R Z6733 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u37 Z2312 37),(R Z7454 u77 77),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3672⟩,⟨⟨(R Z694 u10 10),Z5833,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1628 32),(R Z6882 u122 122),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2478 112),(R Z7600 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4761⟩,⟨⟨(R u21 Z1044 21),Z6244,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z7027 u118 118),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z3018,Z5008⟩⟩,⟨⟨⟨Z262,Z5306,Z262,Z262⟩,⟨(R Z1333 u10 10),Z6433,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2217,Z7321,Z2217,Z2217⟩,Z3337⟩,⟨⟨(R u74 Z489 74),Z5624,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u21 Z1483 21),Z6772,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2352 48),(R Z7484 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3760⟩,⟨⟨Z749,(R Z5934 u118 118),Z749,Z749⟩,⟨(R u96 Z1651 96),Z6925,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R u52 (R (R Z2652 u50 50) u51 51) 52) u180 180),(R Z7700 u118 118),(R (R u52 (R (R Z2652 u50 50) u51 51) 52) u180 180),(R (R u52 (R (R Z2652 u50 50) u51 51) 52) u180 180)⟩,Z4802⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z6290,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2021,(R Z7069 u77 77),Z2021,Z2021⟩,(R u52 Z3061 52),Z5069⟩⟩,⟨⟨⟨Z308,Z5389,Z308,Z308⟩,⟨Z1388,Z6588,Z1388,Z1388⟩,⟨Z2237,Z7369,Z2237,Z2237⟩,Z3462⟩,⟨⟨Z531,Z5742,Z531,Z531⟩,⟨(R u32 Z1532 32),(R Z6799 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),(R Z7518 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3873⟩,⟨⟨Z894,Z6024,Z894,Z894⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6948 u82 82),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7777 u118 118),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4907⟩,⟨⟨Z1191,(R Z6333 u77 77),Z1191,Z1191⟩,⟨(R u48 Z2050 48),(R Z7093 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3152 u117 117) u121 121),Z5145⟩⟩,⟨⟨⟨Z342,Z5435,Z342,Z342⟩,⟨Z1409,Z6697,Z1409,Z1409⟩,⟨(R u112 Z2274 112),(R (R Z7410 u77 77) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3578⟩,⟨⟨(R Z563 u67 67),Z5794,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1576 32),Z6838,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7558 u82 82) u118 118) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4736⟩,⟨⟨Z992,(R Z6092 u122 122),Z992,Z992⟩,⟨Z1851,Z6985,Z1851,Z1851⟩,⟨Z2876,Z7851,Z2876,Z2876⟩,Z4935⟩,⟨⟨(R u32 Z1219 32),(R Z6366 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2113,(R Z7140 u118 118),Z2113,Z2113⟩,(R (R Z3210 u118 118) u122 122),Z5213⟩⟩⟩,⟨⟨⟨⟨Z185,Z5266,Z185,Z185⟩,⟨(R (R Z1302 u81 81) u121 121),(R Z6397 u82 82),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2191,(R (R Z7304 u77 77) u122 122),Z2191,Z2191⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z401,Z5506,Z401,Z401⟩,⟨(R u96 Z1456 96),Z6739,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2318,(R Z7459 u77 77),Z2318,Z2318⟩,Z3686⟩,⟨⟨(R u74 Z715 74),Z5856,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1634 32),Z6890,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2482 112),Z7604,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4768⟩,⟨⟨Z1095,Z6268,Z1095,Z1095⟩,⟨(R u37 Z1988 37),Z7032,(R u37 Z1988 37),(R u37 Z1988 37)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5053⟩⟩,⟨⟨⟨Z276,Z5312,Z276,Z276⟩,⟨Z1360,(R Z6440 u122 122),Z1360,Z1360⟩,⟨Z2225,Z7328,Z2225,Z2225⟩,Z3394⟩,⟨⟨(R u74 Z498 74),Z5671,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1489,(R (R Z6779 u77 77) u82 82),Z1489,Z1489⟩,⟨(R u48 Z2364 48),(R Z7488 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3764⟩,⟨⟨(R Z773 u77 77),Z5954,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1655 96),Z6930,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2754,Z7704,Z2754,Z2754⟩,Z4808⟩,⟨⟨(R u21 Z1151 21),(R Z6297 u77 77),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2025 u101 101),(R (R Z7077 u77 77) u118 118),(R Z2025 u101 101),(R Z2025 u101 101)⟩,(R (R Z3100 u116 116) u122 122),Z5073⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5403,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1395,(R Z6636 u118 118),Z1395,Z1395⟩,⟨Z2241,Z7382,Z2241,Z2241⟩,Z3510⟩,⟨⟨Z539,Z5746,Z539,Z539⟩,⟨(R u96 Z1547 96),(R Z6805 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2406 48),(R Z7532 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3878⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z6040,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6955 u82 82),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2823,(R Z7787 u118 118),Z2823,Z2823⟩,Z4913⟩,⟨⟨(R Z1196 u85 85),(R (R Z6338 u77 77) u122 122),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2065 112),Z7100,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3157 u117 117) u121 121),Z5160⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5441,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1414 32),(R Z6708 u122 122),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2281 112),(R (R Z7418 u77 77) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3593⟩,⟨⟨(R Z591 u10 10),Z5810,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1580 32),(R Z6853 u122 122),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2460 48),(R Z7562 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z4742⟩,⟨⟨(R u52 Z1002 52),(R Z6113 u82 82),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1869 u116 116),Z6991,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z2892 u116 116) u118 118),Z4960⟩,⟨⟨(R u96 Z1235 96),(R Z6374 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7153 u118 118),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3229,Z5227⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5286,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1307,Z6413,Z1307,Z1307⟩,⟨Z2201,(R Z7309 u82 82),Z2201,Z2201⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5540,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u21 Z1471 21),(R Z6745 u122 122),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z7471 u77 77) u122 122),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3710⟩,⟨⟨Z735,Z5865,Z735,Z735⟩,⟨(R u96 Z1643 96),Z6897,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2487 112),Z7616,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4773⟩,⟨⟨(R u21 Z1102 21),Z6278,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1993 37),Z7055,(R u37 Z1993 37),(R u37 Z1993 37)⟩,Z3044,Z5059⟩⟩,⟨⟨⟨Z287,Z5325,Z287,Z287⟩,⟨Z1373,Z6508,Z1373,Z1373⟩,⟨Z2229,(R Z7348 u118 118),Z2229,Z2229⟩,Z3434⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5704,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R Z1515 u77 77),(R Z6786 u77 77),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2378 112),(R (R Z7496 u82 82) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3830⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5969 u77 77),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1749 98),(R Z6937 u77 77),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7716,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4857⟩,⟨⟨(R u21 Z1161 21),(R Z6307 u77 77),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2032 48),(R Z7081 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3108,Z5100⟩⟩,⟨⟨⟨Z328,Z5412,Z328,Z328⟩,⟨Z1399,Z6649,Z1399,Z1399⟩,⟨(R u48 Z2248 48),(R (R Z7398 u77 77) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3542⟩,⟨⟨Z545,Z5751,Z545,Z545⟩,⟨(R u96 Z1557 96),(R Z6813 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2411 48),(R Z7537 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3882⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z6048 u82 82),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1818,Z6960,Z1818,Z1818⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7824 u118 118) u122 122),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z4920⟩,⟨⟨(R u32 Z1203 32),(R Z6348 u77 77),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2074 112),Z7105,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3167,Z5184⟩⟩,⟨⟨⟨Z360,Z5476,Z360,Z360⟩,⟨(R u32 Z1425 32),Z6720,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,(R Z7422 u77 77),Z2295,Z2295⟩,Z3616⟩,⟨⟨Z616,Z5815,Z616,Z616⟩,⟨(R u96 Z1601 96),Z6865,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2469 48),(R Z7566 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z4749⟩,⟨⟨Z1010,Z6133,Z1010,Z1010⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R Z7006 u122 122),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,Z2965,Z4969⟩,⟨⟨(R u96 Z1244 96),(R (R Z6384 u82 82) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2142,Z7157,Z2142,Z2142⟩,Z3236,Z5248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24181 ok24181)
