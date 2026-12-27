import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38992 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522847) (lf 17248632906) (lf 90117)) (node (lf 100617059377319) (lf 819750794189783086) (lf 115459727441956) (lf 100617059377319)) (node (lf 127008023044231) (lf 6420223628153316507676) (lf 127008023044231) (lf 127008023044231)) (node (lf 23757078562) (lf 8043681236124437119030) (lf 23757078562) (lf 23757078562))) (node (node (lf 1155085) (lf 3293523) (lf 738665112927502344) (lf 1155085)) (node (lf 11879702695) (lf 1080977167783411779) (lf 16509747308) (lf 11879702695)) (node (lf 999913480378728646) (lf 8043564129339985739806) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140753663492304) (lf 8855365009061525962828) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 114910844559501) (lf 3187075) (lf 9224065669270903930894) (lf 114910844559501)) (node (lf 12819292327) (lf 7600959357463881646096) (lf 12819292327) (lf 12819292327)) (node (lf 103367511432038939215151126) (lf 7600869298665473605672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372063017957968232630) (lf 1157552656710696968) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10478164998020239958028) (lf 783712101566103580) (lf 16509747222) (lf 10478164998020239958028)) (node (lf 4228341815) (lf 9150368770466037219352) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 9371864818334892130348) (lf 1810525) (lf 1810525)) (node (lf 1153061708849987774) (lf 141303619682326) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 1157536168196784198) (lf 11074084997)) (node (lf 57727112241189) (lf 1144009971319816227) (lf 945846088949710884) (lf 57727112241189)) (node (lf 119310502125705) (lf 7379517370382741323804) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 9372026953419035902006) (lf 16577781927) (lf 16577781927))) (node (node (lf 918820095555379332) (lf 3473761) (lf 693631310174011404) (lf 918820095555379332)) (node (lf 7583703057) (lf 1135024762163740739) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 7896044219945569435678) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 8043744299713359953998) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116560313417880) (lf 3539327) (lf 9224119712466432475150) (lf 116560313417880)) (node (lf 12416639145) (lf 7379400274593406222360) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 7822257249148155150376) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 17248124940) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52228882882575) (lf 819741997224189982) (lf 90170288537626) (lf 52228882882575)) (node (lf 17114325175) (lf 9371765728147973521432) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 9297996778346138517550) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 1157552657918656538) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852274697) (lf 3391803) (lf 141301337915474) (lf 40133852274697)) (node (lf 97318121808009) (lf 1144014369366499382) (lf 135251071254566) (lf 97318121808009)) (node (lf 981897982156300482) (lf 8043699236229295472668) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136905372803241) (lf 8043744288718243676218) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961593097067841052682) (lf 3244397) (lf 9224119711366920847372) (lf 9961593097067841052682)) (node (lf 133053390700724) (lf 1135039055815114819) (lf 133053390700724) (lf 133053390700724)) (node (lf 120410953392339) (lf 9371864810638310735902) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513108) (lf 9298140915524447191126) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330573028833030774792) (lf 954842291477438480) (lf 9224281842053018107918) (lf 10330573028833030774792)) (node (lf 16845873339) (lf 9150296712871999160344) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 7822347321140702724136) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663513306) (lf 747675612126429198) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1319071) (lf 1116979577059827742) (lf 9224119719063502241818) (lf 1319071)) (node (lf 1548473) (lf 7896134288639582126104) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 7896134300734210031662) (lf 14967070935) (lf 14967070935)) (node (lf 3211535) (lf 1157552658589745188) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92919001391241) (lf 3408201) (lf 1126035157578367094) (lf 92919001391241)) (node (lf 1417261) (lf 1135017065582231619) (lf 134153707094086) (lf 1417261)) (node (lf 44535523106831) (lf 7379454321087469649950) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788193594314162220) (lf 9150512912042392404040) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 1187857) (lf 3277173) (lf 693632409685639182) (lf 1187857)) (node (lf 2007221) (lf 6346391609265000529936) (lf 2007221) (lf 2007221)) (node (lf 134704738771155) (lf 9372026940224896368670) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775538391) (lf 9372081032898448162936) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 102815008792731) (lf 878300893584719896) (lf 945846087204503574) (lf 102815008792731)) (node (lf 4094074909) (lf 9297915701458217795608) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 9371927866530652176424) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975676) (lf 88521021014038) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 125906229469349) (lf 1144006672785104936) (lf 9224416956638909235226) (lf 125906229469349)) (node (lf 1663171) (lf 6198817663272125448220) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 9372080992216517935150) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424537) (lf 1157552658723962918) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548875) (lf 3326245) (lf 17248698450) (lf 548875)) (node (lf 127005875314855) (lf 927837185984806947) (lf 135250937036836) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 7379454319987958022172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 9371864823832450269238) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3473749) (lf 111059801817096) (lf 42334217707533)) (node (lf 12819226767) (lf 1144027563506122787) (lf 7748542346939895201862) (lf 12819226767)) (node (lf 999913480378695822) (lf 7379508364282998194206) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1153054011328954544) (lf 9371900864724097204300) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7674638256168252850312) (lf 3277179) (lf 7453223274187839537166) (lf 7674638256168252850312)) (node (lf 1515577) (lf 9371864802941729341456) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 9150395800859894513704) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 1125988426656464904) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 963856087936163868) (lf 108858899480598) (lf 121506572230797)) (node (lf 4228309039) (lf 7379508360984463310872) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 8855419034664868462636) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 141304022384662) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 141300532609094) (lf 9597689991)) (node (lf 89464347826477860678582308) (lf 981891933230809140) (lf 9003056033251550101540) (lf 89464347826477860678582308)) (node (lf 972891882211819656) (lf 7527109337371195686940) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66528037642313) (lf 7896107285733515526202) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980976582788) (lf 3162467) (lf 84671790792716) (lf 7527046286980976582788)) (node (lf 16174686383) (lf 1080983764853276739) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 9297996769550045495326) (lf 14027448465) (lf 14027448465)) (node (lf 1675407239156768820) (lf 9371909873022863589454) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 47830836387863) (lf 711647908310794256) (lf 127552879132686) (lf 47830836387863)) (node (lf 12416622745) (lf 6346391613663047041048) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 9150422822457658785832) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979483) (lf 1157540562351046668) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550765582) (lf 900806791725080606) (lf 8560027925209495666714) (lf 86441664369572614550765582)) (node (lf 9371806279240076607646) (lf 8043618169236979400728) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353181) (lf 7822320302841473335342) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 1157562553523453978) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205152083120300036) (lf 3440961) (lf 141302814310504) (lf 9740205152083120300036)) (node (lf 128104447385737) (lf 981886979388497978) (lf 9002920926362240368678) (lf 128104447385737)) (node (lf 1679437) (lf 8855401011470265925660) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 9371909862027747311674) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96216999387271) (lf 3244399) (lf 127552744914956) (lf 96216999387271)) (node (lf 1482805) (lf 1144046259834699888) (lf 1482805) (lf 1482805)) (node (lf 981902380739748034) (lf 9150512888952648220702) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9298262528114529304756) (lf 9372026971011221946454) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269787) (lf 1080943082922598416) (lf 1125977980356362254) (lf 1269787)) (node (lf 16845889723) (lf 6420223625954293252120) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978123) (lf 9150512894450206359592) (lf 67626206978123) (lf 67626206978123)) (node (lf 1144052310303523002) (lf 1157533965415399438) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 303139) (lf 1144001175226703902) (lf 127553684439066) (lf 303139)) (node (lf 1515697) (lf 9298086838244058185752) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 9298086850338686091310) (lf 14967038159) (lf 14967038159)) (node (lf 3440913) (lf 1125990074983677985) (lf 3440913) (lf 3440913)))) (node (node (node (lf 6198790635083801870468) (lf 3195211) (lf 6051171642093026263048) (lf 6198790635083801870468)) (node (lf 90673421238059478307602444) (lf 1080976068271767619) (lf 127556905664586) (lf 90673421238059478307602444)) (node (lf 5302214671) (lf 7895963155152276619294) (lf 5302214671) (lf 5302214671)) (node (lf 7583948847) (lf 8855401035659521736776) (lf 7583948847) (lf 7583948847))) (node (node (lf 44531361898505) (lf 3252619) (lf 891790796242731022) (lf 44531361898505)) (node (lf 134702859460773) (lf 7600770206279531741200) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443416787) (lf 6641611585233067819048) (lf 16443416787) (lf 16443416787)) (node (lf 136905775440087) (lf 725156514947497992) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 102265185861787) (lf 927848735823216664) (lf 1107975676205760534) (lf 102265185861787)) (node (lf 8389107741) (lf 7600833261072361553944) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356811) (lf 9372062974519473537064) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 141298384551958) (lf 2089087) (lf 2089087))) (node (node (lf 125905692565637) (lf 918828887084392492) (lf 9224480007033692536858) (lf 125905692565637)) (node (lf 12027664488512367419458) (lf 6862900449926877265948) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105567) (lf 7822320306140008218676) (lf 2105567) (lf 2105567)) (node (lf 3195163) (lf 1157559255793827878) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 2105452) (lf 1597575)) (node (lf 127005875298439) (lf 981880382318559267) (lf 891802893421166628) (lf 127005875298439)) (node (lf 12101532535098593321030) (lf 9150341751067296202780) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16443580645) (lf 9371900852629469298742) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293082253) (lf 3539287) (lf 135249057988616) (lf 95118293082253)) (node (lf 3288719401) (lf 1144030862041055299) (lf 9224480033421971603530) (lf 3288719401)) (node (lf 5436465225) (lf 7896026205547059920926) (lf 5436465225) (lf 5436465225)) (node (lf 2007283) (lf 9298140910026889052236) (lf 2007283) (lf 2007283))) (node (node (lf 14295441541) (lf 3416479) (lf 9002749776382260445198) (lf 14295441541)) (node (lf 8120639543) (lf 8043744265628499492880) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 7822239234749645635624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 725164211797442572) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1302559) (lf 1134992876326117404) (lf 1099005860212703254) (lf 1302559)) (node (lf 8523341871) (lf 7379517368183718068248) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 9372080991117006307372) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 1157516374034399258) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 1157562556476244038) (lf 13355835527)) (node (lf 97318121824421) (lf 927841584031490102) (lf 9076897052742051069988) (lf 97318121824421)) (node (lf 1663051) (lf 8855274910680699322396) (lf 1663051) (lf 1663051)) (node (lf 1621357445551554600) (lf 9298059835337991585850) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 25840603766799) (lf 3309923) (lf 7453223273088327909388) (lf 25840603766799)) (node (lf 11879653521) (lf 1135026961187029027) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 7822320294045380313118) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 9150666037728258162766) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252047977422454807) (lf 783705504496336912) (lf 137448483930126) (lf 1252047977422454807)) (node (lf 16711622809) (lf 6862900447727854010392) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 7896107275837910876200) (lf 8120901657) (lf 8120901657)) (node (lf 1702429936701104218) (lf 1157559254048997388) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 999903581619609754) (lf 954849988058832926) (lf 9224110711864247484442) (lf 999903581619609754)) (node (lf 499761) (lf 8043681219631762702360) (lf 499761) (lf 499761)) (node (lf 8523604059) (lf 9150485876150976970798) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 1157516374705487908) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110510650499207) (lf 3547567) (lf 1157562558757945448) (lf 110510650499207)) (node (lf 8560118005452542083208) (lf 1135009369000722467) (lf 9224317884044176670758) (lf 8560118005452542083208)) (node (lf 114912724082829) (lf 9371927859933582409756) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052578913616040) (lf 9371927876426256826426) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124955783) (lf 3342703) (lf 137448349712396) (lf 113810124955783)) (node (lf 11363716799950966136868) (lf 1144050653250650179) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1744981) (lf 8043744273325080887326) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 9150666044325327929434) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50029725442059) (lf 1134986279256612880) (lf 10334978070) (lf 50029725442059)) (node (lf 16845856923) (lf 7379454317788934766616) (lf 16845856923) (lf 16845856923)) (node (lf 50033349713947) (lf 8043744278822639026216) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 1157552657113350158) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10773132750418941878306) (lf 927833887450095656) (lf 137449289236506) (lf 10773132750418941878306)) (node (lf 2105521) (lf 8855401009271242670104) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 8043744282121173909550) (lf 14966972575) (lf 14966972575)) (node (lf 3162391) (lf 11141390374) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7379454317793767399558) (lf 3342667) (lf 738665108095549448) (lf 7379454317793767399558)) (node (lf 11611185293) (lf 1144026468625399884) (lf 137452510462026) (lf 11611185293)) (node (lf 100948774286038799349235726) (lf 6862963501421172195358) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 201218144714798) (lf 8855419050058031251528) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 82209907429036952849072136) (lf 3375481) (lf 1098956382188781582) (lf 82209907429036952849072136)) (node (lf 34638307581975) (lf 7895963147455695224848) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 7895990182247599030312) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310421687) (lf 141296371154952) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 119859250970779) (lf 1080947480969371672) (lf 1107976775717404694) (lf 119859250970779)) (node (lf 16980091067) (lf 6862972505321892069400) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 9371765739143089799212) (lf 138003407855771) (lf 138003407855771)) (node (lf 8523833407) (lf 111061479538710) (lf 8523833407) (lf 8523833407))) (node (node (lf 1026919682362613892) (lf 981879282806915107) (lf 7748380198661611896868) (lf 1026919682362613892)) (node (lf 118211393167559) (lf 7822131141761518780444) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 8855419039062914973748) (lf 2105565) (lf 2105565)) (node (lf 3326235) (lf 1157562554328760358) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 2483101701) (lf 3424553) (lf 17248993398) (lf 2483101701)) (node (lf 1035927981128999046) (lf 1116988373152940067) (lf 7748542328248197529636) (lf 1035927981128999046)) (node (lf 12101532535098593320968) (lf 8043555121041219354652) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16577798375) (lf 9371909859828724056118) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093893) (lf 3318163) (lf 9076707886164538376200) (lf 112710479093893)) (node (lf 3288702993) (lf 1080981565829988387) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 7379535385880762466334) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 9298276018015710412876) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295670941) (lf 3539325) (lf 7453232281387094294542) (lf 14295670941)) (node (lf 3825541145) (lf 5829873772398985314328) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101254) (lf 9150404808059149271080) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905641238745) (lf 747674506507853836) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696870927) (lf 774706001822973982) (lf 1108019656671526934) (lf 34636696870927)) (node (lf 12819325087) (lf 7896026202248525037592) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 7896026214343152943150) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 1157533966220705818) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13745036271621) (lf 3408183) (lf 1157559258209747018) (lf 13745036271621)) (node (lf 128104984289447) (lf 1116992771199623222) (lf 115459861659686) (lf 128104984289447)) (node (lf 12175202411205714526218) (lf 7896107269240841109532) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835899593) (lf 9371864826031473524794) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43432789794827) (lf 3309929) (lf 91268860657676) (lf 43432789794827)) (node (lf 16308953269) (lf 1144034165206794330) (lf 16308953269) (lf 16308953269)) (node (lf 50033618231379) (lf 9298059819944828796958) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664461525) (lf 9372081009808703979598) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759301641) (lf 918813493921341456) (lf 7748542316153569624078) (lf 31337759301641)) (node (lf 1414197357364871227) (lf 7822131139562495524888) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564384921) (lf 9371846801737359360040) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140411) (lf 725164211931660302) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 270367) (lf 981871586225709086) (lf 7748380193164053757978) (lf 270367)) (node (lf 1564857) (lf 9371846792941266337816) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 8855355985369596788782) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 1157533966891794468) (lf 3178761) (lf 3178761)))) (node (node (node (lf 84122371432581) (lf 3260743) (lf 137449758998636) (lf 84122371432581)) (node (lf 12483674284) (lf 981894675969933347) (lf 111063962566726) (lf 12483674284)) (node (lf 990906280989769868) (lf 6420223629252828135454) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68726792233005) (lf 9298077857433082495048) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764486) (lf 3457393) (lf 9076707888363561631756) (lf 927828394321764486)) (node (lf 12685058213) (lf 5829873768000938803216) (lf 12685058213) (lf 12685058213)) (node (lf 1531274456747122770) (lf 9150566932148176764958) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1684415537923153974) (lf 9372063002007264231514) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10404224882845128286218) (lf 878288798956634136) (lf 747687700647411734) (lf 10404224882845128286218)) (node (lf 4094124077) (lf 7895963151853741735960) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961242) (lf 9371909852132142661672) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 1157559254183215118) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517413531813) (lf 1080956277062393896) (lf 9076689881661633511450) (lf 99517413531813)) (node (lf 581699) (lf 9298140881439586730008) (lf 581699) (lf 581699)) (node (lf 761937) (lf 9371927869829187059758) (lf 761937) (lf 761937)) (node (lf 3293463) (lf 909818394999078950) (lf 3293463) (lf 3293463)))) (node (node (node (lf 5033271307) (lf 3359055) (lf 84671522357256) (lf 5033271307)) (node (lf 846773498580074636) (lf 981897974504865827) (lf 135254024044626) (lf 846773498580074636)) (node (lf 122609439695047) (lf 9371720695450234617886) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194641) (lf 9372026963314640552008) (lf 7584194641) (lf 7584194641))) (node (node (lf 114908697059465) (lf 3473785) (lf 6125012664882062114830) (lf 114908697059465)) (node (lf 11437512784544570728486) (lf 7896026197850478526480) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65427317907479) (lf 9297942731852075089960) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204310192311) (lf 17248092168) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478020867438799962124) (lf 1143997876692082712) (lf 14093533206) (lf 10478020867438799962124)) (node (lf 12684992669) (lf 7822203197156533583896) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 7896107278036934131756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153061709118619870) (lf 141302814277654) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10846928735012546469922) (lf 1080958476085649452) (lf 9076545771971115532324) (lf 10846928735012546469922)) (node (lf 118210990497927) (lf 9150296715071022415900) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777825) (lf 7379535399074901999670) (lf 1777825) (lf 1777825)) (node (lf 3473693) (lf 17248600134) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 14093533217) (lf 286725)) (node (lf 96218610196615) (lf 900815587818102830) (lf 127554355527716) (lf 96218610196615)) (node (lf 8486466157489772093634) (lf 6641584557038233780252) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892581) (lf 8855337975369133785142) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559947) (lf 3342675) (lf 91268592222216) (lf 15944059559947)) (node (lf 11879702671) (lf 1117005965339246659) (lf 16778215532) (lf 11879702671)) (node (lf 8191291231262545068174) (lf 8855220868584682405918) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663492272) (lf 9150512914241415659596) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 6493974569610265067656) (lf 3195259) (lf 6125057700878335901710) (lf 6493974569610265067656)) (node (lf 16577454263) (lf 7896107262643771342864) (lf 16577454263) (lf 16577454263)) (node (lf 119311441748167) (lf 7822230227550390878248) (lf 119311441748167) (lf 119311441748167)) (node (lf 9150697582724241866934) (lf 141296371859464) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361549) (lf 878304192388087836) (lf 16778215446) (lf 10537361549)) (node (lf 4228341807) (lf 9297942723055982067736) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 7896134299634698403884) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 135250735710230) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155205) (lf 3440941) (lf 1157540566243360838) (lf 1155205)) (node (lf 57727112241161) (lf 1144009971319988270) (lf 9076743930354720194596) (lf 57727112241161)) (node (lf 128106595147913) (lf 8043600157037493141532) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 9372062982216054931510) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401540) (lf 3490145) (lf 9395421196) (lf 918828891648401540)) (node (lf 11879702701) (lf 1144031961552699427) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 8043618172535514284062) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 8855401038958056620110) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 116560313385092) (lf 119859854393379) (lf 108861181181966) (lf 116560313385092)) (node (lf 12416639129) (lf 7600761203478323494936) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 7896044225443127574568) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 891801246301208588) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 52231030431767) (lf 837756396002107422) (lf 7305649328194964455450) (lf 52231030431767)) (node (lf 12819226783) (lf 7379535382582227583000) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 9371783754641110941742) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 141297579819034) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 1157559258746617938) (lf 40134926016521)) (node (lf 128104984289445) (lf 1144021519950659638) (lf 137450094542886) (lf 128104984289445)) (node (lf 113263389532354) (lf 8855355975473992138780) (lf 113263389532354) (lf 113263389532354)) (node (lf 132506789159081) (lf 8855401027962940342330) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961593105863934074890) (lf 3309933) (lf 108861046964236) (lf 9961593105863934074890)) (node (lf 16241836212) (lf 1135039060579942512) (lf 16241836212) (lf 16241836212)) (node (lf 133605361361107) (lf 7896134291938117009438) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513076) (lf 9371927891819419615318) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416393353) (lf 963849490866397200) (lf 9076842997451894620174) (lf 12416393353)) (node (lf 12685107355) (lf 9297870665461944008728) (lf 12685107355) (lf 12685107355)) (node (lf 14564270233) (lf 7896134297435675148328) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663513274) (lf 1157516373229092878) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1319069) (lf 1116979577060089886) (lf 108861986488346) (lf 1319069)) (node (lf 1548465) (lf 8043708241229526974488) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 8043708253324154880046) (lf 14967070927) (lf 14967070927)) (node (lf 3244303) (lf 141298250907684) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110511187435657) (lf 3457353) (lf 1157562559697469558) (lf 110511187435657)) (node (lf 59927477723173) (lf 1144024264971190339) (lf 135253218738246) (lf 59927477723173)) (node (lf 5436465167) (lf 7527028273677414498334) (lf 5436465167) (lf 5436465167)) (node (lf 1639378441399271468) (lf 9371873840927309676616) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 9346855575561) (lf 3162487) (lf 738668406630432782) (lf 9346855575561)) (node (lf 12416622757) (lf 6862900443329807499280) (lf 12416622757) (lf 12416622757)) (node (lf 14564368595) (lf 9372080983420424912926) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672231) (lf 2105377) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 120407194837147) (lf 878301993096364056) (lf 1044925280483049494) (lf 120407194837147)) (node (lf 8389107765) (lf 9371702677753190219800) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 9150666016837537234984) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 141297579147286) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905424130181) (lf 783720897659125804) (lf 1107970178648211482) (lf 125905424130181)) (node (lf 1728707) (lf 6346391615862070296604) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 7379517383576880857140) (lf 1827037) (lf 1827037)) (node (lf 3473689) (lf 91270270517286) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1161964990027087876) (lf 3162407) (lf 15570575464) (lf 1161964990027087876)) (node (lf 127004935774343) (lf 927837185984978990) (lf 137449960325156) (lf 127004935774343)) (node (lf 8486466157489704943750) (lf 7600815248872875294748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892547) (lf 7896134305132256542774) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3359063) (lf 115457848393736) (lf 42334217805837)) (node (lf 855780697969049742) (lf 1144027563506122819) (lf 9224281872839343685702) (lf 855780697969049742)) (node (lf 999912930287337614) (lf 8043591150937750011934) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 8855401037858544992332) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252833928) (lf 3309947) (lf 7748371179367729233934) (lf 7674638256168252833928)) (node (lf 3825655861) (lf 8855364976076177129488) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068499) (lf 9371756729744811786280) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393833) (lf 725157614727577612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12684861581) (lf 981870486713819164) (lf 1107994367903711254) (lf 12684861581)) (node (lf 4228309023) (lf 7600869289869380583448) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 9298140892434703007788) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 738678859909857306) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 1157559257941311558) (lf 11208302727)) (node (lf 89464347790445215167578120) (lf 1135006070465789987) (lf 9076843009546522525732) (lf 89464347790445215167578120)) (node (lf 1044953874296258696) (lf 7822257242551085383708) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66528037642281) (lf 8043681238323460374586) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3195235) (lf 9224065668171392303116) (lf 1171471)) (node (lf 11879686313) (lf 1080983770423492698) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 9371783745845017919518) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 8855419053356566134862) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 47832447000599) (lf 711647910458277904) (lf 9530343438) (lf 47832447000599)) (node (lf 16711622837) (lf 6420178589958019465240) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 7527172394363048755240) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979451) (lf 1044923633632083980) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 122608365592731) (lf 918821190502998046) (lf 738675008532152346) (lf 122608365592731)) (node (lf 516153) (lf 7600959361861928157208) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 7896107279136445759534) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 747687700647411745) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083657170948) (lf 3473729) (lf 1157559260223012968) (lf 9740205152083657170948)) (node (lf 6789194545579406164104) (lf 981891933633462330) (lf 9224281855247157641254) (lf 6789194545579406164104)) (node (lf 59928551710733) (lf 8855419025868775440412) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855486620552901755048) (lf 8855419042361449857082) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113809185431687) (lf 3260783) (lf 9396125708) (lf 113809185431687)) (node (lf 1387141674337476644) (lf 1135043453861691427) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1089988771796639938) (lf 9298086841542593069086) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9298276040562678857908) (lf 9298276023513268551766) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 17044376608779) (lf 1080943082922860560) (lf 9224480000436622770190) (lf 17044376608779)) (node (lf 12819325083) (lf 6641584554839210524696) (lf 12819325083) (lf 12819325083)) (node (lf 67626206978075) (lf 9371873823335123632168) (lf 67626206978075) (lf 67626206978075)) (node (lf 2072701) (lf 909815644944941070) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 1144001175226966046) (lf 10335649818) (lf 319523)) (node (lf 1515681) (lf 9371873814539030609944) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 9371873826633658515502) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 1125990077601628196) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7379382255801213173892) (lf 3244363) (lf 78074452492296) (lf 7379382255801213173892)) (node (lf 11879686309) (lf 1135019264605519907) (lf 13556875338) (lf 11879686309)) (node (lf 52232104501263) (lf 8043537107742221467678) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523472943) (lf 9150548940839411433544) (lf 8523472943) (lf 8523472943))) (node (node (lf 44531361882121) (lf 3277175) (lf 909805195020648462) (lf 44531361882121)) (node (lf 16443154597) (lf 8043492064049366286352) (lf 16443154597) (lf 16443154597)) (node (lf 1098999269854716114) (lf 6715398561528040243240) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775440055) (lf 1157502079175065608) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 119857371906203) (lf 963853888912646168) (lf 1125990074983677974) (lf 119857371906203)) (node (lf 12685107381) (lf 7895981166252251250712) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 9372080988917983051816) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523833463) (lf 1318934) (lf 8523833463) (lf 8523833463))) (node (node (lf 810742502202318980) (lf 927836086473162787) (lf 91270471270436) (lf 810742502202318980)) (node (lf 1468216364308684866) (lf 7379409283991684235292) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1826977) (lf 7896107282434980642868) (lf 1826977) (lf 1826977)) (node (lf 3244315) (lf 1107976778603741222) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 13020217476) (lf 3309863) (lf 16375881844) (lf 13020217476)) (node (lf 819750800968704134) (lf 981880382318731310) (lf 9002902910864219226148) (lf 819750800968704134)) (node (lf 12101460473106039095304) (lf 9297915703657241051164) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15638241445) (lf 8043744286519220420662) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479126669) (lf 3359067) (lf 137448081276936) (lf 112710479126669)) (node (lf 3288719377) (lf 981902372551442467) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 8043600158137004769310) (lf 7583965263) (lf 7583965263)) (node (lf 16846348531) (lf 9150666036628746534988) (lf 16846348531) (lf 16846348531))) (node (node (lf 14295670937) (lf 3441021) (lf 9076536752677232869390) (lf 14295670937)) (node (lf 3825639465) (lf 9371909838938003128336) (lf 3825639465) (lf 3825639465)) (node (lf 999917878962176198) (lf 7896026211044618059816) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 113643749955257345633878072) (lf 1157509776025010188) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 17044242358287) (lf 1134992876326379548) (lf 1108013059601661974) (lf 17044242358287)) (node (lf 8523341855) (lf 7527091320773662916632) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 7379508373079091216430) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 10805788698) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 1157540566511796298) (lf 13356032135)) (node (lf 101716168335525) (lf 963870381587218467) (lf 9224480012531250675748) (lf 101716168335525)) (node (lf 50033081294923) (lf 9150422815860589019164) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361843598065704) (lf 8043699252721969889338) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 43432789811215) (lf 3342691) (lf 9002749775282748817420) (lf 43432789811215)) (node (lf 16174686377) (lf 1135026961187029059) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 7896107270340352737310) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 9298239990318203011150) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252047979033067543) (lf 810727102260609040) (lf 7453376396575170412558) (lf 1252047979033067543)) (node (lf 1531963) (lf 7379409281792660979736) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 8043681228427855724584) (lf 14564384981) (lf 14564384981)) (node (lf 1702429936701104186) (lf 1107974028415385612) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 8191210140627843104910) (lf 963857187447529502) (lf 91269800181786) (lf 8191210140627843104910)) (node (lf 1056829) (lf 8855337958876459368472) (lf 1056829) (lf 1056829)) (node (lf 6376087583) (lf 9371846805035894243374) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 11007172644) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325703) (lf 3162439) (lf 141303619682412) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 1135009369000796218) (lf 1107976775717978150) (lf 8560118009301034123400)) (node (lf 121509793849485) (lf 9298239962830412316700) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930637) (lf 9150666026733141884986) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697607) (lf 3375473) (lf 9076689873965052117004) (lf 113811198697607)) (node (lf 12416622757) (lf 1144052852273938467) (lf 12416622757) (lf 12416622757)) (node (lf 64327403610195) (lf 8855401012569777553438) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440148023) (lf 9298239996915272777818) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738724379) (lf 1143993478645309456) (lf 945840589646282774) (lf 50031738724379)) (node (lf 16845856923) (lf 7527028270378879615000) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694811) (lf 8855401018067335692328) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366109) (lf 88520216379406) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10773096719422698307588) (lf 963862685005709347) (lf 7453376403172240179226) (lf 10773096719422698307588)) (node (lf 2105505) (lf 9150548914451132366872) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 8855401021365870575662) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 17248337958) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7379454317793767399556) (lf 3391821) (lf 9126985736) (lf 7379454317793767399556)) (node (lf 12684992653) (lf 963883575726948387) (lf 127557442535506) (lf 12684992653)) (node (lf 114912858300615) (lf 7379472335485979164702) (lf 114912858300615) (lf 114912858300615)) (node (lf 201219084238894) (lf 9150566955237920948296) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 82209907429036952849055752) (lf 3408249) (lf 1107963581577740302) (lf 82209907429036952849055752)) (node (lf 65425170161687) (lf 8043555114444149587984) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426781003847) (lf 8043564134837543878696) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805995245751) (lf 725164211529007112) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286173) (lf 1134990677302861848) (lf 1125991174495322134) (lf 1286173)) (node (lf 12685058221) (lf 7379481339386699038744) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 7379535393577343860780) (lf 138003407790235) (lf 138003407790235)) (node (lf 8523800671) (lf 141300800765974) (lf 8523800671) (lf 8523800671))) (node (node (lf 1026919682631049348) (lf 981879282807103532) (lf 8560036937906308562980) (lf 1026919682631049348)) (node (lf 127007486189767) (lf 7895918118056491204636) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810593) (lf 9150566944242804670516) (lf 1810593) (lf 1810593)) (node (lf 3375389) (lf 13288128545) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 2483134469) (lf 3457321) (lf 16778535034) (lf 2483134469)) (node (lf 1035927981531652230) (lf 1116988373153112110) (lf 9076707901557701165092) (lf 1035927981531652230)) (node (lf 128107132035271) (lf 6862972507520915324956) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 8855419040162426601526) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 3375457) (lf 6051171644292049518604) (lf 112711552835717)) (node (lf 7583703085) (lf 1080981565829988419) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 7527109338470707314718) (lf 5436448785) (lf 5436448785)) (node (lf 2056435) (lf 9372062994310682837068) (lf 2056435) (lf 2056435))) (node (node (lf 14295670917) (lf 3359103) (lf 747675610717143054) (lf 14295670917)) (node (lf 8120639529) (lf 6198808653873847435288) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951430) (lf 9371765736944066543656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641238713) (lf 747686058225090572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52228882915343) (lf 783713199668355102) (lf 1126034055449444374) (lf 52228882915343)) (node (lf 17114325179) (lf 8043600154838469885976) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 9150404811357684154414) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 909815645750247450) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541129293829) (lf 3424567) (lf 1157560357721391178) (lf 22541129293829)) (node (lf 101716168335497) (lf 1135007169977434147) (lf 127554489745446) (lf 101716168335497)) (node (lf 12175256454401242972170) (lf 8043681221830785957916) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 136904835899561) (lf 7896134307331279798330) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43433863536651) (lf 3342697) (lf 7453232280287582666764) (lf 43433863536651)) (node (lf 16308986037) (lf 1117024657037197379) (lf 16308986037) (lf 16308986037)) (node (lf 1522263958689046594) (lf 8043699237328807100446) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104664461493) (lf 9372026969911710318676) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945346057) (lf 918813493921603600) (lf 8560199055398266290190) (lf 48929945346057)) (node (lf 11585104751533025091610) (lf 7895918115857467949080) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368585) (lf 8855355982071061905448) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 1157509776159227918) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270365) (lf 981891931754414110) (lf 747682207786909722) (lf 270365)) (node (lf 1564849) (lf 7600977376260437671960) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 9298077843139431333934) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 909817295487451172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454789) (lf 3293511) (lf 141304022384748) (lf 92918464454789)) (node (lf 1425580) (lf 981894683016511560) (lf 115462009143366) (lf 1425580)) (node (lf 120960038027404) (lf 6641584558137745408030) (lf 120960038027404) (lf 120960038027404)) (node (lf 1639378441600868428) (lf 9371864833728054919240) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 927837190414786694) (lf 3482023) (lf 9224281840953506480140) (lf 927837190414786694)) (node (lf 1548469) (lf 6862891436130552741904) (lf 1548469) (lf 1548469)) (node (lf 12544308438262711230546) (lf 9298140884738121613342) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684412239320891446) (lf 9298276037806919712880) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10404368998033204142090) (lf 878294296514854936) (lf 11006148630) (lf 10404368998033204142090)) (node (lf 4094124061) (lf 8043537104443686584344) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 8855419032465845207080) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 1157560353694859278) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 95119098552453) (lf 1116985074618007587) (lf 9224263834251578359834) (lf 95119098552453)) (node (lf 614467) (lf 9372026936926361485336) (lf 614467) (lf 614467)) (node (lf 1056861) (lf 9150666020136072118318) (lf 1056861) (lf 1056861)) (node (lf 3326231) (lf 1157536166049300518) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1812062219) (lf 3195219) (lf 9224065665972369047560) (lf 1812062219)) (node (lf 1433647) (lf 981897974504865859) (lf 137453047332946) (lf 1433647)) (node (lf 113813078204559) (lf 6862972508620426952734) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194609) (lf 9372062992111659581512) (lf 7584194609) (lf 7584194609))) (node (node (lf 114910844559503) (lf 3506553) (lf 84671925010446) (lf 114910844559503)) (node (lf 93696104730989123407757334) (lf 9150404794865009737744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 9371729708147047514152) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 1157533965012746248) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164982626875817996) (lf 711654505380560924) (lf 15570108438) (lf 10478164982626875817996)) (node (lf 16980091053) (lf 7895990173451506008088) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029609626) (lf 9150485875051465343020) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153061709118619838) (lf 10805411862) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1324083581899038754) (lf 1135001672419213347) (lf 9224119724561060380708) (lf 1324083581899038754)) (node (lf 127008023109831) (lf 9297870667660967264284) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105553) (lf 8043618185729653817398) (lf 2105553) (lf 2105553)) (node (lf 3490077) (lf 13556596769) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 14094180434) (lf 548869)) (node (lf 127005338443943) (lf 900827139535339566) (lf 11006738468) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 6715371533333206204444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990885) (lf 9150485880549023481910) (lf 1990885) (lf 1990885))) (node (node (lf 24740957921293) (lf 3391829) (lf 9002758780282980319240) (lf 24740957921293)) (node (lf 12819226791) (lf 1135020364117164067) (lf 135256305746036) (lf 12819226791)) (node (lf 936862535504150670) (lf 9371729702649489375262) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140753663295664) (lf 9298086866831360507980) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7674566190327676371080) (lf 3219847) (lf 90169483231246) (lf 7674566190327676371080)) (node (lf 16577388711) (lf 9150485859658302554128) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415315) (lf 7896017203845363302440) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372063017957162926262) (lf 1157559253780561928) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12684861595) (lf 918820090991108124) (lf 909835981346619414) (lf 12684861595)) (node (lf 4228341791) (lf 9371729699350954491928) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 9371873825534146887724) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 141303753916438) (lf 1056895) (lf 1056895)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 1157552660871446598) (lf 11074117765)) (node (lf 57727112224777) (lf 963869282075574307) (lf 9224317882944665042980) (lf 57727112224777)) (node (lf 128107668906121) (lf 9371765730346996776988) (lf 128107668906121) (lf 128107668906121)) (node (lf 1108013067185733798) (lf 9372080996614564446262) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 918828892453732493) (lf 3514795) (lf 6051225687487578062860) (lf 918828892453732493)) (node (lf 11879702697) (lf 1144031961552699459) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 8855274911780210950174) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 9150548944137946316878) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116560313417860) (lf 684626312694005776) (lf 111060204470286) (lf 116560313417860)) (node (lf 16711622839) (lf 8043483061248158040088) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 8043618178033072422952) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 909815644810723340) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86441664369572614550798358) (lf 837756396606275614) (lf 7453223280784909303834) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 7600896311467144855576) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 7527172397661583638574) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 1157559254988521498) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 1157560358258262098) (lf 40134926082057)) (node (lf 101716168319113) (lf 927843783054745658) (lf 7748542329347709157414) (lf 101716168319113)) (node (lf 119860459299010) (lf 9371864809538799108124) (lf 119860459299010) (lf 119860459299010)) (node (lf 136904835670185) (lf 9150548933142830039098) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961593105864873598986) (lf 3162479) (lf 111060070252556) (lf 9961593105864873598986)) (node (lf 16241868980) (lf 1144046255204073507) (lf 16241868980) (lf 16241868980)) (node (lf 133605361377491) (lf 8043708244528061857822) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618382004) (lf 9150666042126304673878) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14563877001) (lf 981863889644052496) (lf 9224416950041839468558) (lf 14563877001)) (node (lf 1564859) (lf 9371657641756916432920) (lf 1564859) (lf 1564859)) (node (lf 16711884953) (lf 8043708250025619996712) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663316666) (lf 10805690382) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319065) (lf 1134993975837745182) (lf 111061009776666) (lf 1319065)) (node (lf 1548449) (lf 8855364980474223640600) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 8855364992568851546158) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 1157559255659610148) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261177481) (lf 3490121) (lf 76974940848136) (lf 110512261177481)) (node (lf 59926403915789) (lf 981896874993221667) (lf 137452242026566) (lf 59926403915789)) (node (lf 5302214727) (lf 7600815249972386922526) (lf 5302214727) (lf 5302214727)) (node (lf 8523751503) (lf 9150539933640156676168) (lf 8523751503) (lf 8523751503))) (node (node (lf 26939175854093) (lf 3211639) (lf 747675606019391502) (lf 26939175854093)) (node (lf 134702591025317) (lf 7379409277394614468624) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206611) (lf 7379472340983537303592) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672215) (lf 141302814277665) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120409073885339) (lf 900827138058944536) (lf 90167201529878) (lf 120409073885339)) (node (lf 4094009373) (lf 6420241640352802766872) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 9298239969427482083368) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153060609606779068) (lf 90168610816022) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 99517413499013) (lf 819749694678155308) (lf 1125984577426128922) (lf 99517413499013)) (node (lf 1630279) (lf 6641539521041959993372) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 9371765743541136310324) (lf 1827033) (lf 1827033)) (node (lf 3490073) (lf 141298385125414) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 17248878696) (lf 1106053)) (node (lf 100617059360903) (lf 963865983540641827) (lf 7748524313849688014884) (lf 100617059360903)) (node (lf 1646665) (lf 7895963154052764991516) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 8855364996966898057270) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743109) (lf 3424599) (lf 127552476479496) (lf 95117487743109)) (node (lf 1450033) (lf 1080980466318344259) (lf 9224317901636362715206) (lf 1450033)) (node (lf 1712209) (lf 6863008537417445982238) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 9298122895628379537484) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147990681) (lf 3375485) (lf 8560027918612425900046) (lf 12147990681)) (node (lf 3825655849) (lf 9150512881256066826256) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164807) (lf 7379517376979811090472) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943320) (lf 1157503178955145228) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14832345229) (lf 981891931620196380) (lf 1126008766681628694) (lf 14832345229)) (node (lf 8523341879) (lf 7896017195049270280216) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 9150666019036560490540) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 738675009941438490) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 1157560357452955718) (lf 13355786375)) (node (lf 89464347826477860678582280) (lf 1144013269854748707) (lf 9224416962136467374116) (lf 89464347826477860678582280)) (node (lf 8560262142083443769480) (lf 7896044218846057807900) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 8855337977568157040698) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25839664226315) (lf 3228003) (lf 6125057699778824273932) (lf 25839664226315)) (node (lf 11879686289) (lf 1117012562409111587) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 7527172388865490616350) (lf 16174948557) (lf 16174948557)) (node (lf 136905641320629) (lf 9150566958536455831630) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47832447049751) (lf 774698303698001936) (lf 134149948997646) (lf 47832447049751)) (node (lf 12416524441) (lf 6641539518842936737816) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 7600959370658021179432) (lf 8120901705) (lf 8120901705)) (node (lf 68727731871803) (lf 1157552656979132428) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 855771900802187406) (lf 927828389891694622) (lf 9002749782979330211866) (lf 855771900802187406)) (node (lf 516145) (lf 7822320290746845429784) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 8043681231726390607918) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 747687708901818404) (lf 3416479) (lf 3416479)))) (node (node (node (lf 84122371432583) (lf 3506497) (lf 1157560359734657128) (lf 84122371432583)) (node (lf 8560118009301034123428) (lf 1080966172666970147) (lf 945847188461338662) (lf 8560118009301034123428)) (node (lf 12249052440094493458444) (lf 9150566931048665137180) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9150634525732254580904) (lf 9150566947541339553850) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198713999) (lf 3285391) (lf 134149814779916) (lf 113811198713999)) (node (lf 11363716799950966136868) (lf 1135043453861691459) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970819895490) (lf 9371873817837565493278) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 2023543) (lf 9372062999808240975958) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 1116971880478695440) (lf 738675003700232214) (lf 32437673631771)) (node (lf 1532059) (lf 6715371531134182948888) (lf 1532059) (lf 1532059)) (node (lf 52232909905947) (lf 7896161319033439420456) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732084845) (lf 1157536164438687758) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1351717) (lf 783718698635870248) (lf 134150754304026) (lf 1351717)) (node (lf 2105529) (lf 7896161310237346398232) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 8855392014166615818286) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 1125990075454144548) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7379454313395251101828) (lf 3260747) (lf 7453124191697502322696) (lf 7379454313395251101828)) (node (lf 11879686285) (lf 1135019264605519939) (lf 134153975529546) (lf 11879686285)) (node (lf 5302181903) (lf 8855193846986918133790) (lf 5302181903) (lf 5302181903)) (node (lf 201219084517454) (lf 9298122893429356281928) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 44533509398537) (lf 3309943) (lf 1044913185855029262) (lf 44533509398537)) (node (lf 1499191) (lf 8855148803294062952464) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 7379481348182792060968) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 1157503178686709768) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981886983952629915) (lf 963877532842246168) (lf 11140382742) (lf 981886983952629915)) (node (lf 12685107373) (lf 6641611576436974796824) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 8855220876281263800364) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243728991) (lf 108862456250390) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1026919682631073957) (lf 927836086473351212) (lf 7305658340891777351716) (lf 1026919682631073957)) (node (lf 1468220762355195970) (lf 7526983236581629083676) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1810649) (lf 8043681235024925491252) (lf 1810649) (lf 1810649)) (node (lf 3277083) (lf 1157560355305472038) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1089541) (lf 3326247) (lf 17248977012) (lf 1089541)) (node (lf 1035927981531660455) (lf 1080959575597105187) (lf 9076689887159191650340) (lf 1035927981531660455)) (node (lf 12101532530700077023240) (lf 6862963500321660567580) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16443547813) (lf 8855401025763917086774) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3440987) (lf 9076689871766028861448) (lf 112711552868493)) (node (lf 7583703087) (lf 981902372551442499) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 9150404802561591132190) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 9298239989218691383372) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147990661) (lf 3473789) (lf 9224110705267177717774) (lf 12147990661)) (node (lf 3825639449) (lf 9372026932528314974224) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101266) (lf 8043600163634562908200) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775554793) (lf 738678858970333196) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 34636696870935) (lf 1144000075715338268) (lf 1126027458379579414) (lf 34636696870935)) (node (lf 12819325111) (lf 7600878297068635340824) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 7600869301964008489006) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 17248239642) (lf 3162371) (lf 3162371)))) (node (node (node (lf 891803995215036551) (lf 3424565) (lf 1157552661139882058) (lf 891803995215036551)) (node (lf 92919941079177) (lf 981884780365135907) (lf 108862791794726) (lf 92919941079177)) (node (lf 50033081278475) (lf 9297996768450533867548) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835915977) (lf 8855355991966666555450) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43433863553039) (lf 3178857) (lf 9076536751577721241612) (lf 43433863553039)) (node (lf 16174686353) (lf 1144034160575987747) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 8043681222930297585694) (lf 16174948497) (lf 16174948497)) (node (lf 136905641205941) (lf 9372026966613175435342) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1252047979033116695) (lf 819734301515366416) (lf 891790798793261070) (lf 1252047979033116695)) (node (lf 67624059232283) (lf 7526983234382605828120) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 9150485872852442087464) (lf 14564384969) (lf 14564384969)) (node (lf 1702428837122097210) (lf 1157560353560641548) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 999903581619609742) (lf 963857187447791646) (lf 7305658335394219212826) (lf 999903581619609742)) (node (lf 96718788214909369626001440) (lf 9150485864056349065240) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 7600977388355065577518) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 11006910500) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370119) (lf 3211591) (lf 135250735710316) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 1144016568389681187) (lf 1125991174495895590) (lf 8560118009301034107016)) (node (lf 120960239378634) (lf 9372026939125384740892) (lf 120960239378634) (lf 120960239378634)) (node (lf 68727060930605) (lf 9298239979323086733370) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 3408241) (lf 9224263826554996965388) (lf 113811198828687)) (node (lf 1515701) (lf 1144052852273938499) (lf 1515701) (lf 1515701)) (node (lf 64327672045651) (lf 9371909846634584522782) (lf 64327672045651) (lf 64327672045651)) (node (lf 69826975031351) (lf 9372026973210245202010) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50029859659787) (lf 1143993478645571600) (lf 1044919782924828694) (lf 50029859659787)) (node (lf 1548349) (lf 7600815246673852039192) (lf 1548349) (lf 1548349)) (node (lf 67626072629275) (lf 9150548923247225389096) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366077) (lf 141296774512654) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10773132748219717271556) (lf 981877083783626787) (lf 7748524308352129875994) (lf 10773132748219717271556)) (node (lf 9445588753034933305504) (lf 9371909843336049639448) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 9150548926545760272430) (lf 778329) (lf 778329)) (node (lf 3227927) (lf 891803996489564198) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1006739467) (lf 3457357) (lf 1125974681820774408) (lf 1006739467)) (node (lf 97318390243469) (lf 963883575726948419) (lf 14093746258) (lf 97318390243469)) (node (lf 114912858300559) (lf 7527046288075924013086) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 9371927884122838220872) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 3424633) (lf 1125977980355657742) (lf 79724190736521)) (node (lf 65424633159703) (lf 8855220860888101011472) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 8855220874082240544808) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310323415) (lf 10805641224) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 33537051025421) (lf 1134990677303123992) (lf 13288128534) (lf 33537051025421)) (node (lf 12685058205) (lf 7527055291976643887128) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 8043618180232095678508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634616894) (lf 141301337702422) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368103) (lf 981891932693938220) (lf 747687705345048612) (lf 1368103)) (node (lf 113812943986823) (lf 8043492070646436053020) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777873) (lf 9371927873127721943092) (lf 1777873) (lf 1777873)) (node (lf 3391773) (lf 13288874054) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 9463472261) (lf 3506473) (lf 17249026170) (lf 9463472261)) (node (lf 1384489) (lf 1135002771930857507) (lf 9224281854147646013476) (lf 1384489)) (node (lf 114912455614601) (lf 8043591149838238384156) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 9150566945342316298294) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 3408225) (lf 6124958620587021942796) (lf 112711552966797)) (node (lf 3288670225) (lf 1117010363385823267) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 7600896314765679738910) (lf 7583965257) (lf 7583965257)) (node (lf 1990867) (lf 9372081008709192351820) (lf 1990867) (lf 1990867))) (node (node (lf 98966516727940) (lf 3383707) (lf 9002758783581515202574) (lf 98966516727940)) (node (lf 8120639513) (lf 6420169582758764707864) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 7379535391378320605224) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 747674512614801420) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 52231030431771) (lf 783713201077731358) (lf 1126035154961088534) (lf 52231030431771)) (node (lf 12819292335) (lf 9150404799263056248856) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 9371765740242601426990) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 1157536165243994138) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133315338245) (lf 3473719) (lf 1157562556744679498) (lf 40133315338245)) (node (lf 128105521160359) (lf 1135007169977540662) (lf 11140956198) (lf 128105521160359)) (node (lf 12175256455500754599946) (lf 9150485866255372320796) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108474212521) (lf 8043708259921224646714) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43433863667727) (lf 3178861) (lf 7748380185467472363532) (lf 43433863667727)) (node (lf 16308986039) (lf 1117024662070427760) (lf 16308986039) (lf 16308986039)) (node (lf 1522266157712302146) (lf 8855355976573503766558) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104664330421) (lf 8855419057754612645974) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330573028833030774806) (lf 927820693310300176) (lf 909805197302775822) (lf 10330573028833030774806)) (node (lf 1548475) (lf 8043492068447412797464) (lf 1548475) (lf 1548475)) (node (lf 16711885013) (lf 9298077839840896450600) (lf 16711885013) (lf 16711885013)) (node (lf 140204578857147) (lf 738668406630522894) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 270361) (lf 1080950779503992862) (lf 9002758790178584969242) (lf 270361)) (node (lf 1564833) (lf 9371864807339775852568) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 9371864819434403758126) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 1157536165915082788) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499205) (lf 3342663) (lf 1157560360539963508) (lf 110510650499205)) (node (lf 1523884) (lf 1080973869248479299) (lf 127556637229126) (lf 1523884)) (node (lf 120960239378572) (lf 6715371534432717832222) (lf 120960239378572) (lf 120960239378572)) (node (lf 1639378441600868396) (lf 8043708267617806041160) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 927837191354318991) (lf 3506545) (lf 9224317869750525509644) (lf 927837191354318991)) (node (lf 1482917) (lf 8043483056850111528976) (lf 1482917) (lf 1482917)) (node (lf 1531287651155091538) (lf 9371927861033094037534) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1684415537855774774) (lf 9372063014101892137072) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10404369013426366930954) (lf 783709902542848024) (lf 891802890870751254) (lf 10404369013426366930954)) (node (lf 8389107771) (lf 8855193843688383250456) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 9150566937645734903848) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 1125988427059118094) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125905692598437) (lf 1116985074618228776) (lf 9224317877447106904090) (lf 125905692598437)) (node (lf 680003) (lf 9372062965723380514840) (lf 680003) (lf 680003)) (node (lf 1056857) (lf 9298239972726016966702) (lf 1056857) (lf 1056857)) (node (lf 3375385) (lf 1157540564095877158) (lf 3375385) (lf 3375385)))) (node (node (node (lf 5033287691) (lf 3227987) (lf 90169080578056) (lf 5033287691)) (node (lf 3154436111) (lf 981897981551394894) (lf 135255500439656) (lf 3154436111)) (node (lf 122609439694991) (lf 7379481342685233922078) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279994892218925104) (lf 9372081006510169096264) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 97316510998665) (lf 3539321) (lf 7305604285601620901902) (lf 97316510998665)) (node (lf 12416639143) (lf 9371765723749927010320) (lf 12416639143) (lf 12416639143)) (node (lf 103367511432038939215151174) (lf 6715425583125804515368) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372063017957968363734) (lf 909815644542287880) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10478164998020239958042) (lf 711654507528044572) (lf 884758) (lf 10478164998020239958042)) (node (lf 16980091037) (lf 8043564126041450856472) (lf 16980091037) (lf 16980091037)) (node (lf 9224362949183415074970) (lf 7600977387255553949740) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099733975230) (lf 17247862806) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1324087979945549858) (lf 1135001672419401772) (lf 108862657576996) (lf 1324087979945549858)) (node (lf 118211393151111) (lf 9371657643955939688476) (lf 118211393151111) (lf 118211393151111)) (node (lf 1712289) (lf 7822320307239519846454) (lf 1712289) (lf 1712289)) (node (lf 3359007) (lf 13557309514) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 286731) (lf 3309861) (lf 14093918290) (lf 286731)) (node (lf 100616656707719) (lf 918829986596020270) (lf 134151425392676) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 6862945485923151052828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 9371846809433940754486) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 3424597) (lf 108860778528776) (lf 42333143965709)) (node (lf 11745419407) (lf 1135020364117164099) (lf 137455463252086) (lf 11745419407)) (node (lf 999913480378728590) (lf 6862999530218191224862) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153054011328954544) (lf 8855392030659290234956) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7674638256168252850316) (lf 3244411) (lf 7305649321597894688782) (lf 7674638256168252850316)) (node (lf 1107989974287311014) (lf 9298077826646756917264) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415303) (lf 8043591156435308150824) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372058511608756486326) (lf 1157560353292206088) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14832345243) (lf 927827290380328988) (lf 945864778902454294) (lf 14832345243)) (node (lf 8523341883) (lf 6715425574329711493144) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 9371909854331165917228) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 137449758998550) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1351813) (lf 3506477) (lf 108862456561734) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 981883680853491747) (lf 1044925280752042020) (lf 89462576903014139050622984)) (node (lf 1044953874766045382) (lf 7379535384781250838556) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 7822320309438543102010) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707908) (lf 3539297) (lf 6125012663782550487052) (lf 918828892453707908)) (node (lf 11879702673) (lf 1080983764853276707) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 9150422816960100646942) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 9298122896727891165262) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650343447) (lf 702640711203520528) (lf 115458251046926) (lf 30238650343447)) (node (lf 12416622761) (lf 6198817661073102192664) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 8855274917277769089064) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 945844441829752844) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550798350) (lf 878304192522305566) (lf 7748371185964799000602) (lf 86441664369572614550798350)) (node (lf 17114325151) (lf 7896044216647034552344) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 7600959373956556062766) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 1157560354500165658) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098951421956) (lf 3408193) (lf 1157562557281550418) (lf 9740061028098951421956)) (node (lf 128105521160357) (lf 981886979388424227) (lf 909818391442309158) (lf 128105521160357)) (node (lf 119860593516738) (lf 9371873816738053865500) (lf 119860593516738) (lf 119860593516738)) (node (lf 9150666052579048063176) (lf 9298122885732774887482) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 87420906365063) (lf 3211631) (lf 115458116829196) (lf 87420906365063)) (node (lf 16241868982) (lf 1144046255204073539) (lf 16241868982) (lf 16241868982)) (node (lf 8929206034056162730178) (lf 8855364983772758523934) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9150688575524852891828) (lf 9298239994716249522262) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 972878685320454280) (lf 981863889644314640) (lf 1107963581578444814) (lf 972878685320454280)) (node (lf 12819325083) (lf 6346436649659320827928) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 8855364989270316662824) (lf 1794139) (lf 1794139)) (node (lf 1135045111048782010) (lf 17248141326) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1319057) (lf 1134993975838007326) (lf 115459056353306) (lf 1319057)) (node (lf 2105533) (lf 9150512885654113337368) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 9150512897748741242926) (lf 14967070879) (lf 14967070879)) (node (lf 3408145) (lf 1157560355171254308) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110512261243017) (lf 3539273) (lf 9076428662987640897544) (lf 110512261243017)) (node (lf 11068316686594672459788) (lf 1080976068271767587) (lf 115462277578826) (lf 11068316686594672459788)) (node (lf 43435743043599) (lf 7822176178857304195102) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523751471) (lf 8043744296414825070664) (lf 8523751471) (lf 8523751471))) (node (node (lf 26939175854089) (lf 3228023) (lf 9529638926) (lf 26939175854089)) (node (lf 12685058213) (lf 7526983229984559317008) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 7600833269868454576168) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672183) (lf 17247862817) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120409073901723) (lf 927825091357073432) (lf 1098968476816801814) (lf 120409073901723)) (node (lf 8389107757) (lf 7379472332187444281368) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066907) (lf 9372026945722454507560) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609204125884) (lf 141298250317846) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 125906229502117) (lf 918828887084204067) (lf 9076897047244492931098) (lf 125906229502117)) (node (lf 47834058006599) (lf 6715326497336932417564) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 8043618184630142189620) (lf 1827025) (lf 1827025)) (node (lf 3522841) (lf 1098969579348983846) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1319020) (lf 1597573)) (node (lf 127005875364007) (lf 963865983540813870) (lf 8560181053094384680996) (lf 127005875364007)) (node (lf 57729259986953) (lf 8043537106642709839900) (lf 57729259986953) (lf 57729259986953)) (node (lf 133056343867586) (lf 9150512902146787754038) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 112709673787525) (lf 3473751) (lf 9127690248) (lf 112709673787525)) (node (lf 3288719405) (lf 1135023662652096547) (lf 9224480031222948347974) (lf 3288719405)) (node (lf 5436465229) (lf 7379517371482252951582) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 8855419052257054507084) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474329) (lf 3391869) (lf 738668411462385678) (lf 14295474329)) (node (lf 3825655833) (lf 9371873810140984098832) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 7600878305864728363048) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445950812216) (lf 141296639590412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615939724) (lf 1116978477548462108) (lf 127550597431318) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 6863008534118911098904) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 9372026947921477763116) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 747686059164614682) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 1126008769299300422) (lf 11208351879)) (node (lf 89464347826477860678565896) (lf 1144013269854871604) (lf 1107975676206350372) (lf 89464347826477860678565896)) (node (lf 1044953874766045320) (lf 8043618171436002656284) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 66527500509225) (lf 9150485882748046737466) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43431850270731) (lf 3260771) (lf 90169349013516) (lf 43431850270731)) (node (lf 16174686381) (lf 1117012562409111619) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 7600959365160463040542) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 9371927887421373104206) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1252030385236410391) (lf 783705503086960656) (lf 135249460641806) (lf 1252030385236410391)) (node (lf 16711622825) (lf 6715326495137909162008) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 7822320299542938452008) (lf 5973286937) (lf 5973286937)) (node (lf 69827243499579) (lf 141296640294924) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 999887088878043278) (lf 927828389891956766) (lf 9076536759274302636058) (lf 999887088878043278)) (node (lf 499769) (lf 7896107267041817853976) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 8855337970971087274030) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 747687706754334756) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92918464454791) (lf 3522881) (lf 1126027460996972648) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 1080966172667043898) (lf 9002956955159259398182) (lf 8560081976655523119240)) (node (lf 12249124504285802504204) (lf 9298140883638609985564) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9150666052579047833768) (lf 9298140900131284402234) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96217938911367) (lf 3309935) (lf 135249326424076) (lf 96217938911367)) (node (lf 1387172460931514421) (lf 1144050653250650147) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1089990970954113218) (lf 8043735266125826129950) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 69827109511255) (lf 9372081014206750490710) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50029859676187) (lf 1134986279256350736) (lf 747682203089190934) (lf 50029859676187)) (node (lf 2056379) (lf 6862945483724127797272) (lf 2056379) (lf 2056379)) (node (lf 67626072694859) (lf 8855392010868080934952) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019293) (lf 1157540562485264398) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 29140078370853) (lf 900812289283219496) (lf 135250265948186) (lf 29140078370853)) (node (lf 1450145) (lf 8043744270026546003992) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 9371900848231422787630) (lf 17114587343) (lf 17114587343)) (node (lf 3522833) (lf 1157562554194542628) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7379454317793297612932) (lf 3293515) (lf 693629111150755848) (lf 7379454317793297612932)) (node (lf 12684992677) (lf 1144026463994478659) (lf 135253487173706) (lf 12684992677)) (node (lf 6375989263) (lf 9150341752166807830558) (lf 6375989263) (lf 6375989263)) (node (lf 201219084517422) (lf 9371909869724328706120) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 82209907429036952849072140) (lf 3342711) (lf 78072573509646) (lf 82209907429036952849072140)) (node (lf 31339772698647) (lf 9297870661063897497616) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 7600842277067709333544) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310421719) (lf 88519813021704) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 119859250954395) (lf 981868287690563608) (lf 91266713174038) (lf 119859250954395)) (node (lf 12685107357) (lf 6715398552731947221016) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 9297942734051098345516) (lf 120410684874907) (lf 120410684874907)) (node (lf 8523833439) (lf 141300532297750) (lf 8523833439) (lf 8523833439))) (node (node (lf 1026915284316102788) (lf 963864884028997667) (lf 7453232293481722200100) (lf 1026915284316102788)) (node (lf 1468220762757849154) (lf 7600770212876601507868) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1810641) (lf 9371864822732938641460) (lf 1810641) (lf 1810641)) (node (lf 3293467) (lf 1125991177113255974) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 872488965) (lf 3375401) (lf 16510099574) (lf 872488965)) (node (lf 1035923583082487942) (lf 1080959575597277230) (lf 9224263839749136498724) (lf 1035923583082487942)) (node (lf 99135754527527676485877768) (lf 7379472334386467536924) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 134155989721252) (lf 9150548930943806783542) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 95118293049477) (lf 3539291) (lf 9224263824355973709832) (lf 95118293049477)) (node (lf 3288703017) (lf 981902379597906006) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 9371765731446508404766) (lf 5436448841) (lf 5436448841)) (node (lf 2023667) (lf 9372026965513663807564) (lf 2023667) (lf 2023667))) (node (node (lf 14295474309) (lf 3506557) (lf 91268994875406) (lf 14295474309)) (node (lf 8120639541) (lf 9372080975723843518480) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068102) (lf 8855256902879259574312) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775456441) (lf 1157515273583230988) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 52228882915351) (lf 774706000279396382) (lf 135247849947158) (lf 52228882915351)) (node (lf 12819325103) (lf 7822239225953552613400) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 7600878309163263246382) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 891801247240732698) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3359031) (lf 141300801044554) (lf 1122313)) (node (lf 128104447402149) (lf 1116992771199516707) (lf 111061815083046) (lf 128104447402149)) (node (lf 12175256455500821782594) (lf 9371783744745506291740) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 128108608430249) (lf 9298077849736501100602) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603750411) (lf 3211625) (lf 9224110704167666089996) (lf 25840603750411)) (node (lf 12550856885) (lf 1144034160575987779) (lf 12550856885) (lf 12550856885)) (node (lf 1728595) (lf 9150485867354883948574) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 9372062995410194464846) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1253401) (lf 900799095143686160) (lf 9224263827654508593166) (lf 1253401)) (node (lf 1414164371881811994) (lf 7600770210677578252312) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16711885015) (lf 9298059825442386935848) (lf 16711885015) (lf 16711885015)) (node (lf 1702429936633724986) (lf 141296773808142) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1318945) (lf 981871586225446942) (lf 7453232287984164061210) (lf 1318945)) (node (lf 1564861) (lf 9298059816646293913624) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 8043699246124900122670) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 17248321572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261111943) (lf 3227975) (lf 141303753916524) (lf 110512261111943)) (node (lf 12550791341) (lf 927851479636181059) (lf 9224471006431507546150) (lf 12550791341)) (node (lf 114362968260748) (lf 6346436652957855711262) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129722466349) (lf 8855355999663247949896) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908614) (lf 3441009) (lf 7748542315054057996300) (lf 783713206245908614)) (node (lf 16443187381) (lf 1144052856904466556) (lf 16443187381) (lf 16443187381)) (node (lf 12544308438262711230546) (lf 8855419026968287068190) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684415537923154006) (lf 9298276025712291807322) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 50031738740763) (lf 711652308504789016) (lf 1125984577425457174) (lf 50031738740763)) (node (lf 4094124085) (lf 7822176175558769311768) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961290) (lf 9298122875837170237480) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419772) (lf 1098966829294845966) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10773132750418740527108) (lf 981891932425502760) (lf 891797395863027738) (lf 10773132750418740527108)) (node (lf 1597507) (lf 8855419023669752184856) (lf 1597507) (lf 1597507)) (node (lf 761945) (lf 9371909855430677545006) (lf 761945) (lf 761945)) (node (lf 3277079) (lf 1157533967026012198) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1812045835) (lf 3490125) (lf 6051225685288554807304) (lf 1812045835)) (node (lf 103915460010125) (lf 963883583041880142) (lf 134154512400466) (lf 103915460010125)) (node (lf 114912858267791) (lf 8043555122140730982430) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194665) (lf 9298239987019668127816) (lf 7584194665) (lf 7584194665))) (node (node (lf 97316511015049) (lf 3449251) (lf 6051225688587089690638) (lf 97316511015049)) (node (lf 11437260579666835849238) (lf 9371729694952907980816) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426781003799) (lf 9150368779262130241576) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310323383) (lf 9127862280) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 51129237069837) (lf 1143997876691820568) (lf 13556596758) (lf 51129237069837)) (node (lf 16980091061) (lf 7600842268271616311320) (lf 16980091061) (lf 16980091061)) (node (lf 8191345281055680184474) (lf 7822320301741961707564) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578889919) (lf 127554154201110) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 30239724216359) (lf 1080958476085461027) (lf 9002758795676143108132) (lf 30239724216359)) (node (lf 127008023060679) (lf 8855148809891132719132) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105561) (lf 9372026952319524274228) (lf 2105561) (lf 2105561)) (node (lf 3440925) (lf 13288611910) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1122437) (lf 3375405) (lf 909835987185123398) (lf 1122437)) (node (lf 22542605918217) (lf 1135002771931029550) (lf 8560235096289913225252) (lf 22542605918217)) (node (lf 128107668906183) (lf 6863008536317934354460) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 9150666024534118629430) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907479523460) (lf 3440993) (lf 78074720927756) (lf 774704907479523460)) (node (lf 7583703081) (lf 1117010363385823299) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 7822257243650597011486) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 8855392031758801862734) (lf 2007157) (lf 2007157))) (node (node (lf 116558702772356) (lf 3506559) (lf 9076545759876487626766) (lf 116558702772356)) (node (lf 12416639157) (lf 6862891440528599253016) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 7600896320263237877800) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360888) (lf 10805673996) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 34636696838159) (lf 810734797835231262) (lf 6125057707475405668378) (lf 34636696838159)) (node (lf 12819292319) (lf 9297978751853001097240) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 8043618181331607306286) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 1157540563290570778) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666230281) (lf 3359035) (lf 1157552661676752978) (lf 22541666230281)) (node (lf 128104447402121) (lf 1144014369366392867) (lf 134151559610406) (lf 128104447402121)) (node (lf 120410416455883) (lf 9371846795140289593372) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 8043735281518988918842) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961448981879765196810) (lf 3195245) (lf 747674511205515276) (lf 9961448981879765196810)) (node (lf 12483739828) (lf 1135039055815114787) (lf 12483739828) (lf 12483739828)) (node (lf 1522266157846519874) (lf 9298077834343338311710) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 134705544077493) (lf 9150566962934502342742) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 84628054252200188107210760) (lf 927820693310562320) (lf 9076707889463073259534) (lf 84628054252200188107210760)) (node (lf 12685107355) (lf 8855148807692109463576) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 9371864816135868874792) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 738668412871671822) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270353) (lf 1080950779504255006) (lf 9076545766473557393434) (lf 270353)) (node (lf 2105535) (lf 7822347312344609701912) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 7822347324439237607470) (lf 8523603999) (lf 8523603999)) (node (lf 3162383) (lf 1044925284308811812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110512261111941) (lf 3375433) (lf 1157562559563251828) (lf 110512261111941)) (node (lf 1523886) (lf 1117002666804314179) (lf 13288439878) (lf 1523886)) (node (lf 1695823) (lf 6862945487022662680606) (lf 1695823) (lf 1695823)) (node (lf 1639371844329504812) (lf 8855365006862502707272) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 927837191354310790) (lf 3178869) (lf 9224479999337111142412) (lf 927837191354310790)) (node (lf 16443154597) (lf 6198817656675055681552) (lf 16443154597) (lf 16443154597)) (node (lf 1531287651155116117) (lf 9298239963929923944478) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 140204444672243) (lf 9372081028500401651824) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10404369013426501148682) (lf 878297595049787416) (lf 909817289648668694) (lf 10404369013426501148682)) (node (lf 4094074925) (lf 9150341748868272947224) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439131) (lf 9298140890235679752232) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 1157562552718147598) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 99517145063557) (lf 1144006672784883747) (lf 9003056027753991962650) (lf 99517145063557)) (node (lf 1630403) (lf 9372080980121890029592) (lf 1630403) (lf 1630403)) (node (lf 729121) (lf 9372062977818008420398) (lf 729121) (lf 729121)) (node (lf 3408153) (lf 1044926383820439590) (lf 3408153) (lf 3408153)))) (node (node (node (lf 5033385995) (lf 3277139) (lf 7748371176069194350600) (lf 5033385995)) (node (lf 11142112670088899641358) (lf 1080977167783411747) (lf 137454523727976) (lf 11142112670088899641358)) (node (lf 122609439662223) (lf 7600842271570151194654) (lf 122609439662223) (lf 122609439662223)) (node (lf 132506789224625) (lf 7822347340931912024140) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114908697043081) (lf 3162491) (lf 7748326143371455447054) (lf 114908697043081)) (node (lf 16577405111) (lf 8043618164838932889616) (lf 16577405111) (lf 16577405111)) (node (lf 103366625961301253300994070) (lf 7379508369780556333096) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372063017957968363702) (lf 1157540562082611208) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 85837127663781805736280076) (lf 878288799225069596) (lf 16375513110) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 8855220865286147522584) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 8043699245025388494892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153061709118423230) (lf 134151224066070) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1324087980348203042) (lf 1144008871808360492) (lf 111061680865316) (lf 1324087980348203042)) (node (lf 127007486173319) (lf 6346436651858344083484) (lf 127007486173319) (lf 127007486173319)) (node (lf 9445732885817342951584) (lf 7896107283534492270646) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490079) (lf 13557047370) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p38992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31749b6c38126820b2a9b5c61d0c1d4da60e2887d0bee14fc2a1812518c24d9e1b982ab07a94d961de80ab035e0e8c2f285c70ba221f45be80b517854d8e0e081aca6bb0ef405581af07320e8c2f285d110fa4d6e5d280b516e14d5662f832d16614d463fd83b50f66213269bcb611e6634da86fc033002542c663e8f3316553ef60018173032600e40708015013e0284136827304e200647de869b24153ef62248019002a001400090df05da04bc3e9879b10d242c47de843b0a8e482c1a78747058a1e3c2d282e10ecd42c61f08013241647ac10682f09f7b47bc7de8fbb2161437e16382c3068a0d3c7e58fcf21bd4b26311821aa1bf0b541ea50dd85ba0b1286dc53f10f9435e16e811ca1630bf418083d49e6707142a1814690fb07140a347c188ce496a3cbc1c1073206b22edc7c1120a21a2237c60b0c42187c01a801285df21ac43e41f9a54221a2001c03b0072064c17785db04fa005401b8019002e05cc23780030c0a1a5c79990b505ba4bac08e81f10a7e0cb40a34003800600040fc82ed058e0ccc964466186d24d822edc2ef007600e40c9846f0a8e1e5c2a9855503ea02ac00b8037002a000c00086610fae117c13e85da917b0314407888b91d21f0a330d0d90cc2435a3cbc54705de064c05587970aa2005c01d803908de07d400c8037002a222c1a782f1269209ec17681f89117437c33090dc8f2f064c01d8039002e0064001800104fa07ec0fc880f05da1e7c3e180c508be1f5c86d90b10d361e5a3ebc3e1088d0bbe13e82ee8f4713c427785e08f2f0b74161466187c61a5400980350a1a133a25ec91d107d11be00182f526b50bc61a7825e85df05cc0708019002a12f401d800305de22f43cb87d685df0bbc1b481930032005c0df80e7007600e40fc935d02e6038400a935485df11bc2c48019002e06fc073803b0072064c0fc935d05e20bbc0b9936103021fd43fc87ad0f62211c43a93510076064c00180010bb61e2c01d80e901c2005c00c80150f46222c3cb88bd0cc212f2445c0030faf202c0fd47a388661132237c03b0326000c000846f0bb703143e1879f101e07ea25ec09f04e24812237c03b0326000c000846f06b64b22201c3df080511be01d8193000600049648017037e039c01d803903f2176c3db888b107e0bbc178936105ea0014001833908de11b40fd880d10221e6c3d1887b12061f5c39881310f0a0ed442387ad0fea06042eb858f09794b26964815e8bb71fcc42285daa6c31e1c2ca83b50302211c9afc9110fe94d761b28267104220943d687b1108e1fe42edc5db26a121b6002800102be1fb43d1886d08794d6e09787d70f4620440fe535990fa4d5e4748906a6ab4d5405052c9a5921fa29aac4490cc54d4e138809ea6a30bbc17883b4a69f1854307534d8d2e183a9a5c91d111521e648e8878a6930afc16386970d360b749195347920222f29a2d2f503f54d0e4558600897b12f427e5341906620d43d687af108e1fdc1da85db8bb606020fcc00303f204bc99fc811267b23343eb533b8f261e3c3c68eb90cce3aca6b6c78f1ada36ea99cc01d08b94cde2a993189a5317ec1e983d1012a041a693c7930f2234a468e86291a4d4cd698e83eaa667226442d52dfa5be10f23cec79d00154cc601480d8a65f4b844054ec58f261e4476247a780161e963d387a48f571eac40a532d902a0fbc995c7ab10b94ca61ee9316a64f064c0af80c50fd24c9648287c0a647087411182211e0e3f1c01081eea6430f6423392d0a63f13d47c2531d90b62264409531b89ee3dba70fc7930f2218b43178e1ea6330f7498c4ec58c5a18bc762531989e64c5e1f784bf10aa241443d486b91d221aa987c78f0f1a4c3c98ac69b0e811e563ca800aa62709c40f953118362325a987c78f0f1a4c3c30292ee90131eac40448af844221fe1ee87910f1e180445488af0f2e1e8c401887f03aa12f416484d10d894c3e98485f10bd24bc42bb83e1261b1a6c307530b8d364bba984c78f0f1a1824977530787ba12f2982c4bf10fe1e8c45783dd0c014ae600592b903ad4c0e33586671c194bce0e592f291032264440530181123cba97fc3dd0d4e4bf630084bd115e4bee466887ea5f3009c0f952f78c0222ac3cd825f101a09ec0ff52f58c02203448288aaa5e709f40ff52f18f1e1e3434c92ef869e1d0a976c22103f94bae0138124a5d3180c3c987910bf617dc30d84290ca14b9e0298146a5cb009c00952e3915e1802970c90110054b2e1ed92caa5bf002c43592dd91d21e7296dc6d51bbd4b6636a92d78da63ada96ac7910f1e4b4e16f86c2a5a34b0c21e4d6d8f261e3c6b78d6ca59f226443752cd9f7a088481a52cba58610ea964c79b101a07ea963c03100254b167e282212095358e3c987910f1a35a46b1866719ed4b0e956886aa5834abc43452bf8f221e3428686fca57b0f6c3004d6f8f261e3c32b86591bb935b66b786531ad94aee17086c2a573200c4808794a56f00a400952b583961802959c60107de4ac645592af920a2152956c79f255722b43004d958f221e3c6ca8dc70d463722954ceaf0cce3aaa953c5130df94a9632b86591da54a8e47488aca5432414406529f87b20f6c810529d839607fa94dc7910f1e1e3438086fd056e180c36152998c421bfa94bc3d1079a080412652958bf617dc949c3f1084d) (ReplayFast.packedGroup 6 0xefc58c81c30002063404e8b350b160ecc9d98333276a2d141d4878505da04bc3e9879b0fd2056c2d884b9167614d42e485fe8973147c25c85e109b24ee644e93b7922222129dac4a5077e0dfc1d085cf165e17fc9c885410f122d029d9c37f00022cc40ac839507361fa45978b450f360c2c3c287d3076a04c4426851f0b6e228e3d988a30bc14ec61cb93b116610ece2c5818b06fe06b401b8019002e06fc07480e7007600e401e81490326000c639800107660d5c5988159072a0e6c1cb87e9165e2d14858879b016a1f4c098851f0b6e1b542f0889b113a1edc3d6891b10e61dd4226855510d94dd60c583bf032600e401b8019002e06fc07480e7007600f40a4800318e606b458c81c316662c9c4ac80ab002a168c29d801326ea0ccc9d890b1016a2cdc25293ad0bfe081c2e783a8a7630dfc1ce83a5165e2d149d7c78527214dd601b8019002e06fc07480e7007600e401e81490326000c63981ad166614ec0c58b31072e42c405a8b37094a4dd29d0d21509ea488a0c5c193007200dc00c8017037e03a4073803b007a05240018c73035a2c640c58b2702322ce443b8b2910464e82413c58b0cae209a9d6c3f500694e8601c803b164e2c641ba81c307aa0a9400c887704b5208e3c787910f262d0c5a08b3f0b1a0d9c35085290caa137c134888711ee208a43bc375055607649b9418b832600e401b8019002e06fc07480e7007600f40a4800318e606b45968b33164e2c6400a93a106aa0de41be818b16522d0c43b8b3509564eb4857842f0c7a07ca9d6c51d0a6a150429d8b3b16822ce418b86a50b1a13e243bc5910cb2209e134844f104e229443b53a1837e039c01c8193000600dc00c801701d200ec01e814918e606b459693a11632070c5998b27002a0f5415582b3054a2ca459f90b106be1e2c05a8b3727564e940c785810b46169c2d48b39166a2d0c353865904d21d7441288db12294e960e1818d27494eae2e7866716894ea642293a7923a246a9d2c4a50bfe4e8e29d8122a743006400087830f1a1e3c3c88b4516862d041b186a3062e0b4441987ad108e0ed41c3838d02b204bc3f4939f920a1f4a9cec7830f1a1e3c3c88b4516862d041c8939986c60c5c9aec6a326d906b601b8019002e06fc07480e7007600e401e81490326000c63980ab038206b40d78399073e0e8c1d3935d06fe17942f385d119724dbc3c2939116464e6c9cc8b49016a2d529cdcb73016a2eaa9ccc3bb006e4e4c12582550c6e4e2c10d53978da21b545e95395a44a154490e539383b209629c8c35706164d961da936505954e364888832a6df2e1405a8bca99732dbc05a8b94995b094c019842c96472db405a8b8a963b2c7405a8b2298e702ac0e2887d0a3a17942f685f70a7e150c2a28539035e31846598cb1196e2fac3c4810d19121a9418b934109f2162c2c68cad19720df41ea818f06fe0274639835f26db0b441da93659066244442344f98f12137c44287ad113a23cc2f084f90e1d4d061558c7306be0b4441a87af1046099a001c193029200e401d80e7037e02ac00b801900060c241dc936326ca2c9c1938321165a2cbc1b0936d26aa0b2c41a93410f5e0e244118b2b04ce4da612b8b28a6cb0c24194832d06464dbc62f8c5d18b60d84165883526821ebc1c4882318b2099c215c25718ad000e0018193007a00e401d80e9037e038400b8019006e00549b2842b26d24e329c7c5410e454e3600b8019002a42bc9c4c2dd27114dfe1ca8397259300cc96447eb91d21faa9b4c03700724d940c9803d002a006400b80e1037e03a401d800308562ccc593937f07764da4125895902e6047c29d80a1002612ac9c5c03308514e260b9811ca6ff00dc01c936500762c9c0b980e1003200547de936902e64dfc1b9809ea6ff05cc9b982ab013d4dce7db8fb307a94da60b993529f7b005408e470d8bda10ba215c72702e621f428e85ed0bee14fc2a185450a724da40928c61196632c465b83b707764dfc2c78789085609543138fbd0d3e137c44287ad113a23cc2f084f90e193ef63b192070d4232e2215c1d9013d000e0018193029200e401d80e7037e02ac00b8019002a3ef421583b926c605cc9b98329065a0c8c9b78c5f271207ac8575389a7120d3c85b538983e2180c85c825704294e1e142825ea19b2cfc2588f178c861a22215c015006e006400b81bf01d2039c01d8039007a000c7de93651e2e0efc0c9937f164e2ccc0b9811d023e42bc29d895905d642e411b872516824334215842f219200cc31185ef094a1c2c275840b0a1a433a1a4c34906021a6c163537f82e621f428e853f0a86151429c812518c232cc6588cb70b1e1e249c38c7306ca4dfa9c3c3bb076e4e160ec82789e2f064c78b53838ff21ec44128266a70319143924f1782e64da45938f1716520d945998173023e14ec13388250f621fe40c08593166a12ac857842f046e42e278bc11d1e2b0aac1b981d91e2e3c541ea536982e621f49b4851d0a7e150c2a2853918e632cc6588cb706ca163c3c4937f83021fd43fb87ad0f5e227444387a309b14db61b0936ca6fb0e5412f4fcf8c7a183a7e5cfcb1f9e0f529bdc1c510fa17dc1ea537991ee20d29bbc6930c1d4dd61fa8428a6cb052405581c1035a05249ae815326c94dce5939371864e04729b7c35b06120ca4196832318b6)) (q (ReplayFast.packedGroup 6 0x174461f81ae963b0e9c1d1839f07320efc1dd837f1639315e5908bb917462e443c2835b02f21fcc3fa87b70f5a20fc42383b506222ed419d87270e5e1cac5d88bb70d66166c3b14c3f987e14ec00a811e987f12942ff801502de165c08f4b1d837e32e49cd936f26b62c743c2835b02f21fd43d68847076a0c4460b864504aa15041759380982f2f1c05a8b8086930d245dc4c0387be0fd40094705825e070401e80390076039c07481bf0156006400a9363036a17942f485c70b9a17442e98c0302c2305c3828b6316b62d643c284b902322d5a382c37507aa4d9c15282588e031c04304870497b30b1c9a486910d361cbc395876317b1305e0df8c1712b62d2c5b18b55169e004c3c280b5089a2d245a6820d187b0c1c610c6970589305e61087851802305c5dc4c21837e30841528b2326b6113465c82c50c1a1a5c0098207060d30860c283d4982f19149c087230d160b12601c0ab038206d42e985cd0b8e17a42f185ab025e000c01c803b01d206fc00b891518062c6c5b18b5b16b21e142c484b902f62d5c3f987f50f6e1eb4449889d0bc21e8c291855916be1c9c39787290d6e2d3c5b0836b0ec5300e00c801701ce00e4001812f122a300c0559363038206d42e3816e982719149c0842d0e461ab4608c61f0e0d300e05581c1036a17442f481bf06d60f5415582a5163a300c606c365270605e2602c6930df9300e5b280b516d130063c2878917b92ffe3da88a6922b0054097811c8ff31ac43b143498f0a2e445c4844d174504be0e08003007a00ec07380e9037e02ac00b8019006e0054097830907720f041e68329065a0c8c1989363036a16ac2f185c70b9a17442e987f906920584087891517fe113468a8d13097234425ffcd231a4a12e469049159a0e340c25c8d04869300ec3fc834902dd1fe63c287891ad10d26001803b01ce03a40df801700320d243fc891502f230346018c051822148c0c586a30d3e304c1a98762922b00643fa87f70f5a1ebc4238835076a0b2c685838d19f91fe63fc8c0306be095c5ff48278f5e23d23fcc3611a0e342468285890a461fa60bd84dd8bc21fd4488889c869306fc1a484dd0fa70d840bc87f70f5e20d416544dd981602d4600434999d202d4680412f838221f428e85e50bda17dc29f85430a8a14e40d781b506fe0e641cf83a3074e0d240b1810d09ba1e6c09787850f1239ea097c7d30b0604bc6f593911bfd1f4e6f693911c011e6e7328de91bfa1e249c844dd9c5e1e247138e291c5612e62c1812e86930dfc1a48d1d1a6a3434604835b0f120c441d4d35102f10d2609283bb06fe0d246108c3f187230f461386d30f0a0c441d481d9182e0d641da8267108e0ebe48888208753092c12a861d0e0a48221a4c3bb06fe0d240bc87f50fee1fe43d687af0f62211c44e8887104a0ea40ec83af0b1e13641338d791af61e243d143af84ce35da1d4c24b04aa187410d8705006647f49048fb509f60ed473583111bfd0d261dd83b7075e0d6c1b483651c4e38a47178e311ae6163c27c81d90d3e092c1a48762835b16042ce85a3167a2ce4097c5ad0971000e0df80e901ce00ec01c8193000604bc055814907724d8c0d68b27065e2d040008019064e2cb41908b2f0f1211340ac87e90f361f4c098852316320f341e083090752062c34f86a50d462ce45a185a30ecd11361c09390875306fc07480e7007600e401e8193000604bc055814907724d8c0d68b27065e2d041938b2d16662c641e08309006e0054000835f06ae2ca49aa815907661fa459a879b0fa604c429182f316721a942c584f885e72564055853b0026095c59580b5166e12941fa93ad047a10b20d6c3c10612052400c800106520cb4191833117c2317462d8c6f021e319c352852903160d7c1ab8c5702b20ecc3f48c630f36162c3e984f90261062e3c482d110661eb442388f3076a0bcc387412f825e062c1df83bb076e064c01c80370032005c0df80e901ce00ec01e8149000631cc0d68b1903862ccc593801502322ce42268b2907522cd4413836709ba2d0c2d4818e904f209c86644dd81c20ea400a80370032005c01c803d037e03a4073803b0292064c0018c73035a2c9c0c583bb025e113405143a9832600e401b8019002e06fc07480e7007600f40a4800318e606b400a8b19164e062c097811916722ccc4ac80ab0956004c48a8b3707ea4eb4103820309ba0ccc1d485cf091113760008b3102b20e6c3f48b450f361e143e981310b6e13742558488922b0eec59980b521620e941018b4504a6190c43ac665167d13762e18b3d0b0612e2226c193166625640ec824b04aa18dc31e80130066080c8fe90b1016a2cdc25284290a6a2cec27a84fb0c1e480434a92088767070c2d3809d031d04be01b8019002e06fc07480e7007600e401e81490326000c63981ad1666062c59693b1216202d459b84a5077e0eec1db8b1903862c9c00a812f16520d7c78b8b3f27564e940c785a30b4e2ce44138b34825f062c1db8193007200dc00c8017037e03a4073803b007a05240018c73035a2c640e19375167204bc0c785810b3a169c2d48b3d166a2d0c1d987870d4e4ecc3968759122624543d787b1110e21d426e8551089904be0c98039035a00dc00c8017037e03a4073803b007a05240018c7326ea2ce4599818b276242c405a8b37094a) (q (ReplayFast.packedGroup 6 0x12942e483f1091106ae25281aa835b005401b8019002e03a4073803b007200f4097817902c6000c0df80ab165a06b413d82a527622cd4597879f1682150448a479f82f2070c097803901ce06fc00c80010f120c5c2268b1b166203141b787c307aa1e7c3c787d5168604c41b186a30a46062a59ac2a504020a2a58dc78903861134598836f07aa246e3c6879310ea2d1248ac1c30f2219149c083d504aa18541bc81f2835b06fc5b781ad216124363ba87591236247448641ada74606b21d4c3b3166906b60e18b2d273a0ea45a08789094a1fe459d8b1b122a06b42ff4915862e1e242d585c30b9e2cf45a286cf072224545908b310e0b0d5c39787049643070c1b7839507a91fe625287f896372cb40e1939d07522d043c48317094a2cec2918b1b16721a9427c84b90b022f6459e4b1b96822cbc59d86d3094a070c2d185ff0b9e2816380879a922b0acc3338b3e8f3724548e743a9894a15040d5c645085d058e0df887d1e660434087851d0bca17b42fa85450a720ea4058819f02c60a9450287d303561e6c18583171c091f4e1ce820118791e6e0d587d30f361e24735812d1c0928161b7839726f51e6e9c8879b06ae3814352936c8fa737e40968e288357378c0968dea82c706fc0b18da91b5628146c98db10d4a0c5c3c484f90972162c6d68da5087e06ac0c18458835706ac2bb43a990fa14e42a2810f021a3ccc0b98cb3196231cc6448cb70d4a061418b8789268212e49bd8cb506fe059464c835726d905e60978003007a00e401d80e7037e005c0bc830907521f4c5a88c6118120ca4198819f19fe305c69a47d386120c9c196832f17122ccc5908c5717690ea60bc8309025e000c01c803b01ce06fc00b8019006e005460687d3164e2c6c058819f01662d245aa8c0b07520d6c1b28b4f04ae2d1a605c4a5079a0f243c4878b16be2d74343c63f0d0d1f4e18481bf0a860ca419887d3033e02cc60584a51825302e6808d49182e302a3e9cbe10fa6316a62bc19f182f0d843c483a8965702d40598b2a981b05e419683271f792d9e119828a8fd314ec25591a1048e10ba0bcc12f000600f401c803b01d206fc00b803702f22d9c5a88c61181221f40d0851d0a7e15146978d350b1e1e243f44b6782f204bc01c803b006e00547998b2701662d9c5aa4bb3872e0f525b3cf3318f91fe61f8842882f304bc001803d0072039c0df80e1002e006400a81790ff22ecc59980b1033e2dcc590811d182e2d9c1db83bf074a0e5c1ce8c5696cf303478a8b66982f027c12b816897b3170c2ff4bb382f200543fc812f176600dc01c803d023e05a41cb8c1716df2dbc5b04bb397661fe40bc812f007a00e40708019006e00545ec8cb919d205a2681c5c10bfd33a6152801706d6318a344c79309621a2265ccb6f16c231f660b811e98c73c7c79083d4987f17a42f583d4982f129429d8c13980610a25ecc09f055607641b99372976705e47de4bb18b8612945d1c43f090d2dde3c9868896df02d405990b096c712ac60185c3087e120a1a4c3a5072e0e741a44b61966e02c45bb4b23908e0ed23fcc003002e42a400a801901c2000c9a991a08fe719dc33847a3825a2e520bdcb2f01622dba0bcc12f0006005c00c801502f205ec1a381688357132426586990af505ee8d080e126a642a20bcc03710fa14fc2fb81c501c200540929367013e005c00c82dd215d058e0b180b5016631f20b1ccaf0162369a097c003007a00e401d80e701d206fc0558017003200dc00a81c1025e058c18483b926c606d42d585c70b9a17442e9817902c205ec5b18b5b16b22d3c3c283870e5e06ac192831f16be2d2c36783570e0b1dd49d483b483572d8c3c28b5909722d5c5a6844d02322d2a0bdc3c9077206fc055832706420cbc1a48c0102f606ac0c380128357179c2f283df0851061e101828a82f706fc5918cb9089a4d6a0bcc0ab03820ee40da85d30b9a171c2f185ab079a0f040df937116362d8c5ad8b590f0a162425c817b16ae1fcc3fa87b70f5a224c44e85e10f46148c2ac8b5f0e4e1ca43fc8b6082c704bc01e8039007602ac00a87050746058c5a88b49016a2d542e8833a82c705e438283a707460e7c1cc83bf076e04bc0e0803d007203a40df80ab003200540d585d1035e058c19d8bb917462dcc5c88bb10f0a061c5d985ff18262ed43688bd8982714f429b8bad09722eba5d9c4a70cce2eca58ec1d904a90cee2528c03091106ae38283a707460e7c1cc83bf025e000c01e803901ce06fc00c803719724e6c9b7935b0f0a1134591833b0bca179c2e681ab18264e5c38091ce867700e40978705074600640df80e707324d6c1cf8cb9074e4dbc3c2844d164600f49cd8037077605e41df81c10156005c00a81af02c60cec29a8541272e1c040c1939321690cee9b78cb901560cec60b846f0da22452237c70108de1bfc306869500260fe428949158306433a19dc6452702094c39186b70d5a188410d870700220fe4266851282f31c141d383a3073e0e641df837f025e0704001803d007200ec07381bf002e24545a88b1b16c62d3c5a68b490f0a0d6c05a817916aa1fcc3fa85d1094a1edc3d6883f108e0ed41888b5f06761504397872b0bfe2d6c2cd8b60922b1c141d3839f07320efc1db837f025e0704001803d0072039c0df80ab002e00dc48a8c57163a) (ReplayFast.packedGroup 6 0xcee5958b61094a0c840bd832f079a070c2d1853b0bfe1fe42e78b3b168a1c0436a879a83570f3418481bf06520cb4191833103560cec0d080b3069233fc6868d350f12113468e810f1a5e14a4352818b06be095c672434986620c8c1968329079a0c242a1810f06921294134842b0ff234146aa8d4d1aa21e2429486a50b060dfa215c12d1a2a33f46888d190b0614a435284f886930c246a48d011a1e35043c485290d4a11340c58d1f06be095c673433b86620c8c19683290612316c62e8c6f0f121134087935518ce14a4352818b06be10aa0d5c1ab18c202c467641ab835606fc2a1810f067602c4675812d0ff233c219dc4a504d231bc6338c6b0ff21e2425c8c68835706ac05880b319dd06ae62c80b518c9058e0bc812f000600f401c803b01ce03a40df80ab002e006401b801502c606ac5938b510162067c0d080b316922d5419d83490f061e3c3c88d3716be04642dd8b568693256c1a481190d0e14d4486cb59025a2d34009820d27590cee5a5833b0f061e3c3c88d3727322d7a19dcb4b16a212941a4833b16ae1a1c28e85ed0a6a15045ac8b5f09720c5c3528b5b09f2162c4108b528d0f2d5c25282690ff22d6c25c8b5886772d4429d833a86931e245af84a50f162d74154868686772d4425281c30b4617fc2e48b59025a2d341ce833b07aa0a8c0f591a1030642ba19dc37903d606148d041ab837e02ac43e8f33021a043c28e85e50bea151429c8c6119fe34bc69a8d3101661a943c48317097234b427c8d330b162e8c695416382f2070c097803d007200ec07380e9037e02ac00b8019006e00540b181ab12ca2ccc058819f034202cc5b98bab054a0cec1ba834907aa0e745c88877825a2ebc00983fd0f47080c01a43498f061e3c3c88bb7176a04642dd8bac86770a940e18b8906920c441ea87830f1e1e445db939917690c461b781ad86f209720d5c015006e006400b80e901ce00ec01c803d025e05e40b181c3000606b41ba81ab062217dc29a854106760a941ea83a5073a1c043d18b9917aa4e5c3cd47a3874a0e74380812d17422e74367879a867702c40558b6f12be2dec0968b6502f50c4605981a1033e06fc055833b06221e0c3c7879102321e8c5a78bc717922efc2ddc5290b751e8e59a87910f1a1c043d18b9917aa4e5c5c247a38f221e340968ba1173e2e72356cb97025a2f32188c2a506ea070c1ea83a5072e0e743568c010f462d3c5e58ba5172a2f1c368831102322efc2948b71178616742e085ff095612c45dd8bc50b16178444e889f0f5a1ebc43988f51636113a3d1c37503860a941ea83a5072e0e743568c010f461294134811910ea2e645e98bd5174e2f345e78529272e2dc243ac12d172e12e45cd46ad8c8a4e0435b86ad0e461a7c3598b4f0d9a2f245e58ba5177e1e1c486433b834202c40df80ab16de1e7c5bd811916f2147c19d87830f1e1e445c18b810b771a842c6837f8bc24ee426f433b894a09a45be84b90f0e1e245c18b810d664e020d5c375038606fc055833b054a2cd459781ab0bee14d42a083d516762d041d286d3140906ae59a8b2f06fe2cdc5a78b3b03562d043698961122a2cea1bfc91b166a2cbc152837503860f541bf83a5072e2d1459885bb10ee2d1c5a086d102322ce4294887516e22cf42ce8d0296e31e142c1872f104717844118774968f1e1432293810d6e1c8c34f86b316721b345a1890d86ba1cac2c6890c90ef0dd40e182a507aa0e945a28b35165e2cec36a86ad140921d6258887490474e9c44d46ad854a19149c086ad0e46094c1028706867706fc0558b6f1046179419d4823894a1e7c59d8b4716821e2408c8b3909722cf413483bf104621dc5944b659806004c1038034968f12943c893810d6e09a43598b39167a2d0c3c384b892c31e343808b84922b2d043c484a504d22cf425c8119167109a60e18b74835b005401b8019002e03a4073803b007200f4097817902c6000c0df80ab035a067c0d080b304d2245428e85f70a6a150429d8b650f462cd415281c312c22e645e98bcd06161e24352844d03162e9c1aa8bb292c304b45ce8b970f120c5c35284b909f22e6c2c58bb117251e8e5e08b350f4524561528961122a12945a38b4f166a2dc25a7c5c907e22d3c1f1851296e3070c5b88b9917a61e242268ba706de0e5c1ea878d0e022f543688b8496e304b45ce8b7116fe1e345d08701173f1b3c5c2cfa703063cd25bfc1c307aa0e941cb8ba1171e1b3c3828b9b16eb16745ec4b71862e1e241aa837d076a2e7c42386a30f5a2db641982d0922b0a940e18b35172a0c2c5b68915178e1e242268ba506de0f543c78b3f17912db61d2839717964ebc5d2496192c22e2c5a78b65971a04b45c38b35873a2cd25a7c4a50b920fc42898519085a1a5430c8fce968f129415287910c8a4e0448a87f90e4610b434583a5073a3042134c0b1037e2dbc5b684a504d214742f685350a8214ec5bd8b8116f21e2418b86a5097213e45be858b16ea208621f845484d3129405881a1033e06fc05581ab17021e2418b879f16f604b40bd882104d21e3c5c18b3f86c64d72134c1c304d217fa410c59d0b462df425c8b7884d3148c18b87890b86173c5be8b850d9e1c145b88b2105560acc5b28b7f06be0ed442388490f5a1ebc41088f504d22c6e33b87108e0b0c5c3c487048f3f)))) (q (q (ReplayFast.packedGroup 6 0x38943298f030f22388c43b8e070c5241243f38ba1063a14b424e878307a20efc3e3867d052a0a7c1508d9d1a362bf411f80f505151f1e0de891b11ad1e6e3c687911c461f9c5d0831d037a21dc703852d0f26388424e879b12ca020404e8095184a2bf415088750f8e1f243e587ad0f5e1ec43fa87e1109622840d1813e92cb17ec2f8845c92b71e343f38ba10f3e1e4c710878f1c4a17ec2f890530ca638243cd895b08b91e6e3c687e7174221dc703803700821e6c57e47e792be1e343c98e210f22388c43b8e070c5214b43c78e250f060f441e3896d12ca044c0878de5184a0d8c18b87130fce23cc13c87ad039a2db24b2c95f0f1a1e44711878f12ca38924b6c79f12be1e343c98e210f22388c3c78e251ae2195482989658d4625923cfc95f0f1a1e4c71087911c4621dc7038629093a1e3c71287830d3e25b430886470c121b0c3cf8d71053619541b3867d11aa1eb4487875d0b2a0464612479f92da18443c8878f0f2621dc32386090d861874328869f12be1e341e883cd078e05e40ec803704f21e7c4adc0810f1a1e4c71087911c4621dc70386290a5a12743c1831d0e2623d43d787e7037a1f24612809115fa0a8407947e781021e343c98e210f22388c43b8e070c5214b43c78e250f061f9c4ad865315fa0254704496d8d3e257c3c687931c421e4471188771c0e18a4296878f1c4a17ec2f890490caa194c6b88e0908ba020404a809d15fa30944ad831d062e2e844b2c1131bc9257e3c7878d1c4a1e447118e110d421e4c71088771c0e18a452185fb0bee17c41e6890d1c1211740408965122a414c32a8d71012a026c04e8afd184a257c18d831d1a362e84009896980a621f24b2c5f10bf61e343c78e250f26388443b8e07121a382422e80810f22388c3148a4307a20f3482486551ae2025404d809d15fa30944af831b063a0c5c68d8ba11bca076412a896380a6004a48ac7930f221e3c30886c10c12191a43bc78d0f2638843c78e2510ee3824486c653202121de3c687931c4221dc68d8915006e1e3c71285f7079a404432a8d710f362bf401f890c92c3189c2174877a022245401b878d0f22388c3c98e210f1e389452185fb0bee17c41e6865510ee35c43cd8afd08ba10bc2148081013602743138c2512c2256c3518de521be05e24b0c78d0f22388c52185231c320fe4009495b8f1e1e3471283690b2a1e4c71084a1054206fc3c88e230f060f4c4ad495f8f1e1e3471283690b2a1e4c71084a1054206fc3c88e230f060f4c350852912b71c4c47988f50f5a1ebc3fa87c9113e05fc07785e10292066c055803b192d256607987c912371ebc3f0814083471e3c3c68e250f0617a41e983bf0b2a0da42f0817f076a068c0a49310922b1e343c98e210f1e38942fd85f1202219543298d711c1211740408095013a2bf461281bf054216541b488750f8e1eb43fa818090ef1e343c88e230bee0f3418e8877121b21f45d048758102025457e81bf10e921de18d831d1a36019c5d04875894203ca410c02d00251fe62aa90328fd30a84250867c8fcf0da42ca87130eba1ee647987a39222243a3cfc11317411e6e2fd83d307a2025408547058d4214a42c687130d5b136c9db88f28d0f1ed43f345bb8f221e3c1e883cd0c1e1b0c31184f983b2093225cc901115110ae972827888171a6c1a882c687531814163434988ca40c219dc61505e71a4496a42698bf617dc00e842e835724043dc41a1a5ea07fa0c5d0291fca0f441e683c7077e00a40648f7d1e064dec2fb85e9079a0efc36684fb05ea14641838b9903fe2be4020817b902a4cac1f6417985560764125416387be102a097c4ab0851039e26e8180807b17a4244403b877e17a40d94003807a00e401d80e701d206fc0558017003200dc00a8003025e05e40b18309079a06ac0bd8b2716a202c40598b4916aa302c0c58b570d0e147429a854116b22d7c09684b9169a2d6c18f8b4b0d4a13e42c58b6316a5062e252895b079a070c2d1853b0bfe1724486417b835606fc07080ab064205ec179819f034202cc0c58965172221dc5d5418b865e0c84193830904d20cec1a483a90d5a2e645c68bd30a521a940c5835f16d60d5c12b8ba6875314d45a74349865e0c84193830917162e545e38bbf0f1214a4352844d03162e941af825716d10cee276812d0d5a2e545c38b9d0a521a9427c84a50f1216042c5887510422e4a134c32f06420c9c1e681c30b4614ec1348349094a2d3c2ff896d17322e345e985cf0f121c045ea844d0da20cec5d3434992d22f041a4801284d314ec2d1832f06420c9c1e681c309da04b45ca8963170e2e7425282690bfe2e6c2e7870117421b3c3828b8f06770cec0c190b51806004c119803485e70cbc1908327061206fc5998b2d165e2d043c4844d26aa0bcc59c85290d4a062c1af936885e70cbc5a0895901560bcc291801316760d261fc87a285e7168c1978b4106422cbc1938b2d079a0f0418481bf01c20cec1798b2906be0d4c0c5869f0d461d8c5a1433b8b460f040e1818f0fd2095c051417b864206ac0558b2b02f62d8419d80b1025a2dcc3cf8b7a867706ac5958b61064205ec1978327079a0f0418481bf16662cb45a08789089a4d5419d8b390a521a940c5835f16520d2429a8b3b097213e459e858b02ca0ea21a4c4a50ff209a459d84b91679) (q (ReplayFast.packedGroup 6 0x25a480886531dc239f45ef8d6b0c5222a2486c83f0bf617dc1e883cd16122ce459d8b35085e2d1c4b6803304a624344b4496d96122d1c59a8b39167620fc1e883cd14e225b4175825494e3004459c8b3516122d1c5a28b3b107e1e443c785f70bd20f4c1e883cd077e1b14274896d04aa094c10582070c2a00bc30781a30a2606d43458b43203125b62fd85f7085e1e344b4896d0ca629c48248b498c5634e25a3c7910f1e043c08686c4968b17ec2fb842f0f261e443c68bdb17ba29c45dc4b359612184459a4b438f261e345a28cd51d92049c5a14b458f261e443c686d302563b745a1c6531ef92cee3c7878d0bf617dc2f483d307a20f341df8b3b006200cc08481b510fa2c5c6718bdf168224549d683f91d723b3c05981291e6d2d063c7878d0f223b843c98edf0bf617dc2178e7d0c5201047804b3b8f1e1e343c88ee10f263b7c2fd85f7085224545388e7c967300ac0168b390c0618143c8878f0f1a17dc2f483cd077e0b8416186c5060e13a49534b3996122cd63488b34966f1e443c7878d1dc21b4c7674b358f221e3c36181190d812cbe32b8d90965b00341758615023a014c0f84b1b8f1e1e343c98edf0bf60f4c1e883c7021609e458b8d910112195c7974b09801a2c241708124961300343c8878d0bee17a41e683bf09d20b8408e8afd161200b42898b1b0c06181437e8b2b860e0b0a431c7930f1a218a58dc7910f1e1a443614b0987a20f341e383bf26f52bf61e883cd078e0efc015937a94e318a4806496d8f2217dc2fd84290f1a39ec5ee8d69008a3be24b4c7930f2219443c68edd17b6359c73c862f1153011478048638ca619646c7483f8f261e443c7878d14e222a457e8b1b015220fc308801310c61944324860925d21b0c360805102320282431c5fb0bee0f441e688630142245402b938b0495245630887930f221e3c48a8647023225b2469c7930f2217ec2fb83d1079a092c214861d0c8d20fe3c68b1b14e21e4474d801311a60c6c41f8d3e91a71e4c3c68e970f1e3a7480886551b0202a44b480911612128415081bf0306020457e86270f223a6c3c185e907a60efc4698e890a521a8416787131f4a37bc47a88fb021a1ebc3d98bbd0f921f9409e80ef032606c46604969963622a43c687931d2e1e3c74e8a71002602a40408afd0f223a6c3c185fb07a60f4462280a1037616541b481810fea218c3d68d3f0ca2211c14f8051021203240638dbd19820e3c18d83b491a72bf431387910f1a3a6c3c78e9d0f06043c08c8bbd1bde14c416748638bf60f4c1e883cd009e218c12542cf8d460d8c167871310662444479483f8f221e3474d85f7079a0c744b48bbc8f6f1a4495d40a996362bf431388a90f1a29c43c78e9d0f263a5c3c185f10bd20f4c1e883c7077e09e46c0829b0caa0d9c7738b2b161202a42508c450cfa063c46988dd0292004c3db87b3107e1f345968037005203c47be81b5069a330471c819f066d2cb658d88a90f261e3474b878f1d3a0f1c1e882791b0219545958b0914e2004c7978fc3079a3c0c0718f55005e092c7f2821f1a7d2cae3c683d1163629c42fd83d302164adc0834b29850e085a58dc8a90f1a1e3c74e87931d2e0f441e38b1b004609e46c08655003e3c0a3e7c7b50f9d2c6e0118037079a0f44454878d163634fc125800d0f1e3a743c98e970bf617c41e983c704f2042c6c08b090caa3cbc04280e3188a3d540c7828704b2058406b4b1b806e22a43c6878f1d3a1e4c74b85fb07a60f441e3802304f2042c6c08b090caa3f0c79781cf010a37bc08a8c4495fb22a43c8878d1d361e4c74b8b1b1a7e18ac7e08afd078e0f4413c8a710bd20f4c1df802300262cb40a48b2b1fc2087c780802916512cb64548afd0f1a29c41e383d104f2008c00987911d361e4c74b8b1b1a7e18ac2f483d3077e3e840c1834d014205a406381b496571e443c68e9b0f263a5c58d8d3f0c563e842f483d3077e00bc594cf7903623d440c98cc0963722a43c68afd07a20f3412a824d00560f1c13c801d14e2004a57ec8a90f1a29c43c88e9b0f1e3a743c98e9707a20f346c08655209218a43158e5b1a7e256c12a8a4380be004a502d2b10c0125b630486c292bf17ec2fb842e92b717ec2fb83d1079a015c656491b8066094a46cc74306a64c3a454c78d11520b746f748d58c261e4c3c8861d046e1922454c33b0f221e3474d878f1d3a1a8c80a48779152180243ac7f512221f7a431c02f02111f9e00e8278815305cc1308655010a02a479746518ca2180c32747c78c46415c17a8fe48d97236c43146c58d961814362479f87a20f3412682530f37008495b41a38f261e443c7878d0f0638947108e2310ee381c24e852d0c521f9c5d081bd063a1e6c6b8829b0caa19f446b87af0fc205040d180810f1a1f9c5d088771c0e17ec1e983d1006e01040858afc83471e343c98e2110ee381c24e87911c4618a43c78e250f3635c432a8783053619f446c87b11142212c46b87af0fc223543d687f50f3e414c3518de50fce2e8418e81bd12be14b408c813d034630923cdc78d0fce2e844af87931c421e4471188771c0e18a43c78e25148617ec1e983d1079a0f1c4ad86a31bca1e6c7048653209221d413c811b02321f1c00980a1006e01140848d1b005e05e243ac7930f22079c0ec86508f8f1e343c98e210f1e) (ReplayFast.packedGroup 6 0x1e4c3c680e1010a2de46c742d18d460c5c1684b7980420764089807292c700fc6b341818f1a1e4c2fd83d107a601340858181162925663c687930f1e3b7c1b4859500c50bae3c687930bf60f441e9804d02162c5403087ad03031fd43c78edf06d216542f88063010e1174054406383760602030c78d0f2606ec3c88edd0fbe01845ed8531063a04f2030c78d0f2625646fb88f315921e4476e83d1079a0f1c1df937b106e007c0898f811d760bac29480610636258c6b34061879a20dc0268f0f07a20efc1e3937b0f1a1e443c98edd0f061c4c0308b15010a09e46c7406180c2018c5844b759d921b4c0d149598f1e1e343c98edf0f223b74351804d0bf617c47c0891588ba22a247ac1bd0b2a2d6a469c7910f1a188418286970dfd206e46d881a8bb3008c13881ee8b1b1a3c360449b91ee1f82219c02300250ec642483b4809b008c026878d0f262dca1b3c3d1077e061a167c00d0f261e343c885e907a60f441e683bf006200cc0da82530496338430d861316f6191c7648c0302523ad40598f36833f00343c9878d0bd20f4c1df8c0300623ad477681b501663382026c78d0f221e4c76e804d17b60c7429880810f1e3b7c1e683c7033e0ec41b4836306ce31546fb8d8f03060ecc048883f162a126c3f28037008200fc73c8d6712b605e40ec863d0066234a0cfc78d0f221e4c76e804d17b60c7429880810f1e3b7c3c183d3059e17642ca858d0b22315475d883f0306046404e80931bee363c58a86a3053210cc01d8ce1033e1c4c31387e5008200fc73c895b1acd1f960de89588e0b1f8447b87c8833f06f447a88fb0f5e1ecc3e488490fca03bc1da819f027910ce3c7878d0f263b7c3c88edd023237dc3518bdb0bee00c4014802f025e243c73c891500823c12167c78d0f221e4c76e804d17b60c742988783086600c4014802f121e189c16787110e261b3434f890d16f10b3e3c687910f263b740268bdb063a14c40de80810f1e3b7c3c185f70bd20f4c1df88f311f61eb43d987f50fca2d6c09e8c55030606c467081291d92144c25b8705059e2d5e75d81191bed243e2fd85f707a20f34129842d12d124363c9878d0bee17a41e683bf0a320c1c2decec90256068a219c78d0f221e4c76e804d17b614c40de80810f0617ec2fb85f10bd20f4c1df81b519c216f4486890f02523b245bd84830a263ad45b88b7509823b5422a883f08662d5c81b8f4d01ce218c0598c5501222c525bac00d009a1e3c3c687931dbe1e4476e8ebb023e1a840c18fa503263d625b8c5fb0be21154454490f8f1a1e443c98edd009a2f6c18e8531037a02043c78edf0f0617c42f48f73027a2de43ef869f0f5a1fd44878b5b0eb2315439381830af63d8c2aa8ed4921b1e343c985e9077e0f4c0da8ce10f223b740268bdb063a14c40de878f1dbe1e0c4868b751d9204a479b813d0fbe1f843d687af16e2212462a8183013a024c7b18d8f162a066414c83b496eb1e343c985e9077e0f4c0da8ce10f223b740268bdb063a14c43c185f716f6144c28c84b70d9a2dd434f84e90e1e1ab475d4b758bd21e343c9804d17b60efc1e981b519c22dec2fd8b75007a1f5a5bdc7930f1a17ec1e983d107fa00b41fc8eb5021239e458a804101663bb2486c78d0f2617a41df83d3036a33840268bdb159224345bc81291d92110c3c6879315920ff45ba844496f31e343c887931dba01345ed831d0a6206f4040878f1dbe3e0409e86a10d461f7c75d8df70f5a04643fa8b5b18a92dd63c687930bd20efc1e981b519c21e3c76f87911dba17dc28984c10ade3aec3508fa51eb2064c7c045bd8f1a1e4c2f483bf07a606d4670878f1dbe1e4476e85fb0bee16cc2de85b91daa3ad476483fd0a26120c260856f087e3aec48686a11f4a066c7ac4b739592004a41bc78f0f1a1e4c76f87911dba1a843518ebb022637da330c91d106d01361e883cd078e0efc9bd801d01021e4c3c6878f1dbe2b243c88edd0026014c02a8b4b009a00a46b386511612338458a831b1dca3de47a8829d033e064c3308fa10306315226ec4dd02fd2dc62fd85f10fea2d6c5b7c08108b92db68158f810f261e342fb85e92086144c5b5c4f51d912da618e870f028223ec5b2c8a50fc92d8e812846520692d866d98dcb07ce375a5afc02f00252d6e1b4818096af1e4c3c68499091e3ad25aacef91ff2103c8064b538f6606f43f2814096933fa47c083cd077e0c1c82e82f503452c263c9878d169218a45844b498f261e345a48e78969f17ec1e983d10196041a3e5c7e111ee227a3d8c7b10f952d2e2fb85e907a60f341df887d005206d244bc7b5112d1ff648e87fc91cb241447248a99152181c3db47a18f42002a454c8a9003e24340094b458c2a1b0a5a1c01f00252cbe814904109e6415a454c8a9168617dc2fd8429107e3be47fc900d081e2cbc8084b438bee17ec21487930f221e3c30886510c8e234c30492d2965f1e4c3c7878d1cfa194c73c48a9915218443db48638f261e3c3c68863165e3b7a59dc11b00252ce61e883c704f2218c58d47b78f221e3c3db4b3582162c52454c90d107e0f441e683c7077e4dec4544b098c5e359a538c61503e125b69728254915317ec2fb842f07be1e443c785e907a20f34454825504a60bac30a86230d8a1b0c20484e90d161452454c5fb0bee10bc3c8878f0f1a))) (q (ReplayFast.packedGroup 6 0x121a0bec5fb0be21152068c0d1107d044e3c7878d166e044c76741738d16183a08dc61b085d044e0958f848223188c30d8fe101db19dc7f2405180a2314461b815717f901460288cab029e3942075c623051502a61ef847b088d01be3da880080a3054c0a68cdc809b1e4c3c68ac900de007c410878d0f2601bc00f8ac900261e343c887931dba014462a80a9009a2d1c5ed81bd00de00dc3c1853116d21b342fb85e9079a0efc01583070a322dd2026c06f015217c402683c707a61e343c9805118aa063c2fd85e907a20efc0758029005a041c7ac8b6d036a2c5467080b31d6a120c1a6856f02e103ae3c6879300de007c5b9406f809a17c403785fb08b901be3c687930bf60f441e9804d02162c5405485f7079a22a4782806f1ace00fc43e8bda81531e343c9805118aa1e3c76f87911dba1a843518b5680df1e343c985fb07a20f4c026810b162a01bc3c78edf0f223b740548df70d4622a480a406f907e01343c9878d1b1e218c9804051809a1e3c3c687931dbe1e4476e85fb07a60f441e683c7077e01bc085937b162a2f6c028883f010e3bac01f8d6711523cc43518df7015203464318f2e81530f441e3938480a317ec02680510be21162037c78f0f1a1e4c76f83690b2a1e4476e803701523aec06880eb17b614c403740eb81a201443c7878d0f263b7c1b48595037601343c88edd0f0617ec2f883d1078e20dc0898df702fa1fdc3fd87af0f6620d448b82d10eba073413c8b5a81a301443c9878d0bd20f4c1df8149036233840a78ed50f722f6c41b8b71202902a6028878f0f1a1e4c76f83690b2a1e4476e87830be217a41e983bf0d4214a40548149036233840a78ed50af615dc39384b70eb2244c3d780ec81531e343c887931dba14a43c78edf0d420da42ca81bb02fa04443fb406f83760c740a0887502f901463c687910f263b740548ebb0a521e3c76f86a100a201bc0a483690b2a06ec0b98ac90f06007c0be8013023e1fd402980550f5a359c58488f306361c4a054c06f0f261e340688ed50ade01342fd85f70be20baa028c7930f1a01bc0758ebb07a20efc1e383cd00a24dec0688ed50ade2b243c880a90c0a182408d896909b6191c4b6411b8f261e34037814901d63aec05487911dba0f441df83c7079a01449bd8bdb063a14c40688ed50ade1e3c76f83690b2a06ec3c185f70bd205f43fa87ad11e6257c31387130e221a8c3668df70a2a0ae42de40eb8f1a1e443c98edd07a20efc1e383cd26f62f6c18e85310bf60f4c026810b162a1e3c76f81bb0f0617dc35081810f5a1f7c47981410e260104313842f1cf102a63c6879307a20efc1e383cd00a24dec5ed85fb07a601340858b1500de034476a856f159217dc2f4811b0026136c054803f1ace256c16786370a2603ac764812919c102a63c687930bf60f441e9804d02162c542fb8eeb033e021c09780a889b71e343c983d1077e0f1c1e6937b17b617ec1e9804d02162c542fb85e91cf225a402082cf1dfe144c5b58efa82371e343c983d1077e0f1c1e6937b17b617ec1e9804d02162c5403780d11daa15bc08d8e7900823be2215c5f70bd21454289861f080d046e3c8878f0bf617dc2f8842f09d6046c30886c281a3151c06840eb8bd20efc1e981b50f261e443c685f7169600c40178bdb0a261bf448640d180de05cc02687930f1a2b242f483d307a20f1c1df87d702d606d406a80d10856096a037c04d0f261e342f483d3077e06c4670806f1daa053c2d98f1309b62f6c3c687910f263b7418e85310f1e3b7c1b48595037601343c185fb07a60f440be87f50f5a1f7c44e81410bc200dc0758b3489b71e343c983bf0bd20f4c0d88ce1029e01342fd85f1108d01be3c68793009a17ec2f8806f09b62f6c423c837122a3e9226dc78d0f261e4476e806f0f1e3b7c3dc8ebb0d423e9417086c481db221c26d406f8f1a1e4c56480ed00de004a3dcc78d0f260efc2f4805107a606c4670878f1dbe1e4476e87830bee17c4298831d02523b2426085150af21b3439387b90d3e13aa3dcc3690b2a1d643dc870e82231ebc44384de81db1e343c983bf0bd201441e981b119c2065c0ca81111d761e343c887931dba14a43c78edf06d216540dd804d0f0617ec1e983d1079a0f1c1df801f02164dec0c08b1517b61eb418e87df108e22740a083b501da1782088c78d0f260efc2f483d30362338402685fb0bee17c40888bdb02523b2426082eb922a13aa037c78d0f260efc2f4805107a606c46708193009a2b241e883cd078e0bac037883f08862d3c58a80871e1a00a4017937b1dd6092c4b18bda85d701440c981730bee0f34175888510fa20dc5968f58910b00349c442eb8f261e3456483d1079a0f1c1df8029006200bc9bd8bdb121e04a4093890d0c263b240d186190de6183a037c04d12c90186068803a80a301843d687f512b23df43c68793009a0f1c1e8805104f2363c1328f6680a301342fd85f108ba01bc1758021107e014403087ad0fea2562028c7930f1a2b240438b1500a2004a037c0610f5a22143c7878d0f263b7c2ca87911dba39e4296806f1d761a8426f4b5b88b220ce431883e80df0bac01081cd00c21eb441987f50f1e1e343c98edf06d216540dd804d15921e4476e85fb07a60f445ad82d11bee2de458a8107005201bc11a82490f3d01be089806e96f3) (q (ReplayFast.packedGroup 6 0x1e96300800b0f4a22c25c9cb89172a40b25c4cb9317112e860e59304973f3adc6e38b9d8cce3ac2596c7930f1a2cb46e04b9b84f606825ccce0b172f1b447524b95a636408a5b8cb0916e2199c5c34b9389e613ec7ba4b878f262e1a5c7cb3b05852e3658487930f222b5c3958d271ca618bc7164ad78f261e443c78ad697172de45bd867097071e4c3c781f70cce35943948d5a968f2e0c58487290ed62d1c59b4b89a63e41125c3cd531d8a39a25c2c5e90bee14647af8f511eb63d2479b876b09f62dca5c1cb8316121dac5a3d0451f0a13d48164b098f221e340268b09168e18b473d4b838f262dcc3b5902d208a0f6425f887b120a21541f783ed0cca3b146a94b818e6e4d6425f4b6196e21e4c3c68b7f16fa117c1f38b610cca36ba5bfcf6909ea3f725bec3d903fe204c40a88991086216c46883eb0ce218a43168d6296e31e4c3c88b7096f718ac3168db096f31e3c3c68cfb19f21ca46794b759bb633d43178dae96e71e443c6804d1d9a18ac6ac4b719baa33c43158dd296db18241634b6b87a617a41df847b006206c406f4b6987b20fbc0058855120a1e6202cc05902152d6e3c9879116b6387c701862b1c092d6e3c987911a2e34643148d0c96af4bd40fe4b4f9c2a344c3158e169697351c6a486291a592d1e3c8878d161235a25a0c76b0ce520d63c8878d10692ce63c987911b8e37143148da6966f1e3c6ab8ec51cd92cd62f485f70a321e4c3c6906320620d247c484fb165b3aa43338ea2906b20d459686d10d9e3662596c78d0f2220d40d186d31bad231e48288c6963718a46aa4b179d821cac7614b159166180257ec02100252bd608a816895af3b6c6b2862f1ced2b262fd85f7084d1cb6397872d022525b630483cd077e25a618382c692c71194814495f8f1e20fc71b87291c6525663c68a230c0124563328af50166320a489c66b0cd20132487c8ad257924360e5934491e71e341e883bf1e763d7c23285551e92188c30f828b1eb61dac02686691bb1235e3c9878d199a331c3338c7e915318a475648979d223a3c32a8d7e910b180495883ea90eb20fc3c9878f1d0219946be86551d091f0e6d38e630cce397a039c193018a002c96e87c280c30f4c030407180e60034038486383760c640a046af8d5e1ae4307467d8f160a7c316867c908f0ab408348378b8a1e0241acd9b25b63752410c1430245200625a82b502111fee1be87648fef12ac2cc85fe8feb12cc08347e98d7a16843b147e18f1e0cac35987208fbf1a5c267475b86d21d6a3e5c3c9077203aa2acc1bb0b66053c09681a50ab2225c40047b98a4a04a409e45bd8d1e0f8c27484cc88df0c7429885e10f9604f2089c11308de00a43c7878d0f7111be3c6878f0bf60f441e987df02162c5c0df87911dc217dc1e6814717be0c74298846f11ee1f842de8e7d008205022dec78d0f1e0f4c1e685f7028e2f7c23788f70fc217ec1e887df02162c5c3c88ee10a620c740df85bd1ad600fc0a045bd8f1a1e3c2fd87df0bee10a4089803115ae4b9401885fb07a20f4c08585e9079a0f1c1df824b050e035c0d8834d04f20962237c78d0f1e17ec1e883d30fbe042c58b8b410c4e013425082a1037e044c05587830bee17c43e488d701e21fa4020803f1cfa35ac22e84291d3a16f40188b3903b611ba3efc78f0f1a2b5c01180130046044c3c7878d0f261e442fd85f707a20f34018802f085239f45aa86510496184c3e6c27105ba07ca31bc6930e8516f63c6878f1d3a364404480d082f705ec0fe42eb850e097a168c61f0b79044e0898f46830f13ac091411385d60f4c2fb83cd030e0b4421181470f1a1e3c2fd83d107a60bac0c382d10846042458b86370bee17a41e683bf17be1f3477c803f1ad6092c46981b50a2a338c08980b11c4a08046f047cd8f1e1e345ef878d0f1e17ec1e883d305d6061c168842302122c5c2f483cd077e06d467180b10166378475c83f11d9e14a409481131de2389401f8307040235aa3dac02302450b460c3863705d61e3c3c687911dc201341e985e907a20f341df900d0c5635ac12a806500ce2c5c5ef81b519c602c40598de11d724a5c1f882d0830f1ed40c347b995ae2d0a0c3c1870f1e1e3456b8b431df11ed63c7878d1cfa0f4c2fd85f707a20f3401b8109162e01040a38bde8f673d647a8870b1eb51ebe34e860e8a531a5429447ad863608ba31bc1870f1e1e3456b92e48b7b1a5495f42eb8c6e1e343c785fb0b7a17dc21487ad1cfa2d5446a82ea8f5b17ec3c7878d0be2117458d8e9c8c6f061c3c7878d15ae10ca237c78f0f1a11ba175c5fb0bd20f441df82ea8b7b007c3c7878d030e11be56b8012830f17a41df8187005600b42fd83d105d7122414585bc830f1e3c3c6846f1cfa0f4c2fd85f70bd20f441e683bf02122c5c0c38033028e06d45ef8ce300823bb4058828b1bc1061e17585fb07a211bc3c987910bd20efc3288489030e16f63c7878d1d7201343348de085d71e343c782eb08df16f43c7878d08de3ae226dc8a50f9911be006878f0f1a01343c885f70bd20f441df86691bc20a2c57e820d005600cc5ef8e2508de136a2dec5fb0bd20fd424440ef8542128407745298f221e3430c86fc89b7146408944839ef213d481f42eb96aa39f2168ce250e02044a167c68b0c221864307419f8c6e183a0c0c5fb0bd2) (ReplayFast.packedGroup 6 0x2c247cc90310f2217ec2f885e90af612048108555176219944548e5c87d30fa480e485783ee215a1f4c3d9176e120c03086190c12180c3c8878f07d2151c5b186fb09822db4360833316aa41247f0904b03962cda5aac7910c0618243c786c11592182c3cf8b550f22180c304878f0d820ccc1ec81cb20222cdc80a4b6387b218643c8878d0e020bb44b28fe103962e6c2a386190c12097c199929b2096412459bc74d0c021cd49ab88ac92cb1864564860b0f3e259459b860925362d567f48fe50cee1d3456b4b379592182c3cf8bac92cb1864564860b0f3e1e343c8870105da0f640e58b9b03962c243c687910e020bb4304825f253625945ba866516f92596584866715ae40443a6901487d30f64030861909062b24305879f0fbe13b45b187d7088a117c59b827b01a6004c4b2801d16aa0fa442b88e9119240343f99010966f182c22287d708be0efc2f483d303620f6430c8791078e096c1d98b831fc20fbc42b88e911922e2c5848667166e2ec25c1c7d708be2eca5bcc1cb25652dc65848b8316b52d8e24180610c161f7c276861915921e7c5b88bb316c62c243328bb10e522b5a5b8cfe11f223f6c7f285550cee2ec2241c0610c32182c2f885e90af2120c818902520463e642a9879f15922ec45b0c6772051120e2f485f10af2018430c860b0f3e120c7f8904716c213d47c44b618c32414456485f70bd2144c58487910f1a1c045c382ed0cce199443744838bee17a42898482969319dc755496d96f22dec5ba48d196122d6c3338b8317623f742a98f908f6f023413c44838c322b24305879f0f221e3438082ed0f6e1f5c222845f11a2097c419827b16fe120c4b68bab171a1cb43148ba291a31e343c8870105da0f6430c8609056e4a6c4688b7f0396120c5cd81cb077e17a41e981b1078e096c5be83b30f221e345a48b710cce044c5848ed916c237d25b8c7930f221e3c7698bb11be23b445b0c6a320952d2659b8b091f42154c81f4b378f261e3c333872915ae337c629814f1f4123463c687910e020bb430c87c304f621bc7f08fe50cee2e1a437c3d9265a4a723e1c7930f1a2dc47d0903f0aa6374476186671d791ede1df85e907a606c42fd8481166e2dfc0e587c304f61edc94e881510862344409889910de0f643c8896d177219c4314862d1a911f0e2fd85e909022d243e18b6312262d823e1c7930f1a1f0a59bc5fb0bd2120458b8b8916c62cdc5848ec50e5235425c4c78f0f1a3a9c75487291d412d2606f802916a92c5e3c7878d1cde399c3948e6c92db0f6499a929c90671e3c3c68b170e5a39243948e468f6f119481984f51ee507de47488c88317154475041478ed6154c27b8ec280c30184068c34d12d901862fb85e9169214443c685f10af20184818902d20463e643b5855326363b0a030c5e90be22d242bc80610c4a182c2fd80d10fae11140698bc108b903465a48061177e0f642f485f10af218942fb85110c0617ec240814712da095c0688bc10f6e062a068c78d07a617ec2f883c7031e1164419876b08ca361462380d1011620fa0a3d03b208a11942a78b891d4101865a4825f06660d340309031205a3f5c8118f990ed6072c1ee8553176901865a4825f069a18942f485f10af2096c2fb85110c162efc5e38061028e1dac5e286090f1a0f341df8029060e2e241618835034605e40fb8d58828f1e345d340618fae0f641e985f7079a0efc7d390450aa62e540148061060e2e247c2814719a2384c0938bce972b3fb40e5860b00262f0400a8b94978f17dc2f485110bf60f341df848117760c1c5c4883512262cb25ddc7930f1a40ec82284650a9e2eea5dfc3d90bd217c42bc8ff120c6411c0e584f3171e2efc3eb4b8f971e0d2481e4ba38c5a35725c7d063208e3ea481e855126312d2630586090be217a45d184cb099e2f1c4b6834d0af61e4c312860b0c121e442fb83d1079a0efc5c7802901a60c1c22182c3025e194416e824a831709ec3b5811316921d347f281cb03152e3e3058609079a0efc1838b8e978f18945e68bc6978b004c5e08bc4979b182412d8625079a0efc0148307058605e49744bcb8ed61cda5e4c653107d2f1e5e0860b178d20ce81d90370ed620ca5e3c01304b62f161e883c704f2076c01092e89787079413c4bc18c16004c1e883cd003a009412592e8977f117c9594bbd843a19425dccfa1206a01fc2aa843c976f17ec2f483d1077e3d7c7a18f49176e186414584891ea2097c1a68f3b177a151c5dc83330c323d441ec81cb0f261e443c6870105da180445588ad120a23a442a880d120e07fc0fe87371226199c1f5862f1d612ef630587930f1a111c7a684650aaa2eee9548dc2977313b412f833307b2072c3c987910a8e180445588ad120a23a442a880d120e0fbc1f68737122619946ed862f03f52ede7a48f5f0f1a17ec2f483d1077e3d6c5d18bb71e9e13cc14584890ed62cb44898dd6962f1e3c3c68b171c812ede7af8ba31eb63d241ec8f430396182c30483d1077e133c2a3828b04be1dac1998bb58e6e4ab4483405980460f4c2fd83d100b12ece0e583d925652ec63c987911ce23b443178d5a96eb1e4c3c88b74975b03b45c64ba587b22e925d5c60b0f221e7c5648d27171a18b43158e2e974f3f747c8876b09e6154c7614ba5839606825d1c5e90bee14625cacf3500ee))))) (q (q (q (ReplayFast.packedGroup 6 0x76c016840500ce061a5c3c7910f1a244c13e8fe11fda3fc43b5804d1d6e18ac6a54b5592b2016405580610c460efc1e8828b04be187c30d85f10bd24c241a685790fae2e9c13e8b8708d240d481e903b0ed61fe45aa4ba79fc23fb47ee8fdb1fe2153c3b58b5492b3016405580610c460efc1e8828b04b6186c30583cd07e60ffc4ac824d03b6004a4acc0590156018431183bf07a20a2c5bd84ed0c3e186c5cc81cb04fa2dd4826883505da07fc984881520a2210c3b588b312b12e667f08fed16121dac1788ff096f7018430f85f70bd214545cc80590156018431183bf07a20a2c3c9878d12262dea5ccc06117320f44311861b079a09343058ba384a62bf60168afc9733016405580610c460efc1e8828b0c3e17dc2f48b990a2a2cb25ccc0590156188c1df83d10516187c30d878d07e60fec25c8fe1209a09f46eb876b2612414257bcaf7016632125c6c46d20492dae3c987910f1e1e3471d8ea31d523a947538d430c561cac8284b4997323aa2030cb6b0c12018498485f70bd22dac31085110bf6016405584890c3a1e4c2f8834d0af21f5c5b68b9b1746095c5c68b8b115e2cbc3fc8b48971b2df45c6905a974717dc2f485110f1e1e345968dcb1b92370c39488ae973717a42f885790bee14443c9878d04f62cb445787f925512dd63c88b7496971e4c3c88b4a969f1e4c3c88b4e972b15cc3a048afa06222bc831480390063fb25c6c7930f1e3a8c75386551b052e2e812904d09e640fa5bfc46d1fad2dee6e986651bad2dae2f485f70a2601645b585e90bf602ac24485f126120efc1e8828b04be0d342bc87d716da18243c8878d0e024a6c5bd82b716fe370c6ca87f920bd2dfe5bf827d1fad2dfe13e8b7e970f17a42f885790f261e446e28dc71b8633bc3fc862b20a12dee2f485fb015612245b68b2c96eb2dd45bd8cf70c5233b25b5cb6b205a016405585fb0be217a41e883bf2612418c244828b04be0d342bc87d717752e0e1a682c696fb1e3c3c685f10bd23aa47538b890e5615e41a68e3a90073f5c2798fdc89731e4440184b896d717dc2f4851100b202ac1e883bf26120a2c12f834d16d52dc63b5874d02252db6234846d20412dae2f485f10af202ac1df83d105160f34183814704fa20d25b1c78f0f1a4bba5aec74d20552cee17a8f75266e3d8a58dcfd705ea3dba4b6caf901623242457c4f3208d21fe7f882f51f11200e3c88b871d8a2c6a3dbd02520a23e8499b903e80b318243c7878d25de0162361c3d907d5120e00f825480b30164310861d0d863d7c7a88f5b0ed6120c02646c380b2182c1e985e907a20f1c1df8287005e096c12f8013069a06c406b80270f6d12e65c38e6b0c5634c2088c3d91ff103460eb86010972200a030c25f041e0b1a02cc6090f1e1e3497780610c1617c42f486c301a215ec02c81111ebe11ec221860b0062004c1e985fb0be217a41df81b101b2023c22e40598d8617c42f4806101a215ec30f861b0c160f341df8f5b1fda1e7c23d8b6b060e182c01880130c3e186c82686090c061e4c1e985e9077e0b1c12b932320ae19dc0d88f851a2e31b406c812700b22d72088c0610ed604423e3cf51090719dc7aa41118c3e0f341df8307009a186c0d1811105ea120c33b8f7881a3187c06846c380c2187c30d860b0c120f341df80d10d86133c1fb840100260c1c16188af0f8e3fc4828906310fe3e223e3c0610c16182426783f70c3e0f341df830707f6111c30d88f3209a3e9c81d8f8516b615545d886770f8d23ce3b581a316123f8417a8f78915f0f441e681df049921fe17a8b5a8d87018430f80d10c361e443c686c30fae0fcc23d8f5f1ea23d6c7a78f3b0ed6154c0268ed90c5239d2361c0610c3e034430d860b0c121e441e883cd078e0efc4578f5f1fe241448318fa9208e40f4018879f039615440098b55002a2cec5b186c3056e09740f28fcb0442357443f896c8d87182430187910f1e1b0c82f870b1be64bfc76b48af80c2187c068861b0c161e443c787f911e63d6c8268fed208a00c43cf81cb07ba004c5aa8015115e41744b283330e561f7c6af862b1dad22be0e58609067622bc7e34965966e415a479c76b00c2186c30587f911e61e7c4b28b55207d23ce3c685fb0bd2121c7a688f31d5d25963b5861b0c161e34018879f00262d546b08fe112ca2db415b825d03ca3f0410f801f1e012db63c68ab50226182430187910f1e1b0c6fa92ff209525963c6876b156e182416381a3066625945c047f996da1fe47cf4b6d8aa6153c7ce4b638f261e4470e8e1b0c5634525aac7910f1a013476c862b1ac12cee3c987910daa1b4475f8ed11aba0fdc3168e7292db1c2c82f49658f221e343b586d31db1051e2f485f70a2a1e347f88f911fda3da40a38fdc8fbf1e4c3c7804d1da61cac72544838c3e1f1c7be40618c121e3c3c692ef00c10fa6276930480c32edc030861907d20d342418b552061120e80e8bb700c20fa430c900d069a2db437d896487d32edc03086190c16182430187930f221e3c241879f15920fa48188fd7204a072c45487df0a8e2d541998b3b09821b044b64b559592182c3cf902516c22e3259dc5470c32409430487930f1e0ccc94d896da05640a459b874d0cee2b023efc619204a2b2430586090fbe13343eb86fb05862dc44b680d3167525b63c8896c9153) (ReplayFast.packedGroup 6 0x7d40e583d1079a0ccc1a68f990aaa2b24454824d067640ac59b9028920f1c9c1f5479f807a18143c8878d00761e7c37f82ed253e072c483834d25ed241e01e86050f221e3401d879f0dfa17a437f84ed05da4a7c2fd848103962b244b181a1922606823cfc03d0c0a07d43cf890692c718140fa81cb07de215442d8905113221a44098bb9110a08741f981fd05da0b0a483c03d0c0a181c2f887270bd215ec2fb8519099e17a42fb85190be21c9c2bd85fb09021e4c3c687f917262e2476186651d7918de1a9878f0f1a18da01ec03d00761e443c685f70bd21a5c37e851307c6183a468c74d209500f601e83e300761eba3cfc3cd077e2d2a1f5d02d204a40c45b080598ed6013201ec1f50bf617dc01e84270c1a0f341df820b169617c42f483e10aea1e3402c902d20621dac3fc8ab880b317c42f483e10aea17ec24085f70a222e3c3fc8a5b14fa0f9c54b403d841600f42fb85e90a2207d41e883cd077e097c145879f060e2e4c02c85e903ea00f412f83bf07a20a2c3cf85f70a222b244798b472099025e1e883c701a603540098169012e2f0a0efc3cd077e05c40b780cf00260c1c08a82be807b00ec30787910f1a17c42f4820b069a1a442bc803d205a40948188f99204640ac3b5870b0aa63b6201ec5e90be2082c1a685790bee14440fa85fb007a0fac223825b08be122413d879f15922e4c25c81df20990fae01e820b069a00ec30782bb057a1a44199806103ea072c1e883bf171e2c2c3fc827b05161e7c0f68601115622b448288e9101a241c0fd8735259a4b143a68b2f12c62eca01ec5e90be2082c1a685790076183c15e806103ea17ec12b8b3b120a2154585844708be00f41f583ef0f3e10345c588af11a22dd259dc8ab00c24ad2585c5e90be215e42fb85110bf612045c78bbb106a244c5cd42f380761e443c685f70bd20bca580c5f70bd218145bf4af9917a4a72572c1b502e125a61e683bf0c0a25a24b6c11902dd07467dc822103fe4cbc0e847c591321f1243fc03b0f261e442fd85f707a20f34125864f8852193a241c4fb07dd0fce1e883cd03c20932179c697254d082e3c7878d2615077e4378b3b10fd01861ec83dd20450166831905110fe2d3a02bcc9101662be201dc3f30c1618241e883cd00761874105820900260b0c0ef848280770fcc30583d1079a00ec30d8ba3049900ee02c80ab077e0f44145825b0c1617a42fd848900ae2db42218d290076097c1a68bac80af00ec02c80ab077e0f44145825b0bd217ec24483f3043a282c504806100ae18649a28fec80af016405583bf07a20a2c1f9860b0c060f34126825305e607640ed8d950026412c02b8b3880c300ec02c80ab077e0f441458ae48077244c1e9805901560efc1e8828b04be0d3401d825b0bd217ec24483f30c161e4c3c883cd00c22c3c30c824d04a609c40ed8107002625b402b8b0104fa3f82580cb8701622c043148b0a970f331c3148cae961f09f47f64061877e0f34366830700c12c3666680b1161d25b666480b11619018602c80ab077e0f44145825b0c1617a42fd8489261217c412f834d0d9a01842bd84431a520f4c01d85f70a322d543c8878d12da2e5c754406180c2182c30485f70bd22dfe28c84ce96ab1e443c68b5525ae068a5aac6cf0daa383a572c5e90bf601640558489079a0efc3668307176d2b7e08b801287e70fcc31185e90bf6016405584890c4218745bf8adf209a40b4236888495bf4c241f986230bd217ec02c80ab0912187456f9025171a41443b58ae504f6083c33981a3119e4ccc5aa4ae580b2188c30e8b8d0bd217ec05584890f1a0f4c12f834d00763e845e08ccc95bf0fcc5bf86230bd218842fb8b0915be083c5ad86d50a3212e256fc3d300b202ac305806107e6188c2f485fb091222145b68bbf0076110c3c9825b16ea34a405a80bd15da2b943168ade96ff188c30e8ac887e7016405583d1077e0a2c1f94afb992a02cc57d4b5587b21e443c692d907dd2d2e1a68968960b1c2c36d4959996e02cc58248858f262d2c442862f0c56397a442c7930f223ac43168e608b772c242fb85e9079a0efc28c830716aa12e21f9c06100b202ac30587930f221e341e9825b170e221430d861f1fda413413e8b7507e62564234903b08862efc694803b122a16ea442cb8700b202ac2fd85e9175622147f6861909122dfc4ac8fe0910b01640e58bab170e097c3c98791069a2f1430c8651205a10341ec846d11092f162f485fb00b202ac24483d300762b245ba8b8d1f42235c5e0c1931ef12eb61e98059015600ec3c9878d08da24547cc8f6f032632125c3c061170e2eb45e292f117812f1636683cd077e0c1a5e0c61b106a0fdc5ba88f320a12efe2b78446976f365c3c8878d1b961b446e34bad970e1b341e683bf060e1b342fb85e90a3220d25c3cb870c362eae2f485fb00b202ac244825f07a60d3401d8bab16fe2eb25d3c5fb0be22e66138845c970f1b3412f805901560f4c5d38bab12262e645c3835300762eb67c888d703263da25ccc3f317312eae13e8058974f1b343124b7b8f1e1e342b6874091d723344754909919a24225aac6d516b525663c9879119de371c3158dc48b7701346ef862b19f501865bd84ed00b202ac0308623077e0f44145861b0c16182430185f70be20f3412d895916aa093412985bb03b2)) (q (ReplayFast.packedGroup 6 0xd3440183ef11ae215442d8905113222ac409864f25e63da40c98f908c9f4ad47a141478416051a103c07d2641051e03085e90bf6051c24486bf07c600f401d87930f2217dc2f887c3088611744148023002600ac103864e905300f403083e30be217ec3e185e9028e1224221845d0d7e1e4c3c885f70046004c01584290a321944101851120311f0e030869d028e0f8c1e985f70be217a41df87c3058a14640da84cb0232133c0b4857a828f00f435f806107c6051a35fc06107c600f401d86bf206240b43b5869d0226183c40ac61116ba40a235fc06107c600f401d83d30bf617dc2f483d1079a0efc34e860f0c2625a443f834d003e004c28c8307036200a4244828b0a223d6c7d38f85161e11b40c98c7e8a2307a4489883487d71a3c3074349923a20a20efc0291685018610582f300c240c401e878d07a617ec2fb85e9077e40b4288876b022601341a481df07c2051c2448f49088640a432a8b93036a361c7548cd51a5202cc589414780760f4c2fd83d1028d0d260309031205a1dac81683cd077e0c1c58d81a283bf0184818902d0ed617dc2f4851120461e342f890210aea153c5c98ec280c30bcc030418b80461172030c03d03be23542f485fb00c212241e985f107a20f1c1df818b07c2110c2238579069a097413c809d036a05a20c5c5e907a617c41df85750d7e062c1a68ae483bf01841df83d1051617a42fd84890be2077c1f0844703a2097a0efc061077e0f4414585e90bf612242fb85110d7e22bc4018b2c80c300f401d83d30bf60f440ef83e100c2051e143802f05d6096c10b8349047e004c06b808d021501860ef83e10bd200f401d87930f2217c41e683bf00c2111c2bc834d04ba25a418386470c920afc0bc80978052290a030c1df08be01841f083cd077e0d3412f825d060e025c15f40618bd217c42bc806117262de40a341df8bf617a424081df05d61edc1a4c3d30bd20efc40a41df8be217a42ba85fb090217dc28886bf115e40f40c58349069a2cb453b81de81db0ccc130825c807b03b401e8fd70416234c1f54815869a06c23dbc287005e037a076c0ed11a61eda3e3c34d04bd1ede01e8fd286771e4c3c781c91f620cec7f48fe50e9a19dc55f45bb8a9e4c5a076c5bb07c203b401e803b0bf617dc2f4820b20c641447f887b70d3a183c3e384891ebe11b4564851910291ede01e80ed04163fc42dd85fb0bd21edc2448f5f08da22ca3dbc20b07c200ec143825f0f6e1f1c307481583d21e4c3c88885102a08045968b390d9e2e72459c5f70bd214443c9879120c6414445781e91d4a2cb4751862b0402350a0c5c5fb0bd2120481e8349031516ee01e80ed0b7617ec2f484810bee082c831903d11660d2434e87c3058e14647c48b3509f637041008b6a916703b41059063007a16ec2fd85e9090217dc28888b3100622bc596818b03d208041a68b6a831717a42f885770bee144481e9047115e062c7d448b38bee17a428885fb09020a1c178903d115e0d2459645bb84163fc20f4cb550f221e345a440ed81da07a41f1803b0bf617dc2f4869d0c1e1f1c2448519159216ec459846d1e8d16ee8268f790ed613ec2dd48b3902a22a63b59018902b1e443c6804d1d6e18a473147c780760a1c017825f042e0d343e340ed807a3f847f6876b01da0132401cb6d08ca3d323e3c3d30bd20f441e683bf050e00bc12d801303ba06c412a805b01ad1f0e34e83e30bee17c42f4834d0af62dfa2ddc78d009a3aa423687c683d32e4c01d85bb0d7e0f840f4860f0bee17a428887270bf61f0c12f8287058e12241008b7d08da2e123e1c3e10e4e17ec2f885e907a20f1c1a685790fae11142448ac9050e00bc3e1825b03ba1ece13c809b002507a62dd86bf0bee17a428887270bf61a443db825f050e12245c9872703d21ecc2368b7c8f6f00ec2fd85f10bd20d3415e85790fae12243cfc287005e086a35fc5f70bd214442fd8481172617c42f487270aea1e345c4883308ca0d3481d87f90ed63b0a2ddc5f70bd2144401e83d1079a3f847f688030ed607a45b9870b049a0cec7f443f387c2183a0f4c7270f221e3c3c685f10bd23b2c766872b0e52391475f81d1869a15e20d0c287005e183c15e821a807b1e3c3c6803d0c0a07440d088d9206106860f4803b039600f41ec87910c0a1e3437f82ed0dfa13b40d043a986a6097a0f4c1f5007a0744105906303d2414456485ba83d318141e683bf07e62caa0e8c791007a181401d878d03a2241c37f82ed204a07a440a88431166072c088860083d3181c0e581ff03fa4bcc13d822104463d2412d8fb91df607a495b41d18f2200f4302803b0f1a074437f86fd09da0bb41ec81cb03430ea40d083ee87530f640e58a0483a30f6401e81cb03a20ccc1d4825f0c020bb413d88ab25424a7225cc76b176907460e884b90a8e00f4303860503ea072c2fb85e9079a0efc28c830709960b0c56483f30d7e1e7c479904c8f3f0f642dd896520b912e601e86071601074601e860503ea0f341df8b4b0bee17a428881d10e4e00f42f885790fae117c564879f17260f641f78b1710ba1eac25c479f8f6e413225cc1f503960f441e68ec5097207ec126827b03ba096a0e8c791007a181401d878d0f3e241c37f82ed204a072c4548c210592097412f826103ce09ec0e848a98f3e4084812929f0e4e) (q (ReplayFast.packedGroup 6 0x2b3a622c03b188a2e7a62ac2d10079290e521866298a319dc81b4c47844207ea622cbff080d30f611a81ee8c6f00f416885f10bd215d431b8576986f17c42f484c10ae9309699781fa982f07ec3d588ba98270bb416482c2982300ac5a143518e861d041a88576981b00b45804c0b84c2074a474c8e90fad2dee34c8b7a9807064c062405d80ba0362600d3330d852ffe1e883bf006200cc1454bdf92121cda5eec5f70be213042754bdb84fa07ea5ecc07b0f4d2f4e1ef802d16852c361ed887683cb07941624af795ee3d0c7ad82f51e6d2bde3c68b0d15ee372a586c78d12262c325d5c7a310692e7e5d587930f221e345cf4bcd8f564a725e3c54f097d2f163328ddc8de71bcc5da4bc3915240725e0c7930f1a373c6e686651b7d2eee828876b20992ee6019824a976b17dc2f4869d0a292ece9a1884b0c652eb611a8ba296a72d4c1da4bab92261e4c3c8878d1bb619946ef4ba38056085a5bacb75122622125cec02b16012e6e1928722972f03540da4b9386de063a5c7c5970af52e3634d90dc97170aa43424b89874606ca5c3c53b0a66100a5c2c6771486197a5c0cf451e8e17fa5bfc6990ae213325bec40d0c952de6153810a96e71c2436d4b6d910212fa5b5cf791eee0f525b0c7590f462c8a5aec6130492108c58781ef080e0abc48e4b5585ea07f25a5c57112d12d261f18012968f0dcc15183d496773ca479383d49673112c85c4b35855e1a12597c8eb10212c5e30e8b16965b1d542c38528965713cc1f64b1b894e101a58bc237042d0b961728a70962712bc4064b0f8c260924211864a9617186c2034b01803a004a572c4ed120d2b263a387430742206255cc7490e820dc43b34a9786ee1d9a53ec3250e4129de27384cc88331064365884494b71d1c3b383b70f01290e9a38876940b4b8445b49698d32133a4b2c467121f4ccc1f74439887221ac4874963895a1a1248ec4a70d09245633b8630831305ac0e181890bfd244634686110c1d22de10f88b6920f11941f7490580321e9a480c2f525391ffe3ff83b491ef4b0421e48f38a6e1c82474c547097d238600c908291bf087c48648db86660bb416348d9881e0fb2453c8a70c01235e2578108919b151409142e785ce07ca464c39f0369230627984f722b922de00c81d2916b13b422f816291671544203840908be13b421e82ef113d22c6206845f080d22be00d81d2915b239436d48ab8306029a453c88109752296346934e9143112c21c489f8aa212fa44ec46707dd226e0e480d091330f745c040e78376039a449c66b122911be0de846e8ab316242ac47d386421f4a446c1bb26c1218e2958862910f0cb49734821803e20823dcc1bd0f711d6e3c3875a90ff0c9c9b348658f224e02389c7890e251c463c4871082ff06ec0bf47758f0a1dd2387c7890e1d1d5e3c3875683a707240e943ed87b20fb20ebc1c903ad07560e481d481e706fc0794141837a050209ec1bd027904fe0de813e8eb31e1c3ac475d8f0e1d7221cc3db087110ee1ed843a886f0f6c21b443d87b610f2421c8a510c91ffe45287fe8017210c00547f190861fc23edc8430fb51fbe44c87ee8fb322643ec47bd91321ef2417c8db105d209646d882490e723dc446485b91ee221a41dc8f7107521564888872908324444204851923a224a427c8cd11c11fb646687ec909b23a4460484b920a22da3ddc9050f75212648088de908f240445a4601916218022f0c8a70bc1211645085e0906f227c2f04835913a1782414c89b0bc10ed642683b48f53212c1da400b8f52002a3ccc799001512ee1ee84ba897f0f7425f41a5837206920d3c1b9034d03c60df80f083fb072c0fe41fb839607ea1f7c3d907dd06a60dc81a88cfb127433e48198f1a20da3f4c78f0fd120563c8938e8ff71e3c3fd480d838e211a3fac1c70fe903be0df80ee825f14ec0974179864e05e2401c02526a52006489933a8217071c0854105838e0412081c1c7020504260e38108820f071c083418f8386063a221c3e1088506d60e081b4836307040d846858f261a12341c7930d051a063c9868089970f8c26544c987c61322263c3e3098d10261ef8408880b0f7c202440787be101a266c3e30999133e1f184ce88830f84220444587c211123b3c78f0ecd1c963c887248f031e343c047238f221c8a390c7910e411c7e3c8871e8e3b1e4438e41af838206ba0d9c1c103651dfe3c6877e8efb1e343be477b8f1a1dea3bcc78d0ef11d963c787648ec71e3c3b147618f1e1d823afc78f0ebd1f0e0e3880087670de41d946bf845a193e1da88490b7723dc40c4529876a17845ff884e8917060c0b74485908a0ed2223c3b510a2213a1e9c03102c507fe0e592ec828f0f6427985ba8223180495188c880c3122c2f38484807b082c03081470d2a0f8c01e803b07a640c43078613102a3ee48148111039207fc4698fd683ff044c01d86950f221e3437f82ed0c0222ac456890511d2203446081ff04f6199c12d82610cb90f4e0a388d3007a00ec03081470d2a0f8c1e9860f0c261e443c686ff0a5217ec2f885e907a20efc43f801f256e12241458443088e096c12f845d0982027415b812480e701ec03943d3828e234c0308147007617ec2f4848107b21e443c686950dfe0bb401e852909da0f8c1e983d1077e183c309887f003e4adc14581b504be) (ReplayFast.packedGroup 6 0x3722400c66304c20fa42f886130316181c3c987910bf60f441e683bf08f60ff41f8828b0ca235b41258b0108b90fa613d825a85e722641ee818b0132181401d87910f1a0fa434f874d11a21dac82686ff05da234c1798fe103962c543d592f3253a3d4423d880087d3198c13088990316412c30a8fc1039209741f4833307ba4aac9ab834d0e6a154c7d043e987ba181401d87910f1a1954026876b0e5241341f486fc8cc7062c3318a191132062c33181130e9a2aaa57bd03f0c22410a331c0990cc6402255ec02303060492461c0992011198e5bd88990f2200ec3c68605157a1bf4276818b11a62bdc461865f0cc619dc3a68b6d96da3f843088fe896db0f745d048c396da230a57bcabd11a600f45bd879100761e3430286ff05da22640c585470e52154c3eb866308f622fc57b92a11f224bcc79d4b7b91322af439380990be217a422484450af2110c01e847b15ef0f441df88d305161f1a55ec899157a062a56fc04d0ca6044a55ed0190ed6044c3a68a191557184480a48d1809a044c33b88d0923721dc5c29347209a198c308874d20b9226644c878d0f1e18143a0901c9133226448d901c913302642f885e9041615e20c5c18b1ef920ce0e592f525e5062e04c904107ba18143c8878d0bee17a40c588331f46226428a90571236416c3b581131d9a2a8c9a192e311ca4bec36e84bb05da1a8416182e120a5246e302878f0f1a2e5244cc8331f46181404c9041031600ec3c8878d0dfe0bb41ee88d31fca072c971933d25f604d425f81910a8e222e1a681709067181404c9041031600ec3c8878d10661bfc176888b0416416a445c03d029241042f885e90e4e154c2bc84bf0fae21ec23d92a111a63d549798fe490670524302904103161e3c3c685f70be217a428a888b06661d0c2bc883320b5222e82b86050316082c82d85530ea31dac44c418b80761e443c684ed09ee1bf482b40c189ee4c1204ccb7b203a062c01e847b01322dec168891b0bd20efc0da845f0c0e1e343a890571efa3e8c3b5807b032627244e592ab0c02222c3d380c501820054001827d00263c0c0158fe48ea3062c01e847b01322dec168891b0bd20efc0da878d157a1dac02681130ca619543a68aab107e3e047d2843f03261d4463c4abd831600f423d809916f60b4448d85e9077e06d422f87930f1e3e147d3807b03262af482e874d0226271466f89c70cce1804561c7c50189026604c87f8957b00f41689019155718443b58a19809a19dc806491b9eaa3d7c7ad876b009a044c33b874d1ea218447ac48938056004a442c07b264d1fe62b784448fbf11740c1816a813317ec2f88605031610fc22e84cf0c0e17a41df81b502d6026400983fd00791d46303860507a20f1c5d38279099e026c1fe801283172dec3038bbf0ea200f416884430316095c5d38b9f0bd20efc0d8879307a20f341e38279012a026c06e801300660c1c3ef90190da21dac9818f5f11262eda3efc3cd077e0c1c57b81a2831700f430385fb0be2096c5ff818b00251ece13c825c8ea300f412e825f08862e9c5ff860707a20f1c12e87b308851cb627484ca8daf117422243518d361e3c3c685f10bd20d420b0c1610b1b082c80e4585806610220ddc03b03751376313817f1109130e2fd85e9050e121a215c021187906ee1ef860e82ff00ec1e883cd080e00b448d41618f261e443c787830bf617c42f487270dae013480881610e561ca43a787510e9a05fc215852d08aa29a47478a671c6a15d42bd860102ca059c0a492cf188632f42df84c30376163481c41bb83764b2c21b807909221372261c7930bf617c422a85e91d1e15d4026803b0f221e342618c370dfa1cb4745442b8f261e442fd85f108aa3a4a0bfd01102c21d3436b804d0e521c9c3c9879102fe3b442f885e90aea1e443c98abd0076183c347901482ff058436b804d0e521c9c01d87930be217a40bf81490af62aac3078697115105fe36b804d0ede40440b08f951dc614b424b874f0f0620d4215935f0e4e1b5c808804d02c21ca43a787510b0a1d342f885e90aea013401d87930f221e3c3c69001202a112c34786c102fe30dc37e8c490e5b1b3c80c45858f26312c0bf844b200110ae80881610e9e14b43c1849711461d3436b804d0e521c9c3c985f70be217a421585850aea406436785151d7916160b086d7009a1ca43c985f70bd20f341df83e30b0a059480c86d10d9e386c75e8bb5060e1464266803315bd161680881610e9a1b5c02687290e561c9c3c987910f1e1f7c80c86cf1c86131461b86c1202910ae47d87270be217a4366870f063a0c5c2158c550ae910ae3c98bd7021a37c20b0d0110dae0134393840d00761e4c3c8878f0f1a1e0c2f885e915823b6c55f8ac30a5a28642ba8ed30e5a16c43fc88771caa05249a3865b0cba125c2c28c5118ae314c0b08cdf0856316634b86fc98af06ec1b2808b09b910ae3c185fb0bee17a40dc839310521ff40d380ab090e144c215880117fe35ba628c7930f1e17a402687911db617dc80c86cf0a2a3b1a622c06f0bc128663c787910f261b5c76d8ac300763154307868f20321c2c80a46d798a210343148677007a0f6c01d85fb0bd231142438031081213b450c934325c6239497d86d720ae0b445e390408daf1dac36b4a19839628641438fe494331e443c68a190cce)))) (q (q (ReplayFast.packedGroup 6 0xd4617a812d02563c1c1118b2683471e4c3c884691c1a343c3158e0e80af0f341df81f504160c1c2f481b50f220f441e38f5116d641340f482f50346015c3678afa84d340340fa826904160ff4179c3d1079a00b412988c284d30044026803b0bee17a413487af0a2909a601885e9007617ec2438402841700ec3c8878d18b1078e727814d189d0746348860e831701ec601417d87a20f3400e826904aa2c22068c78f107e3a44395895e81331e4c3c7889680cb0f441e683c7077e40442258c62809b0d440c5809902fa013406881dd03c617dc31e85fb085e01940518615201a4054808867703a1062e3028b6281a3013404c863d079a0f4412a805f12b6181c009409986a20344309809907b6013410e803b0bf617a401e818b080e121c105825b04f60a1c4868fd284170344309804d007a062c30383d1079a0984179820b04950bce1e383d1160209e2105c21d047e184c1e883cd078e0efc9b98ef900320f341e383d1077e4dcc0e992e103922c32068c04d01a217ec04c81e30c0e17a401e817f258e121a0e8c7930f1e0f441e683c7077e4074631874d08963a52068c04d07a20f3412682550056181c1e380d1086609e2068c04d013200f40bf84c304b501363c987912022074433b804d0ca24032026d01103a2082c32b804d022619dc068803d05e60d4480684231f6e3be40e483db162a2344404901d116e1dac7e9826391a64062105c0992002013408981d10cce404433b867b01a200f417980990c0a00ec3c8878f0f1a1e0c2fd85e907b6082c0be8e851b7634f474c8a6b090e0fc406a831b0dfa3a3465f86cf0a4616dc0dc83931f8e1c4447888fd274e111c3ba82631235082e02680990f221e3c2fd85f10416115474c420b8f261e44328804d01321e3c2fd85f10416115472c420ba022074433b82f31f82072477283db009a044c333867901a200f41f280990f0614b431b86cb2556082c4359051086e1dbc2a488448c6f1e3c2fd85f10bd2105c22a8e851b7634f424380cd00862c1a0e8c04d01a200f41f280990c0a00ec3c987910f1e1e342fd85f11db63acc6b2831b03a21b3437e83f11cee2b5c296871111f21b2c31b84551d2918de24b841083a31e3c3c9804d01a23acc3c88edb022600f417981d10c2240643678ec7252a2b5c80641d18f1e1e443c98edb0226185c80c86510d9e0fc4763417d813205f2026c0d1007a404417986050f261e441a886370c2e19440e8804d10ea40647db876b0392234480e487580761e4c3c8878d0bee17c437e82d107e213ac7588e9f0d4240520e8c5fb013217c422a860500761e443c7878d0bee194c41f866711321bf416883f109d636d443a8e831cfe095c350874303a2417a44cc6530bf602642f88455107e22a42c646378bf602642f884552022184444c86770ca620fc31b820b177518de80888990cee184432985fb013217c422a883f0d3e00f4302803b0f221e3c3c686fd05a218dc2768af70e82414439488d316d9226644c835101a20bcc7db81c911a31e343c786050e82151c3a183db255621ac1a9843d00fe3e5244cc04d01a200f45e18611201a17c404c85e905a215d4302803b0f1a1e4437e804d11321ca480e48998f263aac1f88bb083a31dac394905d05a20744821482780fe10f2353d2c3086d034604c87930f1e17ec2f8845501a220fc35386651d29034606885fb0be20d44234845f007a404430385f70bd20f441e683c7077e112c5c0900d18c600c4461826900251a9e80885fb013217c422a889905e603441a8846912261e4c1e883cd078e0efc69d8db9201a4dcc2fd85f10bee17a411089db170103462fd80990be211541a8803d20220bcc3c987910c22194421188d1113211a4489845f07a20f341e383bf26e617ec04c85f108aa0f6c3c988270d4e03446a748278c0a00ec3c7878d0bf617dc2f885e9202a2e043a68031203a058c5ee87408d4f17ec2fb85f10bd21a9c50c8bc08d4f0f6c068433b904e20da068c1c9202a3be419d86a70032196406848d188d2244c22f87930f1e17ec2fb85f10bd2044c46886651aca3edc50ccb811df2087c4edc2871fa5230e01d840717fe2dd244cc665179104460888b40909b00cc10c42f385e64042400c9db17650bce04c82f320010d4604c900085e7184c806861501321e4c3c8878f0be217a433b82f3202a00f44008edb0e1640641688351201240742ba854f1da520061e683d1077e0f1c2258c630c2a40543c987910cb21d3480e835120321c2c1388d8c86a30264168835085e719dc2fd80990be2115430986150f261e442fb82f31d2634ec3178e57084e40543c987911d2617dc2f8870b067613ac331c2d120310cee3c987911d261a8474342f38f261e443c78e951a7a18ac74c418b87a20f340168bb88133230c33182611132062c3c9878f07ba026433b82f3157e4aac42693570cb6112412e84450666151c39a42f39132062c04c8677009a1dac80c8677009a1ca43c8803b0f1a181437e84ed11a60bcc0e5833a85e70f7498241d18c0a00ec3c687910dfa13b41ee88d317423fa204cc8990cc609840c5860705e6184430980990e9a3f141328f31007a096c5ff843281332264089876b203200f4179860500761e343c886fd0cc6098444c8727013217c42f488d3100209740e887d691a3044c3c9878f178a) (q (ReplayFast.packedGroup 6 0x9c42ec8b5b16e207ca5d0c74d0d552dd65d5875896db003412e825b03de07cc5b6836b16e92e7e2a2887c96bb186c010802d16b92dc61b58b70972b0d4c0b74b7b84ba096c5bac39716e30a940264b6d83e60c9c0f74b6385c62d86010824503e12d6e13880250bb20c9c0f94b578b921462496c92d129e19544a446f380661bca59dc021046a2cea5a7c74d13f62644042894e969b009c0f54b478fae166422e4b3b83de0dcc0f84b27846e18740f7800d04312a16019816294cf09bc12e49eb86e2097222dc9eb14fe1954542445788b617bc22b49f793ee299c4f3865514d527de4fb86570ca627ea4fbc9f70cb22afa1b7c36f04b92c8637f87070a6e1c9254ec5cf0f0128de51b8a9d0daa2b3a586c53910f922a60588952847700ac11d821285df153c17742098412096c58388a9055a0132584c56d12d12c1e12f836d04b52c062e7877e86870d0c0c2c18502d12bee0e481cb007e0c64327c64f044d2bde25a82b50d092b5e56b87d695bf1dac36e4ad78066110c3798aab8a6a0bca50cc46908790bbe21e82ef097d28163b58ab493b70d4c0b8495f938a1cac4e449398c4600cc49c495b84b60e544acc321118524e610b832104be0e54468c8d104bd246e1cf89158b9a06d2489c5c70369176e21e85db018923561cc81b491a70a1412c48d184b6230e155836d009922e6190804c91534df4109489984d6096a411c02f104521fe0e381c50056008443f48978382070c1a6816890ff08d40344875838e0704411483f907e219601381c3038a435a41fc1c91f65208e14380d6900317cc2fe845c8fef021449c47af8046027a3c9c4f526511e4610f81fb140a202a3c7c1c1038a4abc95083ef03fa04ac0968b268f1b1a74265478385522dda3b8d33311711bce31184068cf717340d746638a6618f62e480568c6f1a6c16245ff8732171c0b381b08bf7155421e45f787b64b422f8d2a1255e0fb436981fc8bd30b7c16045df82161636153825a8a931bb453e452d8a6e1c8a291c5d70bba177c395838716c11446197886489bb0c5c351870e8987172c1d086f90ef911661bd876487f30ad4085419f8c7a067a1fac61303d90f562b6844487a3096c1cb825c879b16642cf84cc878f029c05082ad02110efe2f6818d09ce049408f832910f900ee01d8b46831300ec0c442f380761fda105c03b10fd019601d8b2080af00ec2ff404d80760f5201ec3dd25f900ee02b803d07c2013401d930c807b015c03283d1077e0bcc01e83c70516096c2f8869d0bd21f1c2bc84450416097c2fb83b305760f84009802d079a21f408e43c780ca1a7402b803d07c217c42f4847b00621f5c221857900260d34105825c86cf0ccc12f43518a8e1f5a179c03d0066015c03283e1007617ec2fb83d1078e004c01182f304ba09e446a802103b610bc10c86f308110bce01e803300ae01941f080130d3a008c2fd85f10bd20d342bc86d685a3078c66d4269829e30d2131c0750f4d082e2fd85f10377026c22e41a79b42368c3948d9e83030094053417d8b7e0e4c411405780ae16320b0d34310962452089cc411976053471940d197c631dc0a98c7081330d4c12e4065807a01340dd4057a02217ec2f8803d00ae1154026879300761e44323842307a20f343248727200217a4089876b02fa092c04c901900ca0b442ba90090a9e09c406840998bf617c401e845502261dac39385e90302058404c418182fa17ec2f8803d00ae115408987710ede01343c9803b0f22191c800878f0f060f441df85490aaa1ca474a8e990cce19e43328dbb1d0a0a2c06a83f1015632fc74681b9034e148c622417d8bf617c422a81130ed6098a089cadf107d03463c9878f022635fc6c586531b1102663c9883f0132034474782570cce36da0b0c6630ae9044e13087930f1e4a9404c405983962d5a02bc03d02c20b4402c9057030240042fd85f10ed6015c22c8065107d015e01e83df00ae004c012817c80b300f40b082d1009a0f7c01d811300b20fac82e4059830219dc02c41e9844607ea089c74d022600f40b082d11151068e01381f0830300f40b082d1209241340c08b712095060601e816107be013401d83ea82ff0f7c219416182c200f41ef8057086505862f887270bd215d43c6816102fe06040e58ab51fca1dac469905683034004797807900ca4b2a0bfc5fb0be2116480083db030205fc79641818bf617c422c900100ca1e4c33b8e8e82ff01e4225843b14ca4b0a0b0c5fb0be2116480087930f1e0f441e683c7077e153c81f90411676112c41f87290cee3a5202bc03d00ae013401d87930f2200cc0b0820b07fa0fe432382f31fc1058602b803300623d0c2fd83d1005a04242f483bf036a013401d87930f220f341838fed03020ff41fc864702fe3f840b084dd16122d6c36889588303015c0198fed079a0efc18380311e8640040c0846903d1015e026803b0f261e4402b86490c8e00f401883f507f20d9c1059019079a0efc0fa820b060e144202bc03d03ea40042fd85f70bd20f441e683bf005a00c443e81b50212094c134840d07ea0fe4105830700ae068c79b8eed1eb6088c17a8c5d1a2604a45a641a3879a0efc0fa820b060e068c5a7835104463c1c17a8ef086a331a46a180b315e1068e1e683bf03ea0c1c2fb887d07b61e440d183511de23e1411186d31001) (ReplayFast.packedGroup 6 0x2a642c1cb0015176e234827d0bb530e620484a502c530962228bd589461f5a5e8c3db08d24b7a45cc34d004e0b7415f82c50c0a1f1c12e81f105460e7413788b8977f0d3412e4b818ba61df2576c2df0d221b22538c3e1177d25a6144828300992566162831f058d046e2f285e702c6046c20248af872a07cc4ac8a708f2301fc2328907258217ea331c4a30d320f3434c89690cc61332353c01d256d0d9e95581f70fe5020e04186a6815b09944574083810602b422f8cb10a8e1e4c7b5414b89ee1d4205dc305159102b60568083087e2c6c6578caa815b020c21f8caf1e4601dc44b8f96810702b40e381c101b200bc06e827b18c2070c0418803184a09843c8408395da0d9c2fc8cb1096e02b465d85eb038e070406c8513079e318405d83cb005e094c2fe842d0296225c7798f61081e13d40414aed815a32ec7fa4083838e070c0e28b03175e30e4698808319092ba616f8a7086cf02ec80540ad817602b480540b984f60d9a057c01f00d502b62fc85eb0bfa17cc5c0900f015a02ec2fe83cf16ee001c00492ab03ee071c0e086770fe602e40578aec81770f8465884b70bf217ac1de80090a8e2ba405d90170a2a331c664861d0c361e0466084f7097e21ec9578bd517a2120c70582f51fa92f462fe83cf0d0a13dc33281c1038a3854669812717a12f560e081c51c3233540938bd49983001c0048f6d19824c12664c3e10176074630881d0998f18441e583bd060e1a449b54cb785160bc2655ccb700ea01ec6554cb79e1601dc44b8f38817702ec65b4cc189e613d47c140bb95d217e41e587210176071c0e188030bf20f2c0e085fd079e32ec63088230852092c342865095d3110c1f08cb1096e17e40e185f3038a0b3c40084eb0176309404d811e817717cc2fc85eb0bfa2e0403d80b7912e3e4a056c1c7038202dc05d80ad15d132fe206821d0c9932de4008442996332c478f900500ee32dc3534c61838e07049984b5196a204a4630442798120934010842700d532f698e86c2981317e40e385fd038a109c038414b80ee3c6c7918f2b0bf20f2c0e081c30bfa0f3c7748253085a088c2078c090296318265dc1c7038232e6018847b01b132c665886a70bf217ac2fe85f31702401403d8cb78ade3e4a658c6a7038e070c40183e1192a309413d828704c232bc04d92b70f233bd47d987911fa1325e99781d2984b071c0e081c3013e0294006843f01b11a9e3538c971e9601ec6124caf838e070c3c74c978d4e071c0e1807900fa3c2c3c787af8bfa17cc22a478f80460282353c6a70bd6071c0e081c30bfa1e3c24080d9001a028464b807900fe32aa3c7c6a7038e070401880d710ea1ebc03c807f0f1e32ae44b8f108f1f071c0e081c3014a095c0b48f928d4f071c0e0878f01b2035c2f585fd10ea12043d781c70382036422f84490a8e1a9a3d7c7af192f3c9403b8c25912e3e6a3d7c3cb038e070c1e781c510061ebc00e806900d6108c12647af838e070c4018fbb1fb209ec77e821f03f6202c9708c2504ae1eba612c1c70386200c12e8261192d1e3e22481c7038600042a3800d005e00a401888971956097412f826104f61e3c7cd8fd91dfa01dc79288031f76087c61281d28f1f0f2c0e381c3079e01e403f8f611e223e3c7798f97100611941258f8b086e087c3c7886899570f2c0e381c103860f3c655807900fe3d847888f8f1de63e5c04f880304ae092c7c580dd043e117c3c78869086d32ae0e381c103863e6c03b8f25013e200c130825701ba117c6554cad8d2a183a655c3cb079e092c7ec8efd203e3dc47dd8c97043e1e3c40246a7800e00243534a438e9a290a64bcfd91dfa22dc7dd4c95838e07040e180d701ba003421f80a0893704f424d83b099230da43ac4c898d220b0a642c1c7038a087401f80711dd1320e34d83410e852b162548ac498ff0c9c18f821885cf09bc1734c7d8aa612fa382c423005a101a28dc31d0a6204fc38280f08a2f146c2f2851698f302c41c781a898ef0c84152820104a531ce18e870e98e3174c0da4c6f87b64962636c69d18da1e5c1634c6d8d3a0e7c48d81b30b8e133a634c553260d319e1f0843298cb14ec299840898c7188c019857d0af6170c284816284ef178c2f7848684eb09d413b804c8fd30ddc3f44b1b88f6110a344c68916362dda62ec2a30099316e259810898b311142548c578b86122262ac18302d1314e2568b8a98a308d4010802b0c26187458b81f10856312610c839d188b0c7c01d4ac39586233a621c27104b931063b087670bc6166c3c08748987b10bc2044c37874e174c0d94ba78b361d92504c3a10efd1c36255870d08b924f617181ea925f24bc4d68ba7125124be504892f017a24f2504c0b1174e2822601c18f02412ffe12e825f04de09ac5eec28500992d6e1388b5a97af129c3404bc98c2618649bb4bbb97821dfa0b9c61502e52d6e12d825d07a22d6a4f5c5a513d52b1615380cd020d29365268ac50e562afa53fc72b0e5e2ac250acbbb179228543358a7e9793199c3328a08978b178c22e4bc38b8a1cfc3be4bc1874a0e6c12f4bbb95122b143348a2097732a244e480b312a52ede1ce937c953b0e9454e4bb58e8a2ece3a4868d0ecd27ae22c89eb0ec92ec61d0877c9757110c3eb840702c62aae2e08aaa974f02d4059899a96e30f441454b5b804a))) (q (ReplayFast.packedGroup 6 0xe2c02886e71bf516de0e180d1185e070465183c50be60d841b48de70fc2078a25ec1c51752070c61781c715fe070465185f9036e0ed45918b650f460cec715851105f638fc2c7852b10de14a219dcb650a5e1ffa17dc69f0d62078c2ca87588227071c57f829d054234940d38e4a81a304e40e381c1036e070c17d8113029a0d6c57580d10baa17742eb852b0a4a14bc2988ccf19a232d466c833b0756014425e85b7088e0a741508c6b108a335a2dbc5f903820c6418a8c6b19161adc28844bd8bf20f2c0e0892112321dd436687210d3e1ac447e43ab8bd60ef43728780867707040e18381070e324c373805081a30704089814d038e2bac1ad82fb036e070c19d8c6b007e0a7418c83ab00a220dc66b878b094212f41c08c930dce336431587e506320a7401f81c103860f141e78081010a03440a082790fc6073440d87ac897b0c643ab43ab85f60c640e381c1029a2bac1ad81b70f0a0e1c3ab433b8382044c0a681c715d60bec09c81b703860f142f987e7097a0eac187831d062a324c66c8c8b034e335c25086e700a21dcc36686ed19a216dc3ba891f11460cec3f0c6b30ecd1dce0e081c3029a1b9c02881c715d612841ad85f9036e1f8453e833b19b61d1434f90610eb2245c3b988a28dcf17ac1de86e70f0112f6089814d038226ec0e184bd07060e041c38c8119260144452c8a510e717ac1de8872914b08042f583cb078a17cc1e783bd0eca1d9c36f824d0f021bdc45248738f0221cc3bf44bd822605340e381c115d617f41e784bd05421a1466b48fd8eb2336a25ec113029a06dc3f3835b090a12f4089835b02720ce2422c5fd079e190c5bb47ff808205023f3c1c10f161e2466b81a719b11d2e27a84be8227070c1e285f3038a044c62787670e961acc35881208eaf00fc14e8b528e9717cc1e281c30226313c3b287670d1a1a7c0e08bf5070a071c56e898d05f617f41e78c4d063a14c43a58b7718960a8425087570fce0d641ab8c19183a1aec30787ff181e00fc315871311f20b7c3d88279010203ca3ffc3cb079e0764126820504bd1f9e0e181c715ba0a84298831d0f121a7c2f581b7077a111c47e88448eaf070c0898c4f0be60f143a9cbb30ec91d2e0e185f3078a1d943b3868d131a1d2436fc5eb077a0b3c3c041138382070c5fa8385038e2b7417d85fd06ba044c626831d0a621b7c3a986270ffe1d2c3a28531063a1e1c2f581b7077a111c47e87568ea71d2c18e85310dbe1d143c381c3038e2b742f581b70bfa0f3c1de8b7718960a8422383b511fa2d943a987578fce1c423a9c9190e961d1409c87530eae1c2c82a88738d261d1a3a9c1c3079e17f45bb8c4b11fa071c56e84a10a620c743c381c117ea06dc3a985e110df065c09e47538a6217ac1de8753108b31cc3f3c6cd0f011b7e0e181c1027217ac2fe83cf077a416436f877d00a221143138b770fcd21160e081c317ea16fc3c381c715ba06dc41b8c4b05421284223852911fa1d4c38948378bfa0f3c34246df8f0e070c0e38add036e17f436686df0c4e1c4447e84470fff0a641508c19166a312a36fc13920b2070c2fe83cf0ffd044e3a581c305f604e42fe83cf0dbe1d1482c81130fff2ddc82787e78cee312a089c13920b2070c0e38add03822fd43ff8c4b0ca619540898c1904923c24020803f187619146074249838e17f42f981c5106e0924322933900d109260e383c5079e0714038806b04921f9a41bc0291eba064c7c347ff8386071c56e81c5034e18fc6078071007e3c2236fc74b0bf217ac1e583bd0dbe1df4390868d0e8d1b7e3a581c103862fd417d81390dbe1b9c61181270e8e3e1a09cc5eb077a1c9c3bf81388a0320dc43985008ebb071c0e08ae30542329235fc1c10386329c0a78c3284d307040e182688c8307040e181c5163e053c598433b829a165466d42fb8382070c0e28b3d029a2c92168c789063a14c419d8710834f17f41e7864116ed04e62f983c50e4e1d940e081c300a20b446768c2f1c9e16541b48ca30b7e0e4c0e28ba9038e2bfc3c285eb036e17f41e786851c96199c15084a10cca069c71e82fb0902121c05586bf108a20a429487b10ffa03c409c81a88d7f14942978e4107e238aa17dc5f3078a1c9c3b282d119da17f41e786851c9619940e38aff0542199c3b581c11946070c6178e4f0b2a0da42df8393038a2ea43c281b7077a2f3434f87ff051607d435f8d25040237ec093830f090a198417d46bf854200fc18c84470d7e246433b875c8fff071c57f85fd079e1a1472582a1038630bc1b48a4b038a2ea40e08ca3149220fc0db80ab19760a1c3ff886f0cee2c543d5929d1fbe0b3c7f54bcd8be60f14393876505a233b471e81c715fe17f41e786851c960a840e08ca3038630bc72783690b7e0e4c0e28ba914921e1441f85eb036e33bc24480ab050e1ffc437874d162a2f347f3486fa04e3f8c43781291ef51ffe093830f0ffe06a2677c47b19de1d347a981931ef533be7ab81931efd0b460e081c30e5e1cac1684ced8382070c394826984d232a2675c31f060d33a6642885d0d85339e632805699cb0e9414586210f01338e151827899c346ac0c9910e867f0cfc1624cdf87ba422a66ec33d04b933561ee9272987b30e461e4cd38036113a664c59d031d331e2e681b099830cac35b872499630ab40854cab80f6) (q (ReplayFast.packedGroup 6 0x70c068803902ae071c0e0815315b220dc5fb84a105421e2c0e28b1912fa04e441f81b7078a17cc0288bb5070e1d9482c8bfb0cee161c1ae8759209e245c48c861d0c36228c2238fef205e14942978319061e05ea09ec0f30c12034c0e180d10072055c0e381c102a62b6441b8bf709420a843c581c5163204e42fc83cb078a17cc3b3813d17f61d1c028858706ba41641c3867702ea413c29886190e422fe2079c0d30386034401c8157038e07040a98ad9106e2fdc25082a10f1625fc0e28b19027217e41e583c50be603cc3b38bfb0b0e0d7409e80510e8a0e1c82c8677209e05d4292852f0a622fcc5f58bf90e4218e4370860e82eb07040e281c3163217e40db88290a524e9c187831d0eea2f9c5fc86cd14f904f62f983c50ece21ca089c1c30382071458c85250a622fcc1d58bf881e7034c0e180d10072055c0e381c102a62b6441b8bf709420a843c581c5163204e40db869f01e62fec2c3835d0eb2245c451852b0a4a14c45f88bf317f21adc1d58be500a20c5429140f38386034401c81570382054c4bf83c50be61d9434680f30d76183a079c0d10072055c0a981c3038225fc0e286af0241034e068803902ae070c0e0815312fe07142f583c50be60ef42d685b117e601443c0877f0dde1bd430787470ece1ae435d8120813707040e281c316320c740a04039838e07042fe83cf02262b8c01c84a10d0a329201cc0d10c82026c35f8531036e07040e1811317d2162406980f300a216c42f0831d02a2071c57189a5107e00e2079c0d10c82026c35f8531063a034c0e081c302262fa40a88589038e2b8c4d2883f036e03cc2f08039827a00e43d2413d8d0e0502079c0d101361afc0e081c302262fa42c486410b5a153465085310382269c2f583c50be60ef43c0877f0d9a1bd437787470c1e1d9c34f86b918e61ab464f409b81a6070408980d1038605f404d813d0b5a16c465083ab00a1034e0e08113134e070c1e285fd0be60f3c3c587850f0e32940288ca916ee1b7c3b3409b8382044c0e18be901a2190409c85f9079614ac292852f193e328464c83ab00a205d43ae819701361c8c3928cc10dda1ac46438c8d04d20d8c18a838d1119026e0ba875d038232941d5817d038e2b8c2f583c50bfa17cc1e783bd038a189c3228c5f007e0c6407987c90b7608b411781f5039a199c3328c7b193a0a2c1f880d3090209745da844504f23c2404d8068832f07040e38ae303862fa42fe85f30102021c22e8c9a82eb17f41e7817482fb07040e38ae30bfa0f3c250849f194a32640bac63f16ed04f606881c10386044c5f48589038e2b8c32081b70bfa0f3c45188350bc2245c9af93b70d0e04f46528b77034e18fc62f8c9906321ffa09ec0d10382070c0898be90b12190409c83c50bfa17cc09e869f0ece09a43ad865319362dbc47a413d8382070c5f483c50be6324465487670d62137c64f4113827a17cc1e28753038e070c068814f15b620dc61884a10542070409e80510f0a044c2d98641027206dc13487450b0e416432a86530cee3054614904f02ea1afc18e85310a52228c3aa88fb0e2505d60e381c315b609247848041007e309c3228c06827b070c068814f0bfa0f3c09e8685186104f6068814f0386065c60d8113038e2b6c2d986410bd60f142f983bd0f021dfc0ba86cd0d261afc298817d0b0e30d43b3869f027a31cc37a86f711e230b460f87fd025a31e20cbc11301a216cc0a786410bd6070c1e285f3079e0ef43c0877f0d9a1a4c0ba86bf0a6205f42c38c350ece1a7c09e8c730dea339437b88f1185a02ac60f87fd025a06a20bec0d10c8214c418e81c70386053c56d84a10f1616cc0db83c50be6228c47d870f0d3e1d9c3a341758bd60ef43c081c70386053c56d84a105421e2c2d98641079606dc1e285f3079e1b9c1d58c1f185a049c1878f7b0a4a19dc5b587150ece3dfc5968268827b070c4c183c50be6161c2c18c3518561abc3b34113838e070c068814f15b6260c32081c1075a0e4c0cc8195071e0e2c0288c1b183e20dc3738c310d7e128428d803f114a301a068c0d10bfa0f3c17d81c501a22ea40898e4d0a620c7419d8a4b038630bc0e38aff0382328c1e581b7078a17cc1e782a1094205f40f187650ece1a340cb813d06c20d940ba8de71aea1f9435d8037007e34940ec817926d609520cbca4b038a2ea40e38aff0382328c0e18393033206541c7838b00a2146c6cf8dfb0dbe00dc01f8c771a4904f60cb84a1054214a41da817709b62d9407781930279065e150819682fb0a84298831d06d205f40cbc19d032e126a0bec3690b2a12841508531063a14a40ca846e82270cec06881c51752070c61781c715fe070465181390bf20f2c0db83c50be616dc0898319061e0c546928dfb1bce069c3738e4b00a212842df84bd0ece1c8428881e30d9a38ac2ca852f02f912f60e28ba9038630bc0e08ca3036e1a7c35b86b31c7e078c2c7852b16e90cee06885fd079e1e2c17dc6851c95044e06885d50b6e044c0e28ba9038630bc0e38aff0382328c09c85f9079606dc1e285f3079e0ed459183b109b62d9419d87a30b7638ac25e8d25007e218c71f82fb0ece1c940f186270c7e16543ad822f1c960734250865501e635d40408278897b03442ea85b70226071c57f8139034e12f42508e4a8bab070465181c30726) (ReplayFast.packedGroup 6 0x502263c6b1098d2bce1d28b0095db09f406246ef8c061bbc30b4ae38a1a058a56ec47f08ee015a56dc4690bed2b5e2b984448ad309f45614561949615a42b0883695872b0c3f946ef8dde17c23f6c7ed02bd2a1644088ec94971f5c3f1844492ff32ec4bf4a4988f632ec5d54a09900611724d3c7d71306110a4c6c70307422c024c1c43f0de62aac237497f963611ec37985dd08dd2586192872492b70e640d8443589ea0f643d28601266622044518435097d24f62a884650f2524e6232932891131b2c4444921a2ca184c8c7491f923e184c30a9190923f458c30891669233247c3098918923f46a430891ac923318548ef49178ba206c2482c07521ed23f61108c97188d23ee2b687d691f30f64236827d00e523d633b8223182e18c2423c8470c652016463880491e30f645ec43e983a60fa4623464189ea4ccc4408641114523a607a809e848b091449e414180f61e92098c131026a0c3c0a048d788da1e4a459c8750c060a1c3cf853112b60baa12ac21704360c8412a48af8f26456a455c34f04b9229e182879e914b0c1438148a389ea0fba446c3a30361221e1398cdc90e7013461f85f90a2521be2e18b8e90c713b423746ef8066116411f8ba304320e1c37748458306047a41bc5df00ae11cc22147ff8c0e30323fdc605068a0b1c1ce825e8fcf1f5c22185c10b3215e23f1c4790bbd1f8604f88d7014d1f2619587248f630ca458647ad8386071c04f47a386d60bea3bac4430b8615e23b9c30504291d761b9836b04b91d6e3a687348eb30b540264757873a00ea07fc0ff01451d5601984328bbf11442ef4753883a01aa39cc73b06e21d8a389c4fb22251b8e1a286e28c7b1f5c612863c8e230e8c0da418d8046139c0c681248e0b07140e1811c8ddf0fc437787048e1f0a9c084470587e2247432846f5874a1dfa377c2a90ca11b9631d86fe8dc70cf4371828100991b8e19e825b04da0132370c30505851b7e153828a8d7f12a405146b983922c54404821f116e0fa448646b794121c0a359c2a305151ac62cb859f08891abe03f800a8d5b0bd40fe8b2f16091aae2b285188d1b138c26546638a8e1112322c3ef0c83117c474463f869e0ba231cc21f116e07ec1f4c26107d117ee2b683d50cc61f5a2f8c02d084610222f4c34d058900f62a7803c8bbf114c02b45dd95561f5a2ebc11d21b60492104c1c7041117561ee88a68b6f01fc45941b7864206da1c0c1bf15f505ee1c0817a8b671854457459595ae11ba1dfc023077d16160e489048ab30e2c2ac457f87b232122beccb10bbd153649c92c88a930a0444c448387b2120a028c61900a114c60178b288a57185457642518d3a133a127c2510792093a294c0231155148e3098b268a3701fc2fd45118d2217a226fc69d21b9137630d8b0e897b071444341138736044a24dc39f198d125629e8cc088df188c54244598c361c12216c3a71701105e1d38c7087f3188c2c243b587b231ba1d6c87f18a10eae2a08510870f14dc2a44369896a0fe21b1c39b17850cee2d2845885f71a7416342e98d3a0b12168c5a90ff509a62f886328493151c27684ce8463086410d823304622f72117c4a9020d08b61ef86230c1d078e30a82e903d9078619e8968836f0e7418341a78afe178c2be419d89f60fb20ccc6910d8d065e2cd876282fb06f418a8b2282f70d5c18587a882271cfc069c5c50efd026e01c81c103862fd406981c10386044c0bd8bfb0f0e161c0e38ad917de12540db85af0bc21a1c0be8bf9013607040e281c3163205ec5fd8587038e2b6424a81b70b5e17e42fe803700822fac0cb86cd12c20b420cbc5eb077a1e020bec113038207140e18b19038e2b642fc83cb0bfa0f3c37383ab17ce2fcc187812b027e00dc01f804117c22fac322842d0e46094c30f8a8482f70f142f987390ec9034e0e181c703822b6401c8bf5106e2fdc25081c5163225fc2f581b7077a1dfc3c0873d0e721b345fd858701a6183c37186f50dee2fe45f98be70b5a04ac16886771ef5034e0e081c317ea00e42f583bd0efe1ce45fd85870f021b3439e81c715b220dc5fb84a10226071458c85f9036e17f40be80d317f2066416881970b5a05ec5f9929317d506660e081c300722fd441b8bf70bd60ef43bf873d0e722fec2c3817d01a62fe43c086cd038e2b64250878b022617e40db85fd0c5218ac5f58be1033223ec45185ad25262fca0ccc1c1038a070c58c831d09ba1c3c5f2869f03c2185a069c1c1038a070c58c86e70756034a0bec5eb077a1e0436681c3038e070456c84a10542044c0e28b190c4e05f45f5804102f6065c5fc86e7075618ec5f38bf300e204ac7774197863a1c420bdc1c3038e070456c81c516320104150817b11f505f631381c1038a070c58c81c715b225fc2f581b70bfa067c31c8be117f20c6401f82d10e2216b447c8bf30f620fc407880ab091105ee0e181c703822b6424f81c5163214bc2f585fd09b6210c078841701560f94236848917dd05d642486aa82db071c0e18af3010e30620abc45f0bed04f634a850d099d04e634b8305058d03ce34882e10589034625080f080a3184438a8646807307040e1816d1f2607040e180d10072055c0a9883717ee25fc0e28b190bd60ef4079813d00a21e0437a82cf0dee034e5f98be702563dec33b8f7680a304f434f80f301a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x764137817b04ae291c1508aa701de20fc0e5804d185a2ffc1d183a5058226dc5c5891d156a1a6c2f78a790eca02cc53f912082f303bc491835b154e0a6c14f89f113aa05e40ed82710206013c009417982f6095c41f817904020a1410582be82f305ec12b80ef06b2092c0bc849f86420afa1acc923009e016c009430f824e45620bdca1102f60a541498aa706b625120bdca11093e03bc41f81c903960d644a28a59136e02c413f882d0b7620ec0bd833d068a013418481bf146a0c8419189d512de00fc11341bf8612072c17b82f9025a049c3668a9312de0cc455686d1156a06962e58afa82f728440e5849f06b2251452c89b7016209fc4158841069206fc07782f1107e291c0da898b034a0b44558878706ba1214184817b009906961bc825882f7284424f8a59136e072c1ac8945016209fc4158841148e06d44c5882f069206fc17881a5146a291c1688ab10f0e0d740bd8485144e0c3c086896e834b291c5088359128a29644db80b111160bc40e583a106022ad487c9121029a069453f4a598f2e097a412c3b926c51e5e1a68796893f0e441c1838f156a291c4db834d186d0d6e077835a86b303bc1788a1106b22a9c1adc4b50d090d663338669156a29e45e08b0086370d340b741b5829a0d6c19b41a585a2262a077c0ef128a0ad455381a514220eec3338669156a29e41788b0081df069450883c3051a072c0da89d505560acc4f88c33154e30fc4db80b1071e09fc41884db01de0204042808913162994115c5a7031d06d61dd822b036a105c61d8ab484570f2440b821d034a284414681c9039626dc058838f04fe20c441684db0b760d64881906901e208ac1138ba3093e189c18d862114b220545564817807e205c4b74359834a28440e5828d136e02c41c7827f069206fc13589f10a923d048728359146a049c186896f188e12121acc9f1034a28440e5828d136e02c41c7827f069208740df80e11e820d6415b8a2706be1ff6189848486b327c40d28a11136e0e3c4458a4706b21ff20d2c3bb054630d40d28ab511561dfa40fd1f90ed647ea3fec94513aa06fc0e481cb0ffa289c16e8c4a834b0eec61a82a3054e251415289d505522a9c3c58bbf036626dc1c989f1034a207c4b78127070228d41af8359189a289a40fc2a3054e251415289d505522a9c3c581bf13e20f241468c470ffa289c40b864f061a28d415b825c8c9f07240e5864e902f00dc0218f3314b11ff614681c906264d920d2c5bf072625140df89f1051a07240e5866112de311c0d28a27062612143d487fd103620940d4822701c6099a0d2c9f1051a25141c9866112de311c40b85bf072606fc0e4808504ce207c1d787fd16460694186814d146a313615b8a46988f0d7c1b28a27102f04344c546618392072c01f83190702089c1af8359102e289c5238661056e0bdc51a4c35988e222c2e88c34988f0a9c4a282a505460a046238c3f136e008c6268c4f85ba07aa626c1c90396312e5d991031893064c8ac4c478bc627c41e181c90396063c4c58085215a0b745a64c3f87764d8a61ac7d7186a29e261dc5d114f219ac50882a90cca2a9a61ac83f11721f1c0e481cb050247bc234910298670d3412c4c31801a1a4416f82c30b6716cc1624c2f8d1e1332616c39d0552013238ec5410e390f1e19587228197028425480cb078d30ae22284cd099e167c614c5330c79309e2cb85330b82015a466c8cd0d8d308e2a987ec966309ec3e347e183061f8256dc6191661084603e8ada841308441044c1f87b62c5260ec3db0c0123e60e588f88d5f0f6c35741b7841e06da60dc3d919d1176e03e85da87030a741c04bad8c462eb2215c02b08551c6630d87188ea700b43a9400f8c26003a38ac6110e290b9e01382e6848b009c1224c198d2a1b822f8c61b0be1305e1d1828a981f303c2b58a4a982b107c1794c0f9496158c41b4c0b87c2004a603c3df258d2fe6159868897ef016c12a48a78c42229a3e6c0250f9922ce01788b2962f184c58b4875806621d25fac02f08652fce9cf887b097d2eb60198bac97e321f42f6818e97df00840f8400f801e004458b4bad88b2108c11f801f17592e061f08b5e87a711ec1e94a49806229225becb81255e4a843618b7d03f52fae312860e97d312b45f04be78b961bd25f2c64d17c30acc34244bb89e612ea3a8c4f30ea12c5e30e8b168e2b1a2c38a86c097bb1a5c30c83f2927313d42a7893897b3154c2a8928a87d31eac1f4414788ca051a5e8c55325152f3695092e107d12f0e3b58730950b13dc5424bb3839607248cf48278aa2209a5d6c217158a01b25d4c5cb0ef12a1617a8a8496fb08745be43a7874e1e025c0c6750ce12a162a78adf150a12fa0abc6011102227c2a8807f02ad2dd603f807b22712dae0c9815e82af13b40ab816296cb01f45e84b538aa2492a59ecb9b0d8d0fa611083e89677172c3bf4b2d981609623d0c07b03262cb43d04719883e1c6432347ed80f6064c3f687a0931b263437e4b318e2a014432682b312392cb699e813490ff4b8c4758ade885721fc2154b298d161c5436345dd997611ec2ee8b1a964f1c5437e4b2583262c7e3b589c888572cec5d68235085608640f882a3073a2c6663f804c962f2c5c11b81f1189207ba587cc7f00752bfe0c9886c95f70e6c3c0487590ea0a1c2a641418396) (ReplayFast.packedGroup 6 0x20fc0e58287051225a416982ff064a0c845138aad04ba06f417281f10c0a31040d641bd944e291c0e581e50c6e1a4414e8761156a2ac453f86a324ad05e606880ef01ca20fc19e8345052205e40de82938a920132148c345067a20fc17f896911320132113c0d7122e036a0dec0ef068a0c1c0bcc34f044e28440de8391071e05e20dec0ef064227541138a1105220c8c4b781bd064a2ab43c48309056e289c1a780e50156072c13f81b506922ac424282d106c2262a113c0ef06420adc06881bf84ae2d32068c0ef01ca20fc0e481cb037e03441a2834f044e078417c82ff23f1089e07780d1056e289c1a2833d01ca02ac41f829305fe013412d828d107e07240e588c3055a0abc4ea8945154e0c4c40b84a1044e03c426d881c852703441a78345037e07240e582f923f103460df80ef0392072c068839d07420c0c178829281a306fc14d82c501a203bc41f831f00760972068ca4701ca07240e581bf1f5e3eac07780ab107e2844178825907060be48fc82ff056a2754148827f10620d2426d82cb144e0dcc02682ad055e2514553881701a10b2e1ab87fc856b06fc12c829b107e082c16241bf81ca0a1c12f80ef06020bf441f833d009a0d3407288a7050e0bc43bd8ab5142219ac3338a79154e0ad448b882281df039441f81c9146a03bc0df82cb05e20c2c17b88a7259205ec12f825b068a230c28b877b065a2a4c55a896f0daa04ac8b4430b8d3a0b0a17cc6cd039607248fd877b14090bde07782cd8392072c8f542cb81de03940e481cb050e47aa14dc1c903961a5c34d829d052747e450291fa837f0b540df80e5107e08a63ae896883b30d1412f41bf81de03940df8327107e097c1a288d0837f28d45088389015607240e589d505220c3413f882d0b7620ec11482f902f60b5417086cd0c4e07240e5871f23ee1c2c556417b805e084a077c2dd01dd05e614d89b681df28d407280ab107e076415f834502f203bc4b781bf105a05ec508896904ae0cb40ca417b907e072c13f817b051a01320dfc0ef12de28d415f8179069e289c18581cb10760be43668293066206fc55689b70da20a6e2168ab4852728d415f8a2706164de41a281d9107e0724026826b052503be51a82bf02f20d14513830b03b20394055883f039606f40778969009a2844146826b04fe27c40ca834906be0acc242878b154d03be51a82bf02f2289c18580e501560724077883d107220bc9c6817b1422095c149c2cb13e105ee1e481cb04fe0a4414a829313aa2a9c4a28247096a2dda0bcc34f068a0e341c58ab5136e174c3bf40ef868a0d340e581bf05ee26dc09581b10b9a2a4a072c17901ca03bc16c81d881df05e416e80e5057e03940bc817b01de20fc1a28257009a0b4c0ca823301de20fc1a2804d02f203940bd825705a606541978aad069e4be451381cb0c2a1d840d6cab10d4648fa0cac1ed02fb181416140e582f205ec077883f03960e7414c804d05fa0b4c19283230642289c556896f13aa0394523834f04ae07b40f58615004a00843b0810315622514351803f21090396077817b073a20fc0bc8299009a0c945568789032a26dc169832312de289c0728357070a05f40d68841066d0a6619e8a6683b30cf415f41ad936e06e40bd839d02f20394077883f009a0c2416983250642289c55681b5156206b41a7825703da18543b041ad936e222c5238c43029a262c2d4818e832b0e7441f88b926c505e60e481cb02f2440c0ca829912360c141288a9321c6444c27b910a832b07240bc90e302f2072444590f7136e3cfc0e591031e7a0764072817b01de20fc0ca81ad009a0c2417e8a35024e25bc1988329065a2ab451389d505360d5c1af8a4704ae27c214dc1c903961ea459183b110364e3441d8229059a1c2c17c41b583922cfa0d6c1790392222c87b89b7067a291c0a68311131505e60ec80ef107e05e414d82fd009a1d7407781d9107e05e414d82fd009a0cf40bd820113aa0c140728a27062606b419e8a4706aa072444589b703720e141ac8b23108206d419c898b0e4e0df43bd8a7f15690d667c681931ec90a6e0ec80e502f603bc41f81c9146a0a644db838b05360cf412b804d13e20c240df883d1072206c9c68359144e0b2e1af82ca86b30c241c581c903960ca4195832712de2ab44ea81270f12089c1148661006e18ac4a287c3154d0a6e14c89b711160764077829a853b1a5c34d877a8537291c41f81c9058e0afc34b869b0ef62ad416a804d06ea0ddc4c58a7f029a46c214cc1d901de20fc3cb82bf05aa0b6c026417983b203bc41f8179136e0a6414d804d053a0d34412429d946a07240e582c7057e1a5c34d832b23f210b455686d115690a6e19e829904ba0cf452383c1146a07240e58faf1f560764072817b107e00ec2268a2685330764077883f0392072c48d8251152647c414d804d067a06b60d68298853707240e582ff22b213dc8fc429982de4d8a0bcc1c903960644445817883b305ec0e481cb07460a144458c4b136d05e66248bb281cb05ec07781c9039605e44a282a1154e076407283a3050a26dc88180b3123a29e2072c179128a0a744ea817b053227c412b81d9053603bc41f81c90396082c0268273057e080488180e521590a6e193849e83b305ec0bc8945053a275407781d907722d9a0ecc179128a0a644f8829d13aa)) (q (ReplayFast.packedGroup 6 0x46ec16582cd08b50b9616f861503d90b36059866512910b2e4e48a89177202f436f8a20855f1cdc48488ca852f0b2c0d34195832a0b320dac345107e0c9c0f088d0832b034c06885ff036a034c1a2833d107e06541438823052e0bf4104804d056214c214bc1b5032a208c3db84a9005e0a1c02280d3068a0cf441f92c902f61204158804d04b608ec6338cb0836b034c08980d0832b0114069834f068a0cf41a6833301a220fc0e4819504f6095c140804d05fa06d43e58033043231fc11e830b0d12069c2bc89a71306166c22f89f72356443c4429164836b034c1a2833d107e0654140804d05fa01141a7834d01a206d42bc82d5061506d617e85ed0bde165c2cc84890886069c34e84cb061614641959298832b20fc2a68195036a01140698345067a20fc28985190d3a0c1460c86210dfe0854195820b16f5065602285f50912065412d41b5808a034c1a7834d066620fc0e482b5036a117c12384a7095212941fc8293035a444c8b491af110a064c4e4866713790a4e5518a0d0cce2a620d6c1c90526438c0d6916a8527072427d91a3242e2c9488342478a9a12220dac2b5039211bc123404581a60d3c1a2833d069a034441f81c90bc6170c2e285c70b8201142b28293055e0c2c0da87b718c60ad417e804d0502091e14b8a1515ee24bc883871321c506d612380d301a2170c2e285c7008a0a4c1a2834d066620fc5d9825b036a078418841b581a603442e185c50b8e17040228293055e0c2c1a781c903960bfc191915905ca06d2123c0d301a2170c2e28246855f034c06885c30b8a0d1419e833704ae20fc50a82af0eb10cde16a80d301a2170c2e285c7008a0a4c1a2833d069a0ccc41f804d04b60784140831117650a4e16e8345067a20fc1858247169a0c8402682a505662852123c5e704ae065659a8a14808b03442e285c30bce034c1a7834d034e110c022819507920b4c1498247066e095c5bb8a14866f01140ca80d10b86034c1a7834d034e110c16982bb0586011441f80d3069e0d3406881a707c218145b692e4832b034c1a7834d01a2069c2e18443008a0aec1a2833d107e01341358b7b05ba065215dc345067a20fc15b82930642230c5bd42938bce178c5cc845d004a07aa0a5c345067a20fc2a4804d05fa0d1419e883f0a920134169814b04631824161414b868a0cf441f8231001a052c30282bb16da07c412b823311a1052e41f833d068a0b0c1698292808b03442e085c50296011415ac697060a1884383404581a2171c0a585c30b8a20fc069834f069a069c4d387b70392011488591a7244648945929160808b03442e385c30f6e0724022911322d2235c90a404581a217042e185c503920114460829794e62a8c3358a0c808b03442e085c70b8a034c1a2833d107e072412b8281009a0c2417e88c1097e26cc55189ef146621ec0dc878507261b449578a3706560cbc1988a2513a625ac1af82970c9e049c02283ed22b9052e069834f069a03440d385c70b8a170c199883f0392072c8fd91f1066e0ad40f08349029647e21a4c5c10b8a1a5c17f870106730cac161414b8392072c0a59158856b110c06f80dd056a285219bc0d3069a2ecc06885c30886171c2e285e7068a0ccc0e481cb22060c44497825b012a2032188c1c90396440c13d828b05520c448ac430f93920c3c4d64311832622144e4830f8cca26f215ac25b005202541b441a38eba0ba20a6c2fb19d60ba2069c14d01a2097c15a80d303460c4414881c90396456439383b7073a0e9417d82c723e21a4434b819723f20b9418784f7147e2a8c09385c10a2a14e44bb431184be068c0e481cb029a0c448fd4313807622aa188c25f0d360c441ce82c68623097c069814d05210a6e0e48ad3147625cc56581270621053612f8285050220fc0a6804d05fa0a6a188c6d122d1053617b875d02990be60e482f9053e2b4a187c95f1345053612f828501a20c1440c814d190606161bd8cdc829b0ba412f828501a20c1440c82ed056a034c0d181c9058a1a440c2814d222a46c4912923322d6064c27b8bf3026905360a6830d83920be4186874d2222459c5929230861b07248b2922f19c22c7a17cd1ab0e9a46b20a6c1c904ba0de41bd8991138a2b4c528814d053f1dac8d7422985a60bf415f41a385ba0afc16286050fa6068a069c0d104be0ad406941b5939225dc0948aa281a70a1c41f81b505f20a7c06982e50d2e0b1c18f8228853f0a2441f869b1156311416340d38512034c14f42f9907e299c1698968853f2724143883f0392072c3ae8969063e0ca451f830f12ed06d614482c5053a1a443028c210c6e0afc14381c903961f4c18383c106120c94191819705f227245698a55145a277c567897703720e143c3835d036a1a8c1c0829f23ee495c4a98a4d18862d841b442f9858a1814610863703460b960e481cb103d0ad612f80d1107e171c1d182b505ca22e40d842e581aa033c14383a30b8e20fc0e481cb05ca25a44ac86090d2e1a6c34e829d22b247e48fd91f109ee1dac55185170a2a14d420342e585ca0bde3ae82be85cb0f0414383a3060e1d7461042cb8af2166422142b584be0e8c48980d085370b5415f429185160a8c12e41bd855a024413c41ad8ed6288445489c882f305a4077c39f058d0396921874d247903460bc825f01ca03440bc8a6701de) (q (ReplayFast.packedGroup 6 0x52e0e4814a8377034c0e5883f04be09740dd820d057e0b5401d41bb808a151c222825d0bc630941f081bb00250aee67384888553468c2a9920c84530cbc10c4197984a0f8424483f90a82177c13c83c10e4607443904101808a151c3eb85c901ca034c0e581970c1208a415e879f03660cf434b877d0d2220fc222810101a2072428a85ed0a6e1d8c13782f90297154c8b092230296442a137c1c9246646c48b591150297064c0a5422981a6072c02285470fae17240cb86970c1220fc2228101009e3094072825f04ba0bac1d984890a2a00cc29c8b0f0241072e1a29386832f20fc0228547088a04043eb85c901a6072c114832b063e065c58092990a2908a606981cb036a20fc0228547088a04043eb85c9009a0a042a6825f056e065c28941cb836a20fc0228547088a040416182fd060a145c02682810a9906d619e875d0589065e29b883f008a151c22281010fae034c16182c70eba0d1458092990a2e1534311803305022c620bdc287036a05ea0c0c2150416096a0a5c9a113821b444e441018d3a0402069c0e501a201142a3883f0392072c5d991fb0aaa154c8f780d323e104060ca83cd185103960228547107e222c072814b02020e7c3e3803b177d052e16a80e5869a01142a3816f1116034441f81c903960ba415f839f0f8e09741518379009a0bf48fd91f10a9e47bc3eb85d1172d034641f88b901a20b4c0c080e50d222d1419282c281cb0344169819701ca0c845a640e581a2052c07282d3008a151c41f81cb061609fc2228c2508ba05f45ad419781a20f040a580e504e2063c16980450a8e072c0cb844504fe0c2c19180270239065e1388b9917aa115a0a5c14b045103960228547055203940cb80d105a601142a381cb04fe111435883b325d5065e0c080450a8e072c16687d7088a1ac412d84530b4e06545628196830303441e0876101a20b4c1e086910eca0aec17e82c281a320fc068818104de0cf41a2804d0a921d9415dc0450a8e072c2d285a1088a0b2a137c0d104de0aea165c19504fd0aee5338760830320fc45c40d1907e22e40684101808a151c445834d107e0afc3e3825d074600ea068c0d1107e097412f8a6704d6060402640d181a2040416e8345107e0cf4026826b057618145bd81ec85770d1441f833d009a1524022854703960b0c165827f05761112165c4cf0a160c1a068c83f04de0cf41a280d084df097c16f8691058a09bc41f833d04ae013415282e4852b0b7c644426f868a0e742884101907e0404135826f009a06fe1a281d903030e7416e82be82030a64080883f0a9201341a288d2820301142a3883f039603940df827f0d3a133c0ca82cd0a66015c08084af0302200c22b4181907e063c19b82dd09be0c2c1a28065054a2342080c1bf059a072c022827f0302063c01282dd09be028c185810100c9060602281cb03020a5492a924b218227dc22584b505950b360228547039609fc154c69d14ed0a560e582a90aaa46ec14a90a68553072c92390bb052b1d3414a427f84fe49448dc8555248909fe13f85530a9e46da13fcb53238106fe0228547107e072c2228c2504ba2dec12d8345009a0a9c19b845d0b4e1ac40ca8197832e490c0e5855323762d3c8534197839649349288b4f2179065634e84cc81cb01142a3883f0396495c8de85530aaa493c92480d38d3a30aa027c6b1185101160e580e5009e48fc0ca80d3068a0cf441f804501a301341358b7b05c90116069834f067a03445d3819501a2034c1a6834f008a039402782d30396065c34e830b064a2d1491f4197839615e42cb852b247d03960ca814b01a5013e069834f067a034434f8197069a013c6648045037e0aa413f82cd01ca0a543a680d3069e072c9214295932229ac04589fa81cb065406880d3069a0d3c022833d0d3e065c1a2883f04d601341698295171e069c18580e5064a28ac54786a515950a560ca80d3067a09ac13f80d1069a0d3c02281bf05521a7c0cb804f19920f840728295095232c43cd822e81cb072c0724295932229ac043894e84ff065406880d3069a0d3c0df833d0d3e065c0278cc9068a0ccc41f800703963c6478e90a7218242fc3ad874d121623fc4c887ef268e057c188826104ae09ac32e8a1d009a0e3c14a830905a628ac1b087a9105e09fc05580b1045e253a188c0d101a60d341a78045037e0aa44fb825b014f129c5c5404f81a2034c1a6834f008a06fc1548195107e09c401280a7014616742bc857b0d3a302c16e8b5b04b607ac1618613009e31da166c1cb24790b2e4f387f713090aa62cc843f0af506fe0ca804501a60d3c1a2833d069a034441f829705520134169830b064206fc0698345067a20fc154804d01a20d341a78045052e0654169830b0646096c1388cc9023a009c0ca42a98622034c1a2834d008a0b340d981950a9209ac06882cb06c60d3c19e81cb05510cde0128c4e862322640ca42cd832a09ac141825a85970344069834d069e011414b8195068a0cf441f82cd009a09ac16581e104b50b2e0ca80d3068a0cf441f80d1069a0d3c0228297059a013413582ca859b0b4c17f830a8597096c06880d302260d141a6804503660d3c0ca833d0396095c0a5828b05530a9415482a7061e0b940cb82cb059a116c49680b3224244743a68ad30cca2afa166d11b032645ba165c1cb21f2) (ReplayFast.packedGroup 6 0xf6c7fe412d838207142dd8b91166604b45d745bb8b7637fc0948c8e8b7704ac0938cb28b6721ac1b445a98b523fd210ac2370c3a08522d4d00b081e3bd22aecb050a2323ac1b044e58bd617cc1de8039029a15da26dc1c1038605aa25cc5eb0382070c2f9816b02d20d4c2ba426386ae201a003c00704c506060038180896b001c43f4157800e055a01ec0070079127e0038c1e8183001c0604485800e1e82108c0070421116e0038c1c886b001c21a444d800e32aa21cc007257110b600388f0878f001c35743b1800e290a1d7c0070f490e460038b6486cf001c1b3438d800e17da0b0c00702c10e2e00385d48223001c0884389800e2e121c2c00709710e0e00384388703001c3cc4373800e1e521b4c0070f390d8e0038b1486c3001c971435f800e21da1aec00725550d6e003860086b3001c9a14357800e1e9a005c007001501ce00380728693001c5b44341800e2cda103c007040d0cde00392ca862f001c97f4313800e1fb2188c22504463eb2187c5eb0bfa186c244430d800e308a169c697058508c63b5866c82fb08cc169823102fa07c2184c40f0c661dc41f640ef8d3a0e6407742f985ba0c2a17bc3050f463062172c5c504a10b36310877283db0b740f642cb84a206542998b56857b1884182829e855f1d843b3855d0b420652154c7230a5a14f4265429f84320a9410d429b8ec22e9c0d6876485274d5c473428d8a7214fc265426f8d2e4a6415a82678a6e1f22118c00d04620862123c6970dc108ae158810a845314cc2d0805684130d0431b41ef83b2474c5e8928883b30764946855523a907662a8854f23b5063e152806881230de404881d90bde063a0ecc0911019024e049822a839309ac12081ee83771a4416f85b2836b0adc4b68194835b1394617418786462c320c0c3dd0f4d05ee18f88ab0eae0bc20accb410ed60aba0a9c2ff05aa0b0a0a5c61109d230bc34784cb16521704466851881cb047409185a3031d034e34882c481a3186c307405f80f62daa022c04500b7016c2a8855324e1016e93d855524cd01168e891c70a9e4712003c83f000e1a6c1a7805f008a0bc44ac8968808b017c00380450a8e0d3c34d8749107e016c06882c10742097462e825e81a3001c178805b000e01142a3834f0d361d2441f83a50625016e02d800707720f2465b405b80be001c34d834f107e016c1428281009a0bf4163405f800e1a6c0228547069e06143a3405b85e2001e022883f0392034407280d300be0684003830b05f60d1402d8181000e072402280d101ca017c0d082fb068a0cf418580d3107e0a043ac405b80b6001c0e4804501a2039402f81a105f60d1419e8547032a0c2c3f4814b01a620fc30e86210c461dec24a806102a60a04026832905ae1a0c137830f061a0a6a0a9c0d101ca017c0e4804503421a742a384cf09da016c069862302a6018400382fb068a18843bd814b142a2bdc4974153839243dc88a91090f22441a02dc0070392011406880e500be068417d830b02f6034a003c1c9008a0344072805f03421a742a384cf032a14cc1f1814b01a620fc17e8007050e22cc01780df1046004c2e481870952082424080570a620fc427282b100b60e1c3238254800f0724072805f01a2001c8d290f7236206b402281a10d3a151c26784c301a60c140a5883f053e11a44e48a21151202c42e482470952254a003c1c9008a0344072805f03421a742a384cf0986034c182814b000e15548af9109032606d44e44007835a072402280d101ca017c0d0869d0a8e133c26180d3060a0c0417e82ed09da052c41f80071f923f34919921d22d644540c981351392266c3ea933d0fb20e443f5885911da227436d92170c4600cc10b815306660cf415b88c302b201344cf899706ca0a341588317164624a41d7808504cd054e022854703920344072805f034206540a582e91346054c08c897a836b15543b5921a835b034c18082fd107e0a04026833d0392011406880e500be068c0d0c1a12362469c2a791a483434e542aa85532431052e07280d3029606841429362834303940a581d926c5052e06980e5114e10b40a585d1032e1e7c30482eb02f60b0a0cbc3010361061e25388750901052e0178287142a2bdc06d405f81a6039402285470fae111461281cb00be0a1c23e8b0704b6052c0d88822829720fc04a82ad19620134080c2fd0475017e02285470fae034c0e5805f1602188c310861d0c12040461280e501a212242f285d10296040406980450a8e1f5c02f8623184a12242e8861d0d02072c580862104a2039406881c905fa083c1048293035a4e848b4414b85860f1c154405f81a6061c0a5805e830f0f8417588b30341052e06981cb008a151c58087d680bf034c0e5883f008a151c3eb8c25030e06ec0cb804d05fa040415a80e5036209441f080d1091200cc1fc801318fe086402f82c3065e08f461e869104de17b43b1814b05f1065e41f80d3008a151c3eb8c25030e06ec08082b5088a0f84068833d05ee2c1c0da825d0402083424481970c0a2cd4139801307f2192400f870c83770a041234187808a151c08080d3184a11143eb80e501a220fc2f185e50ba2173c23e84790376061c371845c830f0ad42a3825105fa0aa4195833105861a44114800d030d0aa62a38251039209bc154814b234e453414f84f51545)))) (q (q (ReplayFast.packedGroup 6 0x17f4043845d00a23ff41d7900f07c23dac0e085fd079e0f743519005197603ac7a28f93032626bc34289bf0cee402c1878311201e07042fe83cf0d0a26fc33b900b0d46000c2a380390bd60ef412b899d04fa199c7e889cb0066085c3bf873d033e04b2028c0870bfa17cc21884548007021c3d780a51e8a01ac0018039066602947a28cbb0d460dcc78f900f013240141f185f90796071c0e081c30bfa0f3c80d880310461f5c7d98fd10d0a0b2c35383411dea10a41259013043e01442d48d32800702947a28cbb0d460dcc78f8003010e071c0e081c3010610fc64a838101b2318413d92a1005e3bd47e881fb1006087c7d940a586e63c7c05280bb0f5a3dac04c900501d63e4c0c980870bd6071c0e081c3078a17cc1de88031f6604e44dc892b087e15b44d7901b0eca02d44e3899d04ae2694395877f139504e61b98f1f014a02ec3d68261013240140758f9300f602ac001813908720ccc16482e881770dcc0118f1e80070264802808701763d140018f9301d61eba05dc087002a0dcc78f87ad201e09840028099200a11240e181c5023e13a480983b100d6406a001c149010e3dac0c987af201e02ac00a8005013240147b581c70382070c1e285f3038a047c27490130ece109c77a800301762bbc2b6874d2035109e04c9005038a070c00a811f09d20dcc78f87ad04c200145e99013010e403c04c9005089217ac2fe83b1203615b424487d686e717cc2fe8b6f010d02e634e84e905c21b2204cc5f30bfa021c5b78099014b1ebc04340999e3e0f740e081c3013200e419980b902d6029409c40bb9e8a00e41998f6b038e07047c981390326000c57540b981320f8425b8f6b0bf217ac0e385fd038a32ec7fa851309ea2c445e786a71dea10a40208e6681330264052c015096e17e40e185f3038a1c1408f82e109d50266041808987ba0eba043c087195e3c7a043c0890cc63dac043808915ae3e4c0528f450326070404c83dd137215b48024099814a3d14043808915ae3e4c03d809904c2139409c833310ca18dc21d8fb2814b02240438f6b1976110c22283d51fea117c2a3879320090226043808900d63d12044c087069e00e47b588971f26064c04482611ffa01fc2dd80870bd617cc2a385770c7e0b240528f1f09ca0dcc970886503ae3eca052cf6b112e3e4c7fe85bb010e120400a80bb0172119c7fa4089838e070c05280891e3d02666578f1f0112021c7b5806b0132109c7a24481838e070c05040b9862602e403940898b66071c0e081c301122fb40428ae68113071c0e081c30116022456c443b859210e20b6c54f0901021e26d8f6b038e07040e188971f2632bc78f84e502da10ec3518cbb1e8a064c4d5897d010e24aa21dc8971f2601dc27283ae82db3e4c03b901b0bd6071c0e085f30b763ff42bd8555007204e4005836910e21fac21e843b02ba117c04580dd04ae05b22eac54f09ee17da2d9c1c70382070c63a8be3010e2b82272c01b10ca3eca26dc33310ca32bc1e283cf0f6512e60c9815a890316cc21d42f18c360fca13cc2e10c7d03ae2b784da817701ac1e783bd05e203ac178806b079e0ef4145834f0d360f142f980bb058e0c143b38ac881770f7c98680bb115604b42fc83c50bfa0f3c30a82790ffe10ba05dc2f1069e1a6c09683df00d60f142f9861b033e07443b38481006602ec10c4481879e0ef414541399f263d141898f6a825b01ac2fc85eb0bfa04b41fc86f3069e00e4243856d02721452213c1931f2504b603583cf077a32da035c06b025a00a40e381c110460f2c0e185fd0be60f3c21384b9181212041268a0907a912e65e9812c884f01ac0968029038e070441185f9079617f41e781c5084e32ec1a785d480d7139425c812d00521a6c00f81c7038a01ac0cf806889cb071c0968029038a108c057412d825a0f7c65d84e50c3617f42f9930d08aa184c0e381c3078a0f3c455878f04f113960968cbb0062071c0e088230bf217ac2f98897069e139401c861f0aee143461e431180461eb20f3c079114104b67b584b90dc23fd477a81c70382208c1e583cf025a0c443738fd11792092c7d9821f03cd12e61f080110901079e1e583c5079e0ef43578873200a13d40f343118b5204b20f3c1c7038a2bc40208b58825b1b8434986e31dea071c0e0882307960f142f983cf0c66094c35d812d069e22ac01c84b90df21bec18881e515d21d9c3a186f7269a079c31b46fb838207145a846f9838e07145818baf007e34c235dc6930bf217ac1e285f30a260f8c35786fb0df20d3c31f930d0e861aec3b346338dc61b9c09686e10bd617e428983e31792071c0e0882309da3fd41f6885310ba4b843d586328dcf1b8434986e3038e070441183cb078a17f42f983cf069e00e425c8bc9059e092c3b386850e861b9c32846e38bf217f421446e1838e070441183cb077a0c1c36fc69b0da30d3c16346af869e0bea25cc3e107c612e435744818bd6071c0e085fd09020362357c5eb0be60f841f185768d470f647fa469f80f60602341c3d90d0607ea344c469104d1a0e950838086231a0c1888fde8d07087c1118fbe8bef0f742fb4661a55e0d622fbc5f7097d193e233838c8c930ccc3ad426384c6075231cc077030118ce77a8fd10c723eca300c01706ad17de00588828bab17ac0e081c30be600e40b485768b77) (q (ReplayFast.packedGroup 6 0x2076019829f0c0a06ec63f82c290370bf4026447d88ca120a1b3c47d00ad086e10c821b043a09ec1b34819a1f201fc88c48178cf606bc2e881628133026424f436786ce22c40b04815a69613f2406c27b016d1ede00c90728c9b006c84f43e990120fa20abc3dd02ad191e3268be90c8d17fe3eb87b70bfe0baa403c22317b5200e309861b10032f9432346938d2604923fec55b00ad1ea630f8033048f091c18287738efa0b1a134c40f0446212c13446b587ce1484209457182664cfc94e43938b2e31941c942678d6a099a14ec3bb0539045e2b881168e770f643b944db80f6136a107c07f041d11c62da847084df0c14137430d87ba0c32300c61115b513e615584f889cb0f643004393806613920bcc34702f106a61c981a88e730c9c3fe46e780461ea2345c68b0dcd18f634c863c839300840e4442b804210aa38cc6110e3117ce19085f28e270dc439d45d38d2a1c4a2e6c53b0b9916fe2cd8738874f174c1d34399805a0084605416d87ba112c03c816c854f0a9c5b841a98b7e06a20d9c50700ad059e2e3839902ce06ca3ffc39700751ff61558b1c8fef16642e080568fdb0a9c02640c187ba03023f1c7a3211a088484147dd8c3e1434201478b98320c14310878a8f33119447b8906892b0c2c34e82510f1a1e64383861909291f6e2e085190bda15ea3eac6af0fa705ec31f4633869a1f1c319825c8d271a4c265477b803a301a069c2e101a617ac27485bd02421ed43bd859d1725136e13e84da8f9300c430f8ae28bf3284c4a384af0bf1131e30f86950a1a2c244c687c10ab6131a3e0c47908e6015c29e86348f6712b459a47b18d2a133a0e0c04d0382090612081ea8f5f1a5c28947ad869a0afa10bc0330c46085a3d4c183013d1d5e3ab8b408753153c103435387b20eba0b8c0d9111a036a08bc3e3022e0d4c1d4801302e2033c3d3c3a312291e969a587dc8f4741f4901822323d51e861ec91fc8f3b11a41c6473b8e762e9a19bc079066d1e6e29e849517360b0a3ccc2fb02261c023cbc00d0b86171c06f479587ba0d7a3c9c27d06cd01461ee80508f1f0c2c3c5c77d05f51c0e1ec835a8dff1c0c37f839b16751df614f821b18fe16a23bdc4c102ca0482363c6030c121b1a2b0c61f0ac11dce1ad846d121d1dc61e388708ecf11d422147638b2e015a06ac5d101aa1c423b0c28d03f51d662258382819b12a4066474385c2322221dc7db11dd0e960be82dd058a0b0c2eb854900c90b061708246853b16a41d18168852b064c2ed420585ea10ea0f6c2c1052a180c10281ec852b0b041d2829d02fa1d0c3bf8b3b0ef6179418288a50a460a543924743869e1d0a3abc85707dd1d0e1d2829d21b90b061d2817d054601341bd825700760a74160830510321d1c3bd417d85fa05f239ec07d14311cb62e38b888e3f1a6c37142bd8d2e054c01582470c420c1415e82c70b52086a389c00d0e1b187c2868705899e132c37dc1631872170c2cb8c6500ad1be641486f7a69613fa375c5410e410e061ee8380801f184c007936a81a30f7c06841f3872a07cc0f8832102591b9e30c8b268dc70d3c18fc2c5063e0b1a31ac695099a132c2ad850500ad16562e88a7089d70c94375863510290336066870e863f0c7c275825e85730adc15c8ac8841f155419b420d841a083c2ca46e18c462132364c2b10205041e158810682df05ac46a816e8d77008c0c1848b180e23540b5411796fe15c41a9811702dd116e2328c0108b515ce2b98b948197003406546858c0a15bc34284ce8d47157c53b46938f62047a342c6050ade013c26640cb8306032a331c7c1224d19863da8c028c7b15b4266463784a2013c0ca409b857e026c12e4633858a256401d440b8d36102c0bd85e88bfb0a9c62d45fb864201322fcc2a7020d06160c287608be70e54096400380060a522f5c68f0e59177e293837e88e30f9c238433186622e7a2e6c59f0956015a043c4af010d16ee2a283310e4103c625080f08b671a5428584ce8b530dac1cb804c8b2b0e741e5458d80ee24122bbcbdf06c1158628781628a9b0f6c1d740f1854203c2289cb830bd20d343e382d509d709741ce803a8237170c08d44e58c4611bc61c85c300ad136e4808193117912062e385cd04a110ee94e933f026910e6265886f099d01b6211802d00d910a61e0832701c9109e2a7838c83770b1c161937f06d60132001c00303750f3e0018c308797000c5874229800608a2027c003009d0f16001863c82f7000c0bd43bd8006309a15dc00305750dce0018c1486a3000c607400f8006003a188c003162d0c3e001898285e7000c56e42cb8006158213ac0031495082e00185fa83f7000c2ef41e180061f8a0e3c003106d071600181e08387000c45c41c1800609d20cfc00312d105560018aaa82a3000c468413980062dea096c003118503ae00185948177000c5d540b78006153201dc0030075029600182f28137000c10540578006015a026c0030099026603e800a810f02546584083820e20342c6406b8c424d32028c661114500e6232851a800701ac0288015000a000c2a38039010e112404187ad201e09841a7901b0e0a0b841d8901281072004043406b816e000c2a381c103860f142f9807b02aa05447a2809b17fa01ac3b2901b0e522fea028c0870bfa17cc22a805108be0d4400140518be6) (ReplayFast.packedGroup 6 0x272c33289be82671c7c01083dd07b201249318ba924f21424281928700ae1ff4385810713d61f8c33d91cf225e064c4dc89c70e52272a024c71f07ba0f640249265026649ea0ddc0b304090126024813785660084084c91d12c6110a024c021043a1c7c1ee84ed1752012409b92750ed6217456392390cee188c019927312fe04ec28a85ed0bea14d429b85330e3220040848ad08277178c2f385e50b82172413a8440827319a45114137809204ce284850300420f5c3858107015e097c12e82a5026e1314187882b087e04e430184010c3604cc0b881db0f96093209cc2a501762924307802d051607741dc824a826f18dc0104133898a183c2008012825b02a44158cb8820f140c38585090ade02a41e285a702dd02be413833d068a04b409c40498e3e2ea410e83d909da145c92f876b10ba2b1c91a867724ba08e411e8049067a025e0e5804c8093097c10082fa80430ed41ed86b10a1a49bc8bb8021006201241fb81bb0c860fc438f9271043a13b45d4876b10ba2a2c5208ac7246e19a41008a22809301241ed86b1076a1434937917700421424281871f24e249ac10e84ed090e2ea423b82f30ed608a45f0859f158e2b543298a6e80930f6c35883b50a1a49bc38f927124d60124010821d07ba0f6405785810bde025c5d48be10ed625e45318a91158e14bc33b86790822036643093b709b1025e10e86b10042012405783db076a143438f83d709da0fdc1f880d9012e422206cc3b507b649bc8bb8031037617bc9388037077e08ac06c819110fe04d2057c3db076a1434937917700621424281871f24e213b41798057090e10741fb90890376034c14f40678d4226c2024c32d0a7204dc01086b1043a1c7c1ed84ed076a49c4286803122ee21f49378067090e0fec0dd8adf087604ca010c6b1043a1c7c1ed84ed07d60ed49359271218a140c286917724de008409b84bd065a21f4033848707f606ec09987d1267a4b8440880ad16aa47fc11a923680430fac01081070d620ed428485030042015c1ed850d24de45dc1f590c508ae449438f927109520fec1fe83f1037601243b6813b015e422209dc58107b63fec7ff83dd01c6249449d89370276125c41a84e7276e13644a0404987b61ac41da850d24de45dc1f590c5224a49ac10e800509da217436e923711da238c3de92e1015a47fc11a82370466422493486ef0a5a038c4a5894d0c520122254c02107b61ac41da850d24de0fac86291250e3e49c49358ba917c212a43b58ac701c619dc844845924d100861ed86b1076a1434937917707d64314892821d0042422436480e309530f6c937871f24e22ea4441402187b61c7c938926b076a13b4016841d090e0fec25481bb0ea6008456f91ff11c64b840564487876a0f6c37992370ed621721f5c6b107b60f641f5850d24b10fae1f58487003a1ac41da802d1691121e1ed908887d7008c1ed848724d21ac41da917724de00dc10e83d709da22640198401049e48dc35683eb24d922665a486b0890f0f6c1ec9259006e1ac42818509090e106c1df8056890f0f6c38f92710d6245dc93785090a0600dc10e84ed17521dac531885d246e1bcc11e848710fa12a44bc804112a908c633b823090071dac56346ef96ee1e0c15982168c5f18bc55d8a5f0c5a2772317c62f139e18a44ec462f8c5e18ac52e46a193861a844e346a5865623ca0d2cab9034a296a0d9c50f0365042640186ef021219445c5821682130f74845912724ee08e408486a501c6319c86346a592821a943508933152e254244bc27d247122361ee83d924b5211e0118c068e3b186c488470b8886111423987fc8db7203491c429f87b649b4206926f083612cc934871d0e162c1436d894d11c600fc42341bb8d620f6c17682f5246e1b8414f869d104e06ea441c76b12a921fe3ec88ed15bd21ee28681a48db704cc21d86da90ef0f741ed92670152020c4a347e39636166405443938c46132c1c984ce870f186c61c838708111e8e310813d0a1a0e4c26546eb8ac61f5a112c7e30f461bac112923a8de31bc45d846438c862fe243ac2c706d60b0a439c5e50b8210bc201486f8fae1ff62b287fc90cb1fdc3eb485985ea2164480485d85ea2d5442ccb2f0db9110602b845d0b82110242bc8570036005c83e4857a15e006483246eb843e1e8a318c2230c610e1e20f8056864b0e1c19286eb0811207634e83df103a183a429c4f311391ac61ee83db24cd16a6921854f24710a26358853b00ad00ee1418289007616a412e484d8902256a07bc04d033e03da120c02104d6090207bc02901ee089a154c4e90551212e236818a90830a0419e804c874b009c1d2439380660e4a41fca7700ad20f627684b486130894184483b82260ad241cc3db00fa0d5a416c01f105920de303802111250aa630284cd0c220b1438982a8855f0f8c1674209855e0ddc10448318e06220463e433f85b60cfa417c2fb036a0ba2416c607256d1fee199831e8fc3007460546ed80461f82362c6050ff618ca154c69d09960c2c36283250dda0aa23b9c6050c06094e3b982c28407080c20180310c3600b43e58252905712bc3fb46f9812a2c4a1f3c5b507ce148437c482786420c9c18548258c0a0c8c19482c287d718541f540cb819610ca39cc7390585207e1a2815300991b6630183051039144638585110db1))) (q (ReplayFast.packedGroup 6 0x107c66a8ac324e9041e2c483dd200e400c1ed800904fa03143e288cf0ce619c42d8855710a220a433c927481b311ec1ee912724f611e430486230c3e48e413e80d9069e1d22075c14f13b6471a06cc3dd074e1e0454e83a1133a284c4c08a0f0ab22802043c3dd010a10fc23c84a300ae169c2cf84c908f6449c93d85a50b024c54043841701b205bc8e340d987b60f740c989b9136a26c42d6851f0aae136442d8894810f0f748bc408587ba1c7c075843f010a18dc93d4085810e049c1ee812d01d611e421f847b07e20364042876b026e49e428381b3020e169409c87290e9a2aa493b86770c0249ca09cc9fd15822acc333872f143e095c52941378a1a140c8978057230216942d381ad02de4a148e781af0e9a064c4e340eb825a0f7409380d90ed2021438f80eb0cea04dc09d927b0ed649e4283833b0fee04e4100413b824e04b40aa40eb81b20214075866b13da1ecc54040eb810a021c224865f117e4a8409380d90e3e0f740d5876b24f604ec28480ea835704b4093871f07ba055493c81b30dd61f9a0aac50310c904ee38f83dd035649ec92189010a1a4a1a096c3dd024e0364043808500421c7c22484a3095612b425786f3026e0cec09681ab24f6490c28692870276197c54088bf0cd64a84480413b8cca19dc49f89d114ae49fc0218459212504b625684a301b21da4042813b026e04b433286670e56291412b8a0a827712b425180d9010a2b044fc8a810e56293c12b866b142d049e06c87850ed2021c042871f07ba0f647f9926524b61dac3b792630a161a542828107024e123425184ab026e0cec096874d0e9e04e493084c10e2a497433b8a5d0bbe2a3209bc9f9026e27b209cc72903ba2aa2096c2011581049e1ec83dd24b61fdc41f4107895a1ecc3fb805713e6169439489fc81e318bc328925c81b3036438f85cb1775036604289ff01b21ecc56340d98e3e02144ff833b15aa021c1ee83d901b2499492d874d24c216f438f808513fe0cec56a808707b20364932874f0e9a0f7492d802113c210fc0aa84c11516298c54884930c5a149c208888909ad036604289ff0042278427680d9087e05541878a8b14c618b4078803114922c2c30f927d247619a442c917a81e318b424983d90df22554021841510ce1f3c07880b30272272c1518c1681b31c7c04289ff06762b5401089e107ba0f640548ab70df2161c4aa84a10fae0fc4531804f008618b454884150a4e0362043c71f25060f741ec925f24ea1434940876b175202144ff87b3158e00844f08087006e041c531815507e21f5a083c3d90c5a19f424e88dd10861052043c08507ba0f6492f871f24ea14345d4928325021dac4ff802113c2142428181fb2196423c043895501c6010c89585dd14c5021638f84ed07ba0984042825b04f6041c941927522fa1434940876b10b218dc187923c820f0f74042826104b6314c093871f02761bd44f5802107ae09940f1810724f648043b592790c3e05cc93b874d158219dc100927307e2184c3254107810a098412d8c5302761c7c4f5825d0a06041c4ad812d03b606ac8e89131032626fc32a89c683b70214281826104ba04ec083895b025a143438f89eb04b61bd462981e30ed6473c8c0912f03b6064c21f89b90e52271a114c74d138d078e56a8655158d049e38f80850276098412d86f504ba049c286850303f6041c86890a3219e42a44ad876b025a272c0c9909e824f021409d826104b60f7401090c708a2114c0e38b8b0a6a14dc317865124e502161ec83dd24b608a42b785c10b32130492f871f24ca0984276825d13d6096c1cb80850bea14dc29c850508ba45d40d8926303c61ed41ec9265056e0b5c930874d00ce25d40938a3c83c70e5c13d83d9108248d43b58858810b1c7c11489eb04c209740aa85c107b20f7492d856f0982497c93280210fee20ac0fd84ad218609948fe81e3199214ac930874d12a202144c941e387b20f041b581e307ea4974392862e84530f641ee863724b5080656a8665150d0776394866514f504e633281388313194c4fc41378e3e199433489ff17ce278a023c0e312950086023818922fa06ac010871f02762eec0ee85030a1a1c2c8c089eb026e1dac56a8ac70e9a19dc8bf917b0d1e184417841dd87ba011c8bc41ab8e3e460a0c4c04707b245d2061c69d018501260718934808f0f741ec8049008e496c34a813387b20f7492d80c3815e0c7a023c049004208741ee850d0a0e143c099804703f6030c91c844300ae0f74004845f08f6449c13e8bdb10261f140c580c5238e06442b181888187008402485070a1e011c0fd8443016e0f74024850d004211ec283850f008e07ec09980570e3e49ec13d8af30f4e0f7423d912708be11141a885470b36471c0c98885138e1cac4e5404780420f740998be10092143c28692750c3e087438f8009000a431c0ee923901d6292405b808308be449c13d82010f4e08a484580e3125624d406181270f7e06ac0234229843a0f7411f823524e648043f98805015907761ee90c724f649d430f83d71492449c0418bdb10164b84056920102e6061493b874d1582254433b80e324e6137466f413380420124286871f08e61ebc3f340498042012409983d924c611cc1ee871f175249e428485030e16041c25684af03b600c40b841dba39e44bc33d8193135e) (q (ReplayFast.packedGroup 6 0x4fc20880370c521f0c50b410f87b2448c89887dd0ef244bc3b58a2281d302f405a892a808301041ec810f0086021402388fb24ca1a7412885470aca03a418f833305da09ec1ec8287038a48d417f929d24c6203c3b593570e6d03a61ec926505f60c2c0e286f5065612540439262812b1a7418f4041810a02540878047008204bc3c640418086011c02085650fad010604a81070086011c5388b89008207ec096404181d2010c0238a7117120254083810f07b2448c843854502aa04dc0208a57016626a209bc9570166259a083c4af0e1d03a6021804714e22e2408783d922460254083870f010a010c023810f07b2448c5388b89020e21bc28e8095210e470c09b815501d205ac4d4804112ae14fc3c6416b87ba0f640cd80b3032613fc52b8a83111e1b2c20886270c521e0c5404155821e0f64021925f010a448c09b804711f6499453891c31fee3fcc1ee8937127e24ac248819307ce1d3c4f58950825b0214021810f07b2448c09b8095210e011c47d926514e2470c7fb8ff304f60f7486180e3126e24fc495849103260f9c2a581770bf2249c66483b306dd041e04a83d9021e421c0428043008e29c48e183dd091a12b42578451026e430c0718937127e24ac0838521082216d40c986f710bd043e04a8043010a011c47d87d70aca1bd408785f5095612b42578451080610143ee861b006205ac3e587230c5e423489490c901c604ea087c047010a010c3eb87fd021e100c304868c821f010c04280470fae15942e6878c812b00dc0218085008e23ec53883d9012a06cc8e19265035e12342f384ad0dea497c0968a7514ae1484087412d87b60f741ec812d0356148435a85b510be21e49a58154836700b420241af8086021402388fb14e20f648e1926524be314c43783db07ba0f642f2851d0dea043c09684910826217c43c934b035616d40aac47109fe055405581930ed62e244e541ab954a199454d415587ba0f642da84fc825b298c3328a5c821f0f741ec8a8b14ea295c540876f0ed619e40968412812b010c02383d90956055492f8043008e12ac0aa83d9021e1ff421280950cee49720aac42110dd025662984ab0086011c53883d707b202543eb87fd0e5a10844df91c32246064c8ba409589561f5c2cc86a708b9011e021808507ba0f6492d846f2472011c20681ab24ea025413d815507a602a430d8cd511ea422c07a84211972171c0fd4155808606ac1ee83d924b602546299275008e02143eb8155005a17c4210816319aa07ec165861f0cee171493d880324f10556021808507b20f7492d846f012a1f5c89381ab18a609ec93a8047081a48e466f85fd11ea49cc20f837306a2171c0aa9179238e064c4d741558b8a171c09d81550271025602187d7012a0f740219275008e12ac1ec925b010a11bc91c81af224e09f45058931016626742e3837319aa1a0433b8a16835f00c406d40958356025412d41ab808e12ac0218b46808f0f741ec925b008602142379239080a00b40188cdf224e09f40d583dd07b2496c0218085080a00c4893802d19be100c30d8cd5095a12bc2289275218e19dc02341ab87ba49d41ec925b08de48e420184050c36335434086770446285c4ec816b854a080a0aac6650166272a09dc93f129619944aa4139950226fc059894a826f250c53a80b31369049e1bb8764821f1f5c021c1270ba2173c2d58043087e02141ec83dd24b61ec4931810f16121dac932410f87b20f7492d84c9156e2a944e5810f132a05ac0a791c2821f0f741ec8119021e28bc4bc8315025214943dc87a509fd049e02183d924be0f7492d843f0946021458487b1099e132493292630d1e167c930875f00ae1d3429e8aa1159a1b4c3678a3d0de22b52082c97112f2199c4ae4043887e010c042825081d7187c34a87c11319021e3b580eb154a1b4c52040678326019a021c08708f20f7421f8449008620340828cd5024e49d2082c3dd08f20214021847b224e203401980870e4e10fc25185f1070e337c22985a5020a431a021c0870e4e11ec23c83dd087e128c04284490086078402b9275224e48e486385a504fa049c93985f119be041608280e310ee24c44a886f50e522552021c08708f611e41ee843f010a449c91c827d07ba128c2249275024e49cc2f8841f19be04dc5f08c530f8624c45018043139904de1ee9273083e49d428e85ed0e4e0f6438c92770ebe1d345598a1f1542298456086f50b5a127456a84110ed604b640a885e824f1c9c22f86270fe619dc5eb88c51552285c9a386f50cb61ca45634107929624dc314894c81d72b4454f86d51471021e21f808504a2021a06cd13104f609f405b9242810f021c23d83dd24f6449c06c80eb04fa1b6a075c5ed01d61da423d83dd224e117c33988cf0f8a041c8e3818b22f1041e22f800908f60f7489380eb0ed219cc46787c5018a064421f89da81d710fc1a7874506fa2ed206cc087020e03ac29e80d8820f0f7493d857307ba11ec89391c7186e041c0c99178820f10fc08389b881b3021421f808701b203ac2a085450812003408f40eb825a021421f80d907ba49ec602812724f2041c0758136820f041c4be412d887e11ec23c812c826f26244ca86cf131d04b60b781ae824f2adc54a83dd155e30143679278820f11ec1ee9127010e147422f80850012041c91c83f9101a) (ReplayFast.packedGroup 6 0x188c893871f24f600dc22184791776011c10c802108121dcc15a822d24f21a441d58086808300fc1ee91270e3e49ec8bc8037088a151c221845f07ba00fc037804105ea49e43d78697238e0c7c1998884808f00dc22183dd007e00cc1fe83ff22f248e402082ed05ea49e434b8706808300dc221845f007e01bc00483dd25e62be4407819303ee471c5a087af24f100fe01b804116360f5401b8445008e029c01f8041006e1c2c06c84e10b7e0972053c03f006e0104222870b04be13842df404780de029c02083dd006e1fe401f8a1f016211cc23c80ab141e281c2c8878704a231b42ad87fd133a03ac144851d0a7a14fc0dc85b90ef2280c50d895d008e288a055c06f0a1a13041fd83fd0cf61de450982bb133a288c2d187291302053c8e840a78162029c07880d9015503c6020845f006e01bc9418445098e151c94081590666025201fc037088600fc02084730ffa140c3c640e98d2a18d42b284cc81bb0e6c3bf40478d9e04a424b8500808300dc222844307b203a492f804104ba1c4c0554041806e1fe41ec8443088a03748e1868f0a8e117c037800504c2010430886150ff649743d088fd246a22cc891888522e901061ec80370886111406e925f0082499434780e90aca151c22f806f1776011c26087fb02b2498c345925d0cee285c12b8a4e808f037434783f3006e11142ad8041008e1e3401b83d90886111402092650d1e151c22f806f0dd21fec0ac926281d3129c0538b3504b5037601b844301d2029c06e825a81d301040c280dd01e102ae01b80ab01d2195432c8a6881d300dc07440f1806e0f64932925f24c21d3405580e994da195c56040dd8082061403783d924ca497c930874d143e036612b8094815f11d41b340ab806e27f40c489e880df037413d803700120f741ec8443088a097c12d85470666044c06c86cd01d23fcc7fb925b00821fe493291c301e21d9c3fe851d0a0a043c59a806f154a29bc39b89cb158e242c2dc84990fde13f40ae934b0b2620a2037c0e907b203741ee925b008249943b78667006e110c222827b04be03643fc80f1021e1d9c3fe85050a3a02ac34a86cd02262a6c4df84fd112201bc0d48133025204142a18545015d043e2e1895a81e303a41ec80dd006e0f7492d87f92386111413d825f0226110c2e181672246122425391750326272c33389be81d3036401b80dd088609ec1ee80b71636131c09340d981ba09ec01b83dd01d202dc58d80f1021e1dac06c83d5024f225c893410f806e03742218473163609ec05b844504be044c12d8a6f0e262cd456a8ac70ca648f413e912a81e344bc13e924081d3037413d8037088a097c08983330a8e110c22f83dd07b2496c931804124ca1dac39b8903118e19b401b8a6f07b21c4c92f865315a9037613d83db07ba0f6492c926701ba13b438f80210a12143493592710ef2085c93791770ed648dc17a827d14821b7489288ed11ce00c43ec81f7026a064406f845f07e20fec118866d24d219d4328864b0c220c9206ec3db07ba499c1ec925904f60f5c06e8217246e09f4892803101d2174c00940e987b609ec1ec925901ba085c91b827d224a00c407883a701be11fc07440f187b649bc13d83d924b2037410b923704fa449401883dd24ce0f5c07882510f1a1f54009859724e21e5c2bd876b070e30cc1a689e124d2079411091fe81e30f6c1ee869d24cd03761ed83dd24ce09ec06e923704fa449434e83db07b2496401883dd24ce0f5c128878d104e1f5400985970f2e0e1c2bd8c3309f217a2074cafb04bd03761ed83dd24ce0f6492c80b58d3a0e4a059c5e710e502c601b8442810b14ec29a878c808300dc1ea403f888a00de01b803f0946010413b8454807f00fc01b83db07ba499c042804308a902161ed8037007e0f6492c846f246e010489283dd24ce179c25587dd24de45dc17a827d010a23243888a00810b00dc1ed83d924b200fc25584030c3649a425784ad0082449409c80678cee49aa01fc067094600fa033c03707b60f7493383d924b245dc22b85030a1a1424020912508aa1fdc2d2859f077e063453b81ad0d7600b4352860924da471440b8066807f00dc22b808107b60f7493383d924b245dc286926f00421c7c2768041224a123425584ad095e1bcc91b82f5010a130c48d813902760a8401f89af01d2081201fc0b1016615c44e88a57007e14bc18c87e4810b0bd45188935016a06ea023c6090d8e049c36040438b32167c2644041806e0f6c1eb83d924b200c42198456806f0214021804704a215943c6803714e2010405e84af09c61ff205ec0dd01de06c2057c3d901e1024e0188404806f011c04282510aca1e342e6869d0082010c1ec80372246100c3ee861b0f36097c057825b22521ecc3174037806e0214021804714e231b412885650f1a173434e83dd07b202f453a89af14ae16e40dc838f0162148449f84af0df21ff44f6828d0a7a0a3c4b38a8302521e2418e84ff1122111c1aa83650126261a05ec037010a010c0238a7118da09442b2878d0b9a1a741e688fb07b203a405e84af0ffa138433489bf0f8606cc932926124be1d7c1144037810a010c0238a7118da09442b2878d0b9a1a7402088fb07ba0f645058a0f133a280c2dc85210922043c0598931095e1ff4146853d12ba286c094831d09fe224444786870d96))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc39f829104bd08fe13e808683b710f443581da846711940284189a20208cc83d417b8d2e1bfc16340d182f61c7c11f84b701a247148d0804523a247240dd92fb03664a8434b81ff178e0bb427687070ed2083419982c682f71c7c11f80d1238a47448d0817b238602fc440818882f71a5c05f8129110205ea0c4c18922a105ee0bd9078847f034438f823e83571a541f191c50252075405f805920f2202499982ed021e0b4c27682c9113a06aa11fc23f238d091e1f18465120e079c27690a9048e133a11fd1a1239608fc8e191c50d2a04a40db80bf20f221ac99983e308ca241c0f384ed21520944123c6a70a8e081c87d423f8d2a1434087843905da1f2410290fa84671a9c85540b38a1a1a5409e84390166132a0d8c1b1102502ce37d8b8f005a02ca0a5c01b029506a60d481b2846306cc5e681b8800b0014131422f800a1442114c0050f25086e00288de8433001410d4099800a026210bc0050ab908560028340841b00142bb4205800a20ca003c005000d080e00283128403001425a41f7800a12120a0c005028107ce002844c83cb00141d84161800a0582088c0050221078e002838883c300141c241dd800a16120edc00506d107560028362837700141b041b9800a0d7a0dbc00506b906ce0028358836300141ab400b800a002a039c00500e506be002889a835b00141d741ab83aa43ec00a92b68353231c5be419b8e064ccc23e914e831313d45e34129800a0d8c404821f003204a460981d482d7001435c40d1a38a03448e791a1236605ac0d4800523a2153c8e7879506c24b8497d819b20f205ec0c491c28337001410f80190252075417682c919120afc8e683330682472a0b5d1cf236603448e291a102d6066c8e141a9a392088402c82f522a1066e8e38005239e47441ac92af2396066c2a38ae504a1066e002835b259e0d844848359118e1dac2328bc30cda194c21b416b800a05ac8e4822106c61eac0c6cb5522a105ae002915105ea4744094816b20f106262798bc6830b05dc204417b8be205de2768bc682d720f42f84167a1c24284353906e81a31b7c17680d12392468409f91b282070bb402c40d18dbe0bb40b191cf23660344302815881a300141ac88e50d3603448e184f316e6040a0b1c6df0fa6471a0acc34f02f60b12037c03100de10220aac00509e60d640a7d2af120d052e21990a8827f088402c413b8ee64c3209cc6d900d504de34b8246826b0f7c3aa4133800a085c370827b05da044425a812f88be218a096c4f50715016600280588253001410f8058824f184c06cc02701b1043e12882fb02261252082c2150ffe148a081c0050e060d6499992a107da32fc0fe40f187de19ac94e40e385c2007c0a540d985ba0362037c06f080d038601980270621036618581f305d1033634a87a2817f00141ad40b1916a17da055c04d04720c1a043c005121901be28182f280cf16a491b40498d2a133402787b08083103c65e81e8807f18ec1334037860a1a5c3684009860a1a5c16383050c421df4169400587b600fc1ec925900de00143119237019a4a7440781f7001219bc01f83db07b2496430f803f07b649bc3b580218e3e49c2004c03f07b60f6492c861b00ce49a2002c00504c20f6c01f83d924b201bc0048021006200cc8929177246e033494e88130f8a00dc05f8193177e471201bc3db007e0f6492c802d211200c4892800d000a098401b80e101c6028c862402187b600fc1ec92590082008491b80d902c6102461c878d04a20214058402180821a7400283db007e0f6492c8037016a1e2c40e871f004249bc26182fd060249ac938821710820a04162804d0ed60ddc537865915a900161ed803f07b249640208005246e00cc311869d016a1e2c40e871f004249bc26182fd060249c410b8841058a1dac10689fe800b0f6c01f917707b600fc00291ff01b201bc06683d924b20f5c0438a0113ca0a8c13890c501e242249728031224a02ac02440f187b600fc1ec925907ae2bf2055c1030fea08bc0d9400581b201bc01f83db019a4a7440592e107b2496400280ab11fa22dc93484232111021e037803f07b6033494e880b25c2010400280870c7e0b240eb82dd23fd021e06c80410f1a134434e806f007e0f6c066929d10162124970800524e2021c2f482c903ae47fc16f926b174249b2043c03f07b649c402080d904a21e3434e806f019a4a7440781f707b249648e28439171e12042e280f102c610142b0861b09d649bc934876b144619bc0db808681e301bc01f83db019a4a7440592e103ea0f6492c8031005a44948448193116e26744cc91ff073a09ac14540d980de00fc1ed80cd253a204447583d924b20104276871f0a1a49c456f926e819b0f6c01f83d924b20104066850d01b103361ed803f019a036693782f522ed033617683db007e0f6492c80410c3e1a54383878d0d5e09445c185c5171d02c62e1876281570f6c01f83d924b201bc00283f9246e23f445b92690be24222053c6fd12c21c1a043c0870cca2a0c31589d0810f021c4f040418d6200fe020803f1119010601b8b1b0081021e3158ad0808f033422140418e3e0f7401f803724f6110c23984791776010491c80b7008e0a0414283dd007e00dc18282fd24f22104026876b04ba0dec5378ad524ea2cd43298ac6808f00fc1ee80412472) (q (ReplayFast.packedGroup 6 0x10c41aec0b305e1000e2e98003024e0d82059c12701650bc606c869d05ba137c01382c3072a0c1c1e08827104a07ac01382dd0a260b7e13880e48167143409e861f0166159c1af42a1886207541e3835b02cd0a3e13e82a0842f0a3c1788058822f010c22a84ab0946100a070c11701c203341ae87d5022e188c019869d04a60c0417e821705b3152402682d9067a0ba213bc8370749085e218811700661a74311825305da02d427680cd01c209dc1ad816706c60b7c10b919d0aaa084210bc2170402466a1b1c277022e00cc34e862304a60bb405a84ed019a07dc897821722590d86286878d027a187c34e83df09c6029c089934d171a185a1afc78d0d3a054c2f584e30e4a1adc053435d89d217ac281869d05121d0c1708b3c86b71a7428942b98d3a0d345c18bb70299090e13d8072822f026488b40e1822e038421882430a9a01f440c4243822e2d74309854d00f201f484e82710bb2090c37641178c4e045c13b41f7806602d43c784ed05da07da08bc6270862045c15c42198066086215bc289056d08e630e823881570c840554359867a207a14ec3b905390cb6196842880d718840354357850a21021aac6231039046e2e0811a86731a543864327864e13e205cc289017106f61bc81bc82a71a5c0a9406f8a0601ba15cc26305710a868c082a1230509de13b923b0c4600cc3c782ed016a246c066843109da0d4415c833906aa07dc100914286ab08048c943518d3a0f8c1a685e915ea004a1a0c5550f3909de1a082770a1a0d543d841698d3a159c1a685e917060464464816884ef0d0421882770572490c2aa83508577155415d427784ee09441aac54706a30e4488b42778d3a13b404c9121223e09dc5c1434188620d0415c83512262186c019878f05da02d427680cd040244ba1a8c0b509da186c019878f05da07dc0669183040246021a0c61b00661e3c180869d0c650cee88a81f722d50ce68ca81f722890c9602b855f0992168c0b7431d8aaa0e3218cc3e303bd0c560ef9088862701e40d64311825241ca037c61b0a1201ba187c55100020a9a17fc4f309ea460217bc07d00ea4312043c27b010d06a613e846d03510bce27a889c822f045c5a542f18e122ef216fd0ed21e6085c87841b183622d5216bc3330597151c10142bb8ee21cf2159c46909b50aa62a882a788ca0e32152cbd3212109fe136804c84eb10b4381426380fe06b2110c3df181907661f0871d01e506ae03b807b2135069638181a191024ccc27986448337064c2368568831b0f840ef418988da08a20acc2a704b5051e00d90c281e718f458486990ada04f428480f28207006410f81b117b503ce0d285a10e8e21ec3a040ad831a059c06891c5059602b40798103028e066a081d1c10c420aa48f440f3815a0b2c8e2818d02ce05648d091c901e609d415d81d481e70f9413140ada38a06340b3815901a202b415986cd01e6476c0ec862503c2084419982eb054903ce16580d1015a0acc0c681670c4609fc060914e815b0b2c8e2818d02b2034407980ad0c3e470a056d1cf034208840d992a117b606e4970860b0c1204a40818333015a153c0f040ad831202b48f241038442182408182c683434784542915481e7059c0c6815901a218240d081ab236246a43b580f3045f0ccc0f040f3858e03cc176822f23590b2e0b391c6857700041f442b38566476431191be8357468c30f91ae833746cc31091ce831b066c068416782ce034431082b9234246cc30f82210356470a0b3d1c501a2056415c818d02ce189430591c30576304483c418d8572468411081b3254206348e742bb881e116a15cc15923910ace310861f2369059e31191b282b3034430c8167238a473c0ac82b2855347440a391c683371824371416781a2186c30c861d238a066c15480d10c32473c8e282b30c16182423280bf02524ccc967847d120e13b42678547087a1cf403c8166856f02e42de80f306e22e9a159c61b23850aa6068861b0c320aa48e2419ba36a066c8df42b180f242a2154d1a3235e02fc999847d229904ee3c6813b0329054642081510599098e13191dc854b43f4880814721fd0a86234811082b306cc9578465120e120c279915282971c8453e8338827713b42a38798826f259438140d18276056406891c5114e43ec03e81372386454427a873a826f0f7c01981ad02964682035c137002201aa123d2fb037504ee06881590276473c8e280bf2666214c87d81778f3e0a1c29882eb0be6096a09dd1a12386056425b80d1238a473c09d804523a205dc000807d048e43ea097c1db025e17da123c2870a620874123429f8a9e08420bbc427017e117c440817708dd091e0f081b906664b8459641638a9e0e420acd1c7238a03440b191a1019a470c34a83e302b201f403c90fb17ea42a211cc30505ee0bec0bd83450e2e0134420823905990776233873b071a13b42a387b082b3472c3819333259e07741239078827700cc1ef869b02b204ea148c823050e14c41588bf700250a2617082a882c7058c8e291cf238606cc957847d22a1058e8e391cf01a2058c8e88033016a0a243c74259811a0cf412c428f915a06ca104c2090c7e0ae4357428989da09da12bc25708f909de176820080df015c20d806e84eb119421340d181a246ca131d1db0466455a0a7c14f0365095e95781b28497) (ReplayFast.packedGroup 6 0x4bc02083e11685010609a80eb21c601048384135a0ee43dc111823e81d70f84009801511f241a407584330355012e901818d07c203bc009801520fa012c07540ef81de04d2097d1a9221a11b413e812f22c504ae006869d025504d68d0915b220a11b413e812e8257025431b835901fa09b42b2812a825f025431b83330a8e2212095c0710ec2028a093c26903650106236827d008103be901802901de41f2090c1c5009a03ce136825a81df088c2078161240903ae111840f0afe306c34188bb01d5012e111840f000206cc02c92af0f762364025812b22b503ae334863081b301f4058c0b103b502ae03f8180814f11a428d408f8a9e04ba037c24718f90176060916c8007000c018833907be1a7402e861b000600c4382806f0bde142421984e714ee1a8c0ef859d0156048416182c705aa0d1401d857d044d01760538003011e00c45a4801507be10cc972805d03be04d4077926f01be06b2053c0d9014d037e03f82b0814b05f405240a7811e0174053800300de03cc0b3871f0d3a13b40188b49002a03ac06f813d024e061c9054127862201fc17a83c7036223bc10f8adf2125037e047805d0a12029c001806f0bde03ac07980ab01be48da079c69d0d4502ae30d800300622d2414383550a62065c06b83010156096411540eb811e017405384ed000600c45a480150e3e1dec22c80f30572117c0b380eb024e04f68bb82f50205049e03f831d250643441e3887103cd03ae85c9237247a01e43ac405d800600c45a4871f0d3a09443c685970a2610e42bd84050902017408d40df8006023c0b380311692005413140a7814e023e001803116921a7423d84430fae02542898565109a05c406f808f095e03ac5bc40a7814e000c0188b49002a1c7c34e813d02e607d434e84ed01de049c0b340ef869a05340778350827b029c0fa800300622d2438f869d057204f4128878d08722e3c202848100b9061e8ad83c705ea23bc56f413d89da029c0fa80030572059c0188b49002a1c7c34e8127824e45dc8c185550ed6080446d820c824f0bd41318102814f000c38f812708f61f5c04a82950a8e0ccc92180a70419049e001871f0d3a00c4093813d02e709443c6811b0a262e3a09ec127000600c45a480150e3e1a742768135246e490c0ea8201078e0bb45c191b2826b000c01883df0c460a1c1aa85310522095424d82ab1865049e00183df03bd04860c3849b02420b5418383bb073a042c06b40f985ea0802079c0030ef62eb2075c003006211ec58d80a90fc61594538845d01f205c2066c025262502d6857807923fd029e3b5924280430bb410c4003816a008407580028043082c001c021024e000c06681f506ba0082001c00304ee03340fa926f0d3200841ef861f0a1a05cc09e84cb09c6092c05340cd81e6000c91b8003019a49ba079c6cd016b008417880210c4600cc0be878f014b0c0416c402181e6008405a80a5225d03ce010837d016a03cc89840b580421c7c09a80b5241203ae30f850d027a03ac1af40b5816a04d41b2915a816b04d48f58021026a082c0e8869d0c4600cc05a8253045a13b417681d90402188c019878b22d207dc8d741d9867646c20e8c01506c6302a09ac0210d3a0f7c165861b03b203ac09a80950c6e0a540e883330a8e0d1c15282b306c2080c8ce9197042a46621b0d1e923c608548f342b386ca07840948bd320e90a9601082cb03b203ac00c82b305490d1e1b0838703c20e1209ac0eb0c361a742b787f90d0a08b40ca82510a0614240b785cd0c8e0464417814b0e360b0c1a3830681d7076430d850d027a1e342ad80eb0fba2e1c09a4361802a0d846054387a37e080c8b84385a2e6080c8e042e597520b943bc43798ade18da165c0f300420de41c280a523021a7404a8513014a18dc19982cb239d0e1600a8019181600b4848861f0a1a04f41afc56506bd0de61bc80f30042025431b83330a8e07848c142b385660df604a863706f70ccc2a381e086f303cc010869d06f2025428986370666151c10181e123a10de600a8c0b06ca0d82159cbd3022d0a56019869d0c46094c17e809506ae02da079c02104f203ca010c35b00410a3e16485e8820708049384021800647fc001802104ee44940b3807b24de48dc19c8103005a422213bc003224a0084001917706ca48da010c00300661e2c93780b500661a74311825305da13b4001820100410386311800d002a038405d4243816e02ec13d845f022108b6342822c826b106c3fe40a58c3e143434a813d098e132c2b2844308062e1c05240e1816e117c12140b3a18a006c8ff4003800610c407080b301b31a7406c827705e1038600182dd0c7d000e070800317a6215a050c1930aaa176a001c431026a028400182f0814304d411080e108620d9c1b5828f027a02842a38167052a0dc2147c0e1044204d41b38431051e0ae40b3428f86d60de400c871f051e0acc8484379a2b60acc90442b784f20ada1bbc28f22d90dce8f5801b21710dc63db915a864b0bb41024117a416032e00c909281431a5428684cb09c604f4070801508620f7c0c18567064a045c06580a109661f7208bc50d0c3e045a1b7d083002e42e21b5c8e123d50da6326910486cf41ac00c910486cb0bd41024363806647aa1b0c033005a2382150c01b219d000e00180b281c31f5415080e103ea))) (q (ReplayFast.packedGroup 6 0x8ac39d409b8012026c100407780ee43ea04dc08f01331c7c035c3050d2e18840e5817b05a60b1c195815080574244015806a811f002417f873a804344ec184906c80130024010925b028e06bc075925922461c7c14f926480d7319c867402180120f7c019801500250026010912300660084004871f224e44c489780330c46090c892854f0182439a010c0210e3e01ac34b87af2386499492d91750ff60c32035c02124b60084931917503aa03040d681f30a8e01d48e181d121850086090871f04760084088808f0066188c8c1806b22ed023e047926f02c64a1a047c099011e13dc081813305da08f49648357050a026a010c12104761c7c0108111a4f6499c93c8133093e11a4108821d1012044402281d3048f09ec1308c328043091c0109183053e45da123d26f053e4a1a010c62309ee02fc41c926b24d20084081423b8e3e048411d4073870201cc46391d11682473a11dc0330c46042c05b80bb04f6117c123807304764602123c0330c46474412191ce847700cc3118243230508b62aa8afe845713ec8bc42239272439a10fc23321cd086603d8075215102ae05580be842709d4056413788ce01f409b82490719053e0a78249054d03de07b8048841b11941c14201825e439a0fbc3e308650776233851a82e701ec0b941d98d1e13a4349404f8d1e013c61741b58c4600cc121408f80fa023a04cc09924e106be00c90868353000c8ba4187803643420bbc07f0bed05c636e88e5036505a600c908a82c3006484440e984c206ba05ac85723fe456c904920b016a1752017c287005e03a40bb86090c3a0bac12d8b07068a089c156804d05fa08ec39c8212800b01fc002414d81ea0074034413980ee1392090c3df027103860708c0a823718242894113869a0c7c3048a48821700cc31180b703962efc05d8281079603543d68343103503ae01587e081d30a1c3e340d9806211ec054811b052d02368578007220901ae2a780d880831a741a68b830bd206d462a8567119100e638f80e908620234020800100de03ac0358167241600e43c8886909da4a84085810f05da044c979910482270774881410b80de0104074808d01d610c4035816724161e4408581130142061a089c37721c5042e8ac84fb23f101ae000813b0d3a2e0c03585e881d7000409d8431241603ac0f4816681d700541f1834d1126215c0b4848a81d31c7c037920b23fe18dc04a8547066605340ec408d80820004037871f011a10c423280e902ce0c7490540e9802a2d241f18b5f256e1a741a68b8312b2215c19f80c7057209b4181804c811b01bc1f18015256e1a748ff8637012a156c2898345067a215c0f387fd027a0482020c71f008101ae0b481b480830104218806f241601ac0b38771007101ae1ad806e80830f94035804101d2023490e910923de457c07588f90c3202b436281a8811b03a41f2806b0082189c037869d07c618dc04a856f0a8e0ccc085808d0c322f741678219022608540b8910f11f247d2089c161123e23e4888408d81d201bc31b856f0a8e0254199810b00d60834046410b840246c2074c0e923fd03ae8af91ef01f2486a074c3e500d60104313806f0d3a0f8c31b80950ade151c089833303ee18645ee82cf035a03ac10c80770216079c07483bd0ffa14f437e410b8216085486540eba36201dc07590b683b307649024219a356085448c41f780de482404a83330c6e151c0f0920a811b45348d7919f236213ec17a8bcb05262b7a035c08d23fe01bc31b80950ade151c199811303ee188411c830518320ad4035826702f507de0fb8201041b0784889820322d1080688a820322d507de8d781e12361023604691fe83d3155415341e788a21d9a0f1c4fb0e75076e2b78a710ff2309424485e30b2a1f7a085d0b300ee46b2080c5530ea102360e5802f17020a1c2ff825b0f8e2c1c1138475055a02340858101009906ae0d5858d2149068622287d7184a2f14244419784f62e920b0d1f3059e47da037d20100de47fc38f8197241501be900871f2416456c27a806f03b61cec882406f89ea47ac0b092090f5e01bc8d0416185ea0684476816083b7229c14385ff24121f1c22f93372341076610a920683a30d3424540f989f603e20d8c7c719c62efa0cdc6910a25065e49c915a831b17b42f2857483130edc1e1828b160d03b610a80ed03c9002e03b800a830f095c889404f809e133a0b9c46d069105c61f089210c1d031e37380c718a905862798ade826b0b4c09a817a829b1c4c05c413d8d3a0a3427182d50cc104d616487090d5104be32080be81ef1ff4077c4e301d101068ff804101de03dc907871f245a46a48b1812789ea20c207bd1fd23d60f8407b81df220a062490240f7a40a02fc99980f708be110c22481d50f56078c130825b04f607a483e40f78d86103c83e40f3900e41f2077d1eb008203bc907871f245a1ebc5df922b0f8e144c13084f304f61a443ab922908be489c221844903c903be07781d50f561ebc90a87c704f624048ae40ef87c203bc3d781df20fa049c90440ef977e1f1c151828b0746222c2a388af08da4412020c04106b64802020d1ff008247f2075c33d02a60d640cf80f280970d1407b4041a3d601048d3921f0096442c03d922103364582025d21f07c2012c0ef907e8097103c1118161244101068f580ef0096) (q (ReplayFast.packedGroup 6 0x18489b406b816e10c4052800f021e445c04d814d02ce03e4035912d0aaa085419980f105d1053607c80a5001e043c035912d0d3a03c42f440f9816e06cc9578003226a451c23e90ee816f0294007810f222e1c7c00181b3255e4a8407c9137229602dc87a929d09f6120c335817081f3003c052810f222e01ac89680f9036e4d5c01b814c81f31c7c0019141227e44cc07c90ea829b1a7438f9149228e053489e410f875a0012035c00f00d60292007c00f021e445a007c0a50d3a003c002410f8136003434e812920d502960879117000a0be40879117014a0012087c2b703664a840b082ed0136043c0064161a25a07d418580f12255054638f913081e30b2438f913101d7000c88b874d017e03ac0ea81b7266613443d59357032a1e342a384ed042a1cc419982fb05da03c4891414d8c6e0dec18f410582fa1e2c1828c19059a0f3c17d81ed020a09ba0a1c23517dd001e00390c2812f152414c817d012d04f619e81a2823b01c43fe4085837a0472038c69d01860214146807082270de401591da80e7044c039413b84b6071412e413587c6186465640cb8e3e032a099c71f24c904862228c57088503be22880ef03f61ff42d941198eea111208bc847222d0446097916c80eb42e403a9116821f07fc894410b87c613a4170828901a6077c19881988207110c222855b015d03fe225925e81e72edc2fd40eb8e9a05d40dc40e388a203fa060c00303b5026e0fa80d9013618140e182dd058a0b0c12080c101c5026e06c81bf013503961d4918281c70d1402d8306811b20b4173808c81b3009c16e80cd0386036430282c505860cf407283230169036601382dd019a070c17380d5016903360668271110e181430981eb07a2096c1618321038231da05ac0b501c9035601382e3065a07c2046cb630119030601383c102860b7c122408d833e023412d40b7a1ea0bd48a540b597e2175a03bc21900ee427a04dc2e703922d8c026408f80f20832046c25f04d60d2c0264083802e05b2039c00301b101be1e0813c80db061c905406b8006038a02dc69706b100a6014814c807f008c422402f805e001201bc637012a151c324400da20a0024900800d000a47aa006c00d00670c943a14021a5e607e4344400d8e3e003414f920a801b47fc01c800d23fa481c90581bb109e07543d583e1240a10cc102874d005a0bb4010915b0c360d9409a9208801b00e48fe800d017e08fc10e803308b2007c0368473010500ce42b808c801b07543d5800d244e201c5e99080801b003405f402181e6480a006d15b06ca02349018857241208a4016861f00b5002601c8032800b00340048021000a00ce00191fc805718dc16b8094801b008418286970c420034002802b05f601ac285815305821abc11c80dd164100ae34b87a9241900860028038801b00140068697096e01bc3d491fc801b12dc004c005220a001401c91fd17a6001401c91fd000a4804002800d0216001490080050012003601983df0e3e10cc05a40098066001463381ab10ae1c7c006808f0012469a006d169036a45aa004c623006602ec22f80b704f601ca002c00901360c1417d878b001a0af434e806b000a03042608036800b026c310830500121a7417d80d50dfe3064035832b06ae0b3401f821d057a00ac1b3870909da0b241f98167000a0af400191330472008204dc00906b6002404d8167005603ac0ea83c7224903ae015800907c60da45ce8366813700ac004809b0c6e02542a38333225e0784898409b84160022030c69d029d00de0b28692805700241ad800901d601ac276802b01360184056803722ee1e448c140eb8012026c01580eb015a01ec34e814f22ed03ae0158009020613b4128854704160254199918303c24602035c30505f620ec128402b801200ac182810f0a160c1417d8c19006e08e406e82c104dd0186105806a805700241ad8009000600ac03080eb013631b4056819300f60f8c08882e5023213b43c682510a8e048400d8019250e045c233886d199a0ccc39582e90fd2332a090c2e50326080c19982e90fd204842368ccd0e56332a090c391252104660c9800307c605cc00d8019250e045c233855519861f6c6624117a1322e7486c41118d3a1b7c31f834f1592082493786bd027500ae00483790012040c27682510a8e03ac0048095066600ac10191ce8057006c00c802a82071cec04d40eb83c6026a070c0032319026e004835b013610c4004816701aa0384001807d06824632070c09b00120354070869d0a2610c40b3800307c611a4075801b0032040c116833305f60c148698b9d2129040e001928f057a425a075c00305764992070c00906b6002406a8003013610c40308c6d02ce064c36682e500fa000c1f18469199a1dac0d6801b003243545ce9096818303040ca409b8012026c0d440d58faa002204dc0090006496404d8008818330642d9811902dd026e00183e30c6e02542a383330136080c00a8893035d026e31b856f0006470a04cc7c7111603543eb408f8066038202dc45f01750026004808f224e026493380c10d2e0c1404d8b83238e0e4436f805a81370af40b4408f81320024047821f2249023e04780990012026c01b80eb02060af41b8410388ce000427a82ef057a045a075c2bd02c1026e18286971706084a04cc0090136449c04c80c1a4f2) (ReplayFast.packedGroup 6 0x96c0298b3480171fc41f1836100be001400581df20cd00de09e871f053602e404a83330c6e151c0f09199006e465a012c0170e3e18dc2b2809501ba013c012800508da06cc957800f07de13b4192849480a719fc084402b8e3e47440159182802f013c007809b0072005c8449177001e1a74027809b07c606cc992801f256e001428980ad04fa212a00bc017001d013e00192590e3e18dc04a833d009e2e9c05c404f809e000c9308095066618dc2a3869d0a261c7c029800500aa016c07b85f500ae000c0d7801d028d015e0028095066618dc2a3869d0a261c7c00180570226080c10a91d680af000c07082152311015600780030366075495087f100aa476402f918a80ab09f40f089012319014e04a83330c6e151c007871f0d3a000c1f181df004a04a484b81e12129009631b85650d3a144c04a805b004a03da027c095066618dc2a3800f0e3e026c001800d242e042c90982152421013608e86368093026c0fa861717d5011e00781f502b21be462c844280870cf41a28064808317bc2288118804b17d431b855b01f60092017d0c7025e428a013c00f0eba0cf458382bf05da065a012c283015e02f2010c16b001d005e34e8128801f0084012802f0042009c00b817d0386003c05a8041067a0b12020c021004e005c304860501aa0b9c21580b4805f0b74010c02f002f005c0109238802f0104023806f002e48dc1548042808f01bc00b923700fe010e119914e808301048f580a5002e48dc03c808100de005c91b923d167206b41c1836f08ce023488b4041839a010404f81cd002e02b40378017246e0c3c020d16d002e48dc21a806e80470b2407440218042000c91a40218d3a005c91b802100f2005c0a792368043005c91b814f00fe013485c4017802e0084011856f0ff2020c612845d0bda0102011c023004201d405f806f217246cc09c90828047008400b8003063206842a3802300ea445c00f820b248602540358333247e02fc10a87ef22de017c8dd4041800603dc02b85190085008e18c80c08043005c02380d3008e01d400b80230082008418c803f247e0124271811f02460dd4027825b07a201c403387ec809f01d491f8049002e02440384049802e06ec484801d00920d1404a404980ea005c10592430516097c1998637006e151c0f09252808f005c0208025004207dc0a2805500a6011c2dd8049003b09b400e87fd0c6d012603a80170006042432886250c2e1a741f940478006013c35585ea8083005c03a820b004a008418c804901de03dc042856503122eec22184a504da010402480f3008e09341938821065e130438040478d2a04d430c86e48043005c0fb800300ea00d400b8097088a156c03a804704e60984012836b0006040c01081d509c600fc40481d70592198434e828c812f01d400b804704c2082c0119243089202740ec923f03ca48f2023c023007e07dc001825b07a2011c051845300d200d2023c0c9020e011a042c02301de03dc35f8442802f005c03a92388107178c2f3856b0dad005e00b8075812e00ba00bc017022248d2037c0172469019e2f6806e80bb026c059401d803a038a020c12b03ed005e0019239002e01042a3871f2486154c04c91b28083000c91c804117a61c7c012836b017e01cc88b869f0099010602e8a4900ce0e64020406780ba292403a837303590176304861f24821c7c0429242802f000c91c9237002e187c920805d023646ca00bd237002e088438f92430106019c08b408381b20daa033c00302c648e200bd0b90106005c5e99082802f48dc03c80032472005c38f80670161020e91b90b9000648e438f802d2486420c041923c808301d4020400b8036002a05bc09b0159029601f90b8813f00fc1b9405d8aa20172042c22f063d01ae13c84e901720b841688124809b00fc8d9404186de06b201fc04103060d3418d803f18aa171c12f8c67019e1c4201fc18308160d3418d8c550b8e15d42cb8599007e2af4294832905b609b4026829d0f8d010634e818302f20f8c2198041067e17a41a682d504fe031a034c13d0c6e079c3fe806f00cb0134136813a804b009416e80cc80b300443534029803a004c008c6070f9a0042010c03923d90046008806100b200a4032802101ea01ac113803b8c1a00ec0e282c480430f8430580d100d22edc1ef83e30e3e0f840f781a705da4d8c4dd80210326448a010c3e307be0f84874918700424612034c2ed032e097c583825b072a09fa032c0290c1a0b1c43a82c3002200741a2804d01fa09b404f825b021a063a014c2d5079201641f0860b00c203441f180110c1a0f7c00e82c3058a0bb41918321005201a4006871f034e021412d827b00ca02945d28bd8814b28a44eb81cf13e901961f183e116ea1c7c1f183df07c2011489392670c9e496a014c06506460c840144065872a0074032804d06da23a202cc0a507c6016491c40a580b20f7c052923480d7004403540a580b245b41f0860b00c2034449e805907c248da035c39d073e035a030c60d0a250166303860b085600ba007c83702850016052800f000a0abc8964005a25602940078059000a08dc0824059a22e03c404d82e90616003419982ed02a21d3407581b9036e06cc02c934726ae4a840e78733253a199c32e400f814a1c7c001800f021e445c04d80b7086205340b3807f00d6)))) (q (q (ReplayFast.packedGroup 5 0x449c8bc819308da2bb2012c00300161c7c0a48041000a0024097918322fe45f42a980ed0892048200cc009000a002c00c801b807e000c8e3812f22a100660ea80bf003204bc34f90e68033000c0f9912680170014004800b00ee0d4c001800f013600240068005003600ba005c005004e003c04d81b08013002400780050136002a004c0090032009201ac0b7001d006600c81de804b000c00480250d2e003c04d8035211641f4832908f04ca02fc0ea8639101241e414781d6806b1a5c01a40258d2e003c012802b006b054c021831e8057026c42b4025802a4adc00cc153003200ec583804b04bd007600781f50f5a2edc5df86b30f8d005e010800c8017008401c400780ba06b2002c00324b6003c099809b23fa06dc05f87eb1102001492c83e10042421c0ef912322ea001c01f91c30aa612fc02f84f70666498c34b831e800f026c8fe8147000d0016007809b23fa00148e1803f028e0c4c8614005800601fc92d800f0266153c7fb8ff3013647f400581b7017e083c01e8427210e1fac440858b091e007c44f851f0b6a0dfc41a935f10aa005c19a8263000a006c95b8063224612e48ba401783aa20240db93570fd61d6c0ae873519a6113c045831703ad002e007809b004247f2004c00f0016002400180172116000c02c90c724b600742259274803b000c02c808f218d005e00192668017026c0048017003a496484491ff1ffe3fec02c805d017e08c4005401d802e055400e81332186153c07f8336803b0164843401980c2077a00bc0092122077c306860b00b2026c93792090a260a8405580d0801300241f08011034a077c843401180060f840ef908a801713cc999888116560fbc25d84bf0a4e12442d78583083100261f081df212100160a38011035d000e007809b001610c400181d5078e02b40dc92e103664a8400b8695001200145c182c905da075c123929c802f003c04d800b0862005c03f80ad03ea0ae200bc0030359001634e85e88007002400a800b0862003c04d800307c6005c95b80bf259e001400c8147026600fc05380ac8033002c34e8136802f002400780190006421c0658001001610c404d8857007e07a40564009801e026c004400b801e026c0278039002e003c38f809b07c61a742898021003a002c036909303be00ac002401d827a003c38f829b017202541a286370aca156c34e8513018607d400183e300d2011c219803500e201340fd801d0886042402d84a50092052c328400b801e005c09e871f053602e40dd890903664a84957802103aa025419986370a8e1a74289804f00060f8c0128049006e002c0ce890105ea13ec206827b042e) (q (ReplayFast.packedGroup 4 0x7d40c48473184a071c0d882968017222c38887c6800b000c002800f0e3e000430f86090136046c30d85e70ef2002c00681290bde15e41ef8013184a00540568141003e41aa005c003001e1c7c05f88810bde179c2bc8001013607d423b80a9008a12fc2768093083a12c412782251a8a356c3328d60800b0004007809b03ea001423b8407083a106c2598225010e036a002c003001e1c7c2f385ef000200142ba8c3909da0f7c04d800b015a011400d8019005602cc20e85b6803705fc000401982ee17dc03d91248017004c445831b1236002608a87ac800b11cc05d40018002006400480050e3e002c89882232249000600c80010d220024002871f07c2066c18f833300360b3c005913121f60404897401b801e026c004800d00021d0c176813f040a44a200cc0030012449c005c00f006600060018009000a1c7c0008431017e1f14967800b24f6198c89381dd00fa081c01a85471116064459880c480171c7c00280bf11020004004800b2262153c3a590e6801702fc999871f05e60392000c0030e3e0024000912524ce49c47fd8fff24da45dc000800f000a02fc44087d90136002400684f500a2049c09684bf08c211ac01a84d309aa151c2f0888b0d0e00840c8813080030014005801b00060064000800f000a02fc3e28009004a) (ReplayFast.packedGroup 3 0x41ef800f0136001c00291ff00420c52002c005000e0004004861b0062003c04d81d502ae1eac056801305da2cc494e40138f5a1d7416a819f0f8d00260018001108e2f4c0188c07001e1c7c04d81f5044a004c05f81d511021eac00b811b030a10bc0fe818d05da002418d4017817e0004603801501be0602009c00f0e3e026c905800b8042424a003c00b001e00040099125211200b401482f7000d004e00580010e3e2f4c835829f2125002e007809b002d0016001800f013600040028031001a00b400985e70e3e17bc2ba800b015a0084007871f20d641cc84980a12111004e00185f50bce17bc007871f0136))) (q (ReplayFast.packedGroup 2 0x2f4c039800d0016003c04d8001000a1c7c5e98073001a001c040803f017e00843e287ef110241ac77b907320f231f413e8193031601ec2a98c6909e213bc0af815b08c60cd42c780e6800f00040028bd3001e1c7c039802b000e01dc0444007801e00040028bd30056026c38f8073001a2efc011801c800b) (q (ReplayFast.packedGroup 1 0x301c00a8031000a003c04d92010042422c008802924ce0c4c863400780060004002800f01364804893827d04362f4c84540058002003c38f809b000a) (ReplayFast.packedGroup 0 0x18001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38992 : (runProg 6 (evenMask 217) (s38992,get4 s38992 0) p38992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h34 h50 h51 h53 h55 h57 h69 h74 h75 h85 h89 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s38992 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R (R Z6540 u34 34) u98 98),(R u1 Z4 1)⟩,⟨Z967,Z4375,(R (R Z7524 u34 34) u98 98),Z967⟩,⟨Z1811,Z5074,Z1811,Z1811⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z5667,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z247,Z3704,(R Z6801 u118 118),Z247⟩,⟨(R u85 Z1175 85),Z4635,(R (R (R Z7761 u34 34) u98 98) u118 118),(R u85 Z1175 85)⟩,⟨(R Z2024 u119 119),Z5230,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2887 u118 118) u119 119),Z5792,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z395,Z3866,Z7081,Z395⟩,⟨(R u89 Z1397 89),Z4860,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2212,Z5344,Z2212,Z2212⟩,⟨Z3048,Z6008,Z3048,Z3048⟩⟩,⟨⟨(R Z697 u10 10),Z4135,(R (R (R Z7360 u34 34) u75 75) u98 98),(R Z697 u10 10)⟩,⟨(R u32 Z1573 32),Z4976,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,Z5480,Z2348,Z2348⟩,⟨(R Z3262 u119 119),(R Z6284 u75 75),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,Z6572,(R u65 Z64 65)⟩,⟨Z993,Z4417,(R Z7547 u118 118),Z993⟩,⟨Z1853,Z5128,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z5704,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3761,(R Z6917 u75 75),(R Z295 u69 69)⟩,⟨(R u32 Z1221 32),Z4687,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z5262,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,Z5823,Z2958,Z2958⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3886,Z7106,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z4911,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),Z5366,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,(R (R Z6064 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z742,Z4205,(R (R Z7401 u34 34) u98 98),Z742⟩,⟨(R u96 Z1605 96),Z5001,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z5540,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,Z6328,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z159,Z3591,(R Z6636 u118 118),Z159⟩,⟨Z1027,Z4511,(R (R Z7595 u34 34) u98 98),Z1027⟩,⟨(R Z1919 u69 69),Z5160,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2672,Z5738,Z2672,Z2672⟩⟩,⟨⟨(R Z322 u3 3),Z3813,Z6970,(R Z322 u3 3)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4715,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2110,Z5284,Z2110,Z2110⟩,⟨Z2993,Z5855,Z2993,Z2993⟩⟩,⟨⟨(R Z591 u10 10),Z4023,Z7151,(R Z591 u10 10)⟩,⟨(R u89 Z1499 89),Z4934,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2285 112),Z5390,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3152 u117 117),Z6119,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4241,Z7422,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5030,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),Z5560,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3384,Z6380,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z184,Z3653,Z6710,Z184⟩,⟨Z1095,Z4583,(R (R Z7738 u34 34) u98 98),Z1095⟩,⟨Z1984,Z5198,Z1984,Z1984⟩,⟨(R Z2758 u53 53),Z5765,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z353,Z3847,(R Z7053 u75 75),Z353⟩,⟨(R u89 (R u74 Z1343 74) 89),Z4769,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2165,Z5309,Z2165,Z2165⟩,⟨Z3028,Z5872,Z3028,Z3028⟩⟩,⟨⟨Z647,Z4072,(R Z7313 u75 75),Z647⟩,⟨(R u32 Z1531 32),Z4950,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,Z5411,Z2329,Z2329⟩,⟨(R Z3206 u118 118),(R Z6234 u75 75),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z924,Z4311,Z7478,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5057,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),Z5586,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3434,Z6428,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3496,(R (R Z6544 u34 34) u98 98),(R u1 Z14 1)⟩,⟨Z971,Z4389,(R (R Z7529 u34 34) u98 98),Z971⟩,⟨Z1815,Z5078,Z1815,Z1815⟩,⟨(R u113 Z2512 113),Z5679,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3712,(R (R Z6840 u34 34) u98 98),Z263⟩,⟨(R u85 Z1188 85),Z4645,Z7769,(R u85 Z1188 85)⟩,⟨(R Z2028 u119 119),Z5237,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2892 u118 118),Z5801,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z404,Z3870,Z7087,Z404⟩,⟨Z1413,Z4875,Z1413,Z1413⟩,⟨Z2226,Z5349,Z2226,Z2226⟩,⟨Z3052,Z6026,Z3052,Z3052⟩⟩,⟨⟨Z706,Z4167,(R (R Z7365 u75 75) u118 118),Z706⟩,⟨(R u32 Z1577 32),Z4981,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),Z5499,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6292 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R Z6584 u118 118),(R u65 Z115 65)⟩,⟨Z1011,Z4452,Z7554,Z1011⟩,⟨(R Z1866 u98 98),Z5139,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2645,Z5711,Z2645,Z2645⟩⟩,⟨⟨Z299,Z3765,(R (R Z6936 u34 34) u98 98),Z299⟩,⟨(R u96 Z1236 96),Z4695,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z5266,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z5827,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z3981,(R (R Z7131 u34 34) u98 98),Z519⟩,⟨(R u96 Z1451 96),Z4922,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),Z5370,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3108,Z6076,Z3108,Z3108⟩⟩,⟨⟨Z749,Z4215,Z7405,Z749⟩,⟨Z1624,Z5007,Z1624,Z1624⟩,⟨(R u112 Z2390 112),Z5544,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,Z6348,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3616,(R Z6656 u118 118),(R Z164 u3 3)⟩,⟨Z1031,Z4535,Z7609,Z1031⟩,⟨Z1924,Z5179,Z1924,Z1924⟩,⟨Z2676,Z5742,Z2676,Z2676⟩⟩,⟨⟨Z332,Z3821,(R (R Z6995 u34 34) u98 98),Z332⟩,⟨Z1307,Z4720,Z1307,Z1307⟩,⟨(R Z2131 u73 73),Z5289,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2997,Z5859,Z2997,Z2997⟩⟩,⟨⟨Z618,Z4033,(R Z7166 u118 118),Z618⟩,⟨(R u89 Z1505 89),Z4938,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2303,Z5394,Z2303,Z2303⟩,⟨(R Z3157 u117 117),Z6136,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4249,(R (R Z7447 u34 34) u98 98),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1652 96),Z5034,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),Z5564,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3394,Z6397,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z188,Z3663,Z6734,Z188⟩,⟨Z1121,Z4607,(R (R Z7742 u34 34) u98 98),Z1121⟩,⟨(R u55 Z1993 55),Z5202,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2797 55),Z5775,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z360,Z3854,(R Z7059 u75 75),Z360⟩,⟨Z1351,Z4776,Z1351,Z1351⟩,⟨(R u74 Z2172 74),Z5327,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3033,Z5954,Z3033,Z3033⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4092,(R Z7318 u75 75),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z4958,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2335,Z5416,Z2335,Z2335⟩,⟨Z3211,(R Z6244 u75 75),Z3211,Z3211⟩⟩,⟨⟨Z928,Z4335,Z7488,Z928⟩,⟨(R Z1786 u51 51),Z5062,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2475 112),Z5610,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3443,Z6440,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,(R (R (R Z6552 u34 34) u98 98) u118 118),(R u65 Z27 65)⟩,⟨Z982,Z4401,(R Z7534 u118 118),Z982⟩,⟨(R Z1839 u34 34),Z5085,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2550 113),Z5692,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z287,Z3724,(R (R Z6846 u34 34) u98 98),Z287⟩,⟨(R u32 Z1206 32),Z4671,Z7817,(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z5252,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z5809,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R u74 Z500 74),Z3875,Z7092,(R u74 Z500 74)⟩,⟨(R u32 Z1420 32),Z4889,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,Z5356,Z2236,Z2236⟩,⟨Z3077,Z6042,Z3077,Z3077⟩⟩,⟨⟨Z724,Z4181,(R Z7385 u75 75),Z724⟩,⟨(R u32 Z1581 32),Z4992,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z5508,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6300,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z6600,(R u65 Z127 65)⟩,⟨Z1016,Z4483,Z7564,Z1016⟩,⟨Z1871,Z5144,Z1871,Z1871⟩,⟨(R (R Z2651 u50 50) u51 51),Z5715,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z308,Z3773,Z6951,Z308⟩,⟨(R u96 Z1244 96),Z4701,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z5270,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,Z5832,Z2984,Z2984⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3995,(R (R Z7136 u34 34) u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z4926,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),Z5376,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6092,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z773 u75 75),Z4227,Z7410,(R Z773 u75 75)⟩,⟨(R u32 Z1633 32),Z5016,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2404 48),Z5548,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,Z6352,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z174,Z3620,Z6672,Z174⟩,⟨Z1039,Z4545,Z7617,Z1039⟩,⟨Z1954,Z5186,Z1954,Z1954⟩,⟨Z2680,Z5746,Z2680,Z2680⟩⟩,⟨⟨Z344,Z3825,(R (R Z7000 u34 34) u98 98),Z344⟩,⟨(R Z1333 u10 10),Z4727,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2136,Z5298,Z2136,Z2136⟩,⟨Z3006,Z5863,Z3006,Z3006⟩⟩,⟨⟨Z627,Z4043,(R (R (R Z7297 u34 34) u75 75) u98 98),Z627⟩,⟨(R u89 Z1511 89),Z4942,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2313,Z5403,Z2313,Z2313⟩,⟨Z3167,Z6148,Z3167,Z3167⟩⟩,⟨⟨(R Z905 u50 50),Z4283,(R (R Z7452 u34 34) u98 98),(R Z905 u50 50)⟩,⟨(R u96 Z1656 96),Z5043,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),Z5572,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3422,(R (R Z6410 u34 34) u98 98),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z192,Z3670,(R Z6765 u75 75),Z192⟩,⟨(R u85 Z1127 85),Z4620,(R (R Z7747 u34 34) u98 98),(R u85 Z1127 85)⟩,⟨Z1999,Z5211,Z1999,Z1999⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z5779,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z378,Z3858,(R Z7065 u75 75),Z378⟩,⟨Z1377,Z4793,Z1377,Z1377⟩,⟨Z2202,Z5334,Z2202,Z2202⟩,⟨Z3038,(R Z5968 u75 75),Z3038,Z3038⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4107,(R Z7330 u75 75),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z4968,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,Z5453,Z2340,Z2340⟩,⟨(R u55 Z3226 55),(R Z6262 u75 75),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R Z933 u81 81),Z4349,Z7494,(R Z933 u81 81)⟩,⟨Z1796,Z5066,Z1796,Z1796⟩,⟨(R u112 Z2479 112),Z5643,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3449,Z6448,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3510,(R (R Z6564 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R Z986 u81 81),Z4409,Z7539,(R Z986 u81 81)⟩,⟨(R Z1844 u34 34),Z5097,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2603 113),Z5697,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z291,Z3756,Z6861,Z291⟩,⟨(R u32 Z1215 32),Z4677,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z5258,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),Z5814,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z504 74),Z3879,Z7099,(R u74 Z504 74)⟩,⟨(R u32 Z1430 32),Z4904,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2240 u75 75),Z5360,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3092,Z6049,Z3092,Z3092⟩⟩,⟨⟨Z738,Z4195,(R Z7395 u75 75),Z738⟩,⟨(R u96 Z1601 96),Z4996,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z5526,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,Z6316,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z152,Z3574,Z6620,Z152⟩,⟨Z1022,Z4503,(R (R Z7590 u34 34) u98 98),Z1022⟩,⟨(R Z1894 u53 53),Z5151,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2668,Z5724,Z2668,Z2668⟩⟩,⟨⟨Z315,Z3799,(R (R Z6961 u34 34) u98 98),Z315⟩,⟨(R u89 Z1284 89),Z4708,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2084,Z5275,Z2084,Z2084⟩,⟨Z2989,Z5837,Z2989,Z2989⟩⟩,⟨⟨Z573,Z4013,Z7145,Z573⟩,⟨(R (R Z1488 u21 21) u25 25),Z4930,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2275 112),Z5381,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3135,Z6110,Z3135,Z3135⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4235,Z7416,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5020,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),Z5555,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3351,Z6368,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z178,Z3647,(R Z6686 u118 118),Z178⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4569,(R (R Z7733 u34 34) u98 98),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1974 u118 118),Z5194,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2754,Z5759,Z2754,Z2754⟩⟩,⟨⟨(R Z348 u69 69),Z3829,Z7014,(R Z348 u69 69)⟩,⟨(R u89 Z1338 89),Z4751,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2158 u10 10) u34 34),Z5304,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R (R Z3021 u51 51) u57 57),Z5867,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4056,(R Z7307 u75 75),(R Z639 u9 9)⟩,⟨(R u32 Z1521 32),Z4946,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2318,Z5407,Z2318,Z2318⟩,⟨Z3181,Z6160,Z3181,Z3181⟩⟩,⟨⟨Z920,Z4299,Z7459,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5049,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2462 48),Z5580,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3428,Z6418,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3680,(R (R Z6783 u34 34) u98 98),(R u1 Z201 1)⟩,⟨(R Z1147 u118 118),Z4629,(R (R Z7752 u34 34) u98 98),(R Z1147 u118 118)⟩,⟨Z2014,Z5221,Z2014,Z2014⟩,⟨(R u55 Z2843 55),Z5785,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z386,Z3862,Z7069,Z386⟩,⟨(R Z1382 u25 25),Z4843,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2208,Z5338,Z2208,Z2208⟩,⟨Z3044,(R (R Z5992 u34 34) u98 98),Z3044,Z3044⟩⟩,⟨⟨(R Z692 u10 10),Z4119,(R (R (R Z7355 u34 34) u75 75) u98 98),(R Z692 u10 10)⟩,⟨(R u96 Z1559 96),Z4972,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,Z5467,Z2344,Z2344⟩,⟨(R Z3258 u119 119),(R Z6272 u75 75),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z957 u3 3),Z4355,Z7499,(R Z957 u3 3)⟩,⟨Z1800,Z5070,Z1800,Z1800⟩,⟨(R u112 Z2483 112),Z5653,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3455,(R (R Z6536 u34 34) u98 98),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,(R (R Z6541 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z968,Z4383,(R (R Z7525 u34 34) u98 98),Z968⟩,⟨Z1812,Z5075,Z1812,Z1812⟩,⟨(R u113 Z2506 113),Z5668,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z249,Z3706,(R (R Z6808 u34 34) u98 98),Z249⟩,⟨(R u85 Z1177 85),Z4639,(R (R (R Z7762 u34 34) u98 98) u118 118),(R u85 Z1177 85)⟩,⟨Z2025,Z5231,Z2025,Z2025⟩,⟨(R (R Z2888 u118 118) u119 119),Z5793,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z400,Z3867,Z7082,Z400⟩,⟨(R u89 Z1399 89),Z4862,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2217,Z5345,Z2217,Z2217⟩,⟨Z3049,(R Z6012 u118 118),Z3049,Z3049⟩⟩,⟨⟨(R u74 Z702 74),Z4148,(R (R (R Z7361 u34 34) u75 75) u98 98),(R u74 Z702 74)⟩,⟨(R u32 Z1574 32),Z4977,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),Z5482,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,(R Z6286 u75 75),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3530,Z6576,(R u74 (R u65 Z66 65) 74)⟩,⟨Z999,Z4419,Z7550,Z999⟩,⟨Z1854,Z5133,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z5706,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3762,(R (R (R Z6922 u34 34) u75 75) u98 98),(R Z296 u69 69)⟩,⟨(R u96 Z1229 96),Z4689,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z5263,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,Z5824,Z2959,Z2959⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3954,(R (R Z7128 u34 34) u98 98),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1445 96),Z4913,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z5367,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,Z6066,Z3103,Z3103⟩⟩,⟨⟨Z743,Z4209,Z7402,Z743⟩,⟨(R u96 Z1606 96),Z5002,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z5541,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,(R Z6332 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z160,Z3613,Z6644,Z160⟩,⟨Z1028,Z4512,(R (R Z7596 u34 34) u98 98),Z1028⟩,⟨(R (R Z1920 u69 69) u117 117),Z5161,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2673,Z5739,Z2673,Z2673⟩⟩,⟨⟨(R Z323 u3 3),Z3816,(R (R Z6992 u34 34) u98 98),(R Z323 u3 3)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z4716,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2115,Z5286,Z2115,Z2115⟩,⟨Z2994,Z5856,Z2994,Z2994⟩⟩,⟨⟨(R u74 Z605 74),Z4027,Z7161,(R u74 Z605 74)⟩,⟨(R u85 Z1500 85),Z4935,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2286 112),Z5391,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3153 u117 117),Z6120,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4243,(R (R Z7444 u34 34) u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5031,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),Z5561,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3385,(R Z6384 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z185,Z3656,Z6712,Z185⟩,⟨Z1113,Z4587,(R (R Z7739 u34 34) u98 98),Z1113⟩,⟨(R u55 Z1987 55),Z5199,(R u55 Z1987 55),(R u55 Z1987 55)⟩,⟨(R (R Z2759 u50 50) u53 53),Z5767,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z354,Z3850,(R Z7054 u75 75),Z354⟩,⟨(R u74 Z1347 74),Z4773,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2166 74),Z5312,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3030,(R (R Z5914 u34 34) u98 98),Z3030,Z3030⟩⟩,⟨⟨Z648,Z4076,(R Z7314 u75 75),Z648⟩,⟨(R u32 Z1532 32),Z4951,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,Z5412,Z2330,Z2330⟩,⟨Z3207,(R Z6236 u75 75),Z3207,Z3207⟩⟩,⟨⟨Z925,Z4315,(R Z7481 u118 118),Z925⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5058,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),Z5588,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3436,(R Z6430 u118 118),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3498,(R (R Z6546 u34 34) u98 98),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z972,Z4391,(R (R Z7530 u34 34) u98 98),Z972⟩,⟨Z1817,Z5080,Z1817,Z1817⟩,⟨(R u113 Z2513 113),Z5681,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3716,(R (R Z6841 u34 34) u98 98),Z267⟩,⟨(R Z1199 u119 119),Z4647,Z7775,(R Z1199 u119 119)⟩,⟨(R Z2029 u119 119),Z5242,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2921 113),Z5803,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z405,Z3871,Z7088,Z405⟩,⟨(R u32 Z1414 32),Z4879,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2227,Z5351,Z2227,Z2227⟩,⟨Z3054,Z6030,Z3054,Z3054⟩⟩,⟨⟨(R u74 Z714 74),Z4169,(R Z7368 u75 75),(R u74 Z714 74)⟩,⟨(R u32 Z1578 32),Z4983,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),Z5501,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6294,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,Z6592,(R u65 Z117 65)⟩,⟨Z1012,Z4461,Z7555,Z1012⟩,⟨(R Z1868 u98 98),Z5141,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2646,Z5712,Z2646,Z2646⟩⟩,⟨⟨Z300,Z3767,Z6945,Z300⟩,⟨(R u96 Z1238 96),Z4696,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z5267,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z5828,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z522,Z3983,(R (R (R Z7132 u34 34) u98 98) u118 118),Z522⟩,⟨(R u96 Z1452 96),Z4923,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),Z5373,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3109,Z6078,Z3109,Z3109⟩⟩,⟨⟨Z766,Z4219,(R Z7406 u118 118),Z766⟩,⟨(R u32 Z1628 32),Z5013,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,Z5545,Z2401,Z2401⟩,⟨Z3328,Z6349,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3617,Z6664,(R Z165 u3 3)⟩,⟨Z1036,Z4536,Z7611,Z1036⟩,⟨Z1934,Z5183,Z1934,Z1934⟩,⟨Z2677,Z5743,Z2677,Z2677⟩⟩,⟨⟨Z333,Z3822,(R (R (R Z6996 u34 34) u98 98) u118 118),Z333⟩,⟨(R (R Z1328 u10 10) u25 25),Z4721,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R Z2133 u73 73),Z5290,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2998,Z5860,Z2998,Z2998⟩⟩,⟨⟨Z620,Z4035,Z7172,Z620⟩,⟨(R u85 Z1506 85),Z4939,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2305,Z5396,Z2305,Z2305⟩,⟨Z3158,Z6138,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4251,(R (R (R Z7448 u34 34) u98 98) u118 118),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1653 96),Z5035,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),Z5565,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3395,Z6398,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z189,Z3665,(R (R Z6738 u34 34) u98 98),Z189⟩,⟨(R u85 Z1122 85),Z4613,(R (R (R Z7743 u34 34) u98 98) u118 118),(R u85 Z1122 85)⟩,⟨Z1995,Z5203,Z1995,Z1995⟩,⟨(R u55 Z2807 55),Z5776,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z366,Z3855,(R Z7060 u75 75),Z366⟩,⟨(R u74 Z1353 74),Z4779,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2183 u98 98),Z5328,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3034,Z5956,Z3034,Z3034⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4097,(R Z7319 u75 75),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z4960,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2336,Z5417,Z2336,Z2336⟩,⟨(R u55 Z3222 55),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R Z930 u81 81),Z4337,(R (R Z7491 u34 34) u98 98),(R Z930 u81 81)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5063,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2476 112),Z5611,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3445,Z6442,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3505,(R (R Z6558 u34 34) u98 98),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R Z983 u81 81),Z4403,Z7536,(R Z983 u81 81)⟩,⟨(R Z1840 u34 34),Z5086,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2552 113),Z5693,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z288,Z3733,(R (R Z6847 u34 34) u98 98),Z288⟩,⟨(R u32 Z1209 32),Z4673,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z5253,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2930 113),Z5811,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 Z501 74),Z3876,Z7093,(R u74 Z501 74)⟩,⟨(R u32 Z1424 32),Z4893,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2237 u75 75),Z5357,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3078,Z6044,Z3078,Z3078⟩⟩,⟨⟨Z735,Z4183,(R Z7386 u75 75),Z735⟩,⟨(R u32 Z1582 32),Z4993,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z5511,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6310 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,Z6604,(R u65 Z130 65)⟩,⟨Z1017,Z4489,Z7566,Z1017⟩,⟨Z1873,Z5145,Z1873,Z1873⟩,⟨(R (R Z2652 u50 50) u51 51),Z5720,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z309,Z3774,Z6956,Z309⟩,⟨(R u96 Z1245 96),Z4703,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z5271,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,Z5833,Z2985,Z2985⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3999,Z7137,(R (R Z536 u3 3) u9 9)⟩,⟨Z1466,Z4927,Z1466,Z1466⟩,⟨(R u112 Z2269 112),Z5377,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6094,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z774,Z4229,(R (R Z7413 u34 34) u98 98),Z774⟩,⟨(R u32 Z1635 32),Z5017,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2405 48),Z5550,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R (R Z6362 u34 34) u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z175,Z3642,(R Z6680 u118 118),Z175⟩,⟨Z1040,Z4547,(R Z7625 u118 118),Z1040⟩,⟨Z1959,Z5188,Z1959,Z1959⟩,⟨Z2748,Z5747,Z2748,Z2748⟩⟩,⟨⟨Z345,Z3826,Z7007,Z345⟩,⟨(R u89 Z1335 89),Z4729,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2139,Z5299,Z2139,Z2139⟩,⟨Z3009,Z5864,Z3009,Z3009⟩⟩,⟨⟨Z628,Z4045,(R Z7300 u75 75),Z628⟩,⟨(R u85 Z1512 85),Z4943,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2314,Z5404,Z2314,Z2314⟩,⟨Z3175,(R Z6150 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z906 u50 50),Z4289,Z7453,(R Z906 u50 50)⟩,⟨(R u96 Z1657 96),Z5044,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),Z5573,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3424,(R (R Z6412 u34 34) u98 98),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z193,Z3672,(R (R (R Z6769 u34 34) u75 75) u98 98),Z193⟩,⟨(R u85 Z1129 85),Z4625,(R (R Z7748 u34 34) u98 98),(R u85 Z1129 85)⟩,⟨Z2004,Z5212,Z2004,Z2004⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z5780,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z379,Z3859,(R Z7066 u75 75),Z379⟩,⟨Z1379,Z4808,Z1379,Z1379⟩,⟨Z2203,Z5335,Z2203,Z2203⟩,⟨Z3041,Z5970,Z3041,Z3041⟩⟩,⟨⟨Z671,Z4113,(R Z7331 u75 75),Z671⟩,⟨(R u96 Z1556 96),Z4969,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,Z5454,Z2341,Z2341⟩,⟨(R u55 Z3228 55),(R Z6264 u75 75),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z934 u81 81),Z4351,Z7495,(R Z934 u81 81)⟩,⟨Z1797,Z5067,Z1797,Z1797⟩,⟨(R u112 Z2480 112),Z5644,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3451,(R (R Z6533 u34 34) u98 98),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3512,(R (R Z6566 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R Z988 u81 81),Z4411,Z7544,(R Z988 u81 81)⟩,⟨Z1850,Z5104,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z5698,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,Z3758,Z6887,Z292⟩,⟨(R u32 Z1216 32),Z4679,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z5259,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z5815,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u74 Z505 74),Z3880,(R Z7102 u118 118),(R u74 Z505 74)⟩,⟨(R u32 Z1431 32),Z4905,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2241 u75 75),Z5362,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3093,Z6050,Z3093,Z3093⟩⟩,⟨⟨Z739,Z4197,(R Z7396 u75 75),Z739⟩,⟨(R u96 Z1602 96),Z4997,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),Z5529,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,Z6318,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z153,Z3575,Z6624,Z153⟩,⟨Z1023,Z4505,(R (R Z7591 u34 34) u98 98),Z1023⟩,⟨(R Z1896 u53 53),Z5152,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2669,Z5726,Z2669,Z2669⟩⟩,⟨⟨Z316,Z3800,Z6963,Z316⟩,⟨(R u89 Z1287 89),Z4711,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5280,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2990,Z5849,Z2990,Z2990⟩⟩,⟨⟨Z574,Z4015,Z7146,Z574⟩,⟨(R Z1489 u25 25),Z4931,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2279 112),Z5386,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,Z6112,Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4236,(R Z7418 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5021,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),Z5557,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,Z6370,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z179,Z3649,(R Z6688 u118 118),Z179⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4572,(R (R Z7734 u34 34) u98 98),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5195,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R Z2755 u50 50) u53 53),Z5760,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z349 u69 69),Z3830,Z7015,(R Z349 u69 69)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z4757,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R Z2159 u10 10),Z5305,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3023 u51 51) u57 57),Z5869,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4060,(R (R (R Z7310 u34 34) u75 75) u98 98),(R Z640 u9 9)⟩,⟨(R u32 Z1522 32),Z4947,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,Z5408,Z2326,Z2326⟩,⟨Z3182,Z6164,Z3182,Z3182⟩⟩,⟨⟨Z921,Z4301,Z7460,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5053,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2463 48),Z5581,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3430,Z6420,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3699,Z6792,(R u1 Z205 1)⟩,⟨Z1148,Z4631,(R (R Z7753 u34 34) u98 98),Z1148⟩,⟨Z2016,Z5224,Z2016,Z2016⟩,⟨(R u55 Z2844 55),Z5787,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z389,Z3863,(R (R Z7072 u34 34) u98 98),Z389⟩,⟨Z1385,Z4846,Z1385,Z1385⟩,⟨Z2209,Z5339,Z2209,Z2209⟩,⟨Z3045,Z5996,Z3045,Z3045⟩⟩,⟨⟨(R Z693 u10 10),Z4121,(R (R (R Z7356 u34 34) u75 75) u98 98),(R Z693 u10 10)⟩,⟨(R u96 Z1560 96),Z4973,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2345,Z5470,Z2345,Z2345⟩,⟨(R Z3259 u119 119),(R (R Z6274 u75 75) u118 118),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4361,Z7500,(R (R Z959 u3 3) u51 51)⟩,⟨Z1808,Z5071,Z1808,Z1808⟩,⟨(R u112 Z2484 112),Z5658,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3456,(R (R Z6537 u34 34) u98 98),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R (R Z6542 u34 34) u98 98),(R u1 Z7 1)⟩,⟨Z969,Z4384,(R (R (R Z7526 u34 34) u98 98) u118 118),Z969⟩,⟨Z1813,Z5076,Z1813,Z1813⟩,⟨(R u113 Z2508 113),Z5669,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z261,Z3708,Z6815,Z261⟩,⟨(R u85 Z1185 85),Z4641,(R (R Z7766 u34 34) u98 98),(R u85 Z1185 85)⟩,⟨(R Z2026 u119 119),Z5234,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R (R Z2890 u118 118) u119 119),Z5794,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z401,Z3868,(R (R Z7085 u34 34) u98 98),Z401⟩,⟨(R u89 Z1401 89),Z4865,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2218,Z5346,Z2218,Z2218⟩,⟨Z3050,Z6020,Z3050,Z3050⟩⟩,⟨⟨(R u74 Z703 74),Z4153,(R Z7362 u75 75),(R u74 Z703 74)⟩,⟨(R u32 Z1575 32),Z4978,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),Z5487,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6288 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,Z6580,(R u65 Z67 65)⟩,⟨Z1005,Z4445,Z7551,Z1005⟩,⟨Z1864,Z5137,Z1864,Z1864⟩,⟨(R Z2626 u119 119),Z5707,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R Z297 u69 69),Z3763,Z6932,(R Z297 u69 69)⟩,⟨(R u96 Z1232 96),Z4691,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z5264,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2962,Z5825,Z2962,Z2962⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3975,(R (R Z7129 u34 34) u98 98),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1446 96),Z4916,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),Z5368,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3104,Z6070,Z3104,Z3104⟩⟩,⟨⟨Z747,Z4211,Z7403,Z747⟩,⟨(R u96 Z1607 96),Z5004,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),Z5542,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,Z6340,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z161,Z3614,Z6648,Z161⟩,⟨Z1029,Z4523,Z7605,Z1029⟩,⟨(R (R Z1922 u69 69) u117 117),Z5164,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2674,Z5740,Z2674,Z2674⟩⟩,⟨⟨(R Z326 u3 3),Z3818,(R (R Z6993 u34 34) u98 98),(R Z326 u3 3)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z4717,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2121,Z5287,Z2121,Z2121⟩,⟨Z2995,Z5857,Z2995,Z2995⟩⟩,⟨⟨(R u74 Z606 74),Z4029,Z7162,(R u74 Z606 74)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z4936,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2287 112),Z5392,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3155 u117 117),(R (R Z6130 u34 34) u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4245,(R (R Z7445 u34 34) u98 98),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5032,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),Z5562,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3388,Z6392,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z186,Z3658,(R (R Z6721 u34 34) u98 98),Z186⟩,⟨Z1114,Z4601,(R (R Z7740 u34 34) u98 98),Z1114⟩,⟨(R u55 Z1989 55),Z5200,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2795 55),Z5771,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z356,Z3852,(R Z7055 u75 75),Z356⟩,⟨Z1348,Z4774,Z1348,Z1348⟩,⟨Z2168,Z5317,Z2168,Z2168⟩,⟨Z3031,Z5930,Z3031,Z3031⟩⟩,⟨⟨Z654,Z4084,(R (R Z7315 u75 75) u118 118),Z654⟩,⟨(R u32 Z1533 32),Z4952,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,Z5413,Z2332,Z2332⟩,⟨(R Z3208 u118 118),(R Z6239 u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z926,Z4323,(R Z7482 u118 118),Z926⟩,⟨Z1765,Z5060,Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z5597,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3437,(R Z6432 u118 118),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R (R Z6548 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z979,Z4397,Z7532,Z979⟩,⟨Z1818,Z5082,Z1818,Z1818⟩,⟨(R u113 Z2518 113),Z5683,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z285,Z3719,(R (R Z6842 u34 34) u98 98),Z285⟩,⟨Z1201,Z4659,Z7781,Z1201⟩,⟨Z2030,Z5247,Z2030,Z2030⟩,⟨(R u113 Z2924 113),Z5805,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3873,Z7089,(R u74 Z497 74)⟩,⟨(R u32 Z1418 32),Z4880,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2229,Z5353,Z2229,Z2229⟩,⟨Z3073,Z6032,Z3073,Z3073⟩⟩,⟨⟨(R u74 Z715 74),Z4172,(R Z7369 u75 75),(R u74 Z715 74)⟩,⟨(R u32 Z1579 32),Z4985,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),Z5503,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6295,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,Z6596,(R u65 Z118 65)⟩,⟨Z1014,Z4465,Z7556,Z1014⟩,⟨Z1869,Z5142,Z1869,Z1869⟩,⟨Z2647,Z5713,Z2647,Z2647⟩⟩,⟨⟨Z303,Z3769,Z6946,Z303⟩,⟨(R u96 Z1241 96),Z4697,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z5268,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2976,Z5829,Z2976,Z2976⟩⟩,⟨⟨Z531,Z3989,(R (R Z7134 u34 34) u98 98),Z531⟩,⟨(R u96 Z1456 96),Z4924,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),Z5374,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3115,Z6080,Z3115,Z3115⟩⟩,⟨⟨(R Z771 u75 75),Z4221,Z7408,(R Z771 u75 75)⟩,⟨(R u32 Z1629 32),Z5014,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),Z5546,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,Z6350,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z172,Z3618,Z6668,Z172⟩,⟨Z1037,Z4537,(R Z7613 u118 118),Z1037⟩,⟨(R Z1946 u34 34),Z5184,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2678,Z5744,Z2678,Z2678⟩⟩,⟨⟨Z336,Z3823,(R (R Z6998 u34 34) u98 98),Z336⟩,⟨(R Z1329 u25 25),Z4723,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2134 u73 73),Z5291,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2999,Z5861,Z2999,Z2999⟩⟩,⟨⟨Z621,Z4039,(R Z7293 u75 75),Z621⟩,⟨(R u89 (R u85 Z1509 85) 89),Z4940,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2308,Z5397,Z2308,Z2308⟩,⟨Z3163,Z6140,Z3163,Z3163⟩⟩,⟨⟨Z883,Z4259,(R (R Z7450 u34 34) u98 98),Z883⟩,⟨(R u96 Z1654 96),Z5036,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),Z5568,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3397,Z6399,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z190,Z3666,Z6740,Z190⟩,⟨(R u85 Z1124 85),Z4615,(R (R Z7745 u34 34) u98 98),(R u85 Z1124 85)⟩,⟨(R u55 Z1996 55),Z5204,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z5777,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z372,Z3856,(R Z7062 u75 75),Z372⟩,⟨Z1360,Z4780,Z1360,Z1360⟩,⟨Z2189,Z5330,Z2189,Z2189⟩,⟨Z3035,Z5960,Z3035,Z3035⟩⟩,⟨⟨(R Z668 u69 69),Z4100,(R (R (R Z7322 u34 34) u75 75) u98 98),(R Z668 u69 69)⟩,⟨(R u96 Z1547 96),Z4966,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,Z5427,Z2338,Z2338⟩,⟨Z3223,(R Z6258 u75 75),Z3223,Z3223⟩⟩,⟨⟨(R Z931 u81 81),Z4339,Z7492,(R Z931 u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5064,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2477 112),Z5612,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3446,Z6444,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3506,(R (R Z6560 u34 34) u98 98),Z35⟩,⟨(R Z984 u81 81),Z4405,Z7537,(R Z984 u81 81)⟩,⟨(R Z1841 u34 34),Z5091,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u113 Z2557 113),Z5694,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3737,Z6854,Z289⟩,⟨(R u32 Z1210 32),Z4675,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z5255,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),Z5812,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z502 74),Z3877,Z7094,(R u74 Z502 74)⟩,⟨(R u32 Z1425 32),Z4900,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u75 75),Z5358,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3080,Z6046,Z3080,Z3080⟩⟩,⟨⟨Z736,Z4187,(R Z7387 u75 75),Z736⟩,⟨(R u96 Z1599 96),Z4994,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z5513,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,(R (R Z6312 u34 34) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3566,Z6608,(R Z139 u75 75)⟩,⟨Z1018,Z4493,(R (R Z7588 u34 34) u98 98),Z1018⟩,⟨Z1886,Z5146,Z1886,Z1886⟩,⟨Z2662,Z5721,Z2662,Z2662⟩⟩,⟨⟨Z310,Z3793,Z6957,Z310⟩,⟨(R u96 Z1247 96),Z4705,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z5272,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2987,Z5834,Z2987,Z2987⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4003,(R Z7140 u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨Z1476,Z4928,Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z5379,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6096,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z775 u75 75),Z4231,Z7414,(R Z775 u75 75)⟩,⟨(R u32 Z1642 32),Z5018,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),Z5551,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,(R (R Z6363 u34 34) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z176,Z3644,(R Z6682 u118 118),Z176⟩,⟨Z1041,Z4549,(R Z7626 u118 118),Z1041⟩,⟨(R (R Z1971 u98 98) u118 118),Z5189,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2749,Z5748,Z2749,Z2749⟩⟩,⟨⟨Z346,Z3827,Z7008,Z346⟩,⟨(R u89 (R u74 Z1336 74) 89),Z4731,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2142,Z5302,Z2142,Z2142⟩,⟨Z3018,Z5865,Z3018,Z3018⟩⟩,⟨⟨Z633,Z4047,(R Z7301 u75 75),Z633⟩,⟨Z1519,Z4944,Z1519,Z1519⟩,⟨Z2315,Z5405,Z2315,Z2315⟩,⟨Z3176,(R Z6152 u118 118),Z3176,Z3176⟩⟩,⟨⟨(R Z907 u50 50),Z4293,Z7454,(R Z907 u50 50)⟩,⟨(R u96 Z1658 96),Z5046,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),Z5574,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3425,Z6414,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3675,(R Z6778 u75 75),(R u1 Z195 1)⟩,⟨Z1133,Z4627,(R (R (R Z7749 u34 34) u98 98) u118 118),Z1133⟩,⟨Z2007,Z5213,Z2007,Z2007⟩,⟨Z2840,Z5782,Z2840,Z2840⟩⟩,⟨⟨Z380,Z3860,(R Z7067 u75 75),Z380⟩,⟨Z1380,Z4822,Z1380,Z1380⟩,⟨Z2204,Z5336,Z2204,Z2204⟩,⟨Z3042,(R (R Z5990 u34 34) u98 98),Z3042,Z3042⟩⟩,⟨⟨Z679,Z4115,(R (R (R Z7353 u34 34) u75 75) u98 98),Z679⟩,⟨(R u96 Z1557 96),Z4970,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,Z5459,Z2342,Z2342⟩,⟨Z3234,(R Z6268 u75 75),Z3234,Z3234⟩⟩,⟨⟨Z936,Z4352,(R Z7496 u118 118),Z936⟩,⟨Z1798,Z5068,Z1798,Z1798⟩,⟨(R u112 Z2481 112),Z5646,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3452,(R (R Z6534 u34 34) u98 98),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3514,(R (R Z6568 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z989,Z4413,Z7545,Z989⟩,⟨Z1851,Z5122,Z1851,Z1851⟩,⟨(R u113 Z2605 113),Z5699,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z293,Z3759,Z6888,Z293⟩,⟨(R u32 Z1218 32),Z4681,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z5260,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z5816,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3881,Z7104,(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1432 32),Z4907,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,Z5363,Z2242,Z2242⟩,⟨Z3099,Z6051,Z3099,Z3099⟩⟩,⟨⟨Z740,Z4199,(R Z7397 u75 75),Z740⟩,⟨(R u96 Z1603 96),Z4999,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z5531,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,Z6320,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z154,Z3577,Z6628,Z154⟩,⟨Z1024,Z4507,(R (R (R Z7592 u34 34) u98 98) u118 118),Z1024⟩,⟨(R Z1897 u53 53),Z5154,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2670,Z5727,Z2670,Z2670⟩⟩,⟨⟨Z320,Z3810,Z6964,Z320⟩,⟨(R u89 Z1293 89),Z4712,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5281,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2991,Z5853,Z2991,Z2991⟩⟩,⟨⟨(R Z588 u10 10),Z4017,(R Z7147 u118 118),(R Z588 u10 10)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z4932,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2280 112),Z5388,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3144,Z6113,Z3144,Z3144⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4237,Z7420,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5028,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z5558,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3357,Z6372,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z180,Z3651,Z6704,Z180⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4575,(R (R Z7735 u34 34) u98 98),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5196,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R Z2756 u50 50) u53 53),Z5763,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z350 u69 69),Z3831,Z7021,(R Z350 u69 69)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z4763,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R (R Z2161 u10 10) u34 34),Z5306,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),Z5870,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z4067,(R Z7311 u75 75),(R Z643 u9 9)⟩,⟨(R u32 Z1523 32),Z4948,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,Z5409,Z2327,Z2327⟩,⟨Z3184,Z6166,Z3184,Z3184⟩⟩,⟨⟨Z922,Z4303,Z7473,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5055,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2466 48),Z5582,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3432,Z6424,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3701,(R (R Z6796 u34 34) u98 98),(R u1 Z207 1)⟩,⟨(R u55 Z1167 55),Z4632,(R (R Z7757 u34 34) u98 98),(R u55 Z1167 55)⟩,⟨Z2018,Z5225,Z2018,Z2018⟩,⟨Z2866,Z5788,Z2866,Z2866⟩⟩,⟨⟨Z391,Z3864,Z7073,Z391⟩,⟨(R u89 Z1388 89),Z4848,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2210,Z5340,Z2210,Z2210⟩,⟨Z3046,Z5998,Z3046,Z3046⟩⟩,⟨⟨(R Z694 u10 10),Z4123,(R (R (R (R Z7357 u34 34) u75 75) u98 98) u118 118),(R Z694 u10 10)⟩,⟨(R u96 Z1561 96),Z4974,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2346,Z5473,Z2346,Z2346⟩,⟨Z3260,(R (R Z6276 u75 75) u118 118),Z3260,Z3260⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4363,(R (R Z7522 u34 34) u98 98),(R (R Z960 u3 3) u51 51)⟩,⟨Z1809,Z5072,Z1809,Z1809⟩,⟨(R u112 Z2485 112),Z5665,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3460,(R (R Z6538 u34 34) u98 98),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3495,(R (R Z6543 u34 34) u98 98),(R u1 Z13 1)⟩,⟨Z970,Z4387,(R (R Z7528 u34 34) u98 98),Z970⟩,⟨Z1814,Z5077,Z1814,Z1814⟩,⟨(R u113 Z2509 113),Z5671,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z262,Z3710,(R (R Z6839 u34 34) u98 98),Z262⟩,⟨(R u85 Z1186 85),Z4643,(R (R Z7768 u34 34) u98 98),(R u85 Z1186 85)⟩,⟨(R Z2027 u119 119),Z5236,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2891 u119 119),Z5798,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z403,Z3869,Z7086,Z403⟩,⟨(R Z1411 u75 75),Z4874,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2223,Z5347,Z2223,Z2223⟩,⟨Z3051,Z6024,Z3051,Z3051⟩⟩,⟨⟨(R u74 Z704 74),Z4159,(R Z7363 u75 75),(R u74 Z704 74)⟩,⟨(R u32 Z1576 32),Z4979,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),Z5498,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6290 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3533,(R Z6582 u118 118),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1010,Z4449,(R Z7552 u118 118),Z1010⟩,⟨(R Z1865 u98 98),Z5138,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2628,Z5710,Z2628,Z2628⟩⟩,⟨⟨(R Z298 u69 69),Z3764,Z6933,(R Z298 u69 69)⟩,⟨(R u96 Z1235 96),Z4693,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z5265,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,Z5826,Z2965,Z2965⟩⟩,⟨⟨Z518,Z3979,(R (R Z7130 u34 34) u98 98),Z518⟩,⟨(R u96 Z1450 96),Z4921,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),Z5369,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,Z6074,Z3105,Z3105⟩⟩,⟨⟨Z748,Z4212,Z7404,Z748⟩,⟨(R u96 Z1608 96),Z5006,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),Z5543,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,Z6344,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3615,Z6652,(R Z162 u3 3)⟩,⟨Z1030,Z4533,(R Z7607 u118 118),Z1030⟩,⟨(R (R Z1923 u69 69) u117 117),Z5171,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2675,Z5741,Z2675,Z2675⟩⟩,⟨⟨Z331,Z3820,(R (R Z6994 u34 34) u98 98),Z331⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z4719,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2130,Z5288,Z2130,Z2130⟩,⟨Z2996,Z5858,Z2996,Z2996⟩⟩,⟨⟨(R Z616 u75 75),Z4031,(R Z7165 u118 118),(R Z616 u75 75)⟩,⟨(R u89 Z1504 89),Z4937,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2295,Z5393,Z2295,Z2295⟩,⟨(R Z3156 u117 117),(R (R Z6132 u34 34) u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4247,(R (R Z7446 u34 34) u98 98),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5033,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),Z5563,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3393,Z6396,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z187,Z3660,Z6729,Z187⟩,⟨(R Z1116 u21 21),Z4605,(R (R Z7741 u34 34) u98 98),(R Z1116 u21 21)⟩,⟨Z1990,Z5201,Z1990,Z1990⟩,⟨(R u55 Z2796 55),Z5774,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z359,Z3853,(R (R (R Z7058 u34 34) u75 75) u98 98),Z359⟩,⟨(R u74 Z1350 74),Z4775,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2169 74),Z5319,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3032,(R Z5934 u118 118),Z3032,Z3032⟩⟩,⟨⟨Z660,Z4091,(R Z7317 u75 75),Z660⟩,⟨(R u32 Z1534 32),Z4956,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2334,Z5414,Z2334,Z2334⟩,⟨(R Z3210 u118 118),(R Z6240 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z927,Z4333,Z7486,Z927⟩,⟨Z1770,Z5061,Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z5603,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3439,Z6438,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R (R (R Z6550 u34 34) u98 98) u118 118),(R u65 Z23 65)⟩,⟨Z980,Z4399,Z7533,Z980⟩,⟨Z1828,Z5083,Z1828,Z1828⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z5684,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z286,Z3721,(R (R (R Z6843 u34 34) u98 98) u118 118),Z286⟩,⟨(R u32 Z1203 32),Z4665,Z7796,(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),Z5248,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2927 113),Z5807,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3874,(R Z7090 u118 118),(R u74 Z498 74)⟩,⟨(R u32 Z1419 32),Z4882,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2232,Z5355,Z2232,Z2232⟩,⟨Z3075,(R Z6040 u75 75),Z3075,Z3075⟩⟩,⟨⟨Z721,Z4179,(R (R Z7383 u75 75) u118 118),Z721⟩,⟨(R u32 Z1580 32),Z4991,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z5505,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6298,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,Z6598,(R u65 Z126 65)⟩,⟨Z1015,Z4467,(R Z7559 u118 118),Z1015⟩,⟨(R Z1870 u98 98),Z5143,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2648,Z5714,Z2648,Z2648⟩⟩,⟨⟨Z304,Z3771,(R (R Z6949 u34 34) u98 98),Z304⟩,⟨(R u96 Z1242 96),Z4699,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z5269,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,Z5831,Z2978,Z2978⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3993,(R (R Z7135 u34 34) u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z4925,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z5375,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3121,(R Z6084 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R Z772 u75 75),Z4223,Z7409,(R Z772 u75 75)⟩,⟨(R u32 Z1632 32),Z5015,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),Z5547,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,Z6351,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z173,Z3619,Z6670,Z173⟩,⟨Z1038,Z4539,Z7615,Z1038⟩,⟨(R Z1950 u34 34),Z5185,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2679,Z5745,Z2679,Z2679⟩⟩,⟨⟨Z343,Z3824,(R (R Z6999 u34 34) u98 98),Z343⟩,⟨(R (R Z1330 u10 10) u25 25),Z4725,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2135 u73 73),Z5293,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3005,Z5862,Z3005,Z3005⟩⟩,⟨⟨Z622,Z4041,(R Z7294 u75 75),Z622⟩,⟨(R u89 (R u85 Z1510 85) 89),Z4941,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2312,Z5399,Z2312,Z2312⟩,⟨Z3166,Z6144,Z3166,Z3166⟩⟩,⟨⟨Z894,Z4275,(R (R Z7451 u34 34) u98 98),Z894⟩,⟨(R u96 Z1655 96),Z5042,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),Z5571,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3399,Z6400,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z191,Z3668,(R Z6764 u75 75),Z191⟩,⟨(R u85 Z1126 85),Z4619,(R (R Z7746 u34 34) u98 98),(R u85 Z1126 85)⟩,⟨(R u55 Z1997 55),Z5205,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z5778,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z377,Z3857,(R (R Z7063 u75 75) u118 118),Z377⟩,⟨Z1368,Z4782,Z1368,Z1368⟩,⟨Z2193,Z5332,Z2193,Z2193⟩,⟨Z3037,(R Z5966 u75 75),Z3037,Z3037⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4101,(R (R Z7327 u75 75) u118 118),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z4967,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,Z5429,Z2339,Z2339⟩,⟨(R u55 Z3225 55),(R Z6260 u75 75),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R Z932 u81 81),Z4345,Z7493,(R Z932 u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5065,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2478 112),Z5624,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3447,Z6446,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3508,(R (R Z6562 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R Z985 u81 81),Z4407,Z7538,(R Z985 u81 81)⟩,⟨Z1843,Z5092,Z1843,Z1843⟩,⟨(R (R Z2574 u98 98) u118 118),Z5695,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩⟩,⟨⟨Z290,Z3741,Z6855,Z290⟩,⟨(R u32 Z1212 32),Z4676,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z5257,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z5813,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u74 Z503 74),Z3878,(R (R Z7097 u34 34) u98 98),(R u74 Z503 74)⟩,⟨(R u32 Z1426 32),Z4903,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2239 u75 75),Z5359,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3087,Z6048,Z3087,Z3087⟩⟩,⟨⟨Z737,Z4193,(R (R Z7390 u75 75) u118 118),Z737⟩,⟨(R u96 Z1600 96),Z4995,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z5524,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,Z6314,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R Z6612 u118 118),Z141⟩,⟨Z1019,Z4501,(R (R Z7589 u34 34) u98 98),Z1019⟩,⟨(R Z1892 u53 53),Z5147,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨Z2664,Z5723,Z2664,Z2664⟩⟩,⟨⟨Z314,Z3794,Z6958,Z314⟩,⟨(R u89 Z1281 89),Z4707,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2083,Z5274,Z2083,Z2083⟩,⟨Z2988,Z5836,Z2988,Z2988⟩⟩,⟨⟨Z565,Z4011,Z7144,Z565⟩,⟨(R (R Z1487 u21 21) u25 25),Z4929,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2274 112),Z5380,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6108 u75 75),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z777,Z4233,Z7415,Z777⟩,⟨(R u96 Z1643 96),Z5019,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),Z5554,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,(R (R Z6364 u34 34) u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z177,Z3645,(R Z6684 u118 118),Z177⟩,⟨(R u85 Z1070 85),Z4559,Z7631,(R u85 Z1070 85)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5193,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2750,Z5757,Z2750,Z2750⟩⟩,⟨⟨(R Z347 u69 69),Z3828,Z7009,(R Z347 u69 69)⟩,⟨(R u89 Z1337 89),Z4732,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2157 u34 34),Z5303,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z3020 u51 51) u57 57),Z5866,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z634,Z4055,(R Z7306 u75 75),Z634⟩,⟨(R u32 Z1520 32),Z4945,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2316,Z5406,Z2316,Z2316⟩,⟨Z3180,Z6158,Z3180,Z3180⟩⟩,⟨⟨(R Z908 u50 50),Z4296,(R Z7456 u118 118),(R Z908 u50 50)⟩,⟨Z1659,Z5047,Z1659,Z1659⟩,⟨(R u48 Z2461 48),Z5576,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3427,Z6416,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3677,Z6779,(R u1 Z199 1)⟩,⟨Z1138,Z4628,(R (R Z7751 u34 34) u98 98),Z1138⟩,⟨Z2010,Z5217,Z2010,Z2010⟩,⟨(R u55 Z2841 55),Z5784,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z385,Z3861,Z7068,Z385⟩,⟨(R Z1381 u25 25),Z4825,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2205,Z5337,Z2205,Z2205⟩,⟨Z3043,(R (R Z5991 u34 34) u98 98),Z3043,Z3043⟩⟩,⟨⟨Z680,Z4117,(R (R (R Z7354 u34 34) u75 75) u98 98),Z680⟩,⟨(R u96 Z1558 96),Z4971,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2343,Z5466,Z2343,Z2343⟩,⟨Z3250,(R Z6270 u75 75),Z3250,Z3250⟩⟩,⟨⟨Z941,Z4353,Z7498,Z941⟩,⟨Z1799,Z5069,Z1799,Z1799⟩,⟨(R u112 Z2482 112),Z5649,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3454,(R (R Z6535 u34 34) u98 98),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3527,Z6570,(R u74 (R u65 Z63 65) 74)⟩,⟨Z992,Z4415,Z7546,Z992⟩,⟨Z1852,Z5127,Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z5702,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3760,(R (R Z6891 u34 34) u98 98),(R Z294 u69 69)⟩,⟨(R u32 Z1219 32),Z4683,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z5261,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z5819,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3885,Z7105,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z4910,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),Z5365,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3100,(R (R Z6062 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨Z741,Z4201,Z7398,Z741⟩,⟨(R u96 Z1604 96),Z5000,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z5537,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,Z6324,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z158,Z3589,Z6632,Z158⟩,⟨Z1025,Z4509,(R (R Z7594 u34 34) u98 98),Z1025⟩,⟨Z1899,Z5156,Z1899,Z1899⟩,⟨Z2671,Z5733,Z2671,Z2671⟩⟩,⟨⟨(R Z321 u3 3),Z3811,(R Z6966 u118 118),(R Z321 u3 3)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4713,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5283,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2992,Z5854,Z2992,Z2992⟩⟩,⟨⟨Z590,Z4019,Z7150,Z590⟩,⟨(R u89 Z1498 89),Z4933,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2281 112),Z5389,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,Z6115,Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4239,Z7421,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5029,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),Z5559,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3382,Z6378,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z183,Z3652,Z6708,Z183⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4579,(R (R (R Z7736 u34 34) u98 98) u118 118),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,Z5197,Z1977,Z1977⟩,⟨(R (R Z2757 u50 50) u53 53),Z5764,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z352 u69 69),Z3842,Z7036,(R Z352 u69 69)⟩,⟨(R u89 Z1342 89),Z4768,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5308,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3026,Z5871,Z3026,Z3026⟩⟩,⟨⟨(R Z644 u9 9),Z4068,(R Z7312 u75 75),(R Z644 u9 9)⟩,⟨(R u32 Z1530 32),Z4949,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2328,Z5410,Z2328,Z2328⟩,⟨(R Z3205 u118 118),Z6168,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z923,Z4309,Z7476,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5056,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2467 48),Z5585,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3433,Z6426,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3703,Z6799,(R u1 Z212 1)⟩,⟨(R Z1169 u21 21),Z4633,(R (R Z7758 u34 34) u98 98),(R Z1169 u21 21)⟩,⟨Z2021,Z5227,Z2021,Z2021⟩,⟨Z2885,Z5789,Z2885,Z2885⟩⟩,⟨⟨Z392,Z3865,Z7075,Z392⟩,⟨(R u89 Z1390 89),Z4854,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2211,Z5342,Z2211,Z2211⟩,⟨Z3047,Z6004,Z3047,Z3047⟩⟩,⟨⟨Z695,Z4124,(R (R (R Z7359 u34 34) u75 75) u98 98),Z695⟩,⟨Z1572,Z4975,Z1572,Z1572⟩,⟨Z2347,Z5476,Z2347,Z2347⟩,⟨(R Z3261 u119 119),(R Z6282 u75 75),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4367,(R (R Z7523 u34 34) u98 98),(R (R Z962 u3 3) u51 51)⟩,⟨Z1810,Z5073,Z1810,Z1810⟩,⟨(R u112 Z2487 112),Z5666,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3465,(R (R Z6539 u34 34) u98 98),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38992 ok38992)
