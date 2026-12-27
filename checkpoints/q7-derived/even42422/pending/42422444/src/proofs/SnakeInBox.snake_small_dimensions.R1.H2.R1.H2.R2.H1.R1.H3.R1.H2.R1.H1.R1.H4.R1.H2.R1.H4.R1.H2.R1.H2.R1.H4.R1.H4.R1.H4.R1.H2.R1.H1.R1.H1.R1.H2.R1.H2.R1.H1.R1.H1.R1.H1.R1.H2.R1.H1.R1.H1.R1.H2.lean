import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s15908 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1071934784021938190) (lf 90117) (lf 90117)) (lf 8523341855) (lf 140204578857179) (lf 963857187447791646)) (node (node (lf 96766755192968) (lf 82466727837718) (lf 96766755192968) (lf 96766755192968)) (lf 100344827939109294114897932) (lf 3424537) (lf 109963646361672)) (node (node (lf 161631833489447) (lf 135247849373732) (lf 161631833489447) (lf 161631833489447)) (lf 8120901719) (lf 3293523) (lf 639585917232857096)) (node (node (lf 20535754803) (lf 1126008766681628722) (lf 20535754803) (lf 20535754803)) (lf 69826438094895) (lf 756694357259911184) (lf 9076437672385918910476))) (node (node (node (lf 40134926082057) (lf 1044913185855160334) (lf 40134926082057) (lf 40134926082057)) (lf 1564849) (lf 139105000063164) (lf 927833893154439208)) (node (node (lf 30238650343447) (lf 9002893895968383074326) (lf 30238650343447) (lf 30238650343447)) (lf 16040714439) (lf 3309861) (lf 1135019264605519939)) (node (node (lf 3154485259) (lf 1107994367903711268) (lf 3154485259) (lf 3154485259)) (lf 6241869853) (lf 3162467) (lf 1044909887320178696)) (node (node (lf 65424633258007) (lf 8707755023276515573828) (lf 65424633258007) (lf 65424633258007)) (lf 132507124990128) (lf 734173610880778264) (lf 76968364376076))) (node (node (node (lf 42334217805837) (lf 9002893891570336563214) (lf 42334217805837) (lf 42334217805837)) (lf 13691846853) (lf 1056895) (lf 1135001672419401772)) (node (node (lf 10268893321) (lf 108856349065242) (lf 10268893321) (lf 10268893321)) (lf 981902380739747986) (lf 3326251) (lf 1144046257687216240)) (node (node (lf 129754989961356) (lf 135247849472038) (lf 129754989961356) (lf 129754989961356)) (lf 2089119) (lf 3539313) (lf 1098953083654029320)) (node (node (lf 16711622839) (lf 8781695129655400267858) (lf 16711622839) (lf 16711622839)) (lf 1135043461982863572) (lf 734173611149213724) (lf 1125976880844259340))) (node (node (node (lf 9961593105864873598986) (lf 882787994900316182) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 57729259986953) (lf 3482023) (lf 927840490224205876)) (node (node (lf 10551816850933027127318) (lf 135247849472026) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 48934106587159) (lf 3547567) (lf 9298113888429124780108)) (node (node (lf 3288703017) (lf 1108016358136594470) (lf 3288703017) (lf 3288703017)) (lf 68727060930637) (lf 3359103) (lf 8560235080896750436360)) (node (lf 8389107741) (lf 113643749955258445950812216) (lf 1080953531236483100) (lf 9076842996352382992396)))) (node (node (node (node (lf 1335443) (lf 882783596853886990) (lf 1335443) (lf 1335443)) (lf 17114325179) (lf 1144052310303523002) (lf 1116982328389730334)) (node (node (lf 14161207443) (lf 1044917583901671446) (lf 14161207443) (lf 14161207443)) (lf 130305886822541) (lf 3244315) (lf 117660227756118)) (node (node (lf 22542605918217) (lf 115454224252964) (lf 22542605918217) (lf 22542605918217)) (lf 5973286937) (lf 3424597) (lf 9002650693891923230728)) (node (node (lf 64325524299827) (lf 1108000964973576242) (lf 64325524299827) (lf 64325524299827)) (lf 140203773255855) (lf 810737552788455440) (lf 7231799293808627335180))) (node (node (node (lf 109962438246537) (lf 1107963581577871374) (lf 109962438246537) (lf 109962438246537)) (lf 104466222612656) (lf 115457138711704186634747966) (lf 1080956280485314600)) (node (node (lf 1252047977422454807) (lf 8707754997987748134934) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 7583965263) (lf 3227943) (lf 963886879429279828)) (node (node (lf 19998801930) (lf 1098993765584617508) (lf 19998801930) (lf 19998801930)) (lf 8389369933) (lf 3309923) (lf 891787497707962376)) (node (node (lf 135252279746710) (lf 9224263857341322543172) (lf 135252279746710) (lf 135252279746710)) (lf 16846332147) (lf 810737553325326360) (lf 1062926485121433612))) (node (node (node (lf 112711552868493) (lf 8781541969884674048014) (lf 112711552868493) (lf 112711552868493)) (lf 47834058006599) (lf 3162371) (lf 102266259660846)) (node (node (lf 1270064574955225115) (lf 135247849357338) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1744981) (lf 3277107) (lf 6641539518842936737816)) (node (node (lf 7449468967) (lf 1107993268392067110) (lf 7449468967) (lf 7449468967)) (lf 1990819) (lf 3449251) (lf 945830694041829384)) (node (node (lf 16711622825) (lf 9076897078030818508882) (lf 16711622825) (lf 16711622825)) (lf 2023543) (lf 783712101566103580) (lf 8781532961585907662860))) (node (node (node (lf 95668115996815) (lf 1107967979624284182) (lf 95668115996815) (lf 95668115996815)) (lf 128106595147913) (lf 3293453) (lf 1144013269854871604)) (node (node (lf 270367) (lf 1107993268392067098) (lf 270367) (lf 270367)) (lf 47834326425623) (lf 3211591) (lf 1107993268392067105)) (node (node (lf 7583703057) (lf 1126035154961088550) (lf 7583703057) (lf 7583703057)) (lf 1639371844329504812) (lf 3473791) (lf 8781695088973470040072)) (node (lf 16980091067) (lf 136905775456441) (lf 756694358199435294) (lf 675618011847245838)))) (node (node (node (node (lf 4630585349) (lf 1071934784022020110) (lf 4630585349) (lf 4630585349)) (lf 17114325167) (lf 114852675792889672658419772) (lf 1144003926154002462)) (node (node (lf 14295474329) (lf 1107967979624382486) (lf 14295474329) (lf 14295474329)) (lf 61028197523471) (lf 3440925) (lf 138550948683900)) (node (node (lf 57727649128457) (lf 134148203626532) (lf 57727649128457) (lf 57727649128457)) (lf 67626072694811) (lf 3440987) (lf 675614714251886600)) (node (node (lf 134153036562613) (lf 1108013059601662002) (lf 134153036562613) (lf 134153036562613)) (lf 139654017433774) (lf 900809545336029200) (lf 9224047653772882788364))) (node (node (node (lf 106507) (lf 945833992576712718) (lf 106507) (lf 106507)) (lf 1613893) (lf 140204578889967) (lf 783720897659125804)) (node (node (lf 963857191877664914) (lf 8560235088593331830806) (lf 963857191877664914) (lf 963857191877664914)) (lf 7583965201) (lf 3424553) (lf 1080981569252753494)) (node (node (lf 4094009381) (lf 1108016358136594468) (lf 4094009381) (lf 4094009381)) (lf 1794255) (lf 3178861) (lf 1107960283042971656)) (node (node (lf 3825655833) (lf 8707809067571555745862) (lf 3825655833) (lf 3825655833)) (lf 16846315731) (lf 918823944382414872) (lf 1107962482066243596))) (node (node (node (lf 1171471) (lf 9076743918260092289038) (lf 1171471) (lf 1171471)) (lf 118211393167559) (lf 3227907) (lf 963865988708352046)) (node (node (lf 51129237069837) (lf 115454224154650) (lf 51129237069837) (lf 51129237069837)) (lf 12544200349672429731908) (lf 3424565) (lf 9298077833243826683932)) (node (node (lf 131404458745999) (lf 1098987168514752550) (lf 131404458745999) (lf 131404458745999)) (lf 1621361843598065704) (lf 3277179) (lf 1125974681821003784)) (node (lf 16778756283) (lf 69826975031351) (lf 102265050914844) (lf 8707754992490189996044))) (node (node (node (lf 113261375897743) (lf 882787994900398102) (lf 113261375897743) (lf 113261375897743)) (lf 127556839309448) (lf 3326223) (lf 927841589735833654)) (node (node (lf 29140078370853) (lf 3355754532) (lf 29140078370853) (lf 29140078370853)) (lf 12617969311018801217558) (lf 3424585) (lf 630578717038575624)) (node (node (lf 11879686313) (lf 1071964470836232242) (lf 11879686313) (lf 11879686313)) (lf 138554573168844) (lf 95668450910254) (lf 639588115316588556)) (node (lf 12684992669) (lf 136905708339384) (lf 819744752982736926) (lf 8781325797102559870990)))) (node (node (node (node (lf 1122313) (lf 78068681326606) (lf 1122313) (lf 1122313)) (lf 401441) (lf 139105067245805) (lf 819747502097350696)) (node (node (lf 116558702772370) (lf 1062931982679687190) (lf 116558702772370) (lf 116558702772370)) (lf 13893165199) (lf 3440927) (lf 1135017068199903304)) (node (node (lf 101166882300040) (lf 945864778902454308) (lf 101166882300040) (lf 101166882300040)) (lf 16846119123) (lf 3408225) (lf 9002686722688942260232)) (node (node (lf 34638307680295) (lf 1126030756914511922) (lf 34638307680295) (lf 34638307680295)) (lf 111225898279994892218925104) (lf 981863889644314640) (lf 891789696731136012))) (node (node (node (lf 1155085) (lf 1125977980355887118) (lf 1155085) (lf 1155085)) (lf 11953868501719538221060) (lf 17114816703) (lf 900814494413422636)) (node (node (lf 10330428900450345598984) (lf 9076897045045469675542) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1522263958689046594) (lf 3195179) (lf 1144031961552699459)) (node (node (lf 59926403915789) (lf 115454224252966) (lf 59926403915789) (lf 59926403915789)) (lf 2089175) (lf 3441009) (lf 891787497707978760)) (node (node (lf 8120639513) (lf 9224317901636362715206) (lf 8120639513) (lf 8120639513)) (lf 1675407238955171892) (lf 1080953530968047640) (lf 1044912086343630860))) (node (node (node (lf 43432789794827) (lf 9003083042754686468110) (lf 43432789794827) (lf 43432789794827)) (lf 14362984647) (lf 3318163) (lf 1144009973803499566)) (node (node (lf 1302559) (lf 108856349179930) (lf 1302559) (lf 1302559)) (lf 16443416787) (lf 3408193) (lf 7896017198347805163550)) (node (node (lf 130854635823246) (lf 1108000964973576230) (lf 130854635823246) (lf 130854635823246)) (lf 136355549880520) (lf 3441021) (lf 8707754990291166740488)) (node (lf 4094074909) (lf 1117028513516011702) (lf 927831143905607708) (lf 8781596011980690964492))) (node (node (node (lf 82209907429036952849055752) (lf 1071939182068531222) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1687756) (lf 3211543) (lf 1080963977066709046)) (node (node (lf 1315075283132653572) (lf 127550328455204) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 135804116066455) (lf 3162451) (lf 9076428662987640897544)) (node (node (lf 16174686353) (lf 1062958370958917682) (lf 16174686353) (lf 16174686353)) (lf 1957999) (lf 734170311808974864) (lf 7305550241306580729868)) (node (lf 4228309039) (lf 207816020156506) (lf 900806791725080606) (lf 78067875921934))))) (node (node (node (node (node (lf 548869) (lf 1107963581577773070) (lf 548869) (lf 548869)) (lf 12819325111) (lf 1144052860663513306) (lf 981874339568369694)) (node (node (lf 96766755176584) (lf 882787994900414486) (lf 96766755176584) (lf 96766755176584)) (lf 15906480325) (lf 3473689) (lf 112162668904515)) (node (node (lf 161631833538599) (lf 137447141064740) (lf 161631833538599) (lf 161631833538599)) (lf 5973401625) (lf 3342675) (lf 7748272096877392019464)) (node (node (lf 1482805) (lf 1044950569250865202) (lf 1482805) (lf 1482805)) (lf 1648379043718479918) (lf 774698305241579536) (lf 675616911664529420))) (node (node (node (lf 92919001391241) (lf 1062927584633077774) (lf 92919001391241) (lf 92919001391241)) (lf 1548473) (lf 139104597409980) (lf 954855490918711336)) (node (node (lf 47830836387863) (lf 9076680872263355498518) (lf 47830836387863) (lf 47830836387863)) (lf 13893165199) (lf 3326245) (lf 1080977171206242382)) (node (node (lf 163830319906826) (lf 1126008766681628708) (lf 163830319906826) (lf 163830319906826)) (lf 6241820749) (lf 3195235) (lf 74769341120520)) (node (node (lf 65424633159703) (lf 8781541999571487998020) (lf 65424633159703) (lf 65424633159703)) (lf 132507124957360) (lf 756694357796782104) (lf 76969169682444))) (node (node (node (lf 81000834017446539126980612) (lf 9076680867865308987406) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 14228717765) (lf 1056893) (lf 1144008874291871788)) (node (node (lf 101165338640520) (lf 115454224138266) (lf 101165338640520) (lf 101165338640520)) (lf 1089988771796639890) (lf 3162419) (lf 1144050655733727352)) (node (node (lf 1433647) (lf 137447141163046) (lf 1433647) (lf 1433647)) (lf 1144034166482518174) (lf 3178869) (lf 1107960283042988040)) (node (node (lf 12416622761) (lf 8781713144053909782610) (lf 12416622761) (lf 12416622761)) (lf 1135043461982863540) (lf 711654507528044572) (lf 7305793435686459179020))) (node (node (node (lf 96217938927759) (lf 891795194289274902) (lf 96217938927759) (lf 96217938927759)) (lf 99135754527527676485877768) (lf 3547567) (lf 963869287243235380)) (node (node (lf 10551816850933027127310) (lf 137447141163034) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 65426915254343) (lf 3178821) (lf 1107967979624341526)) (node (node (lf 3288702993) (lf 1126030756914511910) (lf 3288702993) (lf 3288702993)) (lf 68727060930605) (lf 3383707) (lf 8707809033486695284744)) (node (lf 12685107381) (lf 113643749955258445145505848) (lf 1116978477548462108) (lf 9003074034455920082956)))) (node (node (node (node (lf 1327250) (lf 891790796242845710) (lf 1327250) (lf 1327250)) (lf 12819292335) (lf 2072701) (lf 1116979577060089886)) (node (node (lf 14295441555) (lf 1062931982679588886) (lf 14295441555) (lf 14295441555)) (lf 129756131000460) (lf 3277083) (lf 119859251011674)) (node (node (lf 57727112241189) (lf 127550328553508) (lf 57727112241189) (lf 57727112241189)) (lf 8120901657) (lf 3359063) (lf 675614712641273864)) (node (node (lf 64324987412517) (lf 1126015363751493682) (lf 64324987412517) (lf 64324987412517)) (lf 139654084813006) (lf 819744752043212816) (lf 8707538819708075819020))) (node (node (node (lf 109962438312073) (lf 1125977980355788814) (lf 109962438312073) (lf 109962438312073)) (lf 565315) (lf 14093889002893577470014) (lf 1134999476013858856)) (node (node (lf 1252047979033116695) (lf 9002902903167637831702) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 5436465169) (lf 3260711) (lf 1080980469741125716)) (node (node (lf 19998818314) (lf 1108000964973576228) (lf 19998818314) (lf 19998818314)) (lf 6241755165) (lf 3342691) (lf 945830694041714696)) (node (node (lf 135252682399894) (lf 8781596042767016542276) (lf 135252682399894) (lf 135252682399894)) (lf 16443662547) (lf 819744752580083736) (lf 1098955282677268492))) (node (node (node (lf 112711552966797) (lf 9002902898769591320590) (lf 112711552966797) (lf 112711552966797)) (lf 1468216364308684866) (lf 3187075) (lf 900815593925050414)) (node (node (lf 1270064574820999178) (lf 3355754522) (lf 1270064574820999178) (lf 1270064574820999178)) (lf 48933972369477) (lf 3309875) (lf 6715425574329711493144)) (node (node (lf 7449600047) (lf 945864778902454310) (lf 7449600047) (lf 7449600047)) (lf 1982626) (lf 3187075) (lf 1044909887320375304)) (node (node (lf 16711622809) (lf 9003074085033454960744) (lf 16711622809) (lf 16711622809)) (lf 69827109511255) (lf 819744752848519196) (lf 9076680866765797359628))) (node (node (node (lf 113260302041231) (lf 1125982378402201622) (lf 113260302041231) (lf 113260302041231)) (lf 128106595131529) (lf 3162383) (lf 102266796531766)) (node (node (lf 270365) (lf 945864778902454298) (lf 270365) (lf 270365)) (lf 65426781003799) (lf 3227975) (lf 1126008766681628705)) (node (node (lf 11879702701) (lf 891820483057057842) (lf 11879702701) (lf 11879702701)) (lf 1639378441399271468) (lf 3506559) (lf 9076842994153359736840)) (node (lf 12685058221) (lf 136905641238713) (lf 774708756708950046) (lf 675618011981463566)))) (node (node (node (node (lf 2483134469) (lf 1098956382188896270) (lf 2483134469) (lf 2483134469)) (lf 516145) (lf 114852675792889672658288700) (lf 1144001175226966046)) (node (node (lf 14295670937) (lf 882787994900512790) (lf 14295670937) (lf 14295670937)) (lf 12322920481182758518798) (lf 3490077) (lf 139650460311678)) (node (node (lf 89464347826477860678582308) (lf 135247849472036) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1558312547454246994) (lf 3539291) (lf 8559964864919107715080)) (node (node (lf 1499191) (lf 1126027458379579442) (lf 1499191) (lf 1499191)) (lf 1974385) (lf 918813493921603600) (lf 76968230076428))) (node (node (node (lf 1812062219) (lf 1044913185855258638) (lf 1812062219) (lf 1812062219)) (lf 46734412161093) (lf 17114816759) (lf 819749701120606252)) (node (node (lf 963870386017198226) (lf 9076743922658138800150) (lf 963870386017198226) (lf 963870386017198226)) (lf 1728595) (lf 3457321) (lf 1117010366271782998)) (node (node (lf 3020201997) (lf 1126030756914511908) (lf 3020201997) (lf 3020201997)) (lf 2089179) (lf 3211631) (lf 1125974681820889096)) (node (node (lf 3825639465) (lf 8781596043866528170054) (lf 3825639465) (lf 3825639465)) (lf 2007157) (lf 927831143637172248) (lf 882782497342373900))) (node (node (node (lf 25840603766799) (lf 8707908115977032499214) (lf 25840603766799) (lf 25840603766799)) (lf 117661570236615) (lf 3260675) (lf 1080959579020197934)) (node (node (lf 10478164998020239958042) (lf 130849265991706) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 12544308438262711230546) (lf 3506485) (lf 9298113862040845713436)) (node (node (lf 104465417232526) (lf 1107994367903711270) (lf 104465417232526) (lf 104465417232526)) (lf 136905372803273) (lf 3342715) (lf 7305793433487435923464)) (node (lf 16778772667) (lf 140204444672183) (lf 900809546141335580) (lf 9002902897670079692812))) (node (node (node (lf 1187857) (lf 891795194289356822) (lf 1187857) (lf 1187857)) (lf 14698537165) (lf 3440913) (lf 954863187500105782)) (node (node (lf 24741763391493) (lf 107756703236132) (lf 24741763391493) (lf 24741763391493)) (lf 12618104419007622332438) (lf 3457353) (lf 630578717978099720)) (node (node (lf 11879686289) (lf 1107993268392067122) (lf 11879686289) (lf 11879686289)) (lf 138554573168812) (lf 100066497421366) (lf 639588115450806284)) (node (lf 16980091053) (lf 2056315) (lf 819741998096760862) (lf 9002686725987477143566)))) (node (node (node (node (lf 22541666230281) (lf 882783596853903374) (lf 22541666230281) (lf 22541666230281)) (lf 96718788214909369626001440) (lf 139105067245757) (lf 102265857007656)) (node (node (lf 116560313385106) (lf 1107967979624480790) (lf 116560313385106) (lf 116560313385106)) (lf 1958095) (lf 3490079) (lf 1144024267454660680)) (node (node (lf 127555698294953) (lf 1062958370958917668) (lf 127555698294953) (lf 127555698294953)) (lf 2056411) (lf 3473761) (lf 9076473698983914684424)) (node (node (lf 34638307680279) (lf 1108019656671526962) (lf 34638307680279) (lf 34638307680279)) (lf 132507192107241) (lf 1080953530431176720) (lf 945832893064888332))) (node (node (node (lf 24740957921293) (lf 7305793436785970806798) (lf 24740957921293) (lf 24740957921293)) (lf 11953868503918561476612) (lf 17114783983) (lf 918828887084392492)) (node (node (lf 10330573028833030774806) (lf 9224480004834669281302) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1522266157712302146) (lf 3244331) (lf 1144034160575987779)) (node (node (lf 103365905588364) (lf 127550328553510) (lf 103365905588364) (lf 103365905588364)) (lf 1761439) (lf 3457393) (lf 945830694041731080)) (node (node (lf 12416639157) (lf 8707908146763358076998) (lf 12416639157) (lf 12416639157)) (lf 139104933028053) (lf 1134996726496591896) (lf 1062926485121548300))) (node (node (node (lf 43433863667727) (lf 82465788215318) (lf 43433863667727) (lf 43433863667727)) (lf 1646665) (lf 3326211) (lf 819754099167117364)) (node (node (lf 17044242358287) (lf 115454224252954) (lf 17044242358287) (lf 17044242358287)) (lf 16443416773) (lf 3440961) (lf 7896026211044618059816)) (node (node (lf 1450033) (lf 1126027458379579430) (lf 1450033) (lf 1450033)) (lf 131957033337000) (lf 3473789) (lf 8781541966586139164680)) (node (lf 8389107765) (lf 1144050111280234678) (lf 954852741669879836) (lf 9002956940865608237068))) (node (node (node (lf 79724190736521) (lf 1098960780235407382) (lf 79724190736521) (lf 79724190736521)) (lf 1786060) (lf 3277079) (lf 1116992774085738550)) (node (node (lf 1315079681447600132) (lf 129749620146212) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 1108003719927611542) (lf 3195219) (lf 5534662808028219293704)) (node (node (lf 168228903354419) (lf 1071965570347876402) (lf 168228903354419) (lf 168228903354419)) (lf 69826572574799) (lf 734172510832263184) (lf 7748272099076415275020)) (node (lf 4228309023) (lf 207816154374234) (lf 954852741804097566) (lf 78068681228302))))) (node (node (node (node (node (lf 548875) (lf 78067876003854) (lf 548875) (lf 548875)) (lf 12819325103) (lf 1144052860663513274) (lf 981871586225709086)) (node (node (lf 1237139) (lf 891795194289373206) (lf 1237139) (lf 1237139)) (lf 13758931085) (lf 3490073) (lf 113262181245006)) (node (node (lf 1384489) (lf 107756703334436) (lf 1384489) (lf 1384489)) (lf 5973385289) (lf 3375445) (lf 8559928836122088685576)) (node (node (lf 31339638579237) (lf 1062964968028782642) (lf 31339638579237) (lf 31339638579237)) (lf 140203907735727) (lf 783715955024183312) (lf 675616912335618060))) (node (node (node (lf 92369178460297) (lf 1071934784022036494) (lf 92369178460297) (lf 92369178460297)) (lf 1548465) (lf 2089087) (lf 963862690173468712)) (node (node (lf 47832447000599) (lf 9224254824853300346902) (lf 47832447000599) (lf 47832447000599)) (lf 16040714383) (lf 3162407) (lf 1135020366734786638)) (node (node (lf 19998818348) (lf 1062964968028782628) (lf 19998818348) (lf 19998818348)) (lf 8389369941) (lf 3228003) (lf 74770146426888)) (node (node (lf 104465954168982) (lf 9002902928456405270596) (lf 104465954168982) (lf 104465954168982)) (lf 132506990739632) (lf 774708756306296856) (lf 891789696731217932))) (node (node (node (lf 81000834017453136196747268) (lf 7748524301755060109326) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 14228750533) (lf 1056889) (lf 810743601377476654)) (node (node (lf 50029859676187) (lf 129749620129818) (lf 50029859676187) (lf 50029859676187)) (lf 1089990970819895442) (lf 3195187) (lf 1144052854756982908)) (node (node (lf 3288719399) (lf 891820483057057830) (lf 3288719399) (lf 3288719399)) (lf 12987084339227268874272) (lf 3252619) (lf 882780298319118344)) (node (node (lf 16711622837) (lf 9076861049233799479378) (lf 16711622837) (lf 16711622837)) (lf 1117027414004367540) (lf 774704902311346204) (lf 7748515293456293724172))) (node (node (node (lf 113811198713999) (lf 945838390623027222) (lf 113811198713999) (lf 113811198713999)) (lf 128106595147973) (lf 3178765) (lf 1080962877555081268)) (node (node (lf 10551816850933027094542) (lf 891820483057057818) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 65426915254295) (lf 3293509) (lf 1107967980363235350)) (node (node (lf 3288670225) (lf 1108019656671526950) (lf 3288670225) (lf 3288670225)) (lf 62129722466349) (lf 3408255) (lf 8781596009781667708936)) (node (lf 12685107373) (lf 136905775554793) (lf 1144003926019784732) (lf 9076861010750892507148)))) (node (node (node (node (lf 872488965) (lf 945833992576598030) (lf 872488965) (lf 872488965)) (lf 12819292319) (lf 68727732084845) (lf 1134996726899245086)) (node (node (lf 14295474323) (lf 1071939182068547606) (lf 14295474323) (lf 14295474323)) (lf 1695823) (lf 3293467) (lf 131953878917232)) (node (node (lf 57727112241161) (lf 129749620244516) (lf 57727112241161) (lf 57727112241161)) (lf 1794139) (lf 3424599) (lf 675614713312362504)) (node (node (lf 11363716799950966136882) (lf 1062977062656868402) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 139654084812974) (lf 102265521307664) (lf 9002686724887965515788))) (node (node (node (lf 1006739467) (lf 882783596854001678) (lf 1006739467) (lf 1006739467)) (lf 581699) (lf 14093889002893577404478) (lf 1144006675268616232)) (node (node (lf 118209782161559) (lf 9076689879462610255894) (lf 118209782161559) (lf 118209782161559)) (lf 5436448841) (lf 3309863) (lf 1135023665269669972)) (node (node (lf 1417261) (lf 1126015363751493668) (lf 1417261) (lf 1417261)) (lf 8389369885) (lf 3178857) (lf 1044909887320260616)) (node (node (lf 1515577) (lf 9076861041537218084932) (lf 1515577) (lf 1515577)) (lf 16846348531) (lf 102265521373208) (lf 76969169698828))) (node (node (node (lf 112160656195725) (lf 8560235084195285319694) (lf 112160656195725) (lf 112160656195725)) (lf 1468220762355195970) (lf 3195139) (lf 918829986596020270)) (node (node (lf 1270064574955216906) (lf 107756703236122) (lf 1270064574955216906) (lf 1270064574955216906)) (lf 51132995625029) (lf 3326259) (lf 7896017195049270280216)) (node (node (lf 7449468943) (lf 1062958370958917670) (lf 7449468943) (lf 7449468943)) (lf 1908841) (lf 3219847) (lf 1071931485487251464)) (node (node (lf 12752224443) (lf 9003083092232709718120) (lf 12752224443) (lf 12752224443)) (lf 69827109511223) (lf 819740898585133084) (lf 7748524300655548481548))) (node (node (node (lf 113261375783055) (lf 82465922514966) (lf 113261375783055) (lf 113261375783055)) (lf 127556839325892) (lf 3244303) (lf 900819991971561526)) (node (node (lf 270361) (lf 1107994367903711258) (lf 270361) (lf 270361)) (lf 65426780905495) (lf 3293511) (lf 1126008767151816774)) (node (node (lf 11879702673) (lf 945863679390810162) (lf 11879702673) (lf 11879702673)) (lf 132507057627309) (lf 3539327) (lf 8781713103371979554824)) (node (lf 12685058205) (lf 136905708437736) (lf 783715955963707422) (lf 675618012786769934)))) (node (node (node (node (lf 4630618117) (lf 1107963581577854990) (lf 4630618117) (lf 4630618117)) (lf 1056831) (lf 114852675792889672121417788) (lf 783718705078321192)) (node (node (lf 14295670941) (lf 891795194289471510) (lf 14295670941) (lf 14295670941)) (lf 1695943) (lf 3359007) (lf 927851485340483656)) (node (node (lf 89464347826477860678582280) (lf 137447141163044) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1558312547454246938) (lf 3318163) (lf 8707538817509052563464)) (node (node (lf 31339772796967) (lf 1108015258624950322) (lf 31339772796967) (lf 31339772796967)) (lf 62129856946281) (lf 927831143100301328) (lf 76968364294156))) (node (node (node (lf 122891) (lf 1071934784022134798) (lf 122891) (lf 122891)) (lf 46734143692805) (lf 17114816751) (lf 102266125443116)) (node (node (lf 963870386419851410) (lf 8707908120375079010326) (lf 963870386419851410) (lf 963870386419851410)) (lf 50033618231379) (lf 3522857) (lf 1135024764781297750)) (node (node (lf 7315234853) (lf 107756703334438) (lf 7315234853) (lf 7315234853)) (lf 1794207) (lf 3285391) (lf 74770146443272)) (node (node (lf 3825639449) (lf 9002956972751445442630) (lf 3825639449) (lf 3825639449)) (lf 68727597867093) (lf 954852741401444376) (lf 891789696731332620))) (node (node (node (lf 43432789811215) (lf 9003056021156922195982) (lf 43432789811215) (lf 43432789811215)) (lf 13826064583) (lf 3285391) (lf 1116988376039227438)) (node (node (lf 10478164998020239958028) (lf 135247849373722) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 134704470319301) (lf 3350935) (lf 837765198806106142)) (node (node (lf 130854635831471) (lf 1126008766681628710) (lf 130854635831471) (lf 130854635831471)) (lf 136905372803241) (lf 3391869) (lf 7748524298456525225992)) (node (lf 1548349) (lf 1144050661371822294) (lf 918823944650850332) (lf 8560235083095773691916))) (node (node (node (lf 9346855575561) (lf 945838390623109142) (lf 9346855575561) (lf 9346855575561)) (lf 14631420108) (lf 3457297) (lf 963870386754863158)) (node (node (lf 29139809902597) (lf 108856349081636) (lf 29139809902597) (lf 29139809902597)) (lf 135804116164759) (lf 3457357) (lf 7305541231908302716936)) (node (node (lf 16174686381) (lf 1126007667169984562) (lf 16174686381) (lf 16174686381)) (lf 131957301805228) (lf 12483584067) (lf 639588116256112652)) (node (lf 16980091037) (lf 69827377979483) (lf 102265521422366) (lf 9076473702282449567758)))) (node (node (node (node (lf 40133852274697) (lf 891790796242862094) (lf 40133852274697) (lf 40133852274697)) (lf 1564861) (lf 139105000128748) (lf 900812295390167080)) (node (node (lf 116560313417874) (lf 7305793441184017317910) (lf 116560313417874) (lf 116560313417874)) (lf 1695887) (lf 3522847) (lf 1080976068271767619)) (node (node (lf 127555161366664) (lf 1071965570347876388) (lf 127555161366664) (lf 127555161366664)) (lf 16846119123) (lf 3514795) (lf 74770146344968)) (node (node (lf 30239992635415) (lf 7748524331441874059332) (lf 30239992635415) (lf 30239992635415)) (lf 132507057856689) (lf 1134996725959720976) (lf 1062926485121351692))) (node (node (node (lf 42333143965709) (lf 7748515294555805351950) (lf 42333143965709) (lf 42333143965709)) (lf 117111747322053) (lf 17114783935) (lf 963864889196724268)) (node (node (lf 84628054252200188107210760) (lf 3355738138) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1522266157846519874) (lf 3260715) (lf 1135039058432458864)) (node (node (lf 129754989985965) (lf 129749620244518) (lf 129754989985965) (lf 129754989985965)) (lf 2089167) (lf 3482023) (lf 1044909887320277000)) (node (node (lf 12416639145) (lf 9003083073541012045894) (lf 12416639145) (lf 12416639145)) (lf 139104933028021) (lf 1144003925751349272) (lf 1071933684510507020))) (node (node (node (lf 9961593097067841052682) (lf 82465922433046) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 57729259987013) (lf 3350935) (lf 102266662314036)) (node (node (lf 34636696870935) (lf 129749620244506) (lf 34636696870935) (lf 34636696870935)) (lf 134154714497220) (lf 3506497) (lf 7896026213243641315372)) (node (node (lf 3288719405) (lf 1108015258624950310) (lf 3288719405) (lf 3288719405)) (lf 136355079848104) (lf 3506557) (lf 9002902895471056437256)) (node (lf 4094009373) (lf 2039929) (lf 963859940924637212) (lf 9076743917160580661260))) (node (node (node (lf 79724123619464) (lf 1107967979624366102) (lf 79724123619464) (lf 79724123619464)) (lf 1786062) (lf 3375385) (lf 1135007172595253302)) (node (node (lf 30239724216359) (lf 130849265991716) (lf 30239724216359) (lf 30239724216359)) (lf 5973401685) (lf 3227987) (lf 639585916293333000)) (node (node (lf 168228903354419) (lf 1098987168514752562) (lf 168228903354419) (lf 168228903354419)) (lf 69826572574767) (lf 702640711203520528) (lf 8707502790911056789516)) (node (lf 8523341879) (lf 140204713140467) (lf 954849988058832926) (lf 882783596853805070))))) (node (node (node (node (node (lf 141841429250052) (lf 78068681310222) (lf 141841429250052) (lf 141841429250052)) (lf 12819325087) (lf 1135045111048782010) (lf 1080950779504255006)) (node (node (lf 1728659) (lf 945838390623125526) (lf 1728659) (lf 1728659)) (lf 15906480269) (lf 3522841) (lf 116560716128340)) (node (node (lf 26940786663461) (lf 108856349179940) (lf 26940786663461) (lf 26940786663461)) (lf 5973385241) (lf 3391829) (lf 8707502788712033533960)) (node (node (lf 33538661834789) (lf 1071972167417741362) (lf 33538661834789) (lf 33538661834789)) (lf 132507191861423) (lf 783705504496336912) (lf 675616913275142156))) (node (node (node (lf 109961364504713) (lf 1098956382188912654) (lf 109961364504713) (lf 109961364504713)) (lf 1515697) (lf 69827243729007) (lf 981877088682983464)) (node (node (lf 47832447049751) (lf 7748524306153106620438) (lf 47832447049751) (lf 47832447049751)) (lf 5436465225) (lf 3211559) (lf 1144027565989544014)) (node (node (lf 163830319906826) (lf 1071972167417741348) (lf 163830319906826) (lf 163830319906826)) (lf 6241820701) (lf 3260771) (lf 882780298319003656)) (node (node (lf 135252682408119) (lf 9076689904751377694788) (lf 135252682408119) (lf 135252682408119)) (lf 16577896691) (lf 783715955561054232) (lf 945832893064970252))) (node (node (node (lf 95118293082253) (lf 8707754993589701623822) (lf 95118293082253) (lf 95118293082253)) (lf 1630279) (lf 1056881) (lf 819750800632234030)) (node (node (lf 50029859659787) (lf 130849265975322) (lf 50029859659787) (lf 50029859659787)) (lf 1089990970954113170) (lf 3227955) (lf 6198817656675055681552)) (node (node (lf 3154436111) (lf 1071964470836232230) (lf 3154436111) (lf 3154436111)) (lf 2900034) (lf 3424633) (lf 891787497708077064)) (node (node (lf 12416524441) (lf 9076870056433054236754) (lf 12416524441) (lf 12416524441)) (lf 1135041812513849524) (lf 783715955829489692) (lf 8560172032700990390284))) (node (node (node (lf 113811198828687) (lf 1098960780235325462) (lf 113811198828687) (lf 113811198828687)) (lf 110514274869385) (lf 3244301) (lf 1144013272338382900)) (node (node (lf 10671546511) (lf 945863679390810138) (lf 10671546511) (lf 10671546511)) (lf 65426781003847) (lf 3342661) (lf 135247849373729)) (node (node (lf 7583703081) (lf 1126034055449444390) (lf 7583703081) (lf 7583703081)) (lf 68726792233005) (lf 3441023) (lf 8707908112678497615880)) (node (lf 12685107357) (lf 136905775554745) (lf 1144000075715338268) (lf 9076897039547911536652)))) (node (node (node (node (lf 2483101701) (lf 1062927584633061390) (lf 2483101701) (lf 2483101701)) (lf 17114325175) (lf 114852675792889672658419804) (lf 1134993975838007326)) (node (node (lf 12147990681) (lf 1098960780235423766) (lf 12147990681) (lf 12147990681)) (lf 61028331806735) (lf 3391773) (lf 136351925428344)) (node (node (lf 57727112224777) (lf 130849266090020) (lf 57727112224777) (lf 57727112224777)) (lf 51133398278171) (lf 3359067) (lf 675614713446580232)) (node (node (lf 11363716799950966136868) (lf 1071984262045827122) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 131957436039342) (lf 102264245608464) (lf 9076473701182937939980))) (node (node (node (lf 1812045835) (lf 891790796242960398) (lf 1812045835) (lf 1812045835)) (lf 680003) (lf 14093889002893308969022) (lf 783720904101576748)) (node (node (lf 819742003801809042) (lf 9224263832052555104278) (lf 819742003801809042) (lf 819742003801809042)) (lf 7583965257) (lf 3326247) (lf 981902372551442499)) (node (node (lf 3288703013) (lf 1108013059601661988) (lf 3288703013) (lf 3288703013)) (lf 1794263) (lf 3211625) (lf 1071931485487136776)) (node (node (lf 3825655861) (lf 8560235114981610897478) (lf 3825655861) (lf 3825655861)) (lf 16577880275) (lf 900809545872900120) (lf 891789696731234316))) (node (node (node (lf 112161729937549) (lf 8781596013080202592270) (lf 112161729937549) (lf 112161729937549)) (lf 1468220762757849154) (lf 3219847) (lf 927837191689322542)) (node (node (lf 1286173) (lf 108856349081626) (lf 1286173) (lf 1286173)) (lf 64327135158341) (lf 3391797) (lf 7822338307344378200092)) (node (node (lf 131403519221903) (lf 1071965570347876390) (lf 131403519221903) (lf 131403519221903)) (lf 1621361844068098088) (lf 3244411) (lf 1107960283043086344)) (node (lf 137451705696443) (lf 66528440148023) (lf 102265521405980) (lf 8560181039900245147660))) (node (node (node (lf 927837191354318991) (lf 82466727821334) (lf 927837191354318991) (lf 927837191354318991)) (lf 127556839325832) (lf 3293455) (lf 918834390481076278)) (node (node (lf 270353) (lf 1108000964973576218) (lf 270353) (lf 270353)) (lf 12618104419557713788998) (lf 3342663) (lf 5239505895649074839560)) (node (node (lf 16174686383) (lf 1062957271447273522) (lf 16174686383) (lf 16174686383)) (lf 139104127393965) (lf 94568939282476) (lf 9003083039456151584776)) (node (lf 16980091061) (lf 136905708437688) (lf 810737553727979550) (lf 7231799294908138962958)))) (node (node (node (node (lf 4630814725) (lf 1125977980355772430) (lf 4630814725) (lf 4630814725)) (lf 466993) (lf 114852675792886373586534460) (lf 810740302842593320)) (node (node (lf 98966516727954) (lf 945838390623223830) (lf 98966516727954) (lf 98966516727954)) (lf 16040714439) (lf 3408159) (lf 963880282359513160)) (node (node (lf 89464347826477860678565896) (lf 1071964470836232228) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1794259) (lf 3375457) (lf 8781325793804024987656)) (node (node (lf 31339772796951) (lf 1126029657402867762) (lf 31339772796951) (lf 31339772796951)) (lf 111225898279995991730552880) (lf 963859940119330832) (lf 76969169600524))) (node (node (node (lf 221195) (lf 1107963581577969678) (lf 221195) (lf 221195)) (lf 11953832472922519257092) (lf 140204578824383) (lf 102266124656684)) (node (node (lf 1253401) (lf 9076861016248450646038) (lf 1253401) (lf 1253401)) (lf 12470404365078758056002) (lf 3162411) (lf 1144031964036055126)) (node (node (lf 7315234829) (lf 108856349179942) (lf 7315234829) (lf 7315234829)) (lf 1761487) (lf 3375473) (lf 882780298319020040)) (node (node (lf 8120639541) (lf 9076743949046417866822) (lf 8120639541) (lf 8120639541)) (lf 68727329169461) (lf 963859940656201752) (lf 945832893065084940))) (node (node (node (lf 43433863553039) (lf 9076842997451894620174) (lf 43433863553039) (lf 43433863553039)) (lf 14362935495) (lf 3293443) (lf 1135002774548742190)) (node (node (lf 12617752716) (lf 107756703334426) (lf 12617752716) (lf 12617752716)) (lf 14295916741) (lf 3375425) (lf 6715425577628246376478)) (node (node (lf 130853696299150) (lf 1071972167417741350) (lf 130853696299150) (lf 130853696299150)) (lf 136904835670185) (lf 3416479) (lf 8560181037701221892104)) (node (lf 4094074925) (lf 1144050661371822262) (lf 918820090991370268) (lf 8707809035685718540300))) (node (node (node (lf 82209907429036952849072140) (lf 1062931982679572502) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 14631420108) (lf 3490065) (lf 981884785264377910)) (node (node (lf 29140078338053) (lf 115454224154660) (lf 29140078338053) (lf 29140078338053)) (lf 16577650887) (lf 3359055) (lf 7748263089678137262088)) (node (node (lf 16174686377) (lf 945864778902454322) (lf 16174686377) (lf 16174686377)) (lf 138554371571884) (lf 117658683621443) (lf 7231763265011608305676)) (node (lf 1564735) (lf 207816154382459) (lf 900809546275553310) (lf 78067741704206)))) (node (node (node (node (lf 40134926016521) (lf 945833992576614414) (lf 40134926016521) (lf 40134926016521)) (lf 1564857) (lf 139105000128700) (lf 918826693899681832)) (node (node (lf 1237015) (lf 7748515298953851863062) (lf 1237015) (lf 1237015)) (lf 16040714383) (lf 3178789) (lf 1135019267223158860)) (node (node (lf 127555698237576) (lf 1098987168514752548) (lf 127555698237576) (lf 127555698237576)) (lf 6241869909) (lf 3539297) (lf 945830694041632776)) (node (node (lf 65424633258023) (lf 8560181070686570725444) (lf 65424633258023) (lf 65424633258023)) (lf 132507124990184) (lf 1144003925214478352) (lf 1107962482066145292))) (node (node (node (lf 42334217707533) (lf 8781532962685419290638) (lf 42334217707533) (lf 42334217707533)) (lf 116561924391109) (lf 1148555360443678910) (lf 1080958476085649452)) (node (node (lf 10330573028833030774792) (lf 107756703219738) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1089990970954121427) (lf 3309867) (lf 1135039055815114819)) (node (node (lf 129754184654988) (lf 130849266090022) (lf 129754184654988) (lf 129754184654988)) (lf 1695903) (lf 3506545) (lf 1071931485487153160)) (node (node (lf 12416639129) (lf 8707908153360427843666) (lf 12416639129) (lf 12416639129)) (lf 136905641074869) (lf 1143997876692082712) (lf 1107962482066341900))) (node (node (node (lf 9961593105863934074890) (lf 82466727739414) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 40136939708425) (lf 3449251) (lf 900818892459933748)) (node (node (lf 34636696870927) (lf 130849266090010) (lf 34636696870927) (lf 34636696870927)) (lf 1761367) (lf 3522881) (lf 7896026217641687826484)) (node (node (lf 7583703087) (lf 1099009158747635750) (lf 7583703087) (lf 7583703087)) (lf 1941613) (lf 3539325) (lf 9076689871766028861448)) (node (lf 8389107757) (lf 66528440393833) (lf 963856087936163868) (lf 8707908114877520871436))) (node (node (node (lf 96766755192972) (lf 1125982378402283542) (lf 96766755192972) (lf 96766755192972)) (lf 1679437) (lf 3408153) (lf 1144014371850010678)) (node (node (lf 161631296618535) (lf 134148203528228) (lf 161631296618535) (lf 161631296618535)) (lf 5973401673) (lf 3277139) (lf 639585916427550728)) (node (node (lf 20535738419) (lf 1107994367903711282) (lf 20535738419) (lf 20535738419)) (lf 62129856700463) (lf 734173610343907344) (lf 8781289767206029213708)) (node (lf 4228243487) (lf 139105067032763) (lf 963859941058854942) (lf 945833992576516110))))))
set_option maxRecDepth 524288 in
private def p15908 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ac62048403155f07a42114aad83820fba555ca8709412aa60948aa7899205fa2a5c26704ad06ae15f82df0a9506a60d5821f03512a960cf871095470d6c1ac8aa183920fba54fc13d0bd52a7613f8a68953714c42794a9987620d2a54bc3b1058d2a5609b87a2952700442284a9188de12fa547c2c905752a3613382429517099412a45438212150a544c14d024d2a1e0078458950b051c541c1a3020511e623c80aa9503067c2924a7f828e040a53ec26504ad29ee291834713c2285c15c8459046a0932538c5210499296618682bc949b04f43214a43837e02c251ec25b14770b2412149ff828e049a2b1c07b005114ae29583468abb091412d82c9049a153627182b88a33004422c44c38a32130a2a2c1350a89152e121825b0499152617382eb10e515160878543801e03e229ec17d0a6b27fc07d452f802603e2296c2cf057114ae50b82b8889b1134294c9e1049914761178a70891f03ac247451581d61572248c1d9092113560de8a58888f03ac51d444581da14aa140c3230501105622184148387070c521423b845608ea1f1c44507c5034e07580d288571104215442d888210b2214c441085108e61158238846f08ac11b43e1888a0f82208c44308210936116824c80ef03bc03b4399888e0e6205fc0ed017d02ee07680ba817303b405c40bd81da02f2209c4430825105e2218416881f110c207449b8a3a126a003c4d5000d133626a84cc891b145424644698a2a11a227ac53d09e914362a4850c8a13152428444f18a9213c2287c5630a1d122e29a848a88cf1514233451b8a9a14ba28cc54b0a85145e2a5852c868f14a41a343458a360d1226ec5190689116e28b83448437137410d400788b6001a226c44d000d0ae611782b8857b08bc15e40e181d20382071c0e901c5093e116824e81cb03a4072416981de05a22abc4470aad27c60f88a4c89631524258451f8302132409444df84360d1428f84de8a9f127c25244d789ae086a270c21b09c2137a292c1810256132651e84c88a030d1c4fa85290a4a14542a285010a9e27c415e415980f601a20abc15704420562236c03308d929e6116852088e31354238446f8a2a11ba2a8c5350aa1092e116824a893f152c24f80f894ef0c4422a4a758206115e0038457095929ce1a3800708ae14a2538c3fb14660af2274c22d049e001c274854d0899115622a82bc94df06744fa4a6d944a04aa299c54d0a6527c61e883fa93df00dc4f7446d81b6018400389f108d90e5e223839694d707141de83ee882b078420a428184660ab41404475868a11d4072452b8606028c05d44a7894e040223bc52b068d02360468a1c856314fc28e847682d305a4158807694cb0b6c121455d865a29942ae841694d3099c120455d8aba124e28e8492893b0e9c1a5446388c6127206ac0eb01a906de0db80eb061602ea259c53d0965299e0b280788903152424044db89b6086a03cc0ed00f1121628e848494cb078406a49e3810e0b0a23ac4950a2d118623084748a6f14dc24ac5630929114e229800689a313440c6455985b6091229dc26b048114864f18346892303ac24844f38a420d1a25ac4610a7511ce29e84f288bf118c25a407980f211cc22f8481017d155e0b482b1073115562ab855489cb145427244d189a215242ac448788c6121a27fc2bd000e13fc29a845294c70674227448f891e0352530c345085e158428b4a5f875e0d2a52ec20b07b5296e101822894b3082c0d24a57844e087c0a94a5587520d2a529c1a113e9136626c821a93b30d1c4ec812694a30cc413d4a4b9496086a527c3ad07a9147e231851e8a8f117c2a3448f868a123c2ab8518949b012c06b45078aae141a525c4d70ac3158c2b044798a9a11e2267c557099d292606684fd091315142444a4782e207ac09d449181aa063c248854909a129161d6834a948707ac0b88228948308f41384437886e0e4251fc203039928f629a84bc9477078451d442f888210ba51dc443065a086c06a84d91473155c2474a3785ae0b1251ac3af058d28ce27e8a318a8a153a285c5630a1513de29b856309ed14c62a58530945f129c07f45238a460d1a516c4ab08f714d423d4a238622288a276c51509d928ae01b8a2513cd11462288006945300d4513c147025513064ed89e688bb11742604a25897e1166003845788b2115a257c45d095d13ee11784fa889f113c0814a23845e0b9c27dc24f057a138e274854d09f5112e11d84e3089611262248006944308bc1678a0a894711742514a1f93b6049250ec28504890aee11782ba943727f425b4a1993da13e24f4c00713d203ea50bc5150a01285629a84fe942709941ac4a118292049a253c347094e15342914a0f810a002a506c28306e1282e15d845589fe11542934a09845e0af40c08a078a0214542654a05833e27d61a389f50301113e253844f098a0602501c9d1098928060cf81808a4f149c1a349ff898627f62a5849e93f727e44fa834693f3062c0bf44658a9611924fbc34702fe27d629389f38a6a13224f8c54508a127be4ed812893db152c27149eb800e27a624f854b0891279e01b812a93cb0d1c12789e38a4627862a684e893bf0d1c4ec812a8977151425d49dd8a4a0d1a4edc34713b312ec2a2852493af05244e789d58206274e25c89d18a9a129a4e7c037029204aa15bc22f056d) (q (ReplayFast.packedGroup 6 0x2f9e1158a52977700cc06d8be708a5147e09a80370a3d0d7601980db1776114a0bbc35d02ee0e82541c52313a22a0a5b7c22b16dd2b8e00a8ae297d702144484be9810a21a25f3c47b01552f96042887c97c70e9c1e24be1885e2f7e0728bdd88c615b21e2c3e507892f6e042887e97b30a640a0420f841e06925ebc869033a23525eac40b03060f1a4ebc19d13ad29d60ce8a7497a7021404388a697a300dc23b845d0256273c0a6880487070a341c14bcf845629ba5e6c19d16512f2e09a812688db05342364bc985ee2f1e15182588daf00dc36b4b95806a11645ca4bc5806e2f0e00b86d6978301ec0264bb986362ee25dfc2df16a52aee50d8aba889708ac2254bbd819a029c0c04bbb891603325dcc29504f92ede1058152976b036c524ca4905752d465a8823a9577140c2738abb04712d465a882ba9767051c2274bb18292113a5d7c13517452eb614c8b149757021442f4b9b810e2e6a5d4c085010e227a5d3c08510b911e623c818091a3021c4684ba5826a13265d184c913f122c604388b0974700dc0944865810e21925cec08717392e862768b74973f04dc09448b1810a22c25cec08510e92e6e042889690cb021443240f9821603e22a7c10b0a9e2b825ccc02f000d2bce116834695c700bc22c4a0395e6280c5714b97810e25b25bfcb7f04f9298e0a38a62952308b453942918522053406d8a90972b12fc4ff49ef826a27ba5c9c19d03012bc65738285051a09ec186822d0a46282c4f082c915e12d965b284ac95c7042c5714b9189da285c52c8b7a940f281c15e4b63898a2d8c265447988f2131253cca7916f529ee0008a7a971f02144374b8d810a216a53dc2e9045a29ea571c19d0201219e0428866943328645714b8b806629ca054c0a9015606c405f4b8989de140c54b44e385d2138c5ba472d84ba1cb25c3c90b021a23c2578caf1047d2e16042887a94ef0ba453b4b8386221fda271c4e30579154e2668552970314845bd4b7f80f62df619a806a96f70ba41274b79825a01cc0274b6f868e282c2728b6e96ef0ba427dcae7050a0a3427d827a96eb0ba41264b6393c22d8a5b9c10b02121c125b8c827059e207a36fc1e303211b6611584548daf08ac53946cd83d228fa365c33704f91b2636f86d701461b2a261c4c30db2028436644c3814e029436443b989860ee25b7cb5104752a0e0a48a8296db204c167880c96d705245704b69852e09625b3c297162b2c5413e44fb861a13ea5b2c4ed16c7285c54bc24f14b30a3452c827c84d30c7454b827c84af09a412b4af383162bca5b0cb3508ed2d7e01b8ab513f103ee09a80fb0a692d76265830d09ca09ec5adc27f15c52d660c58b5786220f7a5aac32f04f92d4e1678b4896a30c345a7c27f04f52d26117852a952300d45484a81806e2a0228dc0170a352a4e1158a92957b00c455e451583c214520afc15f169103e600980f8966b08b4003441385062cd21f1c30b07c5047e1968412823b047c113811c96470c2c5914b05875a2c1220ac32d08291536173854c969b0a0c5344b4b82be0e5a5a4c37f072d0f8e0dc83e2968f08ec50d84e687fb0cb420b438d87360d2c1c683fd06e10e361cd838c968b0a7c13e4b43850e09ea540c14915012d061428a5115cd03e609980f893ff00d44ff4b3f81da03a417480a894e308b412e8a70967b05cc0414535826a14d40944a1b806e001a07dca1b01f52cee0f9816b02752a46548812a96732c9c1888a48880f0ea420c8406966f0b2404e4a97866e2a5a519c2bb14660fe259aca510841282e1178a0a86b709941ad452f827214ba599c43107152cc61758a08965f0ba40ce8a088a6b000429a817e87870f941e14b2d881a2a6a595c20101c5104e0f0841296532ad40c04b2786220af20a0c26904a904fe09f822502812c9602981ff01c92c8e0dc83e096430c4415d4b1f853209e258ec29f04f12c6e023809696330ba415c4b1782da019403f43a587160e440b783a4962b0cbc12c4b13838a026a588c331066e0b1a587c31d152d05c60b881e504512c3601a800696170ba427d4b09810e0b5c583c2c3065e0b12582c43107a92c0e1c5806507191086141827886df07cc1b78420960305e404142f985f2096257fc31d04f5074e1cd838e83a3074410e81d295fb00d40954a1f86c60df450f4afb805a116257cc2850a752bde09b8ad495eb08042164af3833a05f2578c25b04952aae22e812881172aac2a140278116009a577c03513bd28de0438a3695db0b7404d4237802e08da575c52713e605f24f2c28d13c9017e01a805e95d328e406a4a25802e2892548ca9100c12b9e142827895cb0b641614a9b95360daa571c01704752b8608580fe9433286415c43df87be05fa158c65906f6194a0b4c557056205a256fc0c301352b7600b80f895b700c428f451b84761394115834687bf281c15d435187be148c28d835095b3003422c49d98292276256bc28704f12b56018812695a704cc23b84a30a5d07b606b81ed01352b460b783a086d30e5454d8368869f0f7c1a74acf84162b360df81a6959701c4035816d01052b262aa84d8857f0b7c16482be958f0a341274ac583420602561c1eb02d608a2560c2e704992afe525842c957b04dc0214abb8572096c16f82569573067c4374ab784d6090a55ac9f308a52ace20383330809) (ReplayFast.packedGroup 6 0x134c6048037045605041868bad04fa2d9c414828d08da25820a0c22b06ba2a4c4148bd90e850376054822b180a122a064c9d716ce24c2054c0a90191033628184e716a102a65dc80cd07ca02a4582832f053609f2054c0a901ba23d2054c0cd075a08ac00b80a905920f1460581830832301407d894c8153005c06683e5075a08ac0548c050296253413f851f04f2064c19b83d881530f941d684190152060c0a0819308660f5a0a0c01702fa14f4265812d09ca2d6c1bb40cd819a10c41d6809f031e0b3c04f818f028223d40ce823903021e942658a1705760c34201840916862aba0c7c22b0429052e1158b468283062c1ef8b5d13f1033606682cf028223d40c58ba507be13244a6830d02662d0c3d741418456037400b8b5e81bb275c48e40cd83ba2542064c0cd01922d9c1158923180e2552066c0c90622033424e81d10d160f941d3832f06660f52066c0dd052e05045d683110296083c01980db1672033416f8489031e131c5c9414b9642052c28184cd030206744028b59104d08e61158015005e2f3206ec09f045603740ce81810996285c59082cf042b247c00b8bd4841f0b3c1598b6d002e083a06ec8f516b22542064c0c901ba258c60480171265037606483110792085416482cf059a0ab411c895f033a00dc29280dd028e0b7c5e38858855b08e44de421586222c8428184cd030206744a7814b104a0a640a0873f006e30320a5c31100662ed2064c0c905920b3c0a5834d04560ae45d682ad00660b2c00b82148597114c4f98446855b275c415414b8296032211cc3a7078a302c0c1840b02fe154c1fc420f86222ef4384414b845629bc18882c9013e052c16f818f074e0f941e283d907aa06ec107418f859e0acc4a88257178e1d045b8801100662a4a0a5c3110db103260c782df069a03240a580170022248c12b8732829708ac55d82e104561bb437580371436140c27382bb047608e418782ad068a11cc1318519097e132c5d189e7030205fc0eb815d0296137a064c2e106222c845ab8a3309fa13e4281844303b612244f684cd0302029c5cc80c88573275c4aa421593ae240a064ca4901920004196823b04720ab4247418f845614aa054c3a7078501660c7805901522eaa0cbc19f14fd063e0548059174e02a402c818f001208ac5228a0517d102a60cb8b1500b202a40428894815302a40cbc197178a01640c78009042a29545c2421585ce2d4a0cbc18f00b22f140048a4517c902a658a8059042a2c5402c8017031e08ac23b89ef16de27ec26680a90592065c0bf818304bf0ea45fd4215810a21ca0cbc085115502a604288a880b3016453d819680b3065c17482b9031e0fcc1158b490a4e0d1c53982cd059611ec50a84ed167e0af45bd8b75054e097c18a85130a1e121c231845b0152085402c80e2832f063c15c8bf3162a065a15cc2b904561404186827d051a2e02280c2b905d21b6227fc2e914110ae658a82b9120e0ae40c78b15001213fc1678a5512f913fe00b8b6e85730ae436b8017162a08ac24844d3806e2ffa248ca531241122e529895285732fcc0c741dd93ae26f20c7c18f03ba124443541dd831e077400b8b8d03ba005c0c78b1514f623020eec22b031e0774248834709da2eac24584d317d20b9c15c850089a7002424e449183ba0ba41158b91068d122e0c7886685730c34563827c832f065c46c8be711d907760c78b150456233c0cb8a6f11b1065e0428862831f07740c78197002e2f6a0ccc2e70571065e0cc818f162a065c0eec48b14f60772245c19903b9111e01b8c0517fe05fc4b3895b12d2060c5f141dd831e2c540ee8017124507760c78b15130208ac6028954833713b450b8b75046a2c620cbc085115d063e0ee818f032e066400b8b8e833300dc1158b60832f08ac53b418f83ba066c0cb818f04560c442808b3117d5063e0ee819b032e2f141d9831104562fb45398a0b0a4e27d45c5802f059a122c4f98551032a06640bf83f90922076c064818f01ca126c269419b83ba0c440cb8a21178a2e120cbc037062208ac17482bd141213fc27e81970336005424484bb1462032c4f38ba307f205742234b99845600545cc48ad81ce01aa0eec1dd162a303a0eec8ad1822021458a887306222c5400481dd182600dc1158c05033a005400885250302050c0a384cb091a03343d28729101603640ac4c1186222c54510891e915b08ac58a801716b230440428b15001208ac60a8885140a12744564c15802e0c4458a8009045607746028c13893a254a608c08517a9303e5e28906981b00445494b31874e2cc45054c0b874e0f941e04bd5915630144a84b318592149c574c9f30aa205fc5ea83f883bb068459840dd806e08ac1888b271672147427e850301ba122425d8a1b085e032c09480150aca07745744ae384562b8a604c22b1809301e00b8c04837b06f40d34c05806e2f32601cbb31021300604287ea97ff2ad45624bfd8012295257ec14d15f921ae042886a97f710641e34bf986762fde14a825897eb067c5d94519845614625dec037152708ac549845309fe12244f98bbc89bf065c26f4bb1833a2ec25f6c017002a000411589dd0a4e27d45108a0b091227cc0ca82cd019612440bf4b15852a2c525acc2cf16b1219e5f6886697e700245224bf183422f5a5f7c19d034225625f6c2cf16dd))) (q (q (ReplayFast.packedGroup 6 0x1ac2958a5701fa130a29bc3ed04de123e17b82588043089c00c808100421614089c393044e087c0388155039e0e2a010c22700320204150804f0396088c10f81130abe0e1401086ea870b0024111821f0d91044e11380190102014427c82a1009e07040e581ad0446087c1a685370b5616e41c285bd088207f42c280710b42055407483790736108c09e85bb0b4a076c0788161091e135c2588561092a044c21781a301c9161619a827c8a6f0fa41138019010213e4150804f039207040e580ed004214dc1a985b50b0a02940508697067617da2c2c3850d3607f42208255069200242c280710c960cec073833501fa1a5c163852a8b0b014400481ad0446089c10f815500c60e6c1e28423027a039434c8639092a076c0b084d6870b089c10f834100e20e140aa45378692002433c858104b202cc35880a500a60f443608333058e14ac0848ab889f30064150804f038a07040e582270b5213e401085890cbe02042af834d0a6e0d4c33245378cc216a432d8009044e087c1c98167055216040598663014a14dc322838f01fa0dfc446453780a2055403183790bde0e5c0fd853701c91606113821f06720cec1c5815500e1157e1f68bc904dd14a62c486610c8a01b407e80570dfd130e2d3801b0b09118623087348173120405c44618e82062c39144178e5e1d340c5876e87d7160401286210b46186400480af0bd201ac050805580aa1bea1f3c70d0e22062c38c42a18392088c10f86d6839f0ccc13e410d87a2014e44d887d031622e2027c349001207240e081cb0446087c1f3804f00a6109408686190b460cc419f83370c4e0b1c05785530c4a0f4445982b50c36188c0e783bb080500762c0801d0c390436027852907ce0fac0e481c10396089c0864271834206743a1410d80120cfc19b80af04e216ac2d085b7014e0432138c337067e154c0868261003616d42c5826f05460202130c2610e25043608684c304c31c34085870e821b01dc086886d021e2222086c1090219014e027852907ce0fac0e481c1039609841a48009067a0cc419f83370b7a19fc05782c70aa61adc029826f0a561a6c01085f5033e1c6a029c33f0c22089c10f82a10546055404086590b3e03f4029801b0dfd098619e862c821b04340cf892e80ef2e1c084810f1275013e00481c50396088c113861704e215e42d982ab009e16c403b85a50276012c04b41f9803e16ba03bc1cb04e2185c2d985790556013c2d881c90b4607142d481c10b5614a41f383eb069203c403b83c7148209542d7801f0c2a098203bc1cb038a002403b404f839607242d181c50b5207042d583b30012013c03bc3bb0135013e2bc816501de06b411182270b76110c0ed8329009e169409e813b06be00e420b855b0abe1184270807703f2014452b85a6809f09fc09680f1007e0d9c02783770f5109c636c852907d600240e281cb01360b6c138425d82161cdc12e87388ddb1ca439687268beb17d439246d98c2e07240e281cb035a088c10f86d70db21bae0e686808db3164400480970612073406b80390b1a1a141558a668daf073430d46d5827a2b5c09d4591803600842c846178a520f9c1f58009039207140e081cb0446089c10f809b012e0b6c1dd86d504e20d240418047039a2acc30b46d580121b260e683de8c2f073c32e86170c350986392890704c2242a30bc6350cd61a0407880210e4a1856398819f0e4517d639a810b0e95175630a80f10c5d16d630c80210cd9154e2a98675014217fa119c009015e095412085ab0b5e16c42da85b70b6616841198249014e22722a9c0a3014a17c2294c3eb0392072c0158529162a0b6c136454f80ca295a29ec33716a914ae442889105ce221a294c1cb00122c4a292c5a301fa169a28cc633008e172a070c0e117ba10aa28ac2031599144e19b82548a0300240588acf016913fe1a48009160d11ee084800f08f513e600c801d0036197c30b83570239139e004868b018a0f0a26fc6930702192226dc5db04661752269c133026a1e72264c13f06e205d409d44c38e7a1dac0cf874a82070cc412c40ab820628b405542c5810a0b12248ca3b1691123e22081fd09b5122e2c580fd0b0912261178a72890f08ac571834688f708b422bc45701fd116e22d8a28889b08b422644798a521312239c283048111b60a38a2e88c727fc22dc9d314fd111e0a3854e87cb036c36a42638492098a1efc5ad001505ce0b9813a87b3011c09d43d783e204ea1e2c5f700150f0e2fa800a870f079c0e6435d8376296a18acaa717450c3e117845885c3280401b8ab485730b6415c83ab065e0b0a167c4c30d910b2e1c38ad0858b0304058417982f201fa15cc3ab05890ab6105816f04510a5e19e827c8473197c33082490cc508561428240841f051c0a6895683bb194c31783630cad033616780cc8337110c28a415f8552057a0c7c147102105060a3803514e902a60c782e914e200dc0c782e9015208ac0a088f9002e001c5c4418f8dae005c0c7822b175a2f440cd8b6711f9066e0ce8b671805063e36b8017179e23d20bec1e50399052e20c8402828308ac0a580c6815302a453d8140829706740cd84cb0301031e174819d179a13fc0638478828302a406ec037166a0326277850305d22a5a054c0a90456037400b849117ce005c480801701910376054822b01ba) (ReplayFast.packedGroup 6 0x27b4022823b019e2cda191c50b08f90c261e8830885bb0b741918325064e1b42191c2dd0d9e0cb437042dd86460ca419586d283ff0eec16e41ef886610d41f88227074506460f78190822b0a6c1d240b783fe045200ec0b7003a0faa140c2a708820a021a2c441157d072e0e583f085030c8c182834509ea0a02184c1fd085d0b3e22081fd07a21ba45304191838a0ef40c842a3840210aa150c3390295077610a81dd14390a4e198833500e1052e1d4814a84e30eac584423987622c22112c5130a9505be599839102de2eda0fcc001155106c60b586d4817705840eb821a814b06c405280ba82e308140b841ed83c60d720eec23d063609ea0a9c21d044a054a0e4ca7d066e2a2a0e0c03301b60ba459c418f82922b520b2c431074904ae2868566813307b404c411787562b9208ac05b07022f82089c2a906fe057c27b8292821b0dc459d837481e3284c550835a81db0eac16c89e2817307841fe40b3853209da04bc3bb07dd020e2698793026e2312040c1cb018501fe0e583ee80f30f44215406380c6246c09b87a480c704d409987d080ab083c40f404f93e628542a8817f05760edc1fc402b87360e2a012c22d0a422b02008c011002a1bc200fc1c9038a07040e580090692013c150801f06620cfc19e833701660b1c1ed83ed004a01542d585b506a600aa02ac34907b601542a985a1014e16da02ac05500c6006c2d485bd021a16da031c59f0b2e04342c440558032089c2a780810546015408480fd10fa19641e8865080ab14ac4368881111e062c331402b80320d241ed82270b5619fc33a86790aa6006c2c5854f01022c0c32382a306fa14ac0848878804b013c0e0801f067a0d2419b83db07da002419882c7039602cc19f81c9038a0094015826b071d0096012805508c20b3c38740258b56196c2a983e6804316440fc8578803f007c01082a1004a17d403c804f038a07040e580b30a6e098412a819d08c21ce42d4823901420cec2f7402580f2008400f82a1009e07240e281c10396088c113802507da0f2403f83a306f210ec1c88a5700c6014403d813b012e06b405c80f101da028404140f18b7a16942d0844103fa10bc0eb816101d2292a05cc051035a0e1407680b9010718442f5844103fa020a05cc1fb01ca02e424c40978b52199c2f781fd085e02845ef407f8166088c113821f01e2044c0aa807f012e16a433086650c8a0dfc07e888d014202942f7833b0cc5025e0788155012e045408b80fd029a20640c58826822f194c2ea864f06f604f4024865906e210cc20f4115822a201401a814d025615c44ed411581fa105c329837b039e196204bc09711fa243c0ce8878812f025c08589cd0316263a04bc11512bd01e6010801f0542013c0e481c50382072c113821f0b56196c33880ed00f2118401283ed012e19e407881550c8e0dfc4af88fd022b062c49f4079839607042d580ed0ce2071432d8021003e0a8402781c9035a088c113821f00f200941f680970cf203c40aa8647022a042c089837f031d044e113821f01e205541a4858100e20d041ed40f188760e2a04bc3c9035a088c11383a306f210ec1c8867f14ae018c220807b0be204ec1008633010710bc0eb8161149501e60e085730042007c15089f50be9008600f82a1001207240e281c1039606b4113834d07d20084059807902260d4c015808300aa16ac32d866d0612025c05f80cf0906146425980f102c2045a089c07903960704059802107d2007c150804f039207140b2811300ab0154552871a8227089c01081cb038207140e4804f0542007c1f4807902ca02041a681ad044619c433c811500c6044a0b2caa3069a0d2400481ad0446089c10f826b03ba0e2c19c816483bb055420b811501fa194c0b382a904e2045c258853907320d7c211813d03b909c607e86450012175458d813a822b196c33c864702ce057c29f85410926117c08b80f10c6604ec02480390a3219bc0ec832b01a901e61a6801f0542013c0e481c50382072c0d68227043e01e432d867108c200ac1a9867902ce0aa408a84b10a720e5c0af837902aa191a03cc02107d2007c02781c9038a07040e5822700f200ac1358b5504e1122e32786a306fa1a9a0b2c33302c909c61388317071f00245764271869200240b2c2c715d902ce00480af067602ca03cc00901021cd4138870f01ce02ba010c3e9003e0a8402781c9038a07040e5802500421cd4230865b0a5209c452b88ad0e1d0086010858500d5015613881a30e9d008615081c114ae122c0e082a114ae105c0e581c9004200941a6801f009e07140d68223044e0aac02a835300f2196c32380570e121bf40c5870080f3059429480fd0c960c2405f8079090600e4259813b0baa045a02ac417071e015432980fd0cf1105e33880fd0c9d015602a865b0c8e0dfc20b4055801214a407e841706f6196419c83410166154c02a85ec804314942d5401f8542013c0e481c10396006401084f90b5616cc2bc801f0b5e14dc1a985b90abe295c29284c28abf089c10f806d00d605541a0838a8987295c1c784c306fe015c41244f9804213e400c82a1009e00240e081cb003616442c585950a6e0fa41a9859b0abe0ce419d85810716167c057857f14ae0dec05084c301fa22322afc01b0b160d2400482590166165c052805307a2167c1998341058e)) (q (ReplayFast.packedGroup 6 0x62c4b282d905b62564054894880af011c06d8019035219fc10080e907e600dc4eb844f028605140d4857303022f3426289d1020206cc07a8345102a07540ec81d700d218cc28c817280a706a433f82a30ad6126c100889101ca01440a380570c8d013602380e9003200240c981fb016a01bc35b80a711221b9443e81950d26023c321812f00f204c402984d70436199c24a8485009a051c072407990fa04d409786e507e60ecc03c86c503be2b24208408f912207940be821f0442081409d865901fa051c31687f502b2046203cc87d03d210640e688b7044204d4526406f85920d241f982a30aca159c51c854700f2224443e806f032a1014344840b070a22e41dd868f06020f8203cc2c90142029c0ce85b71202024c331818b030e259416c82db01222fbc4a485dd0152286419580d280df0a8c2b5849b0ace12042b6844103f603a4448887d005203940ca803700a2051c02680570ae21914029818709c20b6c09788a3144a048a02bc20502a60732026c1e3012607341028651088a169a023c01907e617fc3088057035217c40fe80790ace120402385a106060292023c0190c22011c2fd8057009a02e42ff83f3035217c40fe80790ada0f442208349012617bc0d780e1033a023c48086e712a6062c0c3810300de1384201814b02b604bc0f48a9e81c306a42f881af0dc6224443e818709c2051409781070bda17ac2f481c702e1023e2ff81a90be20f440ce82e91202023c0c582d900dd02e62ff81a90be20f44004889b17ee25fc1748b0f011d015e00c8009016a02c40df82030785011e30885ff00320d2400482c90586015c02384090c060ad404781a9015f290c101408f8bfe002405a85f107a22624040c959033a22ca02bc6110bfe00641a4800907e610143068057003e080c05a85f103fa0f4403c85650ace1554240808107660edc36f85ee8103080c2f8860d05fa0b241a4806f078e047c2e0808f014a168202bc60d059217fc1a48009078218241da83cb00ae01bc28a80b480df266c4b281a9117206742f84057801202c42d081a90aa622e2024c1cb04ae0202023c00907fe0f0a010c1e90399006600c8047069200840f483310811008600c8a5100320d241ed8273147e102200cc04706920f6c00c86cd08110066527804706920f6c1e4800907e60ffc02481f70442082c03883c3003e015c08c811b00320d341ab8355004201bc15185670ad213c425a80af0c9e1a5435182af169502be05786510c960bfc1538262815f057c346406f8d6e1a9c32c869b0d82016c08940578722064434980e908820a8c2b086850c92016c1c08811104a20d432e861b030e041c0c284d6809b00241e1404980120d241ed8a4f003e069404f804707fe01241e183c907e60804151856b0d0a126c05b80e50c9201440b781568093011c1ff8692808f0d2401cc31b080500a610080e08043122c158838106fe1b0200ec3a90832097c1e081c503de07ac0248175045200a4104814b0662012412f81ef02ea0ea420c83c1038a07ac114802903da081c026801d14ca08240a5802106da0d7c1d9834b072204ec1d18039008e302c16e832f00ae174c2ed85c70bb217942e585dd09b60a9c1828381059d015e075819b0d5a1a64352869f05021b12026c25f03de07ac1d48419078207140248175045200a4104802106a60e441d1401d8752106412f81ef03d60f040e2804902ea08a4010801d00ae00a4104836d06be046c077834b009a04ea02bc25f03de07ac1d48419078207140248175045200a4104836d06be0d5452a813b01de013630f86210c4618743168039050100a620c83a9156500861088205080900760f7804904be07ac1d48419078207140ba8229086e01bc082841904be07bc0f5804906da295400484c904aa00a4026808f004202bc00e805709fe0bea02bc009015e07bc024836d047e106460582610522015c1e2866d014216ba02bc25d0dd9007600480af020a00a41198553003a302c1f3404987520d2c20c837107520f041de8c0b07da097c0f7816904320d340f581c506be0ecc1508ab307d2074c024806d07d602e435286bd0b3a19f432b805701fa0dfc4124049809205ca05cc3f30172156c25a81670b2a155c351416787e602e42ad84b513e20aa40b381c285531784358859b0d5603ac155837283870aa41cc40b9877202e44f885da82d30d3420c8371038a0d7c1d483b303860d2c52380390092012c21c840507d20ff40cd85c70af617640b485e087fb1a9435e859d0cae05a602b816887db0cc419e814a84330864150c32f054108661de834d075210641af83b307e60d2c31086250c56188c31482a906e60ee410c855b096a0e62089c249022503be07480ef0d8d0fae55982038406069a1f4c20515850ef620c825f07520f040e283bd07e10f9e0108260877b0c6c219814a85231d5c3b4872105221c121b9c2fd06e5036606c82df0aa6029c2d543b9864a103a1b9c443064a0dca1d2c17507450e765ef842886e713742aa840e803b154c00e80210e221c6c385871715021c3a0f7c41906e60ea41e0825f038a0c6c0a584070412078c114839d03dd0e5e17689b312ee23ac4eb894a871f1dc409b880e870b062c1dc89f886bb1e643e987b50fa22e943d2422584ce08921adc01710d90ca62328abc864f00d45e5423b88ca) (ReplayFast.packedGroup 6 0x52441f4069866e01c2029c2a500d500863c7819d0f7d006600c8349066a0d040298403040e0082029c349066a0d04204404d826a1e9a024c0490fd5012e295804b12a60ba44ac404b85d60bb44a5404982921fc200cc01906660a5a023c15502ae05b40354039808e00e440c4047828e053449f4039829220d2014c85d033e21a200cc349001200640148039008e1adc02481a90cea067c0d083cd0d66007c02586630322101420186df061a0efc1618887140e05fa025c1a90cea06840cf886d0aee0d2400486890316223c08b88870096100c1868454809721b420583ff0832222c09a8b4f1535012602380190012012a023c0390052011c00c804d035201e4034806f00920f4402983b300fe0ffc1dd86770ce60bf415a831f012e1414169409787e6143c189407f835201e4034804907a201fc0c18053076608041a483f308060f1c33e810303b6026c1d98009022e025a04dc573092e126c2aa856b023e104421685cb06be287c1bc83870cf208841d0409785920c341e8820103520fcc04d85551416025c17282e3114d026e0d4811f0b96024406c852b08b6039204bc3d10402110407483f30aca11fc216809709ba0cb42e580910b5606d4222409786f20cc43388397051e039203fc3d1040201e4034801f069200241f9865b02f61b7c0c883bf098e0ecc201867d058619cc25d810300fe159424b842d06f22bf407282eb072d01fe17e83250aaa141c20782d30a6a1522024c1a900f201a400f8349001219fc0cf81a10092199c36f8191077e100c16181030a550126436801f069200240c1818b111e045c29583f10092040c53e809b03fe100a037c6930052006402681a907a219aa029c01f07dd0136014804700320d2400483f3013e140405a80b1037e080c0d3840503ee0874110804d083204f4040805303221972029c69301d2192431a815d03ae014c57a83450ad606cc24d861b164a0464011858c80a719241bc837d07421a32026c019001202d405881bf040600a403f80808073002400c80290072013402980b5016206fc0d3821d0406088403780818d260f2c347406f86921014173800900fe025c20c82c3130a04f4037890880a70b9c17680090352225c03c8069003e045c1f7404d807200a4023801900a62fdc026407987960f3c33f40698d860f4433d404d8352002444a804d05d6036433f8977079619ec15c807e80a700e401480190692002428080b5016206fc10181a7080a102410e82210206241c02986590796195403f841912f204f409a862e80a724dc0a4814712f60294417403980520064004803900961adc1a48009035219d41e6804d0d66040c00f83f10806025c12b819115bd013644a81a3126d00e602380290032002401c804b816a02c40df82030d1100e635b8201088203a41a483f3035219d41e686b3003e0fbc02685b70186014c025866314d600e2025c01d07660d240048183035e0f1c04e841b0096063426784d902b604f431e816302c2165c01186248097075c344863d07fe04fc025827a80a70ecc1dd83bf01221ad433185dd035e076c268811e809b1adc1e686b300122c3c10084410aee0d24050886f112e013416483bb077e100c331830d056e217c27e8503006e286c25d80f7025101364408009161e225c437857701d21aa400e8307113204d431e852308ee009409f89e108ba096c10a824f13fe224c15382cd08e900a60238019001200a402680b51136014c0538bf712fe01a401b8079010213a4146808f863609f2040c913002e004c4b982150f7d01e6489825b089a005c009897303ba1efa034c01900522382029c0290032238400c80470052013400480b5113619ac33a80d901b620dc02985cb018a19dc081897f05d20c644c4405383ce035c0e6821f040a0564061404d803200a44a0804700120fcc0d4809f0a0202c40df8203034e07dc0474029808e0064004804d005201e4034800906920b0c1f981a900a619fc3398675054615ac24d8081165602bc17482b50cee040c5d98952815f2ecc4ac408187e606a433f82a30aca28e42aa867500a619cc00483490586036c040895910a2275c22789c70153050c052c29f0721020601b83f3056a060433b84cb098e0ffc24684bb0cfa032c19281e1082a2e7c06a4079801201340238019032602d403c819d0102036c414831b053a0d0a040c0190012064c05a8bd680f300241a482c301022f5c43e8079012700dc244402980120d2402682c3008e00641f98029032607ec05a8081045e2f5c02b887d1122023c01b814314da01e600980170f1e28744514057814e1a22014c04d008e00641f980570aea00a202bc0570cd61a4c0c081a90402131c04f8501011e12ec4808baf002e2574209894880af232400980170f3e28744744029808e00641f9805711aa01e40a08147005221a4280865880f30d2420480190012013416188ef11aa0c3402383f310062eb44768693165e00a202bc0371651013602680570cd60d2402b84050592011c00c800907e606a404f8501016206fc0d381f7043a088403c808f8d2619240a48147073901e62058901070a259420c895d027a01be09a863480af0064004805700d302bc05a4057809a011c00c83f3035219fc151856b0936014c02b8b2b1766235202bc04d003206a4023867501b2024c32d80571202)))) (q (q (q (ReplayFast.packedGroup 6 0xc00c8943122a04d45ca8839006e0c3c25f8a11024e26640a1829f00d900f600c88e3007e25d402080030482006401e803712862454045875104d6264c4f580f88083006401f897511c6250c48a827f008a119c25d80411072051c1938283132d0116001803708a1010600c894311c600fc4ba803d006e0d2402180731612262c18784bf031e26645a2829f16f900fe00c88e3007e09fc0018019122a00f401b8009089227a40c1823a807f09ec1988278807b04cc48a403b8006013c293400380fa08b41178095007a00ec0b5812d01661f340228ad5097214cc00180c50275000e03e822b045a08bc04a899d007e01045068393008a000c58e89b307061082062c03b03e2079403e822f045a0254020822b133a00fc50680b30f9a000c0bc815c808300ec059813e807f00ec01e80b3167500ee03e8095045a08bc05987cd007e00ec08c807d012a08b4117803d00060ddc4d88041059609e201dc003007500fe001803d01662c5c13c403d80fa0254116822f01661f34115899d008a000c32680c50a7600f4318803f0b0e04dc5808375136100f603e822b045a08bc04a899d0006031429d804501662cf42c3800300fa08b41178095016601143e6864d007a17240f880d6818b01f4115822d045e02544ce80c51362000c0678375141a07cc022864d01661f3406b81730b0e00f42e440cf80fa0254116822f01661f3448c8133012a01f4117822d0006011432680b30f9a18c41d28175163a05e42c3803d07ae1722062c07d012a08b411780b30f9a01141af8919027204fc31840b3800609ec03e822b045a08bc04a899d06622b9a04ec73b0ec2042c395409580060a5413c407d862e01f203ac29b04e90106001804100ea0d8c1b3869c80eb000c35083650d7d011602280748083000c320816d0c7500ee01d85930afa01042c1405586f2015203ac07506f208ac0358075000608ac1168b1f0292251203ac045045608bc03a89ab062e08ac022822d00ea268c0018095016620fa04ac04500ea08ac069407d800609ea03ac00304562d9c1168b1d1076051c4a24045808a000c122841305b608bc116807505ae26d203ac2d7045e08b44d8897701862462022c04517ed0176107884e808b0cbc0228251000609da022c0030481001618b827c8007000c18b8074800708ac001822f00ba14f411682591339000e29e805d04b2000c1418285010e0612001c283050a08bc11689b10f9a04dc03a822d045e0a0c4d8827f000a12dc298836b000626d4206831b13710016117822d02cd000e142822d045e1f3416d897704fe102c4758005045e08b40018ba3062a12fc25e818308d227cc1e38045074e033c4db809d158a2f4a03ac27d00bb14f4117822d04e60a5404a80d111d602541428413052a08b402e89f101ae079c031863680bb0a54117822d053a14f4139809501a2211420989b1050a0cfc14d828d04fe03144dc805d058a01d445382db01b610740b789b480eb08bc11689b313622adc4d7839f030a0e540728bd280bb08bc11688450f9a1d5403e805d00ea15f2068c2d702ed0316139833d067e058c04a829d052a08bc11680c504722112062c3f3012a0a1419f833d052a09cc29e80d1018a170c2ef80db01be04aa062c22f045a0314302860106420c4c288850d05de0bfc17e85f9047a17f2062c0db01be031409586ae81a305f40688601018a1aba068c17d07920064117822d07960f440688239141e229c06d81710c150176116822f0f9a1d5403e805d00ea03142cc40d180320fcc117822d01da0b6c3e680d102f605a20bec3c90032177c0be83d10b9a2954556412b845e08b4179812b0855025619f833d05360a54139853d045608b44d1822b045a08bc4ce8087146a269c04a8b0f084e26a204ac22b045a08bc4ce808705821aec35c8613012a179c06288e4812b08bc1168095012219a42df81b501460c0c222832305e10616116800b00c604fc2b7405d800a000c03a805d065211aa0bec5df0bce0f2c2f1417b845608bc06d86050c0217f417e831305a214242884177810e0b020b8caad0be505be206860e82db0d8431f405582920152026c04d0fae04cc492404d826e01320b4cbd30015059e5d188ea82c7184c2f380c50d75035613280d48157068c055416180322a6201dc161007600f431d41618bae00fc2e2415f85060cbc13a825108e50576341858f007a17420adcb49147a00920acc3af161105561338a64829708bc5154121945e13cc090849e812f0c44593851d09fa109425d8097072104561998114828b00d401b87f6822305244ea818e817b06e405e40bf8616151c24083e3022202fa0a0c4eb09fa2dd451e8b18827b03dc4fb4131853e039c03840ab81b6051c055411f80661dca08dc10b08d904660fa80d6822f2fd43dc411385ce2e22070c0191489030e0c580e08047071c01180c2820f0a1c58e4101806a051c22b40fd853a2b9a07dc03700621e62077c285163903ae00780130de5039606d860681c304d40fc80fa81b30c345a240d582ee0d62035c0d300d6206a069c147029a251a065c01914a900a60658028817706cc05d40c7845a031a065c09f17e102e61168ad8815f08040724011802e004204dc47708ba2a2204bc14313cd01fe09c854280f304c4270406f871e04cc09a877c8033006419b808e80d7) (ReplayFast.packedGroup 6 0x1174062812881ff01b426540a181420142076c087001503a609a803881cf04d4072caab00a1038e22e805081bf28545478ae881af042c00440d3829202ea001c003024103460018ad2819f000c08d40c5800604f205fc0030201026e001809a800b001452f40bd80060d4205dc00313bd02de0018afa816b000c17040b380062a0a058c003172902be00189ee815b000c5dd40a980062d7a053c00314350296002838c8147000c59640a180062c3204ac00306d102460018a868117000c22840818006114a03ec00309e501ee00189dc80f3000c1a340718006148a036c00308b1001e001800680d3000c5024067800629ca032cb6b13a6284202ec00313f5016e12d849080af0b9c0ad405597422bca029c005141d01460018476809728f456040498006129a023c005069501060018a6e807f000c575403d800627d201cc00313b100a6002849c8017001400540238006149a00fc14d00062bba00dc3b105160b5414b8ab0803304cc00984468013000c51740058052006c21d800500360d241ed833b0032074434980230c9200141a4801b07b600a401e8038800b006c1e4802906f200e4028801903a200240028213042e007c347803f06720cec34983c30046192421781510ace15ac24d80af013e069426a81bf0c3602fc1ef401f803600640e883d3003e1a4a01fc01b00520d241ee843b07a9001600c81d100360014349843b0051001600d83c900520de401c8051000a00640e883490012109422080230c92054400f868f07aa0cec1e180e9040210bc2b3856b0ac2151c24d80af013e06940d681bf0376135c1ef865d03122c8a00fc029007200640e880230c92054400d83c906f20144004801f034a027c07383c304022f82011c425005202a401c401b805200e400d8341014a006c01c80670b0a006e014801903a2006c34980230712073a011c029004600e200dc0290072006c011c29f00e1006e004801903a20f0c01c8051004600fc33581a9013e02bc24c84810936080422080e90052082c280814f034e06f40568223003e06ec30d83df0d1e197418580bd017606dc00d86350b9e0f642c6403f80320744014803907a21a24034803d80a601945aa40238006002400c81d107860804014837900720144002842f0ad6126c05780e3013e06a433580a1033a015c2d68901006e01a40298143004629b430d80f301ea0c52014c047007e00f400c81d10a7a1a2401c800506920024020866b00921a4c1e8804b066a039c163868b005222ec18888b28097000c00c81d10a7a1a2401f80410cd600e402380490d260f44342803d000a002405a83c3005202dc260404980320d0421f821100e1011e01f853d00720d2402083db068210f40238070808300e402080e703520d241a0820d07aa007c0d24041808201c201ec01903a2001401e819d0cd600e401f827d066a0a4c020c20b008d00fe14e8038807b027c00c81d10a7a1a2401c8bad06920a7413e8317066a0ccc149804b14ba011a01cc039066e00e414d8157052a00fc19f805b008200640e880550c9201240a6814700790156004805507bd016e02080390012016c19b803880b70cfc05840558d12028c1e14041808200e414d81568083010401c8055003207443248147029a0a6c4694055808200e400c81d10ff219240a4829b1001010601c801903a20cdc198833f007e1a2434584e70b9e0a6c0ab864900820ad404886868083015402e403f86920024588403980320744342827d007e1924197868904b20c340028009062e0ccc19a86930722137c1e1805b109200e4427809f05ce02da01fc27d06660cbc00c81d10d12002413e8335078603a40a981b10c6a055c1bc800506921a4c01f8441040219ac1ed80b5014e0f44184889110fa15b4097819500f100fe0ab815314ae0ab41c5403d8032258c469894f12ae070444640399092213c3f88b2f1049001601e8005028600fc01c804106660e42020c331007900fe01e800502860a4a002c03d065e00f4198801903a20104349803d007e040c13c8685000a0c5c036826d06a61a341c5837b12e2237c4c3890f002e052a036c285050604fc31a8045152a2432022c13502661eea002c01903a21a14344803d020600141a480090d02092446c89e7097e285c022824305861a1c4b58977046a052a022c2c916420c5c4bb4041866600f201fc03d066600640e88689007a0d241ea808111c2279c25c84bf13a21394198894112261a2413c82590d0a09fc4bf824901fe2b843408237021226444b9874f047a2ada01ec01903a21a2c00c81d1000a011401f827b04fe09f4344803d02860cf434983f50d220dbc31a804111b622f415a8133026a146c3cb88dd0512235a020c003098100f601f827d000a00640e88649007a0c4449c8149028e261c14f8830807b00640e88649008a1a2401f803d0082236c46582e9028e052442f87fb0262237a01ecbad16d200f2022c01903a201140208bad16ce00f2022c00304fa0b7c4f24041807e001400c81d111b225dc188868a807f0d2400486cb058d00f601c81570c91001600c8915000a004c00b87c1168225d2002c019007a1f04002899715ae0cc45a14005803200fc4c580030032245409a8943000a2e5441c4005853a001201fc0030032245409a803d0f82238c01b8943172a022c41c875100f6)) (q (ReplayFast.packedGroup 6 0x14c030879700821e0a01fc03f01ea0122030c031020100ae159801b0055012e09b80e48057012c015806100e501de0378ada80e7006402980b70fd101860158bb3033a2fd400c80e100a621f2025c019009600045dc80271015012e00c8037061e12fc4e78a2710162d9c408402b8032012c484802b027a24141428ae704f60a34029830d161621ba015c0191212012c00887a3005624140058413121a04dc030818f0276243a030c4bb02822e3a025c01100322eb44834043801a019a00ec01500cd0046008801912122d0409e890480230064484801d0022006440387a3120a010c070891280870b9c021890d050615742394043826e038a015cb990226244c014802b1221007600880191212201c3d1814717322b8c28184bf15ee2434070891305ce066429682c9003a2442008c043002200640258b671216201c3d1890f120a01840068725169a29a4486827f00cb04dc04a4061817e02c403b81370e4a2d34486404b8032241a021c019090e1e8a015c01517320332008c0190022241c0e489048023006448480370032241c06580670022005412b8bbf0f55006600c801b853a023a00cc1610032006c0158b410096005c41e8a630085012e07080a9016a032c4e4404380a6227a015c01b00322d040158b9704d225b2015c01b0056005c00580871736038441880ad1311006e00d8021806e031200dc019005600845bb802b0042006400d80dd002e003c3a28b7f01c20a7c4b980b312e1008600c801b01fa014c09e8892803700640ee80190056006c06e802101ba005c06480e108ba11c401b884301b6051c0308327051a2b5c4d64021802e0ba4055882c8037006c00b8020804f051c05d402180a6224a00dc0a702260384029889a8033024c00d80190826038411c87dd0f6e04343eb40198036024c00c802b006e009c2098053027e008405280c5008a1ee403287bc8043008412382b305f606a408982e7099a2804022878703461b72013c02b0126006c070841300a6009c010c7bf0fca008428f4027822613340538a0101d609ac0a1401b812600ac009802f0086009c00d802f0026104c03684a1097e03e45d789be804f00ac0498043005e004c070801b082604cc017801300da022c25084bf08ce009c03f80b5175e271200dc01b166a13ba021c093003200ac0218013005e0c3c25f8133031e128407c8b350226104c029804b018e2ebc45a404b932202944c74043802600bc59a811301c2004c0178b350a060c3c25f84a10826014c02580c7175e22da013c53b156e09ac005827f008601cc01340a5853e0592049c0190126035c05287b30f8a0c741348b4501121f244eb8788814b024c06b802b006e005c05287b7015202d43ed80290fb9035e049802b027a1ecc0298789016f06741748b630301029618e83b115fe04bc13e40938056004c0178a9080ff261403f874880370c741d88aff003606aa025c413132a01fc3a78ab700a60b2458c889a803300dc0498019009603143ba404b806e004c0368013094203e44198119015200a442a4019812600dc5e2804b01ae051c05b80a502162b8425484ab097627cc0a38037017e03dc11c8018814b03cc1d680a481af00dc05b87b30f8a2fd418e87cb1766021c51a819d05ea1e22025c093006e2f1401580d7028e049c08b8ae1095612bc4f9804b01c204aa07bc12301ee05fa095c7bf019627e43f34117818a1ee206bc037028e02dc06b87c6816f051c0098133016e12fc09140a5814a1f52079c1170fc1029618e8a368097140c277804b0331024e5e280f3029a038404987750f02067c540851f0efe02943be4093978a03cc0a680e10026024c11c812a8127004c049414d8eee20b400980b50152210c014884081e700dc01580f3029a049c070814708f605440a7853b00362ada0a8c7dd17ea1eda0a6c0f301c2051c01b802b08f6049c0a6814f8de62fd437c414d8a7609ac141814317ea052c3f241438f7e0b9c24840f3978a049c3d98bf501c21f2a052c2830149006e141831d003500e60798038825f09fc146844b057e13a2056c2ed015904b642680f90ef504ae41880b510a1046641980b510ad00ae5dc802a81d303cc071402b825a003c0098017000200ac0a1814d02321d4c20980ef0eb203a43ad4119808e0ea409580fd00a60462095caf9025e25ac4d2812b174a041c4d0414d8f86032c209835c828704b400b8143168220ec029889d14c625aa0a5c13501c5050e096800f0026005c3bc87c30dea050c06787ce8287032c29d828306b904f602c800a82770c6c5a2410d833e147a052c39b021a029209cc149001104c609a849f00f904be4b589d700a62272096c03700cd04ae0058af900b2268a093c013026602c200cc9830f6e0064418412180ba1f6a08cc99f12d62694501889c805700ac02fc03701a500ae02f816100562d9c5d6884f01c2271c5fa8986805726cc08c8845168a0a7c06589b5008e10044bb802b174a26c208cc0e1136e2fd44bb405f823204845b38bad02c2213c085814700322b843ec84ad094a12a423789fd09760c9c4e1828715ae104c14689ab00be2de456e40ad834602b2090c11902c2002c5fe89b512ee280c5e9411b8216034208cc11902c226ba071c0e313fd04665b381611381040e03684be807b068401e41018026019a062c05100ce) (ReplayFast.packedGroup 6 0xdc46b401980c202943d9810701a625c200ac0031209001e003850316420c441648072801f00ac15e400d80b22192001c01101da104c001802500320034033800f05b62874029802900c21f7a007c015001a0094001801900160214031800f00da019402480c5004d005600680250006019c00c801505b62874029801b0053046c02787d080371d9c3ef80310071005600a805300a201e425784cd0112023c024811b16d6006c05080ef0f15006e01c876c802b01b4067807080070094006800300a213340148983001606040ce88b08007003400c80250006005416d8a1d0036016c0298061015e1e0a014c04901cd006e07d80e6802b0144266814b002a006c029805b00c2003c3c689f90f0d006e0a5805300b601a200ac0770052003e0058285011a2f02001c055002a017c098800f0006006c077876480ab04d402884a30a8601d41378a64809b00d402a4025809a09ac5328af9004a0034031c05108ba022c3dd805d0fc501360128019001a018c3b1807d13fa0132031c07d13fa018c02d8053003a1c52038c01d0e0d009600c800d004a09ac55b805315f22994164802900e2018409087b680e3016c0308a0b0f220c443c140698fda030c3f9402980c20d72012c091026a014403884a313c2150c03a8a650052096c0348b75004a014c38d407580ea016c029871101861c62026c54316820132048c13500a2128c22e854317461c7a031cb4100c5019e4df80671309023e4c689f9139502264dd87590092024203bc84b018620ba03ac75d01861d1a034c74700d21d7a032c09b108d018e03185430eb1006600681c91682004c00c8267151a0b2414a825305be2d24026806480db026c429406780920312032c07d01c627f40964019803201945b980d10ef9019607180cf0151006603e89fd026a052c2a1801880bf052c098800f0e0501560048066809f016c3c54027930a016c44c400d803e00342098013013a2494029891b10ee015406c8b2e801b009c029805f001a2464014804f1255003600f805306be003404e806d00aa0a7c058400d803e014c532825b05b628740148ab7001a01545a2830d09c6216c43f809710f900363d2800d0e51017e013805f00c901b6020887280cb007c494892d014603bc58e87a704fe023a02fc027003e014c02f806500aa03bc58e827f014221ec047878480cb014c4398041120d017e49180a110fd013e532825b10ea02b44844027803e004e14c822516822b2c19d8bc68007004c03640018002000a00fc01f100e0144266801f004e2034402800514022052013c01f004e20244028807179e014c3f44027803e2014008801f100a009c405804f0052205440382e700ca067c27d80770ee1013e00f8813102e201c00f80231706013a013c01f100a2d9c408807b0976273c3fb401f8136009c47a8b67003e23f2013c02700ea017c04d813d11e5017e013805f00eb026c47b405f8136017c57887a080bf015403c8051142e117403a805e804f001401a802711e2240402884cd158a21b4044800a8163045413e40ad85da11e4562409794460b9c146809680eb0a0c12282c900e902ae17b854a80eb0aec18680748027004c00786f6815304cc3ef40a581ce25ba051c0551231022e018808a80bf017c47d408387ea037a02ac00b010e002c02a8083122e016449340838016020c02c8909173a2ec447b408380aa002c0428871120a2ec4479400d8062017c006810280cb0b9c14180a280bf00c45cf404b8062012a021c0310085015602f8055010601942ac82db14ca09c41428ab704b623dc3d087230062003422682e700522402032c055014a020c47c805511f60b6c1228a1d04fe01943d040a585061562041c14900aa0b6c1228283143a014405d845d006e020c092405580aa017e47e80ab121d015602f88ff01520154481823901c223dc02b890080ab008c2a88a15081a0fdc2138053120221b40ac88f7163228f402a405f814a017a055c04100a621e2054c41311f502965d881490176002c01b8b8c814711cc122825b05921534126409d920e02740058b8f014301e450b82e914b229e204ec0ed1211026e03d84bb1451017e02f88bc8127235c02c88da811704cc094403f807e022a047c1370145022e07f8a0081030d6c441403f833e00fa024c001009101fe01a809a80e72ba4040406d8e5600343d3405b85d2016c02a40498216000a01cc00f0911006e000801a80570b9c17488a2803700e409c4009828e002200ccb7301a21bba004c0e900110056084809c8023058400d8011003200544068bf501c224aa008c019002a004446140198056006400a800b00822192015c02b00920c7414e827c8093006400a88da8057058400c80150ffe005400c802b11b600d40248017008e01b41d684ad032e23ba024cb4111cd00ae00c801502c21ffc093879a803b0424007800300cd005600a802b003a2ee4460813d117e0a14573827b051a014c1868b0b10b5007600a8b41003600ac00e80170ffa014c430804905d22d9454280e111d101265dc88e4803b00ac050813d0ff9005600a804900561e4c00e88bf00e6002c2098b8d01060674088813b118d01ce01580491179007601580490f2600c400e4015802a012401587f7117a104c029808310b606742314015809200ac45f8793028a005424440498056))) (q (q (ReplayFast.packedGroup 4 0xe9c041401f8e6a151449d401d9272016449a401b800224da00bc07f002b0054014881a802b005c40e801d103e006c415805b0fd6008c50a80790ff22c841648c01143a1dcc00a80b9004a026200dc0291036038400d80171039006e123802a802f072400b87eb00360a5417c401b83922084414801b004e15640aa86ff003e043c0288b4109461dcc141852f1045005e04f801d103e2064410802d105206a400d82eb0342009c2ac815504fe1bfc00f811d021e1b6c5a0815f16ce01bc00b402d81562d043b980430dfd006e1e4802b10520ecc5b388250036208411286ff005e096c01680bc805f01f428b847310460e541a7802d821e007a00dcb6704ca11cc00d402b9052207400e8057103d00a600e813d103d009e02987f3104e0104000401d803a007a012c0c10dfd007602383ab10320174413401b81e203541d0822707dd00664a680af119d005e4128823012a208200ac0150ff200b43ca4015805e047a000cb15002a04f400080ed12ed000600a809d0002014400b8231014e024c0054001802a0274000801b1785000600a809d004a00740288079002e2f0c0538001020a1c742b1825b062e0062012c015013a014400b8061014e1e5a00dc035006e1fea00cc4ed04960a3413e4015802a007c001804d1059005600a80030032) (ReplayFast.packedGroup 3 0x3e000800f126e001c1598001003a0d3403e89fd08262d045b3893d008a24fc04a8a9d003d003e000800705660074006c05b0005001e043800f000e003401088d0801f23dc006c007001301040014007800224e2001c0850005001614a848e8007000c4368003000a104c44580af174d000e0018005800e00144304007801a0016002800700b22c545e94007800a22745d6889311060044452887100ba2284076889f0fde00cc01f88a3074e00240034005800a014404080a6800b003c5cd800f175201442668a01178a21d4002887c801f016444988830022229403d807900460c445188a170076003c1fd83f91142)) (q (ReplayFast.packedGroup 2 0x2d044ae804b0f610016002800d801e002400688f508260062007c009001a001c02c89448003000401e8002801b001c050800280130024000c001001e003449d400f8006001c00781c900b6006a007c0070566000400e400d800e01640078905000e0034000893708262d045b3893d0f5a24fc09b8013002d) (ReplayFast.packedGroup 1 0x2c0028009000e0164466800d000225240018b6701c22eb40e8801500d6055c5fc83e4800b000400480050826)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15908 : (runProg 6 (evenMask 217) (s15908,get4 s15908 0) p15908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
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
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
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
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h50 h51 h53 h57 h66 h67 h69 h74 h77 h82 h83 h85 h89 h101 h111 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s15908 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7078 u77 77),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u32 Z1582 32),Z3143,Z4231⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z7321 u83 83) u89 89),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1950,Z3434,(R Z4514 u29 29)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7499 u82 82) u83 83),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u48 Z2248 48),Z3704,(R Z6737 u89 89)⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R Z7704 u89 89),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,Z2807,Z3986,Z6899⟩⟩,⟨⟨⟨Z161,(R Z7101 u83 83),Z161,Z161⟩,(R u96 Z1645 96),(R (R Z3208 u110 110) u128 128),Z4282⟩,⟨⟨Z518,Z7359,Z518,Z518⟩,(R u111 Z2020 111),Z3495,Z4615⟩,⟨⟨(R u21 Z1045 21),(R Z7537 u82 82),(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R u48 Z2352 48),Z3765,(R Z6787 u77 77)⟩,⟨⟨Z1376,Z7736,Z1376,Z1376⟩,(R (R Z2890 u104 104) u128 128),Z4054,(R (R Z6946 u82 82) u83 83)⟩⟩,⟨⟨⟨Z267,Z7134,Z267,Z267⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u48 (R u32 Z3274 32) 48),Z4363⟩,⟨⟨(R u74 Z593 74),(R (R Z7402 u77 77) u82 82),(R u74 Z593 74),(R u74 Z593 74)⟩,(R Z2131 u97 97),Z3525,Z4718⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R Z7586 u83 83) u89 89),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R u112 (R u111 Z2437 111) 112),Z3832,(R Z6815 u83 83)⟩,⟨⟨(R u96 Z1446 96),Z7819,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z2993 u114 114),Z4122,(R Z6991 u89 89)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R Z7297 u77 77),(R Z326 u3 3),(R Z326 u3 3)⟩,Z1828,Z3335,Z4438⟩,⟨⟨(R Z747 u47 47),(R (R Z7442 u77 77) u89 89),(R Z747 u47 47),(R Z747 u47 47)⟩,Z2193,Z3620,Z5800⟩,⟨⟨(R u32 Z1212 32),(R Z7628 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2748,Z3880,Z6863⟩,⟨(R u32 Z1535 32),Z3075,Z4174,Z7025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7085 u82 82),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1602 96),(R Z3157 u117 117),Z4242⟩,⟨⟨(R u65 Z447 65),(R Z7326 u83 83),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1969,Z3445,(R Z4530 u29 29)⟩,⟨⟨Z992,(R (R Z7515 u82 82) u89 89),Z992,Z992⟩,(R u48 Z2260 48),Z3710,Z6745⟩,⟨⟨Z1314,(R Z7716 u89 89),Z1314,Z1314⟩,Z2833,Z3998,Z6922⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z7105 u83 83),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3233,Z4298⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z7365,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u48 Z2038 48),Z3501,Z4650⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R Z7549 u82 82),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53)⟩,(R u48 Z2362 48),Z3773,(R Z6797 u82 82)⟩,⟨⟨(R (R Z1410 u83 83) u89 89),Z7740,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u113 Z2924 113),Z4070,(R Z6954 u82 82)⟩⟩,⟨⟨⟨Z289,Z7141,Z289,Z289⟩,Z1770,Z3317,(R Z4378 u29 29)⟩,⟨⟨(R (R Z641 u9 9) u29 29),(R (R Z7409 u77 77) u82 82),(R (R Z641 u9 9) u29 29),(R (R Z641 u9 9) u29 29)⟩,Z2136,Z3559,Z4924⟩,⟨⟨(R u21 Z1161 21),(R Z7595 u83 83),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u113 Z2519 113),Z3861,(R Z6832 u89 89)⟩,⟨⟨(R u96 Z1457 96),Z7830,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2999,Z4135,Z6997⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z7305 u77 77),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1854,Z3378,Z4467⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7451 u77 77),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2204,Z3644,Z6561⟩,⟨⟨(R u32 Z1221 32),(R Z7632 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R (R Z2757 u50 50) u53 53),Z3884,Z6870⟩,⟨(R u96 Z1549 96),Z3087,Z4190,(R Z7054 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7091 u82 82),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1607 96),Z3180,Z4250⟩,⟨⟨(R u74 Z498 74),(R Z7330 u83 83),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1996,Z3454,(R Z4546 u29 29)⟩,⟨⟨Z1008,(R (R Z7519 u82 82) u89 89),Z1008,Z1008⟩,Z2314,Z3737,(R Z6768 u89 89)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z7721 u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R (R Z2839 u115 115) u117 117),Z4010,Z6931⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z7121 u89 89),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,Z1712,Z3248,Z4315⟩,⟨⟨(R Z560 u67 67),Z7377,(R Z560 u67 67),(R Z560 u67 67)⟩,(R u48 Z2050 48),Z3510,Z4678⟩,⟨⟨(R u21 Z1100 21),(R Z7562 u82 82),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u112 (R u111 Z2429 111) 112),Z3810,(R Z6804 u82 82)⟩,⟨⟨(R u32 Z1419 32),Z7777,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2936 113),Z4086,(R Z6969 u83 83)⟩⟩,⟨⟨⟨Z300,Z7156,Z300,Z300⟩,Z1796,Z3321,Z4398⟩,⟨⟨Z680,(R (R Z7416 u77 77) u83 83),Z680,Z680⟩,(R Z2158 u10 10),Z3566,Z5163⟩,⟨⟨Z1194,(R Z7602 u83 83),Z1194,Z1194⟩,(R (R Z2652 u50 50) u51 51),Z3870,(R Z6838 u89 89)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z3018,(R Z4147 u29 29),Z7004⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7310 u82 82),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R (R Z1870 u104 104) u108 108),Z3390,Z4482⟩,⟨⟨Z894,(R (R (R Z7490 u82 82) u83 83) u89 89),Z894,Z894⟩,(R Z2211 u47 47),Z3654,(R Z6717 u82 82)⟩,⟨⟨(R u96 Z1238 96),(R Z7693 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R Z2781 u114 114) u117 117),Z3919,(R Z6887 u82 82)⟩,⟨(R u96 Z1559 96),(R (R Z3103 u108 108) u128 128),Z4206,Z7064⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7096 u83 83) u89 89),Z141,Z141⟩,(R u32 Z1639 32),Z3189,Z4266⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z7348 u89 89),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,(R u101 Z2016 101),Z3463,Z4582⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z7532 u82 82),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,(R u111 Z2333 111),Z3759,Z6776⟩,⟨⟨Z1371,(R Z7729 u89 89),Z1371,Z1371⟩,Z2866,Z4031,(R Z6937 u77 77)⟩⟩,⟨⟨⟨Z247,(R Z7127 u89 89),Z247,Z247⟩,(R Z1736 u50 50),(R u111 Z3253 111),Z4330⟩,⟨⟨(R Z586 u10 10),Z7395,(R Z586 u10 10),(R Z586 u10 10)⟩,(R (R Z2107 u9 9) u57 57),Z3519,Z4691⟩,⟨⟨Z1114,(R (R Z7581 u83 83) u89 89),Z1114,Z1114⟩,(R u112 (R u111 Z2433 111) 112),Z3828,(R Z6809 u83 83)⟩,⟨⟨(R u32 Z1432 32),Z7781,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R (R Z2971 u50 50) u57 57),Z4106,(R Z6986 u89 89)⟩⟩,⟨⟨⟨Z315,Z7167,Z315,Z315⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3326,Z4418⟩,⟨⟨Z724,(R (R Z7435 u77 77) u89 89),Z724,Z724⟩,(R u74 Z2172 74),Z3615,Z5241⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z7616 u83 83),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R (R Z2675 u114 114) u115 115),Z3876,Z6851⟩,⟨(R u32 Z1531 32),(R Z3049 u115 115),Z4158,Z7018⟩⟩,⟨⟨⟨Z379,(R Z7316 u82 82),Z379,Z379⟩,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z3424,Z4498⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z7495 u82 82) u83 83),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2235,Z3697,Z6729⟩,⟨⟨(R u96 Z1247 96),(R Z7700 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2787,Z3974,Z6892⟩,⟨(R u32 Z1577 32),(R (R (R Z3130 u29 29) u53 53) u57 57),Z4215,(R (R Z7069 u77 77) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7080 u77 77),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u96 Z1599 96),(R Z3152 u117 117),Z4234⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z7322 u83 83),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u101 Z1956 101),Z3436,(R Z4519 u29 29)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7500 u82 82) u83 83),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u48 Z2249 48),Z3706,Z6741⟩,⟨⟨Z1307,(R Z7712 u89 89),Z1307,Z1307⟩,(R (R Z2810 u51 51) u53 53),Z3991,(R Z6917 u77 77)⟩⟩,⟨⟨⟨Z184,(R Z7102 u83 83),Z184,Z184⟩,(R u96 Z1648 96),(R (R Z3210 u110 110) u128 128),Z4286⟩,⟨⟨Z519,Z7360,Z519,Z519⟩,(R u111 Z2021 111),Z3496,Z4634⟩,⟨⟨(R (R u21 (R Z1063 u17 17) 21) u29 29),(R Z7538 u82 82),(R (R u21 (R Z1063 u17 17) 21) u29 29),(R (R u21 (R Z1063 u17 17) 21) u29 29)⟩,(R u48 Z2359 48),Z3767,(R (R Z6793 u82 82) u83 83)⟩,⟨⟨Z1380,Z7737,Z1380,Z1380⟩,(R (R Z2891 u104 104) u128 128),Z4058,(R (R Z6948 u82 82) u89 89)⟩⟩,⟨⟨⟨Z270,Z7135,Z270,Z270⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u48 (R u32 Z3280 32) 48),Z4366⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z7404 u77 77) u82 82),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R Z2133 u97 97),Z3553,Z4726⟩,⟨⟨Z1148,(R (R Z7587 u83 83) u89 89),Z1148,Z1148⟩,(R u111 Z2453 111),Z3842,(R Z6816 u83 83)⟩,⟨⟨(R u96 Z1450 96),Z7823,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R Z2994 u114 114),Z4123,Z6992⟩⟩,⟨⟨⟨Z334,(R Z7298 u77 77),Z334,Z334⟩,Z1843,Z3339,Z4446⟩,⟨⟨(R Z748 u47 47),(R (R Z7443 u77 77) u89 89),(R Z748 u47 47),(R Z748 u47 47)⟩,Z2197,Z3632,Z6285⟩,⟨⟨(R u32 Z1215 32),(R Z7629 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2749,Z3881,Z6864⟩,⟨(R u96 Z1546 96),Z3077,Z4179,Z7028⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R Z7086 u82 82),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R u96 Z1603 96),Z3158,Z4243⟩,⟨⟨(R u74 Z489 74),(R Z7327 u83 83),(R u74 Z489 74),(R u74 Z489 74)⟩,(R (R Z1976 u104 104) u110 110),Z3446,(R Z4534 u29 29)⟩,⟨⟨Z993,(R (R Z7516 u82 82) u89 89),Z993,Z993⟩,(R u48 Z2261 48),Z3716,(R Z6764 u77 77)⟩,⟨⟨Z1316,(R Z7717 u89 89),Z1316,Z1316⟩,(R (R Z2834 u115 115) u117 117),Z4002,Z6927⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7106 u83 83),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u49 (R u1 Z1669 1) 49),(R Z3234 u47 47),Z4306⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z7367,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u48 Z2039 48),Z3503,Z4658⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),(R Z7550 u82 82),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53)⟩,(R u48 Z2363 48),Z3774,(R Z6799 u82 82)⟩,⟨⟨(R (R Z1412 u83 83) u89 89),Z7750,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u113 Z2927 113),Z4074,(R Z6956 u82 82)⟩⟩,⟨⟨⟨Z293,Z7142,Z293,Z293⟩,(R (R Z1788 u3 3) u51 51),Z3318,Z4382⟩,⟨⟨(R (R Z643 u9 9) u29 29),(R (R (R Z7412 u77 77) u83 83) u89 89),(R (R Z643 u9 9) u29 29),(R (R Z643 u9 9) u29 29)⟩,Z2138,Z3560,Z4979⟩,⟨⟨(R u21 Z1163 21),(R Z7598 u83 83),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),Z3866,(R Z6833 u89 89)⟩,⟨⟨(R u96 Z1458 96),Z7834,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z3005,Z4142,Z6999⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7306 u77 77),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1860,Z3382,(R Z4470 u29 29)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7454 u77 77),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2205,Z3645,Z6597⟩,⟨⟨(R u96 Z1229 96),(R Z7688 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R Z2759 u50 50) u53 53),Z3885,Z6872⟩,⟨(R u96 Z1556 96),Z3093,Z4194,(R Z7055 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7092 u82 82),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1629 32),Z3181,Z4251⟩,⟨⟨(R u74 Z501 74),(R Z7343 u89 89),(R u74 Z501 74),(R u74 Z501 74)⟩,(R Z2002 u47 47),Z3456,(R Z4550 u29 29)⟩,⟨⟨Z1011,(R (R Z7520 u82 82) u89 89),Z1011,Z1011⟩,(R (R Z2316 u37 37) u47 47),Z3741,Z6773⟩,⟨⟨Z1360,(R Z7722 u89 89),Z1360,Z1360⟩,Z2840,Z4015,(R (R Z6932 u77 77) u82 82)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z7122 u89 89),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1723,(R u111 Z3249 111),Z4322⟩,⟨⟨(R Z562 u67 67),Z7381,(R Z562 u67 67),(R Z562 u67 67)⟩,Z2083,Z3512,Z4682⟩,⟨⟨(R u21 Z1101 21),(R Z7563 u82 82),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u112 (R u111 Z2430 111) 112),Z3820,(R Z6805 u82 82)⟩,⟨⟨(R u32 Z1424 32),Z7778,(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2946,Z4090,(R Z6982 u89 89)⟩⟩,⟨⟨⟨Z308,Z7158,Z308,Z308⟩,(R (R Z1812 u97 97) u115 115),Z3323,Z4406⟩,⟨⟨(R Z694 u10 10),(R (R Z7419 u77 77) u83 83),(R Z694 u10 10),(R Z694 u10 10)⟩,(R Z2159 u10 10),Z3569,Z5176⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7603 u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2671,Z3872,Z6839⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z3032,Z4150,Z7006⟩⟩,⟨⟨⟨Z353,(R Z7311 u82 82),Z353,Z353⟩,(R u101 Z1899 101),Z3394,Z4486⟩,⟨⟨Z895,(R (R Z7491 u82 82) u83 83),Z895,Z895⟩,(R Z2215 u47 47),Z3656,(R Z6720 u89 89)⟩,⟨⟨(R u96 Z1241 96),(R Z7695 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R (R Z2782 u114 114) u117 117),Z3927,(R Z6888 u83 83)⟩,⟨(R u96 Z1560 96),Z3105,Z4207,Z7065⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z7097 u83 83),Z158,Z158⟩,(R u32 Z1642 32),Z3191,(R Z4270 u29 29)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z7351 u89 89),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,(R u111 (R u101 Z2017 101) 111),Z3465,Z4586⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z7534 u82 82),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,(R u111 (R u101 Z2335 101) 111),Z3761,Z6777⟩,⟨⟨Z1372,(R Z7730 u89 89),Z1372,Z1372⟩,Z2867,Z4034,(R Z6939 u77 77)⟩⟩,⟨⟨⟨Z261,Z7128,Z261,Z261⟩,(R Z1737 u50 50),(R u111 Z3254 111),Z4335⟩,⟨⟨(R Z588 u10 10),Z7397,(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R Z2108 u9 9) u57 57),Z3521,Z4707⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z7582 u83 83) u89 89),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u112 (R u111 Z2434 111) 112),Z3829,(R Z6811 u83 83)⟩,⟨⟨(R u96 Z1440 96),Z7782,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2984,Z4114,(R Z6987 u89 89)⟩⟩,⟨⟨⟨Z320,(R (R Z7293 u77 77) u82 82),Z320,Z320⟩,Z1818,Z3327,Z4422⟩,⟨⟨Z735,(R (R Z7437 u77 77) u89 89),Z735,Z735⟩,(R u74 Z2182 74),Z3616,Z5357⟩,⟨⟨Z1201,(R Z7622 u83 83),Z1201,Z1201⟩,(R (R Z2677 u114 114) u115 115),Z3877,Z6852⟩,⟨(R u32 Z1532 32),(R Z3051 u115 115),Z4162,Z7019⟩⟩,⟨⟨⟨Z380,(R Z7317 u82 82),Z380,Z380⟩,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z3427,Z4502⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z7496 u82 82) u83 83),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R Z2239 u108 108),Z3699,Z6732⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u29 29),(R Z7701 u89 89),(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,Z2795,Z3978,Z6894⟩,⟨(R u32 Z1578 32),(R (R (R Z3131 u29 29) u53 53) u57 57),Z4226,(R (R Z7071 u77 77) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7082 u82 82) u83 83),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u96 Z1600 96),(R Z3153 u117 117),Z4235⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z7323 u83 83),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u101 Z1957 101),Z3437,(R Z4522 u29 29)⟩,⟨⟨Z989,(R (R Z7512 u82 82) u89 89),Z989,Z989⟩,(R u48 Z2253 48),Z3707,Z6742⟩,⟨⟨Z1309,(R Z7713 u89 89),Z1309,Z1309⟩,Z2822,Z3994,(R Z6918 u82 82)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z7103 u83 83),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1649 96),Z3211,Z4290⟩,⟨⟨Z522,Z7361,Z522,Z522⟩,(R u111 Z2023 111),Z3498,Z4642⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R Z7547 u82 82),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,(R u48 Z2360 48),Z3769,(R (R Z6795 u82 82) u89 89)⟩,⟨⟨(R (R Z1407 u83 83) u89 89),Z7738,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R (R Z2892 u104 104) u128 128),Z4062,(R Z6950 u82 82)⟩⟩,⟨⟨⟨Z272,Z7138,Z272,Z272⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u48 (R u32 Z3283 32) 48),Z4370⟩,⟨⟨Z622,(R (R Z7406 u77 77) u82 82),Z622,Z622⟩,(R Z2134 u97 97),Z3555,Z4730⟩,⟨⟨(R u21 Z1149 21),(R Z7588 u83 83),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u48 (R Z2471 u47 47) 48),Z3854,(R Z6829 u89 89)⟩,⟨⟨(R u96 Z1452 96),Z7825,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2996 u114 114),Z4131,Z6994⟩⟩,⟨⟨⟨Z336,(R Z7300 u77 77),Z336,Z336⟩,Z1847,Z3372,Z4454⟩,⟨⟨(R Z749 u47 47),(R Z7444 u77 77),(R Z749 u47 47),(R Z749 u47 47)⟩,Z2199,Z3639,Z6287⟩,⟨⟨(R u32 Z1218 32),(R Z7630 u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2750,Z3882,Z6865⟩,⟨(R u96 Z1547 96),Z3080,Z4186,Z7029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7088 u82 82),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1604 96),Z3163,Z4246⟩,⟨⟨(R u74 Z492 74),(R Z7328 u83 83),(R u74 Z492 74),(R u74 Z492 74)⟩,Z1977,Z3447,(R Z4538 u29 29)⟩,⟨⟨Z999,(R (R Z7517 u82 82) u89 89),Z999,Z999⟩,Z2295,Z3719,(R Z6765 u82 82)⟩,⟨⟨(R Z1330 u10 10),(R Z7718 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R (R Z2835 u115 115) u117 117),(R Z4006 u29 29),Z6929⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7118 u89 89),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u49 (R u1 Z1675 1) 49),(R Z3235 u47 47),Z4310⟩,⟨⟨Z548,Z7368,Z548,Z548⟩,(R u48 Z2041 48),Z3505,Z4666⟩,⟨⟨Z1095,(R Z7551 u82 82),Z1095,Z1095⟩,(R u48 Z2364 48),Z3793,(R Z6800 u82 82)⟩,⟨⟨Z1413,Z7761,Z1413,Z1413⟩,(R u113 Z2930 113),(R Z4078 u29 29),(R (R Z6960 u83 83) u89 89)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z7152,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1789 u3 3) u51 51),Z3319,Z4387⟩,⟨⟨(R (R Z644 u9 9) u29 29),(R (R Z7413 u77 77) u83 83),(R (R Z644 u9 9) u29 29),(R (R Z644 u9 9) u29 29)⟩,Z2141,Z3561,Z4985⟩,⟨⟨(R u21 Z1164 21),(R Z7600 u83 83),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2628,Z3868,(R Z6835 u89 89)⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z7837,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,Z3006,Z4143,Z7002⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7307 u82 82) u83 83),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R Z1865 u104 104) u108 108),Z3385,Z4474⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7459 u77 77),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2209,Z3649,Z6599⟩,⟨⟨(R u96 Z1235 96),(R Z7690 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2776,Z3886,Z6874⟩,⟨(R u96 Z1557 96),(R (R Z3099 u108 108) u128 128),Z4198,(R Z7057 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7093 u82 82),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u32 Z1631 32),Z3182,Z4258⟩,⟨⟨(R u74 Z504 74),(R Z7344 u89 89),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u111 (R u101 Z2014 101) 111),Z3460,Z4558⟩,⟨⟨Z1014,(R (R Z7521 u82 82) u89 89),Z1014,Z1014⟩,(R (R Z2319 u37 37) u47 47),Z3756,Z6774⟩,⟨⟨Z1362,(R Z7725 u89 89),Z1362,Z1362⟩,Z2841,Z4018,(R (R Z6933 u77 77) u83 83)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z7124 u89 89),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,Z1727,(R u111 Z3251 111),(R Z4326 u29 29)⟩,⟨⟨(R Z564 u67 67),Z7383,(R Z564 u67 67),(R Z564 u67 67)⟩,Z2084,Z3515,Z4686⟩,⟨⟨(R u21 Z1102 21),(R (R Z7578 u83 83) u89 89),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u112 (R u111 Z2431 111) 112),Z3823,(R (R Z6807 u83 83) u89 89)⟩,⟨⟨(R u32 Z1425 32),Z7779,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2958,Z4094,(R Z6983 u89 89)⟩⟩,⟨⟨⟨Z309,Z7160,Z309,Z309⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3324,Z4410⟩,⟨⟨(R Z697 u10 10),(R (R Z7421 u77 77) u83 83),(R Z697 u10 10),(R Z697 u10 10)⟩,Z2170,Z3613,(R Z5224 u29 29)⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7604 u83 83),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2672,Z3874,Z6849⟩,⟨Z1519,(R Z3046 u115 115),Z4154,Z7016⟩⟩,⟨⟨⟨Z354,(R Z7313 u82 82),Z354,Z354⟩,(R (R u101 (R Z1918 u97 97) 101) u117 117),Z3395,Z4490⟩,⟨⟨Z897,(R (R Z7492 u82 82) u83 83),Z897,Z897⟩,Z2231,Z3675,Z6722⟩,⟨⟨(R u96 Z1242 96),(R Z7696 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R (R Z2783 u114 114) u117 117),(R Z3931 u29 29),(R Z6890 u89 89)⟩,⟨(R u96 Z1561 96),Z3108,(R Z4210 u29 29),Z7066⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z7098 u83 83),Z159,Z159⟩,(R u96 Z1643 96),(R (R Z3205 u110 110) u128 128),Z4274⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z7353,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,(R u111 (R u101 Z2018 101) 111),Z3467,Z4607⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z7535 u82 82),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,(R u101 Z2338 101),Z3763,(R (R Z6782 u77 77) u89 89)⟩,⟨⟨Z1374,Z7734,Z1374,Z1374⟩,Z2879,Z4042,(R Z6941 u77 77)⟩⟩,⟨⟨⟨Z262,Z7130,Z262,Z262⟩,Z1749,(R u111 Z3256 111),Z4346⟩,⟨⟨Z590,(R (R (R Z7400 u77 77) u82 82) u89 89),Z590,Z590⟩,(R (R Z2109 u9 9) u57 57),Z3522,Z4714⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z7583 u83 83) u89 89),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u112 (R u111 Z2435 111) 112),Z3830,(R Z6812 u83 83)⟩,⟨⟨(R u96 Z1444 96),Z7791,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2985,Z4118,(R Z6988 u89 89)⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z7294 u77 77) u83 83),(R Z322 u3 3),(R Z322 u3 3)⟩,Z1821,Z3328,(R Z4426 u29 29)⟩,⟨⟨Z736,(R (R Z7439 u77 77) u89 89),Z736,Z736⟩,(R (R Z2183 u108 108) u110 110),Z3618,Z5448⟩,⟨⟨(R u32 Z1203 32),(R Z7625 u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R (R Z2678 u114 114) u115 115),Z3878,Z6853⟩,⟨(R u32 Z1533 32),Z3052,Z4166,Z7020⟩⟩,⟨⟨⟨(R (R Z401 u80 80) u104 104),(R Z7318 u82 82),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z3432,Z4506⟩,⟨⟨Z941,(R (R Z7497 u82 82) u83 83),Z941,Z941⟩,(R u48 Z2243 48),Z3701,(R Z6734 u82 82)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7702 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2796,Z3979,Z6896⟩,⟨(R u32 Z1579 32),Z3132,Z4227,(R Z7072 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R Z7084 u82 82) u89 89),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,(R u96 Z1601 96),(R Z3156 u117 117),Z4239⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z7325 u83 83),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u101 Z1960 101),Z3439,(R Z4526 u29 29)⟩,⟨⟨Z990,(R (R Z7513 u82 82) u89 89),Z990,Z990⟩,(R u48 Z2255 48),Z3708,Z6743⟩,⟨⟨Z1312,(R Z7714 u89 89),Z1312,Z1312⟩,Z2823,Z3995,(R Z6921 u89 89)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z7104 u83 83),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1652 96),Z3222,Z4294⟩,⟨⟨Z531,Z7363,Z531,Z531⟩,(R u48 Z2035 48),Z3500,Z4646⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z7548 u82 82),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,(R u48 Z2361 48),Z3771,(R Z6796 u82 82)⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z7739,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u113 Z2921 113),Z4066,(R Z6952 u82 82)⟩⟩,⟨⟨⟨Z287,Z7140,Z287,Z287⟩,Z1765,(R u48 (R u32 Z3284 32) 48),Z4374⟩,⟨⟨Z633,(R (R Z7407 u77 77) u82 82),Z633,Z633⟩,(R Z2135 u97 97),Z3557,Z4768⟩,⟨⟨(R u21 Z1160 21),(R Z7593 u83 83),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3860,(R Z6830 u89 89)⟩,⟨⟨(R u96 Z1456 96),Z7828,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R Z2997 u114 114),Z4134,Z6995⟩⟩,⟨⟨⟨Z346,(R Z7304 u77 77),Z346,Z346⟩,Z1848,Z3375,Z4466⟩,⟨⟨(R u111 Z768 111),(R Z7446 u77 77),(R u111 Z768 111),(R u111 Z768 111)⟩,Z2203,Z3641,(R Z6441 u83 83)⟩,⟨⟨(R u32 Z1219 32),(R Z7631 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2754,Z3883,Z6869⟩,⟨(R u96 Z1548 96),Z3082,Z4187,Z7034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7090 u82 82),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1605 96),Z3179,Z4247⟩,⟨⟨(R u74 Z497 74),(R Z7329 u83 83),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1987,Z3452,(R Z4542 u29 29)⟩,⟨⟨Z1005,(R (R Z7518 u82 82) u89 89),Z1005,Z1005⟩,Z2302,Z3733,(R Z6766 u83 83)⟩,⟨⟨(R Z1333 u10 10),(R Z7719 u89 89),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R (R Z2836 u115 115) u117 117),(R Z4007 u29 29),Z6930⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z7119 u89 89),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u49 (R u1 Z1679 1) 49),(R Z3236 u47 47),Z4314⟩,⟨⟨(R Z559 u67 67),Z7369,(R Z559 u67 67),(R Z559 u67 67)⟩,(R u48 Z2047 48),Z3506,Z4675⟩,⟨⟨(R u21 Z1096 21),(R Z7555 u82 82),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u112 (R u111 Z2428 111) 112),Z3794,(R Z6802 u82 82)⟩,⟨⟨(R u32 Z1414 32),Z7776,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2933 113),Z4082,(R Z6962 u83 83)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z7154,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1791 u3 3) u51 51),Z3320,Z4390⟩,⟨⟨Z671,(R (R Z7414 u77 77) u83 83),Z671,Z671⟩,Z2144,Z3564,Z5158⟩,⟨⟨Z1184,(R Z7601 u83 83),Z1184,Z1184⟩,(R (R Z2650 u50 50) u51 51),Z3869,(R Z6837 u89 89)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3009,(R Z4146 u29 29),Z7003⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z7309 u82 82) u89 89),(R Z351 u67 67),(R Z351 u67 67)⟩,(R (R Z1869 u104 104) u108 108),Z3388,Z4478⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7472 u77 77),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z2210 u47 47),Z3651,Z6713⟩,⟨⟨(R u96 Z1236 96),(R Z7692 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2780,Z3915,Z6878⟩,⟨(R u96 Z1558 96),(R (R Z3101 u108 108) u128 128),Z4202,Z7058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7094 u82 82),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1636 32),Z3184,Z4262⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z7346 u89 89),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,(R u101 Z2015 101),Z3462,Z4566⟩,⟨⟨Z1015,(R Z7527 u82 82),Z1015,Z1015⟩,(R u111 (R u101 Z2332 101) 111),Z3758,Z6775⟩,⟨⟨Z1363,(R Z7726 u89 89),Z1363,Z1363⟩,Z2865,Z4026,(R (R Z6935 u77 77) u89 89)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z7126 u89 89),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R Z1735 u50 50),Z3252,(R Z4327 u29 29)⟩,⟨⟨Z565,Z7390,Z565,Z565⟩,(R Z2105 u9 9),Z3517,Z4690⟩,⟨⟨(R u21 Z1105 21),(R (R Z7579 u83 83) u89 89),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u112 (R u111 Z2432 111) 112),Z3826,(R Z6808 u83 83)⟩,⟨⟨(R u32 Z1426 32),Z7780,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2965,Z4098,(R Z6985 u89 89)⟩⟩,⟨⟨⟨Z310,Z7161,Z310,Z310⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3325,Z4414⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),(R (R Z7434 u77 77) u89 89),(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,(R u74 Z2171 74),Z3614,Z5235⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z7614 u83 83),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,Z2674,Z3875,Z6850⟩,⟨(R u32 Z1530 32),(R Z3047 u115 115),Z4155,Z7017⟩⟩,⟨⟨⟨Z377,(R Z7315 u82 82),Z377,Z377⟩,(R u101 (R (R Z1919 u69 69) u97 97) 101),Z3397,Z4494⟩,⟨⟨Z900,(R (R Z7494 u82 82) u83 83),Z900,Z900⟩,(R u111 Z2232 111),Z3680,Z6724⟩,⟨⟨(R u96 Z1245 96),(R Z7698 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R (R Z2785 u114 114) u117 117),Z3951,Z6891⟩,⟨Z1572,(R (R (R Z3127 u29 29) u53 53) u57 57),Z4214,(R (R Z7068 u77 77) u82 82)⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z7100 u83 83),Z160,Z160⟩,(R u96 Z1644 96),(R (R Z3207 u110 110) u128 128),Z4278⟩,⟨⟨Z512,Z7355,Z512,Z512⟩,(R u101 Z2019 101),Z3488,Z4614⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z7536 u82 82),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,(R u48 Z2349 48),Z3764,(R Z6786 u77 77)⟩,⟨⟨Z1375,Z7735,Z1375,Z1375⟩,(R (R Z2887 u104 104) u128 128),Z4046,(R Z6944 u77 77)⟩⟩,⟨⟨⟨Z263,Z7133,Z263,Z263⟩,(R (R Z1759 u97 97) u114 114),(R Z3259 u128 128),Z4355⟩,⟨⟨(R Z591 u10 10),(R (R Z7401 u77 77) u82 82),(R Z591 u10 10),(R Z591 u10 10)⟩,(R Z2130 u97 97),Z3524,Z4715⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z7584 u83 83) u89 89),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u112 (R u111 Z2436 111) 112),Z3831,(R Z6814 u83 83)⟩,⟨⟨(R u96 Z1445 96),Z7818,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2988,Z4119,(R Z6990 u89 89)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R (R Z7296 u77 77) u89 89),(R Z323 u3 3),(R Z323 u3 3)⟩,Z1822,Z3333,Z4430⟩,⟨⟨Z738,(R (R Z7440 u77 77) u89 89),Z738,Z738⟩,Z2189,Z3619,Z5592⟩,⟨⟨(R u32 Z1210 32),(R Z7627 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2734,Z3879,Z6854⟩,⟨(R u32 Z1534 32),Z3054,Z4167,Z7022⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R Z7319 u82 82),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1924,Z3433,Z4510⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7498 u82 82) u83 83),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u48 Z2247 48),Z3703,(R Z6735 u83 83)⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R Z7703 u89 89),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,Z2797,Z3982,Z6897⟩,⟨(R u32 Z1580 32),Z3141,Z4230,(R Z7075 u77 77)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15908 ok15908)
