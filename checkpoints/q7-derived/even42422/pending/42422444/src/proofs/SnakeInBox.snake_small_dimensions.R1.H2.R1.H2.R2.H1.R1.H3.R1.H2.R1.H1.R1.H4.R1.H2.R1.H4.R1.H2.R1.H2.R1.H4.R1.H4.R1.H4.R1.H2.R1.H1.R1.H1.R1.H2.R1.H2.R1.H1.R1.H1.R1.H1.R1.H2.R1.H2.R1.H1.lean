import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s39605 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 9076843001849941131286) (lf 90117)) (node (lf 1062952877965025420) (lf 1144027565989544014) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040714383) (lf 7600977385056530694184) (lf 16040714383) (lf 16040714383)) (node (lf 132507192074417) (lf 8559919828922833928200) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961593097067841052682) (lf 3375485) (lf 1071947978161569828) (lf 9961593097067841052682)) (node (lf 65424633258023) (lf 756683907067609104) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907527) (lf 963869282075738164) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775554793) (lf 9076680864566774104072) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10256777044239291973655) (lf 918823944650850332) (lf 1071964470836232242) (lf 10256777044239291973655)) (node (lf 16980091037) (lf 9371765728147973521432) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 88520081571852) (lf 6241869901) (lf 6241869901)) (node (lf 140204578693311) (lf 8707745985290935238668) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1319071) (lf 981879282807103532) (lf 1319071) (lf 1319071)) (node (lf 1468220762757849154) (lf 6641584558137745408030) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 2105561) (lf 141303619682330) (lf 2105561) (lf 2105561)) (node (lf 3408159) (lf 9076680867865308987406) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 882796790993436698) (lf 22541666230281)) (node (lf 1071953480082833550) (lf 1080983768276009050) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7583965201) (lf 9298239969427482083368) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 675614714251886600) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837191354310794) (lf 100066497421366) (lf 1107993268392067108) (lf 927837191354310794)) (node (lf 3825655833) (lf 963849490866438160) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 9371909859828724056118) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979483) (lf 7748272099076415275020) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10330573028833030774806) (lf 774706001822973982) (lf 1126029657402867762) (lf 10330573028833030774806)) (node (lf 12819226783) (lf 6346391615862070296604) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 88520215904270) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 675618011176157198) (lf 3195139) (lf 3195139))) (node (node (lf 161631833489447) (lf 1135002774548742190) (lf 161631833489447) (lf 161631833489447)) (node (lf 14698520715) (lf 8855220868584682405918) (lf 14698520715) (lf 14698520715)) (node (lf 16644907176) (lf 91270270042150) (lf 16644907176) (lf 16644907176)) (node (lf 3326247) (lf 82465788215318) (lf 3326247) (lf 3326247)))) (node (node (node (lf 221195) (lf 3228003) (lf 137447141163034) (lf 221195)) (node (lf 11879702697) (lf 6198790635077291409424) (lf 11879702697) (lf 11879702697)) (node (lf 981902380739747986) (lf 8043600165833586163756) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1117027414004367540) (lf 747672307484622856) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 114908697043081) (lf 963859940119330832) (lf 1126034055449444388) (lf 114908697043081)) (node (lf 16711622825) (lf 6641539518842936737816) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 9298239990318203011150) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419804) (lf 1044912086343434252) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107127819) (lf 981874339568369694) (lf 9076743947946906239044) (lf 6107127819)) (node (lf 1564861) (lf 7822176177757792567324) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 882787994900373526) (lf 14967070927) (lf 14967070927)) (node (lf 3244301) (lf 1107963581577773070) (lf 3244301) (lf 3244301))) (node (node (lf 89464347826477860678565896) (lf 954863187500105782) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027432077) (lf 7896125284738862252062) (lf 14027432077) (lf 14027432077)) (node (lf 131957301805228) (lf 141303619682354) (lf 131957301805228) (lf 131957301805228)) (node (lf 3195187) (lf 1071939182068531222) (lf 3195187) (lf 3195187)))) (node (node (node (lf 95118293082253) (lf 3506545) (lf 1108013059601661978) (lf 95118293082253)) (node (lf 64324987412517) (lf 7895909104260166680592) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368595) (lf 8043735273822407524396) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672183) (lf 9002758780282980319240) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14295474329) (lf 927831143637172248) (lf 7748524314949199642662) (lf 14295474329)) (node (lf 1548349) (lf 8043555118842196099096) (lf 1548349) (lf 1548349)) (node (lf 52232909905947) (lf 747672313591545864) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445872513900345131196) (lf 747674507313201164) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86440483642843358226989070) (lf 954855490918711336) (lf 9076843028238220197958) (lf 86440483642843358226989070)) (node (lf 680003) (lf 7822338307344378200092) (lf 680003) (lf 680003)) (node (lf 761889) (lf 10804936730) (lf 761889) (lf 761889)) (node (lf 3293463) (lf 9002758783581515202574) (lf 3293463) (lf 3293463))) (node (node (lf 3288703013) (lf 139648916504648) (lf 3288703013) (lf 3288703013)) (node (lf 61028197523471) (lf 6641602578033813061672) (lf 61028197523471) (lf 61028197523471)) (node (lf 139654084812974) (lf 1108000967859552338) (lf 139654084812974) (lf 139654084812974)) (node (lf 3178821) (lf 1062931982679687190) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 91262015537178) (lf 1204363)) (node (lf 3154436111) (lf 1117009266760155220) (lf 3154436111) (lf 3154436111)) (node (lf 131406606491791) (lf 9371864816135868874792) (lf 131406606491791) (lf 131406606491791)) (node (lf 132506789224625) (lf 639585916293333000) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 96216999387275) (lf 3473789) (lf 107756703334436) (lf 96216999387275)) (node (lf 135802102669463) (lf 6420241635954756255760) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 9371900851529957670964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456441) (lf 8560235080896750436360) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118208171548823) (lf 963856087936163868) (lf 1044943972181000242) (lf 118208171548823)) (node (lf 516143) (lf 981868287690866712) (lf 516143) (lf 516143)) (node (lf 8389369941) (lf 882782501436162060) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 9224254819355742208012) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368227) (lf 1144008874291871788) (lf 1368227) (lf 1368227)) (node (lf 14362984647) (lf 6420241643651337650206) (lf 14362984647) (lf 14362984647)) (node (lf 2900034) (lf 141304022384666) (lf 2900034) (lf 2900034)) (node (lf 3522847) (lf 9076689875064563744782) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92919001391241) (lf 3440987) (lf 1071947978161569818) (lf 92919001391241)) (node (lf 1450033) (lf 1144034160575987779) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 810742495758942252) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768852) (lf 8559964864919107715080) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 82208726765350394861289480) (lf 734172510832263184) (lf 1062958370958917668) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 9298239956233342550032) (lf 8120639541) (lf 8120639541)) (node (lf 122609976533143) (lf 954876376337989704) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204713140467) (lf 9002650696090946486284) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 12416393367) (lf 810734798842003486) (lf 1108019656671526962) (lf 12416393367)) (node (lf 516153) (lf 711654507863588892) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 891801246435426318) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 7305586271203111387150) (lf 3260675) (lf 3260675))) (node (node (lf 100066833784994) (lf 918833290969448500) (lf 100066833784994) (lf 100066833784994)) (node (lf 14631403658) (lf 7896017198347805163550) (lf 14631403658) (lf 14631403658)) (node (lf 62129722466349) (lf 1071947981584711718) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457321) (lf 891795194289274902) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155085) (lf 3178861) (lf 1071964470836232218) (lf 1155085)) (node (lf 11879686289) (lf 684626313029550096) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 963864884029227052) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 945830694041714696) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252850316) (lf 1116982327450206224) (lf 945847186716246054) (lf 7674638256168252850316)) (node (lf 499739) (lf 8855148807692109463576) (lf 499739) (lf 499739)) (node (lf 5973385241) (lf 9298239994716249522262) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 1107962482066145292) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10478020867438799962124) (lf 1116979577060089886) (lf 9003083072441500418116) (lf 10478020867438799962124)) (node (lf 1548473) (lf 6641602571436743295004) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 945844442500841494) (lf 17114587351) (lf 17114587351)) (node (lf 3260687) (lf 882783596853886990) (lf 3260687) (lf 3260687))) (node (node (lf 128105521160329) (lf 1116992774085738550) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611405) (lf 8855364983772758523934) (lf 15906611405) (lf 15906611405)) (node (lf 69826572574799) (lf 141304022384690) (lf 69826572574799) (lf 69826572574799)) (node (lf 3391797) (lf 747680004871340054) (lf 3391797) (lf 3391797)))) (node (node (node (lf 774704907479523466) (lf 3211639) (lf 1099009158747635738) (lf 774704907479523466)) (node (lf 16443187381) (lf 6346391609265000529936) (lf 16443187381) (lf 16443187381)) (node (lf 14295916741) (lf 8855419034664868462636) (lf 14295916741) (lf 14295916741)) (node (lf 140204310192311) (lf 891787497708077064) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 116558702772370) (lf 1116982327987077144) (lf 9224317884044176670758) (lf 116558702772370)) (node (lf 1024061) (lf 7895990173451506008088) (lf 1024061) (lf 1024061)) (node (lf 104576584825608357357961242) (lf 945844441561317384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 8781397853597086302220) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 1116985077504344104) (lf 9224471044914414518380) (lf 105014031999119)) (node (lf 46734143692805) (lf 8855364982673246896156) (lf 46734143692805) (lf 46734143692805)) (node (lf 663585) (lf 108862456250394) (lf 663585) (lf 663585)) (node (lf 3424537) (lf 945833992576712718) (lf 3424537) (lf 3424537))) (node (node (lf 7315234853) (lf 981896879892283468) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644900102929432590) (lf 7527082322370501181480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 1126027460996972648) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211591) (lf 1125982378402398230) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 872488965) (lf 3277139) (lf 115454224138266) (lf 872488965)) (node (lf 61026049777679) (lf 981902377450422358) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 8043735271623384268840) (lf 5436465225) (lf 5436465225)) (node (lf 9445818463007429755056) (lf 7305550239107557474312) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 113811198713999) (lf 3383707) (lf 129749620244516) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 8043555114444149587984) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415315) (lf 9150666023434607001652) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641107641) (lf 9003056017858387312648) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 819742003801809042) (lf 1116982328255512604) (lf 1107994367903711282) (lf 819742003801809042)) (node (lf 4228309023) (lf 8855364980474223640600) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 675618011645919246) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 9002956940865608237068) (lf 1056889) (lf 1056889))) (node (node (lf 29140078338053) (lf 95668450951214) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745223) (lf 7600833264370896437278) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642313) (lf 8657453092) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 8707908115977032499214) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11275534473) (lf 3408225) (lf 107756703334426) (lf 11275534473)) (node (lf 7583703087) (lf 1144046257687216240) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 7896017206044386557996) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 74769206820872) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82209907429036952849055752) (lf 774708755769425936) (lf 1098993765584617508) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 7600761203478323494936) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 1135023662652096584) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052860663513306) (lf 675616913275142156) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12416393353) (lf 86866250981406) (lf 8781541999571487998020) (lf 12416393353)) (node (lf 499761) (lf 7895918118056491204636) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 1071934784021995534) (lf 6376087583) (lf 6376087583)) (node (lf 3326211) (lf 78067741704206) (lf 3326211) (lf 3326211))) (node (node (lf 22542605918217) (lf 1080962877555081268) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625468997) (lf 8043600158137004769310) (lf 59929625468997) (lf 59929625468997)) (node (lf 1639371844329504812) (lf 141300532297778) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3195179) (lf 1098960780235325462) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42334217707533) (lf 3244399) (lf 1044943972181000218) (lf 42334217707533)) (node (lf 16174686353) (lf 9297843639466133225488) (lf 16174686353) (lf 16174686353)) (node (lf 64327672045651) (lf 1144008871808401452) (lf 64327672045651) (lf 64327672045651)) (node (lf 1684415537923154006) (lf 1107960283042971656) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1728659) (lf 734173610880778264) (lf 1098969576328544294) (lf 1728659)) (node (lf 516123) (lf 6715371531134182948888) (lf 516123) (lf 516123)) (node (lf 14564384981) (lf 10805583898) (lf 14564384981) (lf 14564384981)) (node (lf 139105067180253) (lf 891789696731217932) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12684861581) (lf 1144001175226966046) (lf 8707809067571555745862) (lf 12684861581)) (node (lf 1515697) (lf 8043591149838238384156) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 1107974029086474262) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 1062927584633061390) (lf 3408145) (lf 3408145))) (node (node (lf 1044936279962468488) (lf 112161125400648) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306155323533) (lf 8855419026968287068190) (lf 130306155323533) (lf 130306155323533)) (node (lf 1648386740367253582) (lf 1044942876494856260) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3350935) (lf 8560036930209727168534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 918828892453732493) (lf 3408249) (lf 1126034055449444378) (lf 918828892453732493)) (node (lf 31339772796967) (lf 7526983229984559317008) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804037) (lf 927837185985019950) (lf 14832804037) (lf 14832804037)) (node (lf 1144050661371592886) (lf 1071931485487251464) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1237015) (lf 734173611149213724) (lf 8781713119864653971494) (lf 1237015)) (node (lf 4094009373) (lf 810731500642664472) (lf 4094009373) (lf 4094009373)) (node (lf 16846135515) (lf 1107974028146950152) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711704186634616894) (lf 1044912086343630860) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581619609750) (lf 810742501865848876) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14228750533) (lf 8043744272225569259548) (lf 14228750533) (lf 14228750533)) (node (lf 1827025) (lf 115459526115354) (lf 1827025) (lf 1827025)) (node (lf 3244315) (lf 1098956382189010958) (lf 3244315) (lf 3244315))) (node (node (lf 90673421238059478307602444) (lf 1144026466477916236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967751) (lf 7896026211044618059816) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991999184944) (lf 1157560360137310318) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3342663) (lf 9076680872263355498518) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 4630618117) (lf 3424597) (lf 134148203511834) (lf 4630618117)) (node (lf 131403384938639) (lf 1135024764781297750) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965261) (lf 8855401018067335692328) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 9002650693891923230728) (lf 16846348531) (lf 16846348531))) (node (node (lf 783713206245908618) (lf 3506559) (lf 137447141163044) (lf 783713206245908618)) (node (lf 1107989974220062870) (lf 6715398548333900709904) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804250415255) (lf 1144014369366540342) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812229816) (lf 639588115316588556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386419851410) (lf 1144000075715338268) (lf 1108000964973576242) (lf 963870386419851410)) (node (lf 8523341855) (lf 8855401009271242670104) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 78073982828558) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 9076861010750892507148) (lf 2105593) (lf 2105593))) (node (node (lf 1315079681447600132) (lf 963865988708352046) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 99135754527527676485877768) (lf 6715398556030482104350) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803241) (lf 141303082745892) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211559) (lf 8781713106670514438158) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1812045835) (lf 3514795) (lf 129749620244506) (lf 1812045835)) (node (lf 3288670225) (lf 1144052854756982908) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846519874) (lf 9371756731943835041836) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641074869) (lf 891787497707880456) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 97316511015049) (lf 89619861930000) (lf 1071984262045827108) (lf 97316511015049)) (node (lf 12416622761) (lf 9371648634557661675544) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 9298113888429124780108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139654823035098) (lf 76969169600524) (lf 139654823035098) (lf 139654823035098))) (node (node (lf 50029859676187) (lf 954852741804097566) (lf 8560235113882099269700) (lf 50029859676187)) (node (lf 1056825) (lf 9297870667660967264284) (lf 1056825) (lf 1056825)) (node (lf 8523604047) (lf 82465788272662) (lf 8523604047) (lf 8523604047)) (node (lf 3514795) (lf 891790796242763790) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 1144013269854871604) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285802504204) (lf 954849988058873886) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132507057627309) (lf 141302814277682) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391789) (lf 82466727821334) (lf 3391789) (lf 3391789)))) (node (node (node (lf 86321394720907) (lf 3408241) (lf 1071972167417741338) (lf 86321394720907)) (node (lf 1482805) (lf 6420169578360718196752) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230546) (lf 9150503889449974857772) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204444672243) (lf 7305658325498614562824) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14295441555) (lf 810737553325326360) (lf 8560172046994641551398) (lf 14295441555)) (node (lf 1007667) (lf 6641602569237720039448) (lf 1007667) (lf 1007667)) (node (lf 14564368537) (lf 725162012505718792) (lf 14564368537) (lf 14564368537)) (node (lf 139104664527037) (lf 1071933684510392332) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 17044242358287) (lf 819747502097350696) (lf 9224317901636362715206) (lf 17044242358287)) (node (lf 2105521) (lf 963856087936204828) (lf 2105521) (lf 2105521)) (node (lf 778273) (lf 17247272986) (lf 778273) (lf 778273)) (node (lf 3522833) (lf 7231871352502177021966) (lf 3522833) (lf 3522833))) (node (node (lf 368651) (lf 119857706909768) (lf 368651) (lf 368651)) (node (lf 130306960629901) (lf 9150666011339979096094) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203907735727) (lf 1107994370789785670) (lf 140203907735727) (lf 140203907735727)) (node (lf 3473729) (lf 882787994900512790) (lf 3473729) (lf 3473729)))) (node (node (node (lf 43433863553039) (lf 3506553) (lf 891803990382395428) (lf 43433863553039)) (node (lf 34638307680295) (lf 8043492064049366286352) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426915254355) (lf 9372026949020989390894) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950943320) (lf 7748515291257270468616) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 47832447049751) (lf 783715955829489692) (lf 891820483057057842) (lf 47832447049751)) (node (lf 12685058205) (lf 9371756720948718764056) (lf 12685058205) (lf 12685058205)) (node (lf 16846119123) (lf 725162012774154252) (lf 16846119123) (lf 16846119123)) (node (lf 140204578889951) (lf 1107962482066341900) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 270367) (lf 927836092177694764) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 9150566931048665137180) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 129753177489434) (lf 1810641) (lf 1810641)) (node (lf 3473693) (lf 7748515294555805351950) (lf 3473693) (lf 3473693))) (node (node (lf 129754989985965) (lf 981897979403911246) (lf 129754989985965) (lf 129754989985965)) (node (lf 16040714439) (lf 981877083783888936) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107241) (lf 630578716367486984) (lf 132507192107241) (lf 132507192107241)) (node (lf 3490121) (lf 9002902903167637831702) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 548869) (lf 3359055) (lf 8781713111068560949270) (lf 548869)) (node (lf 1433647) (lf 963886879429279828) (lf 1433647) (lf 1433647)) (node (lf 131406606491847) (lf 7822338313941447966760) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507191877809) (lf 8707493781512778776584) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961593105863934074890) (lf 3391869) (lf 1098969576328445988) (lf 9961593105863934074890)) (node (lf 65424633258007) (lf 7600815242275805528080) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 1144013269854912564) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554777) (lf 7748524298456525225992) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1252047979033116695) (lf 927831143905607708) (lf 1107993268392067122) (lf 1252047979033116695)) (node (lf 1135011022027194524) (lf 927825091357114392) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 8389369947) (lf 141296639705100) (lf 8389369947) (lf 8389369947)) (node (lf 140204310388959) (lf 8781532961585907662860) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1319069) (lf 1080958479508570156) (lf 1319069) (lf 1319069)) (node (lf 14362984647) (lf 6715371534432717832222) (lf 14362984647) (lf 14362984647)) (node (lf 1777825) (lf 135250735710234) (lf 1777825) (lf 1777825)) (node (lf 3440927) (lf 7748524301755060109326) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852274697) (lf 3424599) (lf 891803990382395418) (lf 40133852274697)) (node (lf 1071961176731410574) (lf 1117012565295038554) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448525) (lf 6641611587432091074604) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 7231799291609604079624) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 117658683621443) (lf 1126007667169984548) (lf 1187857)) (node (lf 8120639543) (lf 981863889644355600) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 9371927874227233570870) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523849851) (lf 8559928838321111941132) (lf 8523849851) (lf 8523849851))) (node (node (lf 84628054252200188107210760) (lf 783715955963707422) (lf 1099009158747635762) (lf 84628054252200188107210760)) (node (lf 17114325167) (lf 6420178592157042720796) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 882783596853862414) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 675618011847245838) (lf 3219847) (lf 3219847))) (node (node (lf 161631833538599) (lf 1144009973803499566) (lf 161631833538599) (lf 161631833538599)) (node (lf 14631420108) (lf 9150368773764572102686) (lf 14631420108) (lf 14631420108)) (node (lf 1941613) (lf 1044926379994693665) (lf 1941613) (lf 1941613)) (node (lf 3375401) (lf 747680004065935382) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9597722763) (lf 3260771) (lf 891820483057057818) (lf 9597722763)) (node (lf 11879702673) (lf 6346364587667236257808) (lf 11879702673) (lf 11879702673)) (node (lf 1089988771796639890) (lf 9371765739143089799212) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1135041812513849524) (lf 74770146426888) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 114910844559501) (lf 981874338628845584) (lf 1126035154961088548) (lf 114910844559501)) (node (lf 16711622809) (lf 7600770210677578252312) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 8855401042256591503444) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419772) (lf 1062926485121351692) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10404368998033204142090) (lf 981871586225709086) (lf 8781695121958818873412) (lf 10404368998033204142090)) (node (lf 1564857) (lf 7895963154052764991516) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 882794047717539862) (lf 17114587355) (lf 17114587355)) (node (lf 3293453) (lf 1125977980355690510) (lf 3293453) (lf 3293453))) (node (node (lf 97318121824393) (lf 963870386754863158) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738501) (lf 8043699237328807100446) (lf 14832738501) (lf 14832738501)) (node (lf 138554371571884) (lf 135247849472033) (lf 138554371571884) (lf 138554371571884)) (node (lf 3277107) (lf 1098960780235407382) (lf 3277107) (lf 3277107)))) (node (node (node (lf 112710479126669) (lf 3539313) (lf 1126027458379579418) (lf 112710479126669)) (node (lf 11363464596172608782372) (lf 8043483056850111528976) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 121510330785989) (lf 9371900847131911159852) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775308983) (lf 9076545756577952743432) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295670937) (lf 954852741401444376) (lf 9076689888258703278118) (lf 14295670937)) (node (lf 499765) (lf 9371720692151699734552) (lf 499765) (lf 499765)) (node (lf 67626072694811) (lf 88519813251080) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345000124) (lf 7231871351402665394188) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798358) (lf 963862690173468712) (lf 9076870049835984470086) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 8043699236229295472668) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 17247387674) (lf 1056857) (lf 1056857)) (node (lf 3326231) (lf 9224119712466432475150) (lf 3326231) (lf 3326231))) (node (node (lf 7315267629) (lf 139646433034307) (lf 7315267629) (lf 7315267629)) (node (lf 12322920488879407095878) (lf 7895981175048344272936) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 131957436039342) (lf 1126015363751493665) (lf 131957436039342) (lf 131957436039342)) (node (lf 3293509) (lf 1071939182068645910) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3162451) (lf 3355738138) (lf 1335435)) (node (lf 7449468967) (lf 1135023665269669972) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125265038) (lf 8855364989270316662824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014928) (lf 6124958618387998687240) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 113809185431691) (lf 3506557) (lf 108856349179940) (lf 113809185431691)) (node (lf 135802505322647) (lf 6641602564839673528336) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215052822) (lf 8043744285419708792884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775325369) (lf 9224317867551502254088) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118209782161559) (lf 981874339434151964) (lf 1062958370958917682) (lf 118209782161559)) (node (lf 516127) (lf 1080947480969412632) (lf 516127) (lf 516127)) (node (lf 6241820701) (lf 945832893064945676) (lf 6241820701) (lf 6241820701)) (node (lf 9445881518900173848766) (lf 7748524300655548481548) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 29140078370853) (lf 1144008871808360492) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 6641602572536254922782) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 91262015537185) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 9002956941965119864846) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92369178460297) (lf 3539291) (lf 1098969576328445978) (lf 92369178460297)) (node (lf 3288719405) (lf 1117024659922944112) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 7527082324569524437036) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 9002686722688942260232) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 82209907356971112272592904) (lf 702640711203520528) (lf 1071965570347876388) (lf 82209907356971112272592904)) (node (lf 3825541145) (lf 5829873772398985314328) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068439) (lf 1080977167783411784) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204713140443) (lf 9076437672385918910476) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14563877015) (lf 819744752982736926) (lf 7748524331441874059332) (lf 14563877015)) (node (lf 516129) (lf 7526983236581629083676) (lf 516129) (lf 516129)) (node (lf 6376087639) (lf 945844441963970574) (lf 6376087639) (lf 6376087639)) (node (lf 3285391) (lf 7748308128972945932302) (lf 3285391) (lf 3285391))) (node (node (lf 100067236438178) (lf 927840490224205876) (lf 100067236438178) (lf 100067236438178)) (node (lf 14631420042) (lf 8043591150937750011934) (lf 14631420042) (lf 14631420042)) (node (lf 68726792233005) (lf 107762944606258) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506473) (lf 945838390623027222) (lf 3506473) (lf 3506473)))) (node (node (node (lf 15944059559941) (lf 3244397) (lf 1107993268392067098) (lf 15944059559941)) (node (lf 16174686381) (lf 7600743184681767469072) (lf 16174686381) (lf 16174686381)) (node (lf 48933972369477) (lf 981879282807144492) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827109511223) (lf 1044909887320260616) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850312) (lf 1134996725959720976) (lf 1044926379994791974) (lf 7674638256168252850312)) (node (lf 1007677) (lf 9150296712871999160344) (lf 1007677) (lf 1007677)) (node (lf 8120901705) (lf 9298276037806919712880) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245805) (lf 1125976880844062732) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164998020239958042) (lf 1134996726899245086) (lf 9076870048736472842308) (lf 10478164998020239958042)) (node (lf 1548465) (lf 8043555121041219354652) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 1062938032812687382) (lf 14967038111) (lf 14967038111)) (node (lf 3293455) (lf 891790796242845710) (lf 3293455) (lf 3293455))) (node (node (lf 828759099802173576) (lf 1135007172595253302) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14832738445) (lf 9150512888952648220702) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574767) (lf 891820489163980868) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424565) (lf 7231871356900223533078) (lf 3424565) (lf 3424565)))) (node (node (node (lf 918820095555379338) (lf 3252619) (lf 1108016358136594458) (lf 918820095555379338)) (node (lf 16443220149) (lf 6420178585559972954128) (lf 16443220149) (lf 16443220149)) (node (lf 16443416787) (lf 9371927868729675431980) (lf 16443416787) (lf 16443416787)) (node (lf 1144050661371822294) (lf 945830694041829384) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 116560313385106) (lf 1134996726496591896) (lf 8707908129171172032550) (lf 116560313385106)) (node (lf 4094074925) (lf 8043564126041450856472) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844770185242) (lf 1044909887320236040) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 69827243729007) (lf 882782497342373900) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 122606218043535) (lf 1134999476013858856) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953832472922519257092) (lf 8043735265026314502172) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 106390194915959185433296928) (lf 108860308766746) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473689) (lf 1044913185855258638) (lf 3473689) (lf 3473689))) (node (node (lf 7315365933) (lf 1080976071694614604) (lf 7315365933) (lf 7315365933)) (node (lf 14027448519) (lf 8043591156435308150824) (lf 14027448519) (lf 14027448519)) (node (lf 62129722695761) (lf 1108015261510713452) (lf 62129722695761) (lf 62129722695761)) (node (lf 3227975) (lf 7305793441184017317910) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 2483101701) (lf 3293523) (lf 127550328438810) (lf 2483101701)) (node (lf 91277957943850287122137102) (lf 981902372551442499) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965263) (lf 9298113868637915480104) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 8559928836122088685576) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911371) (lf 3408255) (lf 130849266090020) (lf 96217938911371)) (node (lf 1107989974287310998) (lf 8855211853688846254096) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748119) (lf 954863182198407222) (lf 119311441748119) (lf 119311441748119)) (node (lf 136904835801273) (lf 9076842994153359736840) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 963857191877664914) (lf 1116978477548462108) (lf 1126008766681628722) (lf 963857191877664914)) (node (lf 8523341879) (lf 7896161310237346398232) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 725162012908371982) (lf 14832853205) (lf 14832853205)) (node (lf 1056881) (lf 8707908114877520871436) (lf 1056881) (lf 1056881))) (node (node (lf 1315079681447624741) (lf 918829992434565166) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259986953) (lf 7822194193255813709854) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 17247387684) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 8781695092272004923406) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92369178460297) (lf 3440993) (lf 108856349179930) (lf 92369178460297)) (node (lf 3288703017) (lf 1135043456478969976) (lf 3288703017) (lf 3288703017)) (node (lf 50033618231379) (lf 8043591158634331406380) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706483601589) (lf 747672307484540936) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724190736521) (lf 783715955024183312) (lf 1108000964973576228) (lf 79724190736521)) (node (lf 12416639145) (lf 7822122132363240767512) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 1080981565829988424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139654890217714) (lf 9076473701182937939980) (lf 139654890217714) (lf 139654890217714))) (node (node (lf 14563877001) (lf 918823944785068062) (lf 9002902928456405270596) (lf 14563877001)) (node (lf 499745) (lf 8043492070646436053020) (lf 499745) (lf 499745)) (node (lf 6376054863) (lf 1071934785297694734) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 747675606019424270) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241189) (lf 1116991674574110772) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 8855256897381701435422) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441399271468) (lf 115454224252961) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3244331) (lf 1107967979624284182) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42334217805837) (lf 3285391) (lf 1098987168514752538) (lf 42334217805837)) (node (lf 8855234388183685070992) (lf 5829873768000938803216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327135158341) (lf 7822338316140471222316) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684415537923153974) (lf 1125974681820889096) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14161207443) (lf 756694357796782104) (lf 1107976775717503014) (lf 14161207443)) (node (lf 1007679) (lf 7822176175558769311768) (lf 1007679) (lf 1007679)) (node (lf 16711885015) (lf 137449759055994) (lf 16711885015) (lf 16711885015)) (node (lf 139105067180221) (lf 945832893064970252) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832345229) (lf 774711505823563816) (lf 8781596043866528170054) (lf 14832345229)) (node (lf 1515681) (lf 8043600157037493141532) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 1125988427595989014) (lf 778333) (lf 778333)) (node (lf 3440913) (lf 1071934784022020110) (lf 3440913) (lf 3440913))) (node (node (lf 1044936280432255112) (lf 113260637044808) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 130306960629957) (lf 9150566932148176764958) (lf 130306960629957) (lf 130306960629957)) (node (lf 1648379043718479918) (lf 1107993268392067105) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3375425) (lf 8781397859094644441110) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1171471) (lf 3424633) (lf 1126035154961088538) (lf 1171471)) (node (lf 31339772698647) (lf 7600770206279531741200) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416773) (lf 954858784151896110) (lf 16443416773) (lf 16443416773)) (node (lf 1144050111280234678) (lf 1098953083654127624) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 30238650343447) (lf 711654507528044572) (lf 9076870032243798425638) (lf 30238650343447)) (node (lf 8389107757) (lf 7527082313574408159256) (lf 8389107757) (lf 8389107757)) (node (lf 14967070931) (lf 1125988426656464904) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186097745982) (lf 1062926485121548300) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 999903581619609742) (lf 819749701120606252) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1671365) (lf 8855401011470265925660) (lf 1671365) (lf 1671365)) (node (lf 2105567) (lf 141301337702426) (lf 2105567) (lf 2105567)) (node (lf 3375389) (lf 1107963581577969678) (lf 3375389) (lf 3375389))) (node (node (lf 130304007577741) (lf 1144026463994478659) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 927833887450136616) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991998988336) (lf 1126030756914511905) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3408201) (lf 9224254824853300346902) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 4630814725) (lf 3473749) (lf 135247849357338) (lf 4630814725)) (node (lf 131404458745999) (lf 1135024762163740739) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448785) (lf 9298122875837170237480) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 675614712641273864) (lf 16577880275) (lf 16577880275))) (node (node (lf 927828394321764490) (lf 3539327) (lf 945863679390810148) (lf 927828394321764490)) (node (lf 1515577) (lf 783705504831881232) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 9371864823832450269238) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302006923448) (lf 6124958620587021942796) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1253401) (lf 756694358199435294) (lf 1126015363751493682) (lf 1253401)) (node (lf 12819292335) (lf 9298239960631389061144) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 78067741761550) (lf 14832804045) (lf 14832804045)) (node (lf 2105585) (lf 9224434963340837355532) (lf 2105585) (lf 2105585))) (node (node (lf 1368103) (lf 981880387217866798) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 783713201413275678) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16644964585) (lf 141303216980004) (lf 16644964585) (lf 16644964585)) (node (lf 3227943) (lf 9003083042754686468110) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106507) (lf 3539297) (lf 130849266090010) (lf 106507)) (node (lf 7583703081) (lf 1144052852273938499) (lf 7583703081) (lf 7583703081)) (node (lf 120410953392339) (lf 819749695013699628) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 945830694041632776) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697059465) (lf 918823943845543952) (lf 1108013059601661988) (lf 114908697059465)) (node (lf 12416622745) (lf 6198817661073102192664) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 9150666036628746534988) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 882782497342177292) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 954849988058832926) (lf 8707809066472044118084) (lf 6107144219)) (node (lf 401441) (lf 9371657643955939688476) (lf 401441) (lf 401441)) (node (lf 6375989279) (lf 88520752660502) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 945833992576516110) (lf 3547567) (lf 3547567))) (node (node (lf 89462576903014139050622984) (lf 100066497462326) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 100344827939109294114897932) (lf 963857187447832606) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 141303082745906) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359023) (lf 891795194289356822) (lf 3359023) (lf 3359023)))) (node (node (node (lf 95117487743115) (lf 3441009) (lf 1098993765584617498) (lf 95117487743115)) (node (lf 31339638579237) (lf 702640711539064848) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063486623812) (lf 9371864818334892130348) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905775538391) (lf 8560036922513145774088) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12147990675) (lf 819744752580083736) (lf 8781532975879558823974) (lf 12147990675)) (node (lf 8254808091) (lf 6715389545532692463640) (lf 8254808091) (lf 8254808091)) (node (lf 16711884953) (lf 88519813054472) (lf 16711884953) (lf 16711884953)) (node (lf 139104664395965) (lf 1098955282677268492) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52228882915351) (lf 92369916067880) (lf 8707908146763358076998) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 981870486714122268) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761945) (lf 91262015512602) (lf 761945) (lf 761945)) (node (lf 3211543) (lf 7305658328797149446158) (lf 3211543) (lf 3211543))) (node (node (lf 385035) (lf 131952334995528) (lf 385035) (lf 385035)) (node (lf 8707854109071898083468) (lf 9298239963929923944478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191861423) (lf 1126008766681628705) (lf 132507191861423) (lf 132507191861423)) (node (lf 3506497) (lf 891795194289471510) (lf 3506497) (lf 3506497)))) (node (node (node (lf 43432789794827) (lf 3539321) (lf 945847186716147748) (lf 43432789794827)) (node (lf 34638307680279) (lf 8855148803294062952464) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426781003847) (lf 819754093060210740) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 8560172030501967134728) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1252030385236410391) (lf 819744752848519196) (lf 945863679390810162) (lf 1252030385236410391)) (node (lf 16980091061) (lf 7822239225953552613400) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051474) (lf 76968028749836) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578889919) (lf 1125976880844259340) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270365) (lf 954857689941966892) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 9298140883638609985564) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 141303082745882) (lf 2105565) (lf 2105565)) (node (lf 3490077) (lf 8560172033800502018062) (lf 3490077) (lf 3490077))) (node (node (lf 129754184654988) (lf 1080977171206242382) (lf 129754184654988) (lf 129754184654988)) (node (lf 13893165199) (lf 1080956277062434856) (lf 13893165199) (lf 13893165199)) (node (lf 132507192107217) (lf 630578717038575624) (lf 132507192107217) (lf 132507192107217)) (node (lf 3539273) (lf 9076689879462610255894) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 548875) (lf 3440975) (lf 9076870023447705403414) (lf 548875)) (node (lf 3288719399) (lf 981901277938794580) (lf 3288719399) (lf 3288719399)) (node (lf 122609439662223) (lf 7896125290236420390952) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057856721) (lf 5534662808028219293704) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9961593105864873598986) (lf 3416479) (lf 1107976775717404708) (lf 9961593105864873598986)) (node (lf 65424633159703) (lf 7895963147455695224848) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 7896125296833490157620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554745) (lf 8560181037701221892104) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100615582834835) (lf 954852741669879836) (lf 1126007667169984562) (lf 100615582834835)) (node (lf 1564735) (lf 954846689523990552) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 88520081686540) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099734106334) (lf 9002893890470824935436) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319065) (lf 1116987276527599660) (lf 1319065) (lf 1319065)) (node (lf 1687751) (lf 7895963155152276619294) (lf 1687751) (lf 1687751)) (node (lf 1712289) (lf 141303753916442) (lf 1712289) (lf 1712289)) (node (lf 3473695) (lf 8560181040999756775438) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926016521) (lf 3359067) (lf 945847186716147738) (lf 40134926016521)) (node (lf 8781505959783715618958) (lf 1135026963804553306) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948559) (lf 7600842279266732589100) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 7305586267904576503816) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9346855575561) (lf 139648916504643) (lf 945864778902454308) (lf 9346855575561)) (node (lf 3825639465) (lf 1080943082922901520) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 1080976068271767624) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615707) (lf 8707502790911056789516) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330573028833030774792) (lf 783713201077731358) (lf 1108016358136594482) (lf 10330573028833030774792)) (node (lf 17114325151) (lf 6641539521041959993372) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 882794047180668942) (lf 16980353181) (lf 16980353181)) (node (lf 3227907) (lf 6124994650483552600078) (lf 3227907) (lf 3227907))) (node (node (lf 100617059377319) (lf 819754099167117364) (lf 100617059377319) (lf 100617059377319)) (node (lf 119860593524874) (lf 9297942726354516951070) (lf 119860593524874) (lf 119860593524874)) (node (lf 68727060930637) (lf 1062940778772611105) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408169) (lf 82466727739414) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1155211) (lf 3309923) (lf 945863679390810138) (lf 1155211)) (node (lf 16174686383) (lf 6420151563962208682000) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970819895442) (lf 918828887084433452) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1135043461982617780) (lf 882780298319003656) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 114910844559497) (lf 981863889644314640) (lf 882796790993535014) (lf 114910844559497)) (node (lf 9150418326558640242840) (lf 7895918115857467949080) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385289) (lf 9150666041026793046100) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 1071933684510310412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 1080953531370700830) (lf 9076861041537218084932) (lf 1286173)) (node (lf 1564849) (lf 8043537106642709839900) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 891801246972297238) (lf 14967070879) (lf 14967070879)) (node (lf 3162383) (lf 747675606019506190) (lf 3162383) (lf 3162383))) (node (node (lf 128104447402121) (lf 981884785264377910) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480325) (lf 7896134291938117009438) (lf 15906480325) (lf 15906480325)) (node (lf 1135039063399170220) (lf 141303753916466) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3309875) (lf 1107967979624366102) (lf 3309875) (lf 3309875)))) (node (node (node (lf 112711552868493) (lf 3277173) (lf 1099008059235991578) (lf 112711552868493)) (node (lf 11363716799950966136882) (lf 9371648630159615164432) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134705007206611) (lf 8043744281021662281772) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310421719) (lf 9224119709167897591816) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14295670941) (lf 963859940656201752) (lf 8781596026274342125606) (lf 14295670941)) (node (lf 499757) (lf 783709902878392344) (lf 499757) (lf 499757)) (node (lf 12765696389844770185298) (lf 882794046778015752) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445872513899808129212) (lf 8560036924712169029644) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614550798350) (lf 981877088682983464) (lf 8781695129655400267858) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 9298077833243826683932) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 107762944606234) (lf 729121) (lf 729121)) (node (lf 3375385) (lf 882783596854001678) (lf 3375385) (lf 3375385))) (node (node (lf 4094009381) (lf 954875282128011340) (lf 4094009381) (lf 4094009381)) (node (lf 12322848423588720590862) (lf 7527055300772736909352) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139654017433774) (lf 1108013059601661985) (lf 139654017433774) (lf 139654017433774)) (node (lf 3342661) (lf 1098960780235522070) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335443) (lf 3195219) (lf 107756703219738) (lf 1335443)) (node (lf 7449600047) (lf 1144030864524427348) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 9298086847040151207976) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 639585917232857096) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 96217938927759) (lf 3539325) (lf 115454224252964) (lf 96217938927759)) (node (lf 135801968320663) (lf 774698305577123856) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 9371909858729212428340) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641238745) (lf 8707908112678497615880) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100615985488019) (lf 981870486714081308) (lf 1071965570347876402) (lf 100615985488019)) (node (lf 1040447) (lf 1134990677303164952) (lf 1040447) (lf 1040447)) (node (lf 8389369933) (lf 1157554856002420748) (lf 8389369933) (lf 8389369933)) (node (lf 1056895) (lf 8707754992490189996044) (lf 1056895) (lf 1056895))) (node (node (lf 24741763391493) (lf 810743601377476654) (lf 24741763391493) (lf 24741763391493)) (node (lf 40136939708425) (lf 774706002158518302) (lf 40136939708425) (lf 40136939708425)) (node (lf 1982626) (lf 3355738145) (lf 1982626) (lf 1982626)) (node (lf 3195173) (lf 9076743918260092289038) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10201727113) (lf 3318163) (lf 1107976775717404698) (lf 10201727113)) (node (lf 3288719401) (lf 1117024657037197379) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 7600869300864496861228) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028083) (lf 9076473698983914684424) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072140) (lf 734173610343907344) (lf 1107994367903711268) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 6346382606463792283672) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 963886874261880904) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067229403) (lf 675616911664529420) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 119307280507017) (lf 819741998096760862) (lf 8560181070686570725444) (lf 119307280507017)) (node (lf 1056831) (lf 7600770212876601507868) (lf 1056831) (lf 1056831)) (node (lf 6376087631) (lf 1044913185855119374) (lf 6376087631) (lf 6376087631)) (node (lf 3293443) (lf 8781325797102559870990) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 954862087988478004) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 819741998432305182) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868428) (lf 108856349179937) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3522857) (lf 1062931982679490582) (lf 3522857) (lf 3522857)))) (node (node (node (lf 24740957921293) (lf 3162479) (lf 1126007667169984538) (lf 24740957921293)) (node (lf 11879653521) (lf 7895891089861657165840) (lf 11879653521) (lf 11879653521)) (node (lf 64327403610195) (lf 1080958476085690412) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440148023) (lf 1071931485487136776) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252833928) (lf 1144003925214478352) (lf 1062940778772709414) (lf 7674638256168252833928)) (node (lf 8254890011) (lf 9297870665461944008728) (lf 8254890011) (lf 8254890011)) (node (lf 5973286937) (lf 88520082333708) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245789) (lf 747674506507878412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 1134993975838007326) (lf 9224444001326417690692) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 9297933718055750565916) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 1071945232067444758) (lf 17114587343) (lf 17114587343)) (node (lf 3326223) (lf 945833992576598030) (lf 3326223) (lf 3326223))) (node (node (lf 1044936280432255142) (lf 1135007169977540662) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 15906480269) (lf 9298086841542593069086) (lf 15906480269) (lf 15906480269)) (node (lf 62129856700463) (lf 945863684692525124) (lf 62129856700463) (lf 62129856700463)) (node (lf 3359031) (lf 7305658333195195957270) (lf 3359031) (lf 3359031)))) (node (node (node (lf 918828891648401546) (lf 3277175) (lf 1126030756914511898) (lf 918828891648401546)) (node (lf 134153036562613) (lf 6641539514444890226704) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564368581) (lf 9150666019036560490540) (lf 14564368581) (lf 14564368581)) (node (lf 1144050661371822262) (lf 1044909887320375304) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 116560313417874) (lf 1144003925751349272) (lf 8781695105466144456742) (lf 116560313417874)) (node (lf 4094074909) (lf 9297942723055982067736) (lf 4094074909) (lf 4094074909)) (node (lf 14832853203) (lf 1044923633363648520) (lf 14832853203) (lf 14832853203)) (node (lf 69826975227999) (lf 891789696731332620) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 855771900802154638) (lf 1144006675268616232) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11953868501719538221060) (lf 8855392004271011168284) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1827037) (lf 141300532297754) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 1062927584633176078) (lf 3490073) (lf 3490073))) (node (node (lf 7315234829) (lf 1117004868713644108) (lf 7315234829) (lf 7315234829)) (node (lf 16040730831) (lf 9371756729744811786280) (lf 16040730831) (lf 16040730831)) (node (lf 62129722695729) (lf 1157560360003092588) (lf 62129722695729) (lf 62129722695729)) (node (lf 3260743) (lf 7748515298953851863062) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 4630585349) (lf 3342675) (lf 129749620129818) (lf 4630585349)) (node (lf 131403519221903) (lf 1080981569252753494) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465169) (lf 9371900844932887904296) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 8707502788712033533960) (lf 16846332147) (lf 16846332147))) (node (node (lf 113810124955787) (lf 3441023) (lf 134148203626532) (lf 113810124955787)) (node (lf 1107986675685179542) (lf 9150359758868735950864) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804250415303) (lf 963870381587365942) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 9003083039456151584776) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 963870386017198226) (lf 1134996726765027356) (lf 1062964968028782642) (lf 963870386017198226)) (node (lf 4228243487) (lf 8855392002071987912728) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 78067540377614) (lf 14832853197) (lf 14832853197)) (node (lf 2105599) (lf 9076842996352382992396) (lf 2105599) (lf 2105599))) (node (node (lf 1315075283132653572) (lf 927837191689322542) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 57729259970569) (lf 7895981169550786134046) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 107756703219745) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326245) (lf 9003056021156922195982) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1138699) (lf 3473761) (lf 115454224252954) (lf 1138699)) (node (lf 3288702993) (lf 1135043453861691459) (lf 3288702993) (lf 3288702993)) (node (lf 1522263958689046594) (lf 8855247897879028072492) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104933028053) (lf 74770146344968) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 97316511015053) (lf 810737552788455440) (lf 1126015363751493668) (lf 97316511015053)) (node (lf 12416639129) (lf 8043483061248158040088) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 1135039055815114824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139654890217690) (lf 76968230076428) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 7969822190145161576584) (lf 918821190502998046) (lf 9076689904751377694788) (lf 7969822190145161576584)) (node (lf 466993) (lf 8855148809891132719132) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 1107974028549603342) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 78068681228302) (lf 3449251) (lf 3449251))) (node (node (lf 57727649128487) (lf 1135006073083625524) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802504260) (lf 9297978755151535980574) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104396091597) (lf 115459526115378) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309867) (lf 1125982378402201622) (lf 3309867) (lf 3309867)))) (node (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 1107994367903711258) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 6198808649475800924176) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 7896125292435443646508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1684412239320891446) (lf 747672308289945608) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10537345171) (lf 774708756306296856) (lf 1125991174495420454) (lf 10537345171)) (node (lf 8254906395) (lf 7895963151853741735960) (lf 8254906395) (lf 8254906395)) (node (lf 14564384921) (lf 630578723279699976) (lf 14564384921) (lf 14564384921)) (node (lf 139105067049149) (lf 1044912086343516172) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 990895282853224588) (lf 783718705078321192) (lf 9002956972751445442630) (lf 990895282853224588)) (node (lf 2105529) (lf 927827290380369948) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 2416189466) (lf 778329) (lf 778329)) (node (lf 3457297) (lf 1107963581577854990) (lf 3457297) (lf 3457297))) (node (node (lf 385069) (lf 116559171977288) (lf 385069) (lf 385069)) (node (lf 121509793800333) (lf 9298140884738121613342) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648386740299874350) (lf 945864784204152902) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3408193) (lf 9002758787979561713686) (lf 3408193) (lf 3408193)))) (node (node (node (lf 25840603766799) (lf 3449251) (lf 91262820859940) (lf 25840603766799)) (node (lf 65424767508519) (lf 7822131135164449013776) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 1080959575597318190) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 1107960283043086344) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 756694358065217564) (lf 9224443984833743274022) (lf 47830836387863)) (node (lf 8389107741) (lf 7822230218754297856024) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 639588115115261964) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711701987074490430) (lf 1071933684510507020) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8191210140627843072142) (lf 94568939323436) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1736901) (lf 9298122869240100470812) (lf 1736901) (lf 1736901)) (node (lf 1826977) (lf 127554154201114) (lf 1826977) (lf 1826977)) (node (lf 3391773) (lf 1125977980355887118) (lf 3391773) (lf 3391773))) (node (node (lf 130304812884109) (lf 954876381639639118) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 954855485617012776) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991730552880) (lf 1108019656671526945) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3424585) (lf 7748524306153106620438) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1122313) (lf 3539285) (lf 137447141048346) (lf 1122313)) (node (lf 855780697969049742) (lf 1144031964036055126) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965257) (lf 9371909852132142661672) (lf 7583965257) (lf 7583965257)) (node (lf 16846315731) (lf 675614713312362504) (lf 16846315731) (lf 16846315731))) (node (node (lf 927837190414786698) (lf 94568939282476) (lf 1044942872669356068) (lf 927837190414786698)) (node (lf 3825655861) (lf 927820693310603280) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068499) (lf 9371900852629469298742) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854496202495295672) (lf 639588116256112652) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10330428900450345598984) (lf 756691603313459230) (lf 1108013059601662002) (lf 10330428900450345598984)) (node (lf 12819292319) (lf 9372062965723380514840) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 78073982910478) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 9076870017950147264524) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 1080959579020197934) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698537165) (lf 7600842271570151194654) (lf 14698537165) (lf 14698537165)) (node (lf 136355549880488) (lf 135247849357345) (lf 136355549880488) (lf 136355549880488)) (node (lf 3260711) (lf 9076870019049658892302) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1812062219) (lf 3162467) (lf 134148203626522) (lf 1812062219)) (node (lf 7583703057) (lf 5756068777307456864272) (lf 7583703057) (lf 7583703057)) (node (lf 133605092925651) (lf 7527091331768779194412) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863572) (lf 1044909887320178696) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114910844559503) (lf 927831143100301328) (lf 1126029657402867748) (lf 114910844559503)) (node (lf 16711622837) (lf 6346391613663047041048) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 9298276018015710412876) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084845) (lf 891789696731136012) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2080595979) (lf 963859941058854942) (lf 8781596042767016542276) (lf 2080595979)) (node (lf 1056817) (lf 756690504137375772) (lf 1056817) (lf 1056817)) (node (lf 8523603999) (lf 747686058896179222) (lf 8523603999) (lf 8523603999)) (node (lf 3383707) (lf 1071934784021938190) (lf 3383707) (lf 3383707))) (node (node (lf 89464347826477860678582308) (lf 918834390481076278) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14027432133) (lf 981871586225750046) (lf 14027432133) (lf 14027432133)) (node (lf 138554573168844) (lf 130852689133618) (lf 138554573168844) (lf 138554573168844)) (node (lf 3522863) (lf 945838390623109142) (lf 3522863) (lf 3522863)))) (node (node (node (lf 112709673787531) (lf 3457393) (lf 1108000964973576218) (lf 112709673787531)) (node (lf 33538661834789) (lf 7600761199080276983824) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262711230532) (lf 8043708252224643252268) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775538359) (lf 8707610875103090622472) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14295474323) (lf 89620398800920) (lf 9076680881059448520742) (lf 14295474323)) (node (lf 1007643) (lf 7822194189957278826520) (lf 1007643) (lf 1007643)) (node (lf 1117012018962530456) (lf 74769206878216) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 139104127525053) (lf 1107962482066227212) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 34636696870927) (lf 918826693899681832) (lf 8781695123058330501190) (lf 34636696870927)) (node (lf 565315) (lf 1080949679992668188) (lf 565315) (lf 565315)) (node (lf 761937) (lf 91270269943834) (lf 761937) (lf 761937)) (node (lf 3227927) (lf 7748380186566983991310) (lf 3227927) (lf 3227927))) (node (node (lf 163830319906826) (lf 136350381572168) (lf 163830319906826) (lf 163830319906826)) (node (lf 1695823) (lf 9298275992726942973982) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 1044950573076250706) (lf 140203773255855) (lf 140203773255855)) (node (lf 3522881) (lf 945838390623223830) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43433863667727) (lf 3187075) (lf 1044926379994693668) (lf 43433863667727)) (node (lf 65425170161715) (lf 9150296708473952649232) (lf 65425170161715) (lf 65425170161715)) (node (lf 47834326425623) (lf 7896026217641687826484) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 8781532959386884407304) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1252047977422454807) (lf 819740898585133084) (lf 1044942872669356082) (lf 1252047977422454807)) (node (lf 12684992669) (lf 7896026202248525037592) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 88520081489932) (lf 1810525) (lf 1810525)) (node (lf 140204578824415) (lf 7748515293456293724172) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 270361) (lf 963864889196724268) (lf 270361) (lf 270361)) (node (lf 1468216364308684866) (lf 9371927859933582409756) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1810593) (lf 130852689133594) (lf 1810593) (lf 1810593)) (node (lf 3522845) (lf 8781532962685419290638) (lf 3522845) (lf 3522845))) (node (node (lf 1062952877965025420) (lf 1117005968225271886) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040845519) (lf 1134999473396187176) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 6124949611188743929864) (lf 132507192107185) (lf 132507192107185)) (node (lf 3391821) (lf 9076743922658138800150) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 141841429250052) (lf 3457359) (lf 9076897045045469675542) (lf 141841429250052)) (node (lf 3288719375) (lf 1080980469741125716) (lf 3288719375) (lf 3288719375)) (node (lf 131405532684431) (lf 8043699242826365239336) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057660081) (lf 639585915622244360) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87420906365067) (lf 3441021) (lf 1125991174495322148) (lf 87420906365067)) (node (lf 93696104730989123407855638) (lf 9297915697060171284496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 9371864822732938641460) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775456473) (lf 8781541966586139164680) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100615985504407) (lf 963859940924637212) (lf 945864778902454322) (lf 100615985504407)) (node (lf 516151) (lf 963853888912949272) (lf 516151) (lf 516151)) (node (lf 6241820749) (lf 882782497342234636) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 9076680866765797359628) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319057) (lf 1135001675037114412) (lf 1319057) (lf 1319057)) (node (lf 1753287) (lf 8043537107742221467678) (lf 1753287) (lf 1753287)) (node (lf 9445732885817342951584) (lf 137449758998554) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490079) (lf 8781541969884674048014) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 1062940778772611098) (lf 40134926082057)) (node (lf 1071961176664227982) (lf 1144034163059310682) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448465) (lf 6715425585324827770924) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 7748308125674411048968) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898509) (lf 734170311808974864) (lf 1044943972181000228) (lf 44531361898509)) (node (lf 3825639449) (lf 8855391997673941401616) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 1135019264605519944) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523833435) (lf 8781289767206029213708) (lf 8523833435) (lf 8523833435))) (node (node (lf 10268893321) (lf 810737553727979550) (lf 1126030756914511922) (lf 10268893321)) (node (lf 1144019320927797406) (lf 6715326497336932417564) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9298154428528259072156) (lf 891790796242821134) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3252619) (lf 675618012786769934) (lf 3252619) (lf 3252619))) (node (node (lf 95668787273890) (lf 98966985834548) (lf 95668787273890) (lf 95668787273890)) (node (lf 13826097290) (lf 6715425577628246376478) (lf 13826097290) (lf 13826097290)) (node (lf 68727060930605) (lf 1071947978161569825) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424553) (lf 882787994900316182) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1171595) (lf 3342691) (lf 1062957271447273498) (lf 1171595)) (node (lf 11879686313) (lf 6641512492847125954576) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954113170) (lf 954857684640268332) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2023543) (lf 891787497707962376) (lf 2023543) (lf 2023543))) (node (node (lf 7674566190327676371080) (lf 1080953530431176720) (lf 891803990382493734) (lf 7674566190327676371080)) (node (lf 499763) (lf 8043492068447412797464) (lf 499763) (lf 499763)) (node (lf 8120901717) (lf 9298239993616737894484) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 1098955282677186572) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069837) (lf 1116982328389730334) (lf 9224434994127162933316) (lf 51129237069837)) (node (lf 1564833) (lf 9297915703657241051164) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 945838390623084566) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 78068681310222) (lf 3244303) (lf 3244303))) (node (node (lf 128104984289417) (lf 1080963977066709046) (lf 128104984289417) (lf 128104984289417)) (node (lf 13758931085) (lf 8043708244528061857822) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 137449758998578) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 1125982378402283542) (lf 3326259) (lf 3326259)))) (node (node (node (lf 112711552966797) (lf 3309941) (lf 1126029657402867738) (lf 112711552966797)) (node (lf 11363716799950966136868) (lf 6198817656675055681552) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704470319301) (lf 9371909854331165917228) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421687) (lf 882780298319118344) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 98966516727954) (lf 1080953530968047640) (lf 9076743931454231822374) (lf 98966516727954)) (node (lf 499741) (lf 7600842268271616311320) (lf 499741) (lf 499741)) (node (lf 12765570287955625000986) (lf 891801246032773128) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 9445872510601273245884) (lf 8707610877302113878028) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 86441664369572614550765582) (lf 1080956280485314600) (lf 9076870068527682142312) (lf 86441664369572614550765582)) (node (lf 42336097181701) (lf 8043708243428550230044) (lf 42336097181701) (lf 42336097181701)) (node (lf 1056849) (lf 108856349040666) (lf 1056849) (lf 1056849)) (node (lf 3408153) (lf 891790796242960398) (lf 3408153) (lf 3408153))) (node (node (lf 3020201997) (lf 963882481382768716) (lf 3020201997) (lf 3020201997)) (node (lf 12322920488879407095822) (lf 810740296735686696) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1974385) (lf 1157560359734657128) (lf 1974385) (lf 1974385)) (node (lf 3162439) (lf 1107967979624480790) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 10872832138) (lf 3227987) (lf 108856349065242) (lf 10872832138)) (node (lf 7449468943) (lf 1144030862041055299) (lf 7449468943) (lf 7449468943)) (node (lf 5436465229) (lf 7896161319033439420456) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464106941382832) (lf 7231763262812585050120) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 113810124972175) (lf 3359103) (lf 127550328553508) (lf 113810124972175)) (node (lf 855785096552431766) (lf 7895981161854204739600) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441748167) (lf 9371927873127721943092) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238713) (lf 8781695088973470040072) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 118209782210711) (lf 1080953531236483100) (lf 1098987168514752562) (lf 118209782210711)) (node (lf 4228309039) (lf 7822347312344609701912) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1107974028415385612) (lf 6241755165) (lf 6241755165)) (node (lf 1056893) (lf 8781541968785162420236) (lf 1056893) (lf 1056893))) (node (node (lf 29139809902597) (lf 819750800632234030) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729796874311) (lf 7527046288075924013086) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 10804936740) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 9224317870850037137422) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11275468937) (lf 3375457) (lf 1125991174495322138) (lf 11275468937)) (node (lf 3288719377) (lf 1135039058432458864) (lf 3288719377) (lf 3288719377)) (node (lf 1080978823360118928) (lf 7822230229749414133804) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 139104664576213) (lf 9224047651573859532808) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072136) (lf 756694357259911184) (lf 1126008766681628708) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 6420169582758764707864) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 1080980466318344264) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578857179) (lf 675616912335618060) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 119309428007063) (lf 89620801454110) (lf 8707755023276515573828) (lf 119309428007063)) (node (lf 499769) (lf 7822131141761518780444) (lf 499769) (lf 499769)) (node (lf 8523604059) (lf 1062927584633036814) (lf 8523604059) (lf 8523604059)) (node (lf 3318163) (lf 9076473702282449567758) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663461) (lf 963869287243235380) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 7600878300367170224158) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639378441600868396) (lf 108862456250418) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3162411) (lf 1071939182068449302) (lf 3162411) (lf 3162411)))) (node (node (node (lf 42333143965709) (lf 3211631) (lf 945864778902454298) (lf 42333143965709)) (node (lf 16174686377) (lf 8043465042451602014224) (lf 16174686377) (lf 16174686377)) (node (lf 51132995625029) (lf 1116987273641525292) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975031351) (lf 1098953083654012936) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237139) (lf 734172511369134104) (lf 1071947978161668134) (lf 1237139)) (node (lf 516147) (lf 9371657641756916432920) (lf 516147) (lf 516147)) (node (lf 8120901657) (lf 88520216551438) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 76969169682444) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164998020239958028) (lf 1144003926154002462) (lf 9224480030123436720196) (lf 10478164998020239958028)) (node (lf 2105533) (lf 8043564128240474112028) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 1098966829831716886) (lf 14966972575) (lf 14966972575)) (node (lf 3375377) (lf 1044913185855143950) (lf 3375377) (lf 3375377))) (node (node (lf 1044931881915957384) (lf 1144014371850010678) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323589) (lf 8043744273325080887326) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438094895) (lf 945863682545041476) (lf 69826438094895) (lf 69826438094895)) (node (lf 3391803) (lf 7748380190965030502422) (lf 3391803) (lf 3391803)))) (node (node (node (lf 918828892453707914) (lf 3375481) (lf 1108019656671526938) (lf 918828892453707914)) (node (lf 1499191) (lf 711647910793822224) (lf 1499191) (lf 1499191)) (node (lf 16443449557) (lf 7600878309163263246382) (lf 16443449557) (lf 16443449557)) (node (lf 1117028513516011702) (lf 1062924286098292744) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 116560313417880) (lf 1143997876692082712) (lf 9076843010646034153510) (lf 116560313417880)) (node (lf 8389107765) (lf 6715425574329711493144) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139091) (lf 1071945231127920648) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634747966) (lf 945832893065084940) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 999887088878010510) (lf 783720904101576748) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 11953868503918561476612) (lf 9298113862040845713436) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1827033) (lf 115454224113690) (lf 1827033) (lf 1827033)) (node (lf 3522841) (lf 1071934784022134798) (lf 3522841) (lf 3522841))) (node (node (lf 59926403915789) (lf 1135019267223158860) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448463) (lf 819747495990444072) (lf 14027448463) (lf 14027448463)) (node (lf 111225898279995991999184976) (lf 1126029660020228204) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3293511) (lf 8781532967083465801750) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 2483134469) (lf 3391829) (lf 130849265975322) (lf 2483134469)) (node (lf 131404458746023) (lf 1117010366271782998) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448841) (lf 8043744278822639026216) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 8781289765007005958152) (lf 16443662547) (lf 16443662547))) (node (node (lf 113811198828687) (lf 3473791) (lf 135247849472036) (lf 113811198828687)) (node (lf 9076653869361651826838) (lf 9297933711458680799248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 981884780365283382) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812360888) (lf 639588114645499916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 963870386419859607) (lf 1144003926019784732) (lf 1071972167417741362) (lf 963870386419859607)) (node (lf 8523341871) (lf 9298113859841822457880) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 88520215707662) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 8781713105571002810380) (lf 2105597) (lf 2105597))) (node (node (lf 1315079681179164676) (lf 954858789453594670) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 99135164195684672269221896) (lf 8043555122140730982430) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 115454224138273) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162407) (lf 9076842997451894620174) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006739467) (lf 3490145) (lf 127550328553498) (lf 1006739467)) (node (lf 7583703085) (lf 1144050655733727352) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157712302146) (lf 9150395803058917769260) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028021) (lf 882780298318921736) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697059469) (lf 819744752043212816) (lf 1062977062656868388) (lf 114908697059469)) (node (lf 16711622839) (lf 9297861658262689251352) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 8043735291414593568844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138555311407322) (lf 747674506507796492) (lf 138555311407322) (lf 138555311407322))) (node (node (lf 2080612379) (lf 927831144039825438) (lf 9224263857341322543172) (lf 2080612379)) (node (lf 466977) (lf 9150296715071022415900) (lf 466977) (lf 466977)) (node (lf 6376054815) (lf 88520752578582) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 882783596853805070) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241161) (lf 1144013272338382900) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249052440094493409292) (lf 927828389891997726) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 139104396091565) (lf 141301337702450) (lf 139104396091565) (lf 139104396091565)) (node (lf 3326251) (lf 747680004066017302) (lf 3326251) (lf 3326251)))) (node (node (node (lf 81000834017453136196747268) (lf 3375473) (lf 1126008766681628698) (lf 81000834017453136196747268)) (node (lf 168228903354419) (lf 6346382602065745772560) (lf 168228903354419) (lf 168228903354419)) (node (lf 12544200349672429731908) (lf 8043699245025388494892) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1684415537855774774) (lf 7231871349203642138632) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12147957907) (lf 783715955561054232) (lf 7748515307749944885286) (lf 12147957907)) (node (lf 417819) (lf 9371702677753190219800) (lf 417819) (lf 417819)) (node (lf 16711885013) (lf 725157614459142152) (lf 16711885013) (lf 16711885013)) (node (lf 139104664527069) (lf 1062926485121433612) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1302559) (lf 810740302842593320) (lf 9076743949046417866822) (lf 1302559)) (node (lf 1450145) (lf 954848888547246108) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 10804822042) (lf 778321) (lf 778321)) (node (lf 3490065) (lf 747675606824828942) (lf 3490065) (lf 3490065))) (node (node (lf 3154485259) (lf 117658683621448) (lf 3154485259) (lf 3154485259)) (node (lf 130305886822541) (lf 9371927861033094037534) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735759) (lf 1044943976006484038) (lf 140203907735759) (lf 140203907735759)) (node (lf 3440961) (lf 9076545764274534137878) (lf 3440961) (lf 3440961)))) (node (node (node (lf 43432789811215) (lf 3473785) (lf 882796790993436708) (lf 43432789811215)) (node (lf 65424767508503) (lf 7895918111459421437968) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 9298239972726016966702) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 1125974681821003784) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832447000599) (lf 774708756574732316) (lf 9076897053841562697766) (lf 47832447000599)) (node (lf 12685058221) (lf 7896017195049270280216) (lf 12685058221) (lf 12685058221)) (node (lf 16846151899) (lf 675616912134291468) (lf 16846151899) (lf 16846151899)) (node (lf 140204578889967) (lf 1098955282677383180) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1318945) (lf 918828892922937388) (lf 1318945) (lf 1318945)) (node (lf 14228750533) (lf 8855419025868775440412) (lf 14228750533) (lf 14228750533)) (node (lf 1810649) (lf 141302814277658) (lf 1810649) (lf 1810649)) (node (lf 3440925) (lf 7305793436785970806798) (lf 3440925) (lf 3440925))) (node (node (lf 103365905588364) (lf 963883580894396494) (lf 103365905588364) (lf 103365905588364)) (node (lf 14966972615) (lf 963862685005971496) (lf 14966972615) (lf 14966972615)) (node (lf 111225898279994892218925104) (lf 1126035157578367094) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3457353) (lf 8560181045397803286550) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 13745036271621) (lf 3359063) (lf 91262820859930) (lf 13745036271621)) (node (lf 1071961176731410598) (lf 1144031961552699459) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436416017) (lf 9371927866530652176424) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 6124994647185017716744) (lf 2007157) (lf 2007157))) (node (node (lf 927837191354318991) (lf 95668450910254) (lf 1071964470836232228) (lf 927837191354318991)) (node (lf 3825655849) (lf 954842291477479440) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631447) (lf 8043744286519220420662) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056315) (lf 7231763265011608305676) (lf 2056315) (lf 2056315))) (node (node (lf 10330573015638421454856) (lf 774708756708950046) (lf 1126027458379579442) (lf 10330573015638421454856)) (node (lf 17114325175) (lf 6198817663272125448220) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 747675612126429198) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 9224470992137856385036) (lf 3187075) (lf 3187075))) (node (node (lf 161631296618535) (lf 1116988376039227438) (lf 161631296618535) (lf 161631296618535)) (node (lf 13893214347) (lf 8043564129339985739806) (lf 13893214347) (lf 13893214347)) (node (lf 16108036264) (lf 141303753916452) (lf 16108036264) (lf 16108036264)) (node (lf 3309863) (lf 9224443971639603740686) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122891) (lf 3195235) (lf 135247849472026) (lf 122891)) (node (lf 11879702701) (lf 5829855753602429288464) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970954121427) (lf 7822239236948668891180) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1135043461982863540) (lf 1125974681820807176) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 97316510998665) (lf 954852740864573456) (lf 1108016358136594468) (lf 97316510998665)) (node (lf 12416524441) (lf 6420178589958019465240) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 8855392031758801862734) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366109) (lf 945832893064888332) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107160603) (lf 963857187447791646) (lf 9002956971651933814852) (lf 6107160603)) (node (lf 96718788214909369626001440) (lf 7600815248872875294748) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 88520752775190) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 1098956382188814350) (lf 3178765) (lf 3178765))) (node (node (lf 89464347826477860678582280) (lf 927841589735833654) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15906513101) (lf 1080950779504295966) (lf 15906513101) (lf 15906513101)) (node (lf 138554573168812) (lf 141303216980018) (lf 138554573168812) (lf 138554573168812)) (node (lf 3162419) (lf 1044917583901655062) (lf 3162419) (lf 3162419)))) (node (node (node (lf 95118293049483) (lf 3482023) (lf 1126015363751493658) (lf 95118293049483)) (node (lf 64325524299827) (lf 7822122127965194256400) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311307530437) (lf 7896161321232462676012) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672215) (lf 8781397851398063046664) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12147990681) (lf 918823944382414872) (lf 9224254833649393369126) (lf 12147990681)) (node (lf 11585104751533025017882) (lf 7895981166252251250712) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 1794139) (lf 747672307484598280) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 1125976880844144652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52228882915343) (lf 927833893154439208) (lf 9003056051943247773766) (lf 52228882915343)) (node (lf 581699) (lf 1134992876326420508) (lf 581699) (lf 581699)) (node (lf 1056861) (lf 91268122460186) (lf 1056861) (lf 1056861)) (node (lf 3277079) (lf 8560036925811680657422) (lf 3277079) (lf 3277079))) (node (node (lf 1417261) (lf 138549404860488) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 9372080983420424912926) (lf 52232104501263) (lf 52232104501263)) (node (lf 139654084813006) (lf 1071972170840522834) (lf 139654084813006) (lf 139654084813006)) (node (lf 3547567) (lf 1044917583901769750) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9961448981879765196810) (lf 3219847) (lf 1062940778772611108) (lf 9961448981879765196810)) (node (lf 30239992635415) (lf 9297870661063897497616) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 9371765743541136310324) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955257345633878072) (lf 9002893888271801679880) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1252047979033067543) (lf 89620667236380) (lf 1062957271447273522) (lf 1252047979033067543)) (node (lf 16980091053) (lf 8043600154838469885976) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 76968230133772) (lf 6241869909) (lf 6241869909)) (node (lf 140204578824383) (lf 8560172032700990390284) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 270353) (lf 981879287706239020) (lf 270353) (lf 270353)) (node (lf 1468220762355195970) (lf 9298239962830412316700) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1777873) (lf 134151224066074) (lf 1777873) (lf 1777873)) (node (lf 3359007) (lf 9002893891570336563214) (lf 3359007) (lf 3359007))) (node (node (lf 129754989961356) (lf 1135020366734786638) (lf 129754989961356) (lf 129754989961356)) (node (lf 14966972559) (lf 1144006672785145896) (lf 14966972559) (lf 14966972559)) (node (lf 132507192074449) (lf 630578717978099720) (lf 132507192074449) (lf 132507192074449)) (node (lf 3440973) (lf 8781695096670051434518) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p39605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46be2c480070e5a211243fc35f07021fa600387e910fe1c82395c72b0871213e43f884ea2f346bc0d14ca780ee01e45cf4ca58b1245e41be4c45994e31142d38ca4a30f05640428007230e1d1a951c17b05560492939c12507321dbe939876ea543008c11a804d245118be317858ca53f1c4c11d85950bed4a7612480c8a537150c38552998a9212ba098c13101d54a5e216825101954a5618086e48beb1c4c2fa5293830a04240ba5291846217ca947c717057a18dc34c528d85ea1b1a945c599005d0eee1b28417077549162b5924502cd0e5e2628365072d4a260bd82e70276052a943c4c301ea04820a7c17f009e143c0a7528582f60bc4026814ea5071c3c28486270d914a0630b80d108d6111293fc2af099e1d562b5875502410e9602283a4a4fb00a404c527b8c321aca93cc7990341211e4238588a4ef0ab40e05275878e011403547598eb249ce3ef87faa47f142c91f527190c21d5e41c8756a4df08f421080aca4db11cc1ba526b879a07e2924c51124923664364526182fa0abc267812124a219fa6e4c51105ea1b240a58d9991161dee41c877a9b130d746cc4d638c2616325bed26116fa04fc59d47899ac60b7416b8dc88e771cec3c44d639b120b646b152698b260ab4933d1bd0bed498609d813717ad1dd60bd87748e6b1cd49305265898e05ec1578775824a1dd40a5473d82f613ac412873d0ee6052a931c6a509d5498640c8458a4bf0bd4288925d82f6053a3d4c85f0f5148fe0be923ea4b70cfc09187d70ed321d43b452598fae0cfa92bc04523291ee63dc88850ea148a60be9228a4ab1da443a87528f9b22443e651f1a3e20532929c2af0cf60494928c8790edb20e43b6524f846217da926c047001d492e0858134a4930bd40a7524781a2110a912c62324491ce639c817d0eda0492922c77f105d490e2b587558ed221d441947378e6e1d52920c8570eff22443bf471f8e3e1e2a91fc1250eea053a3e0c7c110d321fc434523da31e095a3f0c7e106d91c7e38f883c8e531ca400347cb8f96099291dc127019e045291cc59b039948de072863ca46b1cec3ac5233a2f21622918c279237d48be3f0836e907b20f42c447758eea22143b3485d8e6e2172916c8770fef217c3fb522b8fea21d442d47ad8e761eb206bc0d7001d48a605887530e6a1da409247e7a3061f9a913c23d084217da912c2ef0d91488e4388883910a220a3f1c82d0fc51f2e3e58875110d488639d876e9b330dac3f0c5890fc221f441e4d0d9a1a079c6cc48118872001c40888530e51487e3cc81a2a43b1c542a68586a43714640aa52198b321a7290bc5050a56483a90ac24703952d3617482e51699484e260871105460c3c3269211867e19f443987d6a41f47c40a7520d873a01b28f5c56b23d61172905c70d09fe1a9c903c56b240e1bc2904c56b238a481e447882ea3fb060c28c91fca40b0c6c12081a50439480e18d91f4a2db0d441a1916ca40318542c651ff808a003a8fec5410b0d15ce2b9857506b5184638d8610a2e7144c28a83768fab1f5419f4c718b1245cc0ee4bb78bd2174a5cdcbb700f201dc5cd4bb7976e01d463851e7a3ce0cfa8fdc189039505be0c0816ea3f318643354b1d8e1a1c4458e51f78e7620ea8fac1a5051d47ce2e3822290e71cd443951f18ad61dd44428830a3db13fc29591ec84c70c1c13151ef8306148c0338154a3db12f4219856b08ae47ae4188817910a205a41bc739106e15aa8f4c29d0c9e0cfc8e291e78fa6223e448888e8eb721fc3ad51e5839606ae0c481aa84c70b8c14e8255067e479413147c9910a1f228f2c7c9110a1f523b8c86b0ee1478e239826ca3c3091c17b81f6a3bf21d43e551dd8c3216328edc2f704d9476615c80e6a3af06242c651d585ee091c1ad51d3808a01a20b6c18102d947463bd833f0e721f6a8e7c6ff0bc904d60c28134a3870bd48e151cd810a1e6e3cd91cb90d61d1a8e4c6f70ce5471e068800e8deb1c3429c86f4a38b1c3437a51c38e1e144419f814f0faa47064428774a37f1c4c2fa91bd867e217442f87d8903f186c22348139122207a401c8570e5f2244401462b902618ac3978866a3771ebc424c87d109146e60ee87af0e3e21242d951b78f32067a41fc83f0b111e763ce875f90a61d7a3f7c82d0fdd1c963928006a36b46243cb47b7824e12da399c7330f6d46ce3da91b1800e1cb6397872c8f431ccc3d051af8f420e0439987f08e471c8c1af87e90701469e1b091a6a35b1fbc416879ea3530d848d451ab8e361c542ef51a988f6469e1c08439234b1fa443f880ca3470dbc3d9c7e10e3e1c7638e80068e4f1ecc0ca87270f1d46861b0845323251e563998794a33f0f1c1bb443786c210da8ced1890f5d202e8c1880aa2ff001c8bf8198a33720b4409519990a620428cbc20b03b91e662c4879910fe20fa8cac0cf001d464e21b872b90221cac42151918e2e1c54359518f902620b43e2518d8422068a8c5c7170e2a18743594843908616223dfc7bf231321f43c540db81b6003a39fc87d0e7d1f0e42987c2a30f21ac3925185808602728c1c87d0fc1460602180b3013945fe3c5887d0e3945f6021800ea2f716241c09179907e45de43f87e8a2eb21ac3d94841908216228b9c7b310d621028b8c1a30f631ec48b7c87f0f3145b60c4821ca2d7107411d85950be9) (ReplayFast.packedGroup 6 0x4e5e06a800ea72b17743855393856e1a6a9c8c17f106220bc39b8769015e0cd4092538f82aa0be4075538d8442088c12081a8a7170c840b947e98fd20df29c4c31b270f0ad414852bd84064af29c2c47b07014e0e10591b6a7030ba49bfc6c526fb220c3ea537b84de06a29bcd0cf04123dba21fc477089210fa9bbc5e5084a18429bac2f7047e0d6a9b9c6b90d66145c99e53719ae635c41ad536f87d2200c2fa536da36607729b5c28104ad4da62148610a6cf12bc0895365830a15f40c1858326c711d40745361849618329afc12700594d761c68e3ca62711fc989535b88f60dfa9acc42507094d5e8f386f2a6ab114c79f53538bc6094404e535183da01529a7c43508ee0e1a9a6c2811f714d2e3998854a6930b5c8835347a1f64d1616b9044a6870b5c82453418d6e1acc18f929aa67f13fc1b7533d85f61b9a99dc2b70d314ce6985879285330544073429585320d0c14a533785ae404299ac61d2655119e2338374a6670a04710533188d20dd2997c59f0b360b0434c44f583663802277c4ef09ea161a996c00d0b194cae0688444a6531adc37383410e154c9e424883ca64b18742c653238c3a111a990c0b500d14c7e13486408f671ecc1b5531d8fde0e0298dc4290c194c66212860ca62f0b5c807531585ae43e28cec1dd233a4a42976c28325d94c4e1428102a623090c10f530f855e1f7295fc1b1257d4c3610781dca617004c8d8530984124c1e14281a2a60b1e1c19f530390e62252980c20903454bfe0098e36a5fb201c41852fb907e16248bb919b086a46c41b4837ea5f348cc1bf52f784c2066297ac37506e6134428d8586a5e7134c34c52f189be10e2977c01b0026395a976c26104ad4bae2248374a5d308240ee52e787160dfa972c6550ca24b8e386831325c349cc37952df816600ba96ec12700614b6e3ed92d9a3824a2271cc3951c7149a69348588a49321a48cd9248a5af469421a52d58ebe1ca2969d1b10f8a095a968c2b305254b3e42e85f4a59b136c07552cb8d521632964c87111061b121eac3d506ed4b1e103833ea58b0e341bf52c388f611fc7dd52c1884a093c30852bf8026065295ec26f03554aee3a187b4a57308640d352b785fe1b9a91ed23d08691c9e13781ab0352080c0d68726a56b0f741c247278e4e0772366c6150d9a1ada951c0a500221c943a080548f7f095c3df8198a54307740d68203034d4a4600b8194a51b19dc943c83f10d2195293fc453086949ce41b8898a4d3466c21a52658e4245dc1bf5261886a202c1b752538be6493e42e8830a493195c21c86e909be1ae291fc51509f547a618991e8a44b13349395219847649a2907c17b241d485e0bd9216a4170c349055203883e4a828fac17d24fd47560bd9248a3871c449294dc98566480a448c4c9247d2216285926490eb05ec6e4486b82f6470a432c4c92545217e389929090a71c449304397882e0e5a425c17d250d0eee28383ba908b1c3c946483b8e22489241cc713249d20b638c92188ff30ae48ea47df856647d21b7c35d06dd19fe388867e8cfb1c4433e46798e2219e20a6c17b0299052e0bd814a829305ec0a446f18e1a1bc2379c70d0de51bbe38686ee815305fc05440ab82fe02aa1b6c35d06d90dae1ae836a8cf71c4433d46c38e1e1b0a1bfc35f06fd02c60bf80b0815b05fc05645f18e2617c22f7c7130bdd17de38985f6824b05f4092411f82fa047a090c17d024104760be811c824705f409146c58e1e1b12364c70f0d911b0638786c08d8f1c3c36345f38e2617ca3dec7df0f791df63ef877c8fa320e43fc478790721e1a003c7d1000d1f1e3e887c68ec71f443b14761905a1d823a1c82d0e85201e42f88069003217c400482390ea208a40cc87510311fd643a87f4904f221441347fd910a1ff23e7c8850f9d20964488824906b214c432483390d6212a3a0c86b0e81162642285888ad720ec2b54831906a15aa417c8330ad51f6e418856a8fb320bc2b5433f8fb60cfa398c7d9067d001e39880068e431c84003443586c210d221cc3610871058e0bc816282cb05e40b2416182f20582057c17f015d0e061af838082cf05e40b3529f883a4a7a949c54b25254a6e38a929aa52b1c5c94a529d830e4a72941c2ef250549be0bf926ea513141494452278e26489a90dc1832435485615c9214a52f0ae48ed40cd830e0332063c187018d032e0c380ca8193061c0644155830605520bac18102e905c60c081708c1f1c6c307460d8e361832305c71b0c1545ae389916a834f06240d346e78e2e1b9a34ec7190d3906a60c481a88e171c54385469b8e321a6a34cc7190d311a5e38c86968d2b1c6434a4173830205ca384c7150e111c1e38a87068e0b1c5438246e58e2e1b92371c7170dc51b8638b86e08dbf1c5c36f51f7830e4a5a8f7c2fd23dd1f5e0df833f0fae1e9e43a87a68fbb0cfc2b591f70fb91e5e3c587968fa71f4c19f52b3867e1f7c3ee4227836649e2110c221068a089a8c3c03d230d1eee44887baa5630f1c10052af86be48ca93dc7170e2a49ea956c43b0c7947368e681a2a55709840c9474d8fa21d323a5c82d0e954aa600d871ea2f3120c1c0474790d6056401e8747010921b6429886c86fb0d7c1be471f8e3e066243ec35f22f1214643588508f1721f43c58194a54f138c39552a583461cb6003872d0f3d)) (q (ReplayFast.packedGroup 6 0xd7c1c592f899bf368c67581b319bd368e0d881b91b45522610785d29b3b370c1308d9ca90f48043835485897e14cc2b554838062032aa40c2bd0c721a72a3fc249019951f601e8006a8f70104003547982b203eaa3bc2ff047e07daa3ac6190d7151ce1d48423075551c630a86cb0d6d51be212860ea6ff00549bf546d889203b2a35c1fb12ed51a62a887069bcf108c30e87190c3a4c8c6f38444a8cf35b4a32c5410751464e1b091928e471c8c406529183de4a42a31c18928c3087c04c545f830e060c03553e386a606041a3818502224f8c089545d8dee177aa2dc187030a00b2a2cc03b19f1515e23b8112978b06040c28ac301ee2f126a8c47b08fa3542a2ad1ad06f9514e0c3818107f6026aa28c1870302060c01a803f28a2010401d8cfd00d60e7404d54518082345aa27ccd9036234eaa26c6bd264d512e09094498ed24962a23c53d06320592a22c2f50d8950861ee809a99cf0e541c58ce683ff109ca1041fb83f60d2c0ff5443847a10842fa5441864215442ec870a89730abc267812324aa02ba25ac4b90ade12d2a1fc075062a059aa1ec41b0a0e20baa1dc55102e9138e2718436a87313441c35437863e1524334870aa827504c1b9851b06e950d69ac860ea86737c41c254318c1e50be216802ea85b10041d3542b88fa10d2a14c4250c15509e192855102e5509628b86e4a847188c7f2542184860244064436b87160daaa0fc32326e9507635a86b90c2a1b9aa0dc31f0e0d50662ef85e5282f0914308541589a20dd2a09c54706ea13441ad53cf856a0a3a9dec54b27154e9e10c81aaa21344241c690fca73b19b433984d30d394e562a68708a5630f14958537f871a0daa9bac54d27294bd62a08547088d4b0627c9322a577134407552aba72619742c6410f863a043c2a58174a4f7153c2a885e4a3fb01240fb51ab902a10d28c8c03f000d462e23e91a69be310942ed82450c1d37b62a5816e8ec7040c1c087630fe1379e2688dc58a8e0d6a6dfc6f70cd536ee2f085e52582069a6dcc4f9075136de2ef80910bc136c602383a89b3f198c99d4d7b8b4e35ea6cdc4d30d35364e268843b0965156e2ad85630aca1a8c186937e9b0b0c1c14e87d49b030aa4311867a9af708dc2f94d738a9235ca6bbc54b021e0c740b84d73863e19a43834d6d878a0e9a6acc2ff0b761b92681c251019919c626d84d50ce1332e37292010dcd33160f6935125764e7a648c4db0d3918c6318858c98b304cc01647f989f218741d4800908890f5e1eb83728f1317e438d83230bbd1c6e2fc85e28e33145428d84448e2f01141e583a68e2b3f742298fd8869f0d3c9ba4587869e4bd2277c34f09dd16061a791fc8af70d3c3fc435b869e161a1acc34f06b50d5609693fa869f1e248c886151b0235b438a8789232218548c5939d0e361c6438b85810af60d641aa834f03f209b46bd8d590cee35cc6cd85e918da32446658d030b56189c62c8cc5078e11d26b9cd731af6356433b83550f12464430a834f04da0d649ce81f91ada1c640f48261186d35ce6bd8d590cee0d3c1ac939d03f235b438a871b0e3236fc6c985e9279d356638d87191ab2166c6dc4d599ae60d846b6883d23121c6c38c8d770b3a06b4a0982d71ab135ee1aa8789232218541a7826d06b24e740fc8d7306c249ec6b6883d23121c5438d87191be237146f68d9f255609840d68c350b3a17a46f34d779b720b5c6bb4d6da73a36ec16b8d7a8e2b35cc3c4927b0e2a46ac1ee93bd0e2e1ad426f8d6d1b6246a46e24d6d8f1235cc1b0927b277a0b5c9d38d8508f635b26b9c789231635cc6db541383d24aaa8c8d1910f1150461d683dd074d4f069e08bd490cf466c433540f875a4c9aa06c3c706e5502e1fd83aa98b31c6c38c8c58a81307b49cf540792d6259c2d38952a40f14f418c9206a80b0c643795403911e1bcaa00cb63026e2f0a9ffcb2102762e5a9fec58b0d654fee059802ca7f31dec0a553f7829a4fd693793f38e6e1de29f8c2af099e19f49f7c5f510ba21da9f6c1b7033d4fae2fa9271015d4fa617487dc9bdb4e746f65339a6724afa9f3c0d900594f963f1836c945b19dc2f48a2ca7c712b414853c1826e2dea65dc03d2781316662c8cba8eb31d641cc4cbd838a087a62cc7190e2e32f42d38c58a7c3006c1b553df90e620ba9eec8430f871f0c12b517b87ba45ea6f6cded03d2367a9edc3610e554f6602380a0a31b1e648c653d7808a0f1c1d353d588d6110a9e9c02324514f460fc8068a79f07a4636528785064a1a9d3c7170e2a210c8cc93a70871343632386f09a0734340f481ed1a054f36437888f0de147c60bd82f100a647c2993d3270b654f2e00d836ea79306cc0cf53c786d6460c3d7480b901610d29e2c189001d46d68da819ea7874ea42f952d7a5ae0e02328c6770ca14f060ac8084a77f06b49d853bd8e361c541fc85de994b0e2c65253bb8422067a9dcc96712da172c4aa53b7934617244ce53b58416067a9d9c8830fb5487e913927124dd3706105921e9ae70b5c6b94d819b820b5c6c053b180360652951c03725454ebe1b787e3275b0d742c453ab802246c2638c20b18e14ea642e8896a74f137c35a53a58ea64e8e3b481248e731ce419f53a1808a0f341d3539f807607729cec34f0e361c5c2df83590b7a0f340fb539b821a05c29ccc7e706f9) (q (ReplayFast.packedGroup 6 0x169c3ed882f27fe220c43986c50c3e1a7459b85931b022c7c94b8b24a747163c0c18181030a2aac478858306a60d342be869b166e0abca5893a32593140c27f8b3925922cba9d1d4ab0306061c0c08a5308421c4c0c28aab02ee4e8c41754b18306061c0c08a53030a2aac4799498a95f220c363455ba926060c100813f030e060409d8a53292a2cd4210823d0e26061455588f105ba160c1a9834d0afa156c3738b390a060ba4a578b7d061a52c426184cf16622cdc34c865b0b1952c60c0818503062aac2c181770fb21f7444782a1055e1bc45938b370c8e4ceaa57c57d069a1b9c2ba8347295b1c2c6a98708a957060c0c08185155623c426184cf16622dec59b455ba926060c100813f030e060409d8a53292a2cd4210823d0e26061455588f105ba05dc30f94ab1672140c17486c5111620dc26484c3099e2cbc5988b370c722dec5928b7d054e156aa55c183040204fc0c0813b11e20d342be92010dc952a631780eea927080409f8183030204ec4788575068e14ac2978b3116fa524c0c18201027604fc0c088f1069a15f4a5482e905c62ce459286310dcd52a6100813f027606040c1852f16fa14b459685dd16460c242e38185155623c42958b3116f62cdc157818714a6525459a8421047a05dc8df94a78b222ca2a4ac201027604fc0c081830b0a0d5c30694950a5e14b45be85d716595256100813f027652a4a538181030623c42c283570c1a332c59c82e90a061c3c0c38a53030a2aac16e858306a605dc41b856b11164884362861f1652008ca558b37292a1a640198cf30dee1ad2a55c181030a060c55582af024952a60c0818503062aac2668b28a94f0604100813f0276060c0c38a53083e2ca2a4cc01f235d524e38586650b19521e2c283570bae1832a02c34d0afa5072964c62f0dcd37de29e94049bd34b2433f4ccb869a15f46654ccf8eda0482143c76d099a5262100c181158e0a1c09b8201178f13345de4b7b8b0615d41a983470cbe0ca6a438698840306041438137030e29e41738ac703060ca45c3802104720aac5bd8b7d178e2f4421092290302060c1a683570092013410093fe96b70aac5ad4bc7830e060453c81770b0a0d5c30685d7293e2f1c04f8b9f082a329c1848ccf29252dee56382ab030e060409b8a7905ce05dc386830d16b50ca60c08287026e25040c38a79158e0b740bb8183069a15f46f48b7b06520a8415782a717622f4c5d5949517a21084a528b7d0dda191c3318bcf0a6a1bc444c8837292e18dc37346ed8302060c09b8941294a2df40c38a7908420b9c2c1835302ee4a3c34d933b292e2f5435a858f0c3e37dc36288891116217441b86ed288552962c18575068e1984a43933a96f70b445bd54a386a60d1c14854a186ae0d1c10f549f8b0a0d5c2ec860c96f70a1c09b8de9030e060453c82dd02ee060c1a685850afa0d5c5bd822f047a2e7c5e8860d0b8e176c2ec8bbd178e2df4a0e841f0a721b94379949724e52dee0bb8287026e37a417392590ed22b1c5bd8124a933008c0924de983021c4c3888bd1292a2f4a5bdc287030204dc563818714f2008c5de4b798c6e18d40774b5b804208e439c428783060a1c5bd81830afa0d3437286e71216480235fc575068e358ca4342878302060c599830b030e298c56385850d760ba41438b79055e133c35f86b516b6163c6f48235045e08f45a58b4f16ee17649b04de98d761ad426782af0e1e060c0c38a6303022ccc2ba8177068e4acc43d880910c619f4323870b0b8e52648df8b770bae2d9c29d807707cd2d6e35d82af099e1afc35a870f0306061c531857502ee16141ab83470c222ddc11e8421256621ec5ad867d237e191c2e3870a9aa7186435b4b5b83060d5c2c2861116ee16445ad46bf8e1e060c0c38a6303022ccc16e857502ee16141ab83471bde354c3838b7d0a7a1afc2c7861116ee08f42f493568d7f06040c18b330a7a1c3c0c38a6302ee37a45bb823d08424acc3ee887b0d7e19fa6f4c18103062ccc29e870f030e298c0bb858506ae18342e386f3112a226444d8873256619fc11786bf169e20dc2ed841516cd354e3878183030e298c16e818102ee16143238d530b1e19f4437887b111e4acc11a822f047a2d2c5a78b7726c217642e386ef16f9354e32382dd1bde1c3c0c1818714c605dc2c283570c2237a45bb823d0b26169c9598b45169621ec33d8d810c3e4a5c5a842878d762b1c14386b51aa5516e31c8b6a9aa70b740c1818714c6516c67987cd80462d6a143c6bb0b0615d41a98347050e1c1c34c86150d6d0a1e174870f0302060c599830b030e298c56382dd02ee16141ab81850c8e198432f8b53022e03cc1508d530dee18345bb823d05ae1f4c3e68286a93b06040c1813f02761a9459c42d5830e05dc0c1818516f62de45318ab516ee0b3416a870f055e133c11e8421256621ec431867b0d7a17caa4dcb79026e2f4aa4cc5c7030e060c5319443082a2ddc2eb8b66a92f04dc2888bd4958f06040c18185158e04dc55a53df8e220abc26793df0cf952562c283570b321842a49c0af29231cdc398548f81e60a849828166a91b06040c186a70d464f029e8c357069a060c0c393d08d9b14543664e7986c20d7473c548b83ce0652974c03f25d14be60bd81791651368e29f84b08ee305f40bc847d01f9050e3b8814299d7) (ReplayFast.packedGroup 6 0x2e1c5e98021004e2a8a5c3c18103062d1409b8b8697af00cc0108bd399e633c43758cee979b15d41a3863097672ecc1694bcb85a606040c193c097930c343784bb5826e2d425d9c1810306526a315c2610c5610d2169c04b05a61e0467e4a97808a0ea2169c2d300962a5ca388bb3075200248eb861d0b06060c2be818506e64d8a5d9c04b152e51c46bf83ad078a35941ae8019176a48ba561c6b70d72062496547e18b6a177a169c04b152e51c46bf82d31aea1f845d28d648fc300645da835d0fc2061c0c2839515850b4e01d82d317652ed61a9834d06ae0d1c2248453266a4dc25d9c04b152e2e946b2835d1aba51c41ab834718e235f42fc8bb30e360eac023821c9767160c1a98357068e100410e85e10dee1a642cd4ba5878a0dca5d1c61b0942111a5d0c40107552e7611e85f2959708f42109252952f1cf46b04a57899e4c3a3c0c045079a0ea239ec2d91b0d0b4e0f38d568097060c39e81870096077c8e9404b869a0d5c0fc804a840320943b9404b8e7a0124025820103060b4c0c38a9114ae14c43c0850505ce053434f8773104a13aa39ec1830402012c1ab834d03fa35e467e81ed030e2a443c0869f14ae0b9c28282d30a621cf23c0c187069a15f43728d870d4a2a5a025c201030e061402588490f022b0e0168cda90930eb41d44781808a011c67e80a51a2d012e0c182011af2061c02581df03da474c67e404b86ae0d340fc804a814f4fcc058404b84020b4c3c080a70f0233f401d81831696012c5618849273e1ed44c091b09587060c5a5804b130200ec68b8075109b46cc9cf4781830e060c8e940a785a614c418582011af233f401d80a71a2e05943c088270d7e46e4424c047030e06049d146bf8a06498a053c20119fa00ec16985311af201d405381dd0f6a1ebc8cd88490b661a946c38cd106a605dc1a68357068e1aec28186b709d6185430e8619104a35fc9b88d830fb2113423c84348ca71df40a545eda58e1e022f5c04528bd156e340859a85a7080442682d30afa0d343738d7903020d5c35f8d5703f207a448f42d3909a0b4c2ba83470ab6354a2d6c2af099e48422adc55b05ce213437482d30b5a06041008d7919a2160c1a98177069a0d5c1a381850dee360c35b861d0c2a4dc434c8d7f06c22b0c6ba86770bda17ac5e98acb0a0a20fc43486530ca20c1c150852b09861f72561c5e70b3529f61a9834d04d929ee4308a738ef64a22426d40505a516be35286a317ad0b4e0c082011b0e35e416986bd1afe15d442642d3830208046bc8d870afa0d3437285ad0ab633445ea85050d4e0b9c5ef85af05a606040c38a7f047a25340bb833f0ef60534026804f264d16be0c28181159a252c15082af176a52945ee45ad840206040c3834d0b0a15f41ab85ad0dca361c2d7860d14f62f5453f86a717be527c2eb8a7317662e9253dc5ad0402361c6bc86bd1afe15d40c0884d868e1a94351894117ae18c66b187068b5f2f443528bda8b5b156c0c08201068e29f4a0285af293e2f242ee85ad26e916bea028a7d030216bc5ce9487174116bea028a7d0ab608040c08183069a15f40c285af109a29cc4a28bdb0c621b9a539c1810bae24dc6658bcc909b1bdc0c08cd10b060d4c0c38177030a1aec28882f50d6e185434c8a7b0bae2b0c539884d179529ee17a8511030e06040bb8185159229ec5ec884d861208bc15785d1a7f20cfa2d7d40514fa156c1008575068e1c2c2d6c6190b5a1aec35b45ad9af235f40c081870b0a0d5c3068a7b0dd2060c2e8884d109216b42d783ad009e077c0388cfc94fb08041a6857d14fa50741ee818703022e8ca4f809f1a2e329c53f80791749329e0c38181069a15f43738ca700f222b46654ca7924648025d9c09f252d2e8e2be834d03022f6c3738945030a060c3184a7d8aea0d1c35d86b51aa61aec35a83dd040206042c18353030e1bdc6c186b70c2a358434c8a7d1a2e027ca4f82191aba528c1408bb294fb08042ad8cd114fa061c0c08a7917a2527c6534a7d85ea14440c08177030a14b453e8def082a5254a4f8abf29262e8aa4ac2f50a2206040bb818515922f64a49c4cf25931f6c963d1c1029537be0c3818114d6527c53d4a7d85ea061c0c08177030a0c2403c8a7d147e0abc944877b258d156e10081810306061c2c2835711e22ccc529855b166a18346658b390d4a361c35a949f0bae4b222adc18103062ccc1008575068e156c6f78b390d4a361c35a8d539aa61c2a9d1c203013137be0c0818311e20d342be86e50dce1afca0e455b830606042ad8def16714b26591809f165a4a5e03c8d169bdf15f41a686e7030606040c288f10c6318c4a54455b8bce06040c18b33040235e42c183530d761a942d38d8716421ad437b86b71b06185434c8d7f166e188c33b8b251aea4a5c2ce42018b060d4c0c3818102ee060c1a6857d030a0b74100813f02762aac5299495166a1c4c11e84212926156c2e38def16fa501418686e50de62ce44498897111e140c174888310ba1f6436285f5099e187c2c7869d166d37be2ad85c72926060c100813f030e060409d8a53292a2cd4210871311e205dc1a6857d295637bca218861259220da6f7c201027e04eca55855b2926060c0c3818114a6525459a84210e26050416e858306a605dc1a6857d0b1e4e8c32386f70dca37bc59c850305d2)))) (q (q (ReplayFast.packedGroup 6 0x1c4c11e8421244e1334011886110ba1d5c3e880b10736006400387e5059a20c4280933e859b007c1698181030614bc2958b7d16f62cc2143c181030604fc59b415f803e160c1a98b790d31056e00f82d30b060d4c0c08183027e2cdc5bc882c803f0b4c2c18353030e060c143890b14c6007c11c823d168a2ddc0ad8bb3105a16646b1869a82b70a1c00f8183030e298c3e68239168a08bc5a7833503022ccc0c28ab5068e133c0ad812301e203cc3ef8b5282b70a1c00f8bd71796060c0c38a63046a2d2c02582d3047a2ddc2dc8b630a1a106c198833d03022ccc2d181770ece1da4441882f0d8e14ec16a8b66803f06040c182871666061455a818714c60b4c2d7815b00e6056403a8077169e2d9c561801f065e0b8c5a88bbd1766133c090804b03060a1c2d7815b00e60604599818714c601d45a7807716ce2b0c00f82e316a22ef45d982d305ca2d2c2db8b7716fa0b340af85670616168c3b2876b111e217448685f70b262e1a00fc18103060b4c14385af02b601cc599818714c601d45a7807716ce2b0c5be870d059a057c0ac830b030a2ad42c1835302ee007c5b88bb30dda1f4c92c888f0ed21bc4091864709921a6431a8b6a96e3133c157925a95870d5c1a385dd0445007e0c1828703022ccc0c38a6305a604f40c2801f156924360c18357068e1bc4379864b0b8e2d4c0d28224859b060c0c3828714c60604599815b05a605642d7813d0616061455a890d121605dc1a6857d0d3e0b343718bcd16fa1c345e88bb3099e0abc92c87692932048a0adc5af0ace060c14382d303022ccc09e830b030a2ad40c38a63121a242c0bb834d0afa056c34f82cd0dc62f345be870d17a22ecc15787310e6e5264057415b830a060c1438ab5030e298c0ad82d303022ccc09e801f921a007c8d88183050e24342c4415b8b5e159c0c1828703022ccc185818714c6012c2c1835302ee02bc3ab815b15862ecc34c86ed251e51c45a88cd305c60cfa561c183030e0a1c531856703022ccc0c28ab506a60d1c25c80f101e60a4c5a9415b8306061c1438a630ace02bc3a7888f0eae0604599830b030a2ad4169864715862ecc25c80f301ea056c5a98b710de219a45be4ac38b5e060c143818116660c2c48581770dda2b0c19f82e316a22b1c5de4ac383060a1c48582d303021c345ee8cd28ddb06140c18287156a242c15082a716a62d44a528bbc8b5f159c0c1828705a60604599830b030e298c2d785530dda2b0c5be8b9f0f9a02bc3a78bb1111e34323e6c18503062ad40c387cd14c52ec63768183050e2f2c174870f03022ccc1858185156a012c2d1858306a605dc3a8875711060cfc36182af0c3e1a645d94b9f8302060c1438b33030e298c1ab834700e601d45a78223050e060c0c08b33030e298c03b8b6700ea2d3c1698ac316fa1bb42b3804b0b46171c2ed8df727862dda561c18303020a1c599818714c615d41a38bb116ce2e7c03a8b4f0bba4dd4a5087090c322b0a5cfc28703062f2c2d781810aa60ba4387856716660c2c0c28ab5030e298c4858177173d2ec60c18287179616bc0c0855305d21c3c2b38b330616061455a818714c6242c0bb8077173f523c5a994a517660abc39887370f9a02ba376c2dd05a516be0c1828717960ba4387856703022ccc1858185156a061c531890b05a605dc37686a316fa0b545b380770a76523c52b8b53294a2eca16ac69f0aea0d1c0c0818305a62f2c14386a316fa1c1c32387090b8e242c2d782d5158f19642c646ed83060a1c174870f0ace0604599830b030a2ad448582d30096168c2c1835302ee1b1c440888b111a223c95982a1055e0a9c5a98bb316a252945be853d0de220dc32384c928b61a622b3c183050e0604599830b030a2ad40c38a6312160b4c02585a30b0605dc2b3855d0836108420a940116ee2d9c2dc85b517962d342d786c7111a4acc15582a1055e2d145a98bb30b324aaa2d7c2d30aea06040c183470d3e1a8c5be85d70e110a1e16985af0dda0b441434aa3834a087a376c18703020b4c09b8a790096060c389870f16ee2f542da85b7178601c40278ccc8b5f061c0c082d3026e29e4025857503060d1c11a822f047a4ffc5cf8b770b6e16bc2ec94ac8b5f061c0c082d3026e29e411e8b770096060c11a93ff0b722f0c2db949717960b9c2d185af108a222c3bd814e850f06041698137158e2f1c0c082d3026e2504563804b0b46060c14382a1055e0a9c5d88bb3175652945be8bbd1796525c35a948d108a222c440888f17be14d45e7866315461bb45bb4bdf830e0604169813714f205dc41b84210de22ddc3238aa2977b160c1a6857d251e18dca3a86e2850f061c0c082d3026e29e41738ac702ee0cfc1438bbc97bb4b2c5be4bdb8a221b225ecc23d0842499a5ebc183030e298c169804b046a08f45a585b716ed2f4e210924f244d2de602594710c3e0b4c2d1858306a6061c0c08183030a04ec09f8a5311e22aac5e68b7d0d4e14bc1868b7916720ba436188811112223c42e86f10de6191c2e3869b0b1e489c59a859917ae2c7a5bcc18503062de25e8c18103060b4c025947112162f345be8b3306162b1c30f8177059a523416d863716a20a9c3ea87c904c92dde0c0818316ee04dc5e84aa38302060c1698575068e1c1c5be858306a61a6c563804b030e06142fc85990066) (q (ReplayFast.packedGroup 6 0xd74954543da46650029f9c00901664fcca1dc545013550161218358a7e700249f9540188fa0e02391c47d0e4650aa8f8c58923261f8c8f853f38166460404d93df864205c26c9c47d27ae0f1c1ee8d93152d4f0e23e837e8ae70d642b9858309610f661ec835aa783049c91d93bd02214e960228d5306b60fac1d353a384960944036523f87560e9c29f923e87ef0fdc6a9537b85ee07e29bac26d05f203a29b1c183030e01a29a8c15301d116ce0cc85b30f1f20cc3c7518fa31e10d2395c35d0e554cfe1e880c100d94cd60a9806ea64f0d748d7530f808246ba3d9c38d0f65354e1e08d52a5a306ac96881a6976b07140d44bab976a2c9409d8baa976b04fc5da52f1868605d2963c28327b937161d594731b894a5e18f85e4a52b0c842f24c7d86f63ca25d3cc7d174e03d457752678a8a05ba5d4d267175203cc57b52699e4e0b5c790526781f203dc5605263864205d2929c18524a5496e7b782611f35494e0c180e6a49f090c06547c388460e123c8c1970f861e42917c3230e11489628b86de83eb07d40f98358a4071e543e392029b7f13446df521984c2480a6f7c3ad1bdd484626a8030a4171bdc33652078f261f14901c197035a4dec12b51f5838a00c28f8ccf306dd47a61059306a3ab0b5c7b451d384164f228e4c47b19a5470e24b8386a373144c28d83a8a367135c34a51ab81a6124c8bcc461088537be26f8a969bcf0fe41c24dbf89aa03aa6cfc04507da0f041d34d9389be469a6c3c7ef233636161c08d8387ba4bc41d54d799af20e1a6bfc4f91b72379c1d54d7988ee334a6bacbb3108d356600d91ae9aa70f2c1ad4d0d89f6007a681c45319a533ce26f884899e311f4a3d91aa94af05f452b4cef82fa523a669c36124d11ece1ae87b299a31c348f4428789920a1a5e9c71317a52f660bf8bd8959705fc56545ad82fa16b25adc17f16b5331601d8cc4999b05e49034ccb8a1e47c2653c17d24493246388921897bf14bc90542d1860e0b425eec17d27bd2f5e208948497ab05fca1e4bd180364eba5e7c2e31b092f3601d9350979713349014bc98e2247d25e3c2f523a92f0e0be91c2905b08f441642cd84620b325dec01729152ece1af800697630f14a3348758e1e21d25cfc35f22f1159e31b856685ab0b0416a404b899e012a5cec421173907462889444839f07441a881ce970f14fc6c94b7d8c3247225bdc6191b7d2116288884496f3135ca404b77808e514a5b8c32528d12d9e192943a96a70b0c6484b5189a6367a5a7c42d1a052d2e2908d58968b149494a4b39884e0322594c5f90b392c9e3e887aa95870d141a8828e921b141c1dc482d884202b49388b9c8fbf0a340d547cd8996164433e456785f60af437185770d390cc611f821c85ab135c41642d3846217d2168c2e3053a1cc2166c5cd0be9056e2a1870880970abc33e401f8aea06040c183470096168c169801f027604fc16a8b7d05a2056c2a985570a5a2cb41668b3905d21b1c444885d295a060c0c3818114a6171c2eb8b9d16690b360c0818305a60b545be801f027e04ec47892cb069a15f416642d18302060c09d813f11e20d342be869f293a0b365e686e282b70b4c168818103060b4c16a8b7d02b6007c09d8185027e2aac26788f1030e294c388804b0b4615d41a3833110c6159c9ff82e5046a0b342ae85030a022ce459585b5166a1f342f942cd911a168c0c08177030615ac36382cd1671159e0c181870302294c0bb85670ad6106c2108b2b0b722cd22b3c18103061f7a198c15b05a6007c09d8181030a060c09f8aab055e061c5298711009605dc2b393ff06621f7e2818501167216ec595433185a6060c0c0801f027e05dc0ad87110276061c529818515560abc2b393ff05aa2df426788f10096168c2ba834706622ce42db8b3515961f362e386eda5961c222b3c2e5046a4aca198c15b05a6007c09d8181030a060c09f8aab055e133c0c38a530e22012c2d1817705d21b1c959888b047a08d441b8b3527fe106c2dc8b2a85ab056c169801f027606040c28183027e2aac15784cf030e294c388804b0b4605dc353852f061a0b5459c850305d21b1c445888d106e4acc20d8421046a2cac59a85b927fd0b56186801f02b60b4c09d8181030a060c09f8aab055e061c52987110096168c0bb82d50a022cac2da85bb166a4ffc17294a717b10b5602582d3003e04ec09f82cd061a14bc353815b030206140c18aab055e133c479818714a60504388835302ee0d1c3ec856b111e488437886470c962c9ca4c812301e20a4a166c183030e0604529841b08422cac2da8b34850f049422e88170ecd057e3b4812282b7007c169813b003e0b4c143815b06a6160c00f8b790d3a163c0af864705a6012c0c381810306061409f8a5311e22aac1668b1f055608e401082d5166a17e40198b2919de133420f83310f5606fc2b385afa74a02ba2b3c19b0302060c1ab834700e608441128b228663060c0c3818114a6107c0c28aab099a15d42c287570fa202bc1cc807306f20f842058b2c85ab06040c2818305a6007c09f8aab030e294c010804b0b46489c42b8861111e0b54a558b7d065f1a9c5e442d58eda0aac092415b85a6007c14381810306056c09f88f106a6160c00f8b790d3a163c169804b0b46061c0c08177030606140a0813f14a623cc5558b351652) (ReplayFast.packedGroup 6 0x4eb4423874b0e6601fc04281dd046a105405882c90f7207c2a8fd4c520de3d1aa88d4e30036424aa68d06f29a1543e12680caaa1b152438254d186ba531479a88472322006c80554bba0de2032a59c34525352036006858d29824eb440694d1290952862fc859ea6ab06b42cf530f86ba5282837c2d7261e4d54837952106ba532c8f48de72a194d5616b935520de52ec837801b06ba0b644239511243254cc82d5355a0de4cda987d06f06ba3eaca59801b261d4c4e1598290a31f0c94385506f85ae0d7483793132a1e547c8c782d91bce47a49aa551f85ae41bca87827f2626006c1ae95230416547c9ee818b236d548ea908de720d5543e989801b20de0d74a878281261e0d7416c95312a66548c7d8550fa626006ca90835d261e5452989d06f2a420d74a92953726265484a9b950f2a4954de16b901aa31f11fc229918f25d954b6018802d049a0732a8cc47f050652e639488110ebe52e2a69c28308fe48f2837c2d72a3254848379009205a534c815953329f9534e229952d25d941bea8c952120de54da9aad0692a6641b2837d4d700360d74006858d298a41bc30a82d9108e46447a1506f86ba41bca69884723224d52a9bd01b2a1f543ca99953585b24072a99c00d2401546616b800d290252f4a6b8fb10b1a1854a8c5531819e3ed2a6bc01b08a64864a6b552b8d96190aa90c2d7001a4774a959520aa5f0ea400f83c906b52f0e2678bc2aa5b1f1ca6b552b85ae54b400d8019001a1634309952b1d6a1e0426f91a1203154b6006858d264e531430991f1007e4d52a95c64520294d3e229934eaa5300348ee55279026122aa92c2d7290134362be8d0caa0f09249bd478f8f1e06529b5c7c726d553e614194f4a99b09fc14190e6a407480c42346458c8a537ca7c480d901a185416e95068c8b1914a66901f0c8a53e400d835d03d2524ca9254cd8c8a53e4a669525a98a3cd2322c2d701a21912a91c26127b9191632294f900360d746f381e92a1a547ca5d94cd298a3ceaa90c2d92a23034482f550d81a24162a70c2d72975532e068905ca81f0b5c16c905e9e4300f40ac95110e51191616b94cb29f2006c1ae86451e42211c8d787a103b64c1a790d4f90c8a006c1ae81e92a3e5432322d4f900360d74322884723e24644a6293548c8b53e40f494cb003600241ae8f21050611fc3df825929a616249438449233619d421c864509be503a790d4f906ba52f4a6288470f2a1ccca70803f019e3c82a65c2d7299654541ae952104fe379c6e0906aaa43532c81694f9298a53347a054cb85ae53e40f4801b06ba532ca8f94931bce531479e54cba9f207a4006858d0c26186400d94cb29a21e4c0cc826105b241c2a65c00d0b1a184c229902b298a532c9aa551f841620fc41e916f2312068c12a8198aa3b0b6483154c9a99219aaa8dc6810ab616841279318aa33033ca8bc2d91f6947a641f916f23d14c4e23f88430ebe4664989813f087147c6004835d23e1528600c94a0aa2b033c7d955118ebe040aa87d4d308a64062a80c2d91ca553e6a8794f92a225214a80951385ba4262a88c2d72a1f53e4006835d2902402c16c901d23ba163480d861508fe0a0c94394d327ba189480c55058c265412a86c0cf1bce3ebaa85d1c502ce542639d889aaa0f033c7f455058d021902a81c0cf1f8d5406006858d0c2a186484a909708a6534aa7fc6810cd553f616c902ea9f70c7c14754f981a253b2a7bc2bd1b3553d67d9827f20594a9613f92a4a9e7033c0688ff49af3114c6bc54f1864617749ca52d384fe4b4aa77c0191da5461e1049186a45b19f49168398a9db4cdc84651bba37616c21ecc3d107b153ae0f481dca4331e543e39218a9d310141f9835aa9cf0d140fc54e58f324c02a71c041264d53860f493b0a92700fc8d89492a9bf0104a6ec01b264d4e963628d9924bd0fde1fb84f709e24e929b6c20f26d9536e23b8d02a3470d748d143f787560fdc1d454d986360872a4ed49d010933ce679836ea9af20549a754d59b82405aa69c47f19a5534600487e32336533e9e58cf399e610da8e8d1d1029d53360f494cb80360d7401f871d0e4a46248ba93b0a99319bc18f9394a91b0d74a4654c7892a0e1aa4ac35d292953161fd8384a9873f6406990faa983033c7d254bfa06a034c7d254ad81a252b2a5ec0cf1f4552ee0689024a97304fc0815251809649440914fab81a23eaaa59c0d1296552de439804aa96b006ca4b54b3819e3ef2a58c0170076079c8bf54ad819e3f727d5c0cf1f554f262a78170977b06cc5de4b27964e06fa3cbc1b30f2e4f22406c453101952ae01c8006a953488444654a786be1622a52d16b294706fc3d68862a94300e48d8549f810252768e58840a937034487d540f87521aeca0753f380124fcc1d55499807e525e1af91aea7330e349cc53b1a5424ec2a4ac01b2919524e3da92e8a91f413416b9104a91b00fc8d74d879b0e1e7aa45c7ef2336360ca00548787ba4abe9579400a5f7000497d5485819e3ee2a40c0cf1f414bee23e835f25f53ec60678fb09017202c9e55469807a46ba07ec0fd02060a8409254678fe220546c2545f89322deaa2dc0cf1f59469623e91a527854e669cc937ea8a70e2c7255445a11e06dc83a480d819e3f923c7c78f0b6104f6406875b027a040a953c47d254d46968d28438a553))) (q (ReplayFast.packedGroup 6 0x5cc2a2854f07491d7646a81d511ad147e02c831d02fa05dc0bf95570056290c90281d51489064618d940481b709240fb405f886613a202cc05f01b601640bc80d50eba147c17e824900c207da02cc0db00b205f40bf8179147e2af403080b901f70bf40fb40db80be05f40bc80fb01be234406d40fb80be01640be817f02f203ec0598887147d03ee02c8191056a03ec0aa80d5024e1dc41a0828e8a3f05fc0bc88ad001d03ee0c8805f0a3e148c06a817906e203ec313891d06ca24cc007491d9272003a313c92f001d064602f817902fa075455f8ac111a246546e4955b157503ee68381e71b2901fe0f481ed19fd017e023805982f209bc564805f0c4e00a409380df01c229b401a805900fe24845c68b9301f60dc45c783651a0e35046ca8017156d03ee215953f0696032203fc17900fe079c67b80fb170224a40c68ab681f705e40c58191123a2ada03fc17f02f2346c69c807f01f529b60bc805f1592189c06a875d0052037c00789272ab6246a3aec91f001d189e0bf817900be29a4564826f024e037c313920503aa29aa313c17902fe29b4534817d14ce062c6aa8d1b1a720104a3c807f8eba472c0ea807e80bf2b2417e8acd0c4e017c443c17f02f222b49cb48819b4a0824697462782fe05e490d815501be038453c852514da29d453f86270ac20cdc19985590d4a1b144408887104a477c13282d70d7d2b260be817f02f228fc5648acd85fa018494e857902a92b260bf817902fa28fc2b4833b066e0cac2ac8177003a2af40ea8abf240a0c6c1218223043a2aec2e3819b2aba0d6418082f9159a2b040c581bb0f4e355444a885b05ba1bcc6bd8acf0bb22b22aaec17902fa2af41588ac12ab7062c6aa82d71b194a76030929caa7f018ca9f5559863a1514aaa8170aaaf00ac1598ba8aaab04340075223a44619faa9bc1a7051d4b56216953697530bf41ac8247049200aa55bd2d501f511962329530956b0ad45d446a182fa05ec55a8ab70d422ae2925c2b5249532961af8ca4a66b01149b1835b1aa64cd2aa9c31502c955461b091b0a37746ec0ee551188d654c430b84432a0a14fca8884b6aa9f039c075851f02a92ea626a924a974f2ea45d3554d8a26150c1ad51b5802606c48da8196aa9704ec21b5525a37254929b0c5b926c142ae7e090bf090642aaaa4d0150d7a4062aa3d17309f555161c284b4a79302649e4809caa7b0b8ca9e5543885a183aaa0c52502a954fe2918154aa7b0a943e9553b8a9e023c0b75539824e044aa9bc251019154c630b8444aa570c6c1228358aa5317042de82ff0a3a1b8aa92c4d11b89548e28984d12a4314fc1ad551f8b4e27aaa8ac00d01d554469668640aa07054c29354d58b4253462cd824f23f5533e18e8290a97351cc90e83aa8f87134c2a4865f06b61f0c25754b58a921ae2a1ec2b9057a16829e1c9a713560dec4d7536b85f609b29aac1ef12e94396104820f21c94a9e4ce896f0b4e2682943c2d91c7d486690c92fb2432006c16b92871bce403a943c2d72432006c13f835d29a949260228eb48fcb114c3f2521986ba1d6a678c35f19e133be1888cee99a314d466851f186be46c2408c36110212f4e0bf8bd295971c4c5654bd98e262f623f4c35f0fd133363868ccca2df06248ee4bc78e1e2f1a166c4130599443e15d826ca0e70a544c74fa9841200fc9524d03806a46ba424c035109133ce36586b0827b09fc09e827f08fa52e2675c1892401203616c90ae8fcb20543f28cf28f83151c3394771831249320a0c6cb0b8501ee0a0807b10191cae14093008e4717e42cd4657873a17020a0c65700f60504a404645819e3ab20a0c6450cae01ec006801b028252f490c87228283195c03d8645001a4774a8a81410e4748047d846578cae010416b807b296a5212225c0cf1d610cb636585be83e345bc9aa819e8283114c130936b254d03f630a952a80f701ec0f88141299e01ec97d872280f71cac23e81410c8a1a7c1ae8cd3108616248d7844f08961d7c8cc87ef0ee210e4a0093c30a5a10441c684eb10562094910873b0fb203f4196807b02c91d6e13f883f235e45bc0ed81a28e5705040f890330e4719140a081f12a52415423f82830c8a07c468190530c2a41541ae8589249220fa0a0c65700120d740a084df07560f74a1e41418cae11f4395413d828211f409e84388caf07c416b908b05ae19140f8800d0cae114c900910e8caf006c8f846558f821952322c6451f5254c43228fa920823ea4322901d1f52191400d94d108fa00341ae872308a6112c8388d6319d641cc141847d107e46bc9ee928722ee1d6c434825b0cfe5004081865710de01ec3bf94468e47006c39194d183e23ea43229056a99f4bec81954c189a219ba07dc17902fa03ea7d4c6451f520b64a60548b885249827d4cfa908fa00241ae948b0b1152ee2d09261849e18327d4c64503e20b648194d75819e3ea2322d2610c8a35d400d9502a95711ec21a52619aea4bec9304d759aea498632281f105ae444a90cc45324324a9a391c47d00124984a088722a54f1f9440a8009299d191632282db254e35d400d94849aeb01041ae8d74a54f0d7495353ad86ba0064a5547b982d6026a322c1f105b2537c84541f1886207c2164c6cb0b7907c683794bb1bce5344322951129c6006400d80152a3e0564107804106ba) (q (ReplayFast.packedGroup 6 0x16c05988f125f215a42b2833b066e156400e8b2302da201405f81010c8e06940d380dd165a022c0078105052906964788073056a0e643fd87ad037e066c10583e9165a022c0078105052e0d0406d81d5164105de1bd83e8820305b444a817902f6016400e807f00b64be40bf8a53016600a458f8b2311e223cc2b4856506760cdc195855904de0404596808b001e041406c8b2f02ee0e6c03d836901a2342c6a3803b156d05de08282b50ff61eb40df819b04164714a7d8b3a820305b4402889500b205ec0bc8b2300fe05fc5298029163e016c97c80730ad2159419d83370656156400e81a702ee21dc33e8b3702021fec3d681bf041647141f48b3b0cc20372080c39902020dec3318b3082ef1ea43fb81bf07320404105837b238a2cc43348b3a82db05e40bd8059003a01fc02d92f902fe294c0148b1f0ad2159419b88730fea05dc59681a702da040459d86470cc22cdc2cb867c82ef05ec0bc88f102fe294c045800f01b22cbc06b80bf91e202fa06bc8190fea1e9c0bd817911e215a42b2856106760cdc0e0839b00f6035c0688459164a09846d9416d8fea21cc02c817b02f22c8c03f817f14a600a458f805b25f201cc15a85690aca0cdc1958559003a069c2e781010c8e471444b880707d20dec59881bb0cc619f459b410181ba0e642c78597166e136c9c940dd86f62cc4085829480b701fc02c8569067605ec0bf8179003a016c06e8a5325f200a496a8b1f166a16540808b2d167207fc1248b23164205b43d3885b22d617dc10781ed19e905b619d8337037e070410481e719e904062ca817f02f205ec52985690aca0cec19b810116760c7c0b682cd22d62c8c2e38243044505b618f82b510c2218c3e887ad073206fc1bd819b1662042c3348296820316540bc817b11e615a42b2833b066e05f413785c90bea218443187d10f5a0e640df837b1086211c598875f0f42042c08093011a2104362b4833b0656156406ac5c90bea4ea4379405b80fe043402d831d020e153c0ba405b80fe01640bd817f02f2294c97c88f100522c7c02d80bf8b1e165c59b84db2555016e0bd805902f201fc0bf8a5300522c7c05f80c125f2035423b810d003a05b40cd94d9164608241058d2d1a620e1c693859f0bf2220402d940d1a45016e02d80411a29016e0bd817911e205fc52988f306760cdc13781770f4e070400d81e91642016c0078105156e34420bbcd3102f605e447885690656156444a885b05a62cd42eb8b3b238a120c688810523fd05b60bd8179163e23c42b485650ac20cec19b8559037e1e8c3d587a70f7620943e8885b07360e641bc816d081601142a0800f166601ec27382dd09c905b60bd8179163e23cc1ee833b065605fc2e3916b166a176c5918213007e527a06ac10d07ba01fc15a80590ad2159419d833702f605dc0bf8179003a05b401480c1017e035497c8b1f166206ec08584d50a8e0d6c0d281bf0f561f441cc8379096213b41e58a96834b05ec0bc826f0336536459182090416344469887631bce349a086c10d02f605e402c807f02fe05b406a8b3109aa03040d241bb8b1e165c59b86631b3506960bc817b166205dc02287172a420eaa0b6ca53021e2982086c477071201640bd817901ba4be4596837b1ace0b5c6d640dd80fe035618e810702d901fe02c817d02f605e4555831d00fe05b402c807f02f605f40bc8aab063a233c0bf8a3d021a003c06a8aad0492016c55f40d582fa05ec02c807f006248140ea8aae80ff05ec0be8059119e05fc51e81791556021caaa817b02fa01640bf8a3d02f22aac0468aaf00fe0754556407f82f605f40bf8059147a02cc03f8349125101fe0bd817d00b205e4555831d02fe28f405c817706b20bfc149817102f605f40bc8aab02fe28f40478ab1011a2abc2a2855128ea2ae435085e50b9e37ca02cc17d00b20c741d280d500fe0024006810d2ab205c46bb816d0ada15442a7815506920bf418080d101ba1ad414781a503762b8456f8add15c610cc3538de2834b00ac0d2809c83770e9402c807f063a04340b8856d02aa153c6bb8389001a0024aac855106021ad40b680d502fa02340ea8aeb15ca2b9c5768ae906f61a946ed407f80b20c741d2807f05f205dc1588359037602e40b9856d02a906ee06a805905f205f40bf831d02ee0ac41ac8a7f1752291203fc0d5074a01642b0833b066e0ccc0be817f003a28fc53c819b03122af41808ac1159229d45238a43148a2904528807f0126062caac81bb149e1e9435294ae94eb29d45604ac9958229e451f80d500b205f40bf81a5148a021c5364ac1957a0d2c51f80d5074a016418e817d02fe2b249028ac0959303540184a79959229e451f80d500b20c740be817f051e29d44538a450126465253aca3f01aa29d402c4ac9947e03541d28059063a05f40bf8abd06965364560ca45157f03242b88172957b03541d2954e94ff09040154a7981aa0acc0184a75811a021c0be8a6d8eba003a522ca4503aa290a51fc0d5074a016418e817705fa2ea4494c35103ed24860df891d8f5a21ea06ac059063a0ad408380d502da1dc4147451f811a54da1d2c059063a0e9415a81070a3e221e0c4828e8a3f01641d280d5020e0c748be816c874b016418e817d02fe0e9405980430056229c007810d02e2153c6e49180874b016418e851f00c6) (ReplayFast.packedGroup 6 0x5641048a6b164601345c4457d86ae0d1c10f80d306a60a3c0c98d171aba35842e9827f0f49156600381890af9065e00381970ab115f633188628ab3156400b85648ab3355c16b8d8e800f001c2ac85830aea16142be85eb266a0f6a2f5c007079a17ac521932710a9290e42a801b003234022f5c0410bd6290601d8cfc90ab359416b8daa8bd7011400383cd27a10df61b091ae800f001c6d5800705ae35920a1c1430325001e0038019003617ac680400783260d341ab8a410092001c1be815903ee1a821bec2251252001c520803706a60d341ab834726e221541d2837c90ab064c23b847d070e35a21bec347069a0d4c1ab881126e1001e520822503260d4c1a68357068e001c68b804716ee36c401d8db91ad2137c42a9370800f001c02382d71a41001e5208039044a0d740c3818106ae0d1c0c28db9074e0f745218d2b16ee1cf46ea80070fe20df41c6838b19d237740198cbd0131290e16b8a4316ee3482521c19305ae290c23e8dae94870ea426f8a4100722042520c5eb0ac91a8652086a082870e940a14a41830e06040c18a41165601345384a41830e06040c1805300a2294a42ac47d10211cf6023942c8d43061c0c08183171e2c840278a68828705640a187248caf0f7443f45d3841635f221cc047013108961128dc705ba3582112c2d70e79064e06981931a9e1a84112800b0b19089606985d3075a061c0c08357068e0e9c1128d1308022154a31858c844b034c21c8cf90ba60eb41d383dd148e195c0c98d4f044a35145218d630b1a185c520887e948701cc0698cf9069a0d5c1a381891a7607dc69e821d03ce0fe6104896e844b01cc2e983ad01a610e467c83a7030e060c1ab834707f2353442a91d70b1a34f4112821111f2013c459485581a6064c6a786a18c2e185440246578ba60eb40c38183006a01ac06994588ba7034c21c945901a610e467c85d31a26195c6a1835d10aa4a8c66c86a1148521560698d3b01a610e40f38cf88caf034c0c9926d1a9d174e06981870302293c02380990432353404d83dd0406291421c8cf9148e001c8d888550f6a174ca0481dd0bce352c0ef8657003d293e0698047030e0604527851f1a99293e023818703020d5c1a385c728c1291e06980171a75198e06886628327064c30f8a7c9487034c69d41938326187c5214a4581a60d7c5bb8d44832f061c0c192748327034c9298d3f030a060c07784691a9234dc0068009089234ec1308a45148e064c0cb81df002e4d8c67c4a478302060c3c9919b086e552c09f8b24948b034c1a98187068e06140d6802b289e34f40d488630525290e2c181830afa0614077847501a2494a520c0d31aa21eb46a44a3f834646b41bf472d86be1cb40cf4809830e363c6718da104122022069c0d3003d202605281e715111e960c381810f49139e26f881088cb335c96283751a49034e0698439808a061c0c1936308ca01aa069c4e71ac2034c6da84df0302061468288091b5601ec9d6881528ae10e2494c4f9003d1b961af926489cf007c27380d381a606040c181850dc9198e0c1818508d203a2273c353069a139c06786628f37020c3cd819e90c74774402485b899e209e157867b0f7b333c43c46338bb6087a273d26d0c660de406787bd0302061440280cf02220a343198379104e0d4c0c3818306ae477400581cd005a139c31388dd11fe22e44ad8021026e336a413c8050d0247741a9818706ae061401691fb0b411ef62c18575030206149b346338c66060c0c280cf01d2494c224825903020614088811304de11dc91e46339baa1ef40c48183030a20246e6906f26ca03a492986330b1920261a98183069a0614067925323c603a2402c5751a191ef606793e28f771eec64a80f517591eee07b80f317751eb623e84831bc1139e3d684e71b951eb62738dd1072633923d5d2e90f624c023d2cc6f153201dc5cc47a39a420b5c68b479782b206045e28bae8eb3072c2cf471784121e5a372c113087603a2370c34d06ae4ac2350c01b06ba061c0c2871d23124efc019466384da494a2b2cd0505ae33f22acc46506ae0d340fb451f8802026a273cce719da0e346eb4465869a0d5c93543a589be007a1b4c46d08e20d6a19bc54709650cae26b92cc852f1a6c6cd821389ae110a0dfc81908ad06ee0d4824103550696370942508ca1b920b6c4d509b2110a080c24d0199035e16e82d9201502fe268851d06b502e618e811502dd025608a817081270a7412a82648117132c01285970eb202ba03fc50100b71f6c41384ea80b301fc15a808b063a041c147807f0116041c18e805b056a0164014851e80b301fc0458107056a05fc0bd8059063a221c049800f01b2297c0688d7702e229842a28a63086635bc16b8db28127066c03f808b020e0c7402d807300b215a419d832b0ab205ec0bf8093012a021c52c8a5d1aee05c4530855114b629941bd85cf07d2084c3de88088117016c03f82b500b205ec0bf8179003a294c97c88f1005202cc05c80bb01160c6c0ff8089165a003c08280bf03364ae4149817b02f22c7c2b4856506760cdc06b8b350c1e163c2d081bf0cc61eac59887d101bb0dec1cc40d78c8e05ec0bc80d9165e159419d83370b2a035c0df885b0f5245ac43b85c90cfa2cec3308b36817f041418d93ce811705ec02c817900fe05fc5298029163e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c442638a590d4e28e438386470b0610cc50c8d7313960a8c183833f0cfa08dc2c78611145d296683381e92039294e3529067203a07a44bd86211309291e40484df0b16290c35b852702a615dc2b68277148e293e09d907105b240f2523c58b09be1adc47b89150d4a45a486081ef1e3d29160f490649487145c0058521075124a648283651201218e0f381e91d851b5e026804f12ed054e49481530a42149436b886292530bdc404800d23b60d4415d935103ed054e17b880902a6137c4949503113d290600d85b292530f241e581fa82a729040a985230a2a242a0a9c2f71012187c49484fd113e054c40889051202168c52188fe94830bdc404861f125213f40a28a41144a282c28a89ef113e20442d189df148713141b283bb08ba20643ff489f913e07ea520c145125215b45e3925f0b461de40fd937b0e6e20441a28249047e092c28a88c313362884937807300ea05cc4a0492985ee01240fd81f706a2092c13686d7079216f239ac52b086612f439a882e913f16f412581f690c720440fd48558a5a103c03f4633831218ca408c00b00d6541c0374809801646e2402c9150b5624023d6c00d031250e41c384d309aa125c24a898512ea235414a89730f5a00c4016824d0f870734098c2b902611eb60c481cf12a6165c01387a59cb63a4c1408e6c8f47163c0c4805919be362c0db8cdc8f3b0ab42c9867c8e53032c372c6e5011e02445c446e5972202346124481897615fc24086e5003a1e7463487290e26032c0668049241e14dc2998b97011e31723cec4bb02fa14ac96d811b0e2631b43bac4d701dd1b9625d817d0dca14ac3cb856b067204ec3ba47978efa4a22372c4bb0ade05f46198c4b18d20a9c3898775024a04dc3b5922127fe1cdc5eb817318ba01cc0478a910dc308f40574481897605f438882af0dc204943b6876910f220bc2958c4b18d216443e68481194d1b86388867508ee12ec2b7857f003a1b84024920f242e14dc2998b970e52317404780ca8dc305f400e80cd0dc21b9439485050a561e5c38887db23822f2407880f5029605c49ff4797989e008c54a47299896008c54846e58dca31342108a8c8dcb008c20e8a928dc331240118a8e8d43068c3ce81028cc7033ca9c46579d22392c1308e6c8bd7108c1b945d38a8e0dcc21181968b0f0d2415c954e8b0b1344257457d8a9e023c213953b02e64e2c1a08343068a0c7406580c9247601142be4583a0be0b6481a457d884e032406780cb024e03c42ba93c5232a0d6407480eb253a1604136803109a6187c0e6858f0af715ec53681d510a626122bdc8d710a6267a2bac3f70752018c0744565937e003a2acc0090139067e0cf84efa35a0e02232cd9f09e2060a003c0070f850646003819086d3001c1b440bf800e02fa21cc0072a550fde003952487b3001ca5c43a5800e37121adc0072a990d66003952286af001c1ec4353800e53a21a7c00707ed0d360038d7e84ef001c6a941f5800e07d2112c007282507f6003834e832f001c2c34193800e13ba0c3c00724390616003857a8307001c1ad4181800e0d6206cc0d923e9050e9758cd2827b011c5d0409f8e1a0c4c92c401f80ca51fa003c00706a6027c00f8d6903260d7c0038183030e49d42b28197125235c4394919901a74baca15409f800e060c0c392750aca04f400f81970326034c49481431bc2376423e84390f6a195c0038183030e49d468780470302027c6b68203281237aa0a1c13d01a624a40238193000e060c0c392750aca065c0c081430f5a508443f4143803e24a40038183030e49d42b281931baa11fc6ea8197074a2042069c13d0b06034c2ba801f096e001c0c1818724ea159423282250afa050c0c981970cc615620a1c19302b2001c0c1818724ea065c1af8483028621fc3728f2107ba09dc6b68181030e29dc0c28ac5069a0d5c5e581fd172915f60c9846502b2001c0c1818724ea159409e858301a615d400f84b7032e06046ec8d0f06be050c33187ad14ee013c0268bc10dc22e52112c193030604f42c180d30aea007c25b8197030a002496082251bb23784074844919e1089609e858301a615d400f84b700124b040c980070306061c93a8565032e08942accdd50ab236ba112c13d0b06034c2ba801f096e0024960819308ca05640038183030e49d42b28197030206141af8483044a3c845628a770506008c0168ce288cb064c0038183030e49d42b2813d0b06034c2ba801f096e065c6948d3506be120c390872910fe45dc8cc83dd0ae634ac21a84490326120c0c38185005a11922b9d2c109f200241d5456580822902112c19703261eb4372401f844a007a2acc3612a310896112857501a6160c09e84f909660e1a21cc197236255441af8dd486a7198c402413d800e198c09e4347916e0674459413d81a60d4c1a38559051e065c0c985830aea16141ab88050ae6087c2b2835f06f212c421c87a3081615f43cb83e11bbe36a409e8dbc8873061c0c084388ae7034c1a9834d06ae0d1c5be8de70ae515962b28b771b5e0b5c6b4456586ae15641a3821f069a007ca288193000e060c0c39275032e06142b287a30bd600b443181f70d4220240ac8d5d0ba6227c95245eb8ab21e8c0038183030e49d42b2834d003e0d5c1ce83c503fa15f42f582d71b4117ae1ab8347043e064c0c381810306) (ReplayFast.packedGroup 6 0xd941bd80f91fd52cd607a80f712552cce7f58ff7072a38923ddc4b503121eec4ad89d716463eec0d88e24966323fc483837b12052cbe16082c300612cb64008888965702448b64b258a7e0eaa591cfcd1fae11ec7e74b2191a6067446b4b1f92e6018447d4aed822212d2575cc0f0a0e3012573c2cf0a7a2b9a55ec18905662af2574c18926252b9e16b82d915cb058ca8486f095c71c4c11d87d295c314dc29e8a1c8c4b1894154867a959f09fc4c74acd85ae4172564c58b001a45e2562c12b03052b060a98387092e0d4a55fc2b5157b0c7c1484ab993860dec4dd4ab78d5616f2558c2b101d51f862c587e10d612abe0a98387070a151c1f88182955b00340c4800b0226046455582b501420a4494b8f9c955700340c481132712046254cc4430a7e111254acfc50016077c0f3806d1d652a4e0d880130e5921360f3801710992a460c486470c9e19244d289b3056e0a423a8c41b0a1a02b436388830ea12a3e2198dcf23d92a360c481cf02a6002c01482bf025a07340c18247084601b2544c189003a06c40e7895694ff002c1e083a7084e01aa53ec4290b3529e6006813301d129de0c481cf057e534253aca7114ea3914723838b14e529d60c48a71036e41dc1ca8a7393ba164c4ed4a7192ce25a42c8895a94db00b447488dd11a6165c7258025114d29ae12391fa94d327f41bd89dc817302e40b94a6396e20c94252817094bb035c84c8a4385ae40721eac4f10751054e1ea8152921700340734875854e049241dc4cb10130aa441d862324451c6617f85b70d9b092c0fc4583881e0f9a291c189047e087a259c1e71dcd054e0a9800d101203b21e9c00d01d9054e1e985230d9a054a1e5c96b0b4e259a0a9c58305ba148c28a84b30b061a941ea890b0796054c1e9861f0e32168c43a4719809207b452e458382a60f2c29181ed03ce0f2485e44b387960f54291851502a6290c48a8a25027612cc51c86a70a4f079c80e44b39486202450585230a2a289400683d50b161c6448a813b0b0610cc50c815307960134465804907a618f42bc85770ada197c6b9870716e212cc1a28111024e03321e5c523079629120a9c5230a2a0f541e9861f1486054c293898694bf36640e8452792fe23dc35281d114e6222a291c3d51486054c40485790016149c03785c30a4625dc4c388f714be013c4588a690b4a260c1288a630c1929a62788a6194c2448416e903894c30b6416b906694bf054c5218523130e0f5447b82f5001601bc1e9861f09fa291434f93a494a70dec1cb4a45948a3bec523c2d71d95291616e82d91d71148e0a98a430b86002c1ea806f1012149c291891513de014c43584f113f20b7453549f990c63ad2435ca0514b9148e0a98a430b86002c1ea806f10d6148c43583d50016054c0378a7090d727e41ea890109fa290c1e9861f0016054c03785c310d60bcc34f81d111161dec52281ed24b9291652e81371266509c50286d7117602340ea8992940b0b5c77949f994860f54404852709e216ac52183d50016054c03785c30a47148c16e8a5c90d7162c359886b0b56148c351891700a6297a435c9f10d46148c0f68a6a8a47297c0f390bc8a33171c37943d58a46146400583a887a7002c1e985230a320ea21e9ca430b160f4c27886b687a7294c5238809001a03a415d826d05c20d2c1a08a4302a613f4435917307aa0ddc1e98a2512fe1c3c53a88c3009a4a1452f877b14d6222c536486b94a605ec5238809001a03a415d826d05c20d2c1a08a4302a615dc2b684fd0b16002c53087190a2a28944bf8a050e1e21ac024835700d249743be89f9128204dc2c18a592a92291422986bd208d27e62b684fd02e205cc047810913f228445eb89d890d71c3c2b684fd031229d4461804d046a4a143bd888b14d229dc09b894102e2049c08381cb138a2594183829f10d529de75d84531d7d29d60bd85790ada13f40c480cd024e00a4147817112ca27144a08233060e0a7c532c1370ba129860a9800b00de29845328a7183da29ac0f482d91d9d29b635e8a6894d707a476f4a698d8a0b6477b4a6594c2054c52185c3001601bc5298809001a03a415d826d069615e44bb898712f616944c1860d14c629941b2897494cb3c1435e8f0894c725dc02788b10e7a0322530c1531486170c4048a6112ee25ec4ba8365228e0b6487f4a6182a6290c2e1800b00de2024529800d01d20aec136834b068215e42b68a5f009a014c45d80cd14ba049c09b81711265297e78d82d91de5294e52388091486054c00588f7121614548b9806f0b8620142788a5314bb218c80a4a5394a624a447f4a53a28e0b6c87f4a4f80ea23e2523c5790aee15b400584df2a5e003440480e9057609b426f858b14861adc293834b0682054c2b68a4714a6293c4bd8a0b02761a9452c4a4f8aee0aec34c858b1486137c35b8809001a11140a98a4f130e04ec2c18a5908661a9c50c865f1471293e2c58a4309be1adc404858b001a137c222813b149e1a942c1845307864132529c00d09be162c35b844501d2062447b8915120a1a9452c813f11e205c409381090396241c47a843321d242d40d88e8a948f003440480e9057609b45218a4714a6244448a86211209294e4048a430b16137c35b800d088a0b841a5834102a615e42b6817b02764a243bb877b10e6294c4c38a331416)) (q (ReplayFast.packedGroup 6 0x193c4b68543088e2c8c1408ccf9fb611ec7ee4cbd8d92019c637869505820b0c15b82bd12ae1a140a981830a52234c4ac83510686152c48d80f30622256c48d895f003a062400580230822167c45791f700e602840b3821f0f0a171c1f3c80707cd31be16182b70582019c15e89570d921a140a981830a52007446989590312002c1a883430c8e31bc32f854b12da246c4ad831301e6008c45780cb00e602840b3821f0f0e171c44c91c498df054c0c1858b001619cc3e0c54307551a160a981830b16061c3e086848d93003415e832a8d0b234c4ac8153001a060c0c3854f0a8e25b40888b3512c6100e32782679fce3f14130900680cf054c00682c1056e0b0c348868500ce100c133895911a61b2462681830a9e151c088891b166a258c3278ae71fcd31362138b97915e1ce6011895a8d930b04161826711a6100c0338b2f0d0a1a440a982b70e72060c20684270d9213344ad473991a62564006854f0a8e044459a89630c9e38b2364c267058222bc16188d300ce2cbc14d834906a210942118967047a31a4347c95d12ce22bc005806d12a6170402885a91c05099e2018067165e1a1434786910c3e054c00682c1057a0adc161829b06861ce4626840d0ae2109c21286c91776099c5cb8ba9022203ac23584af06a605ca636cbbb116e26ec4e38239099a1654725818b12e631a68fe9228972f2ce40c480f118ba12dc4dd89c706f216546534267884e2eec59c842306e610942b8800d03120e1c08a8b971752097459a8175012e31744e189c7131e130c2e5826698bb0a0c13f8e62989b054c00681830a9e151c0888c4d11b623444728c4f81f22e4a626c1530306151c2a78b3517262e045d4c189175238a25c9c18917261e945d4ce1d0366387a5c9c189012622347db8a8983723f42446c1b111191ce60a9800d0312269446c87390306153c2a38111174e26bc3278fd71f8a2a247164739884e10945dd89a7175226c2201c067165e1a14347869105820af415b82c305360d0c39c8403084e10943648b931776269c4d88ba91349100e0a9858b001a06240c181870a82153c2a388ed139e04442238b35143a100c59189e1004e2ce41408e2c8807153c4a7818906a20d0c2018405043e032c4d188cd033a01d40108e0a97270d0c14d82c3056e0af416086910d1e1a1459780670e7215c421384250d922eec5c98aaf0e16278451889cf175316543d24b938d1e2cbc1a1829b05860adc15e82c10d221a140338739084e1b245dd8b3908460dcc0c48b9704ba2e4c4f089cf17421e925cbc1891ca239045c8828113751b260338423084e103416186c911bd2e4e34283430ae21c2c2e38067283e108c1b98425084e2cbc347861f056e0a6c13386850d22130c2668ba913ae11ac94c4267977604943b3876b0f9221741338b93137645ac4e34b93977606243d28ba1036622e44c88ce1061e2d6a39cc15312b2234c4ab896d02fa061c2a6941f0e16109c1f8842508462554457895b12ce0dcc187822f099a008c5c887130f4a2f2c12e8738911b06dc14090ba812751140d881b92195019e00682bd05860d241a88b930126229c47084150d92237c44688d503ee019c0734b95804a2372446c2c301262e4c45382c111a60af446c82b711b62cbc342868f0312062c1c288dd004a2e545cb46c985860b0446982bd11b20adc46d861f001a1b2431a80ea8d93229c11c817f05360d241a888eb0e1e0bbc2868c2511aa07e40fb85a300921b24444888d0e6e4acc056830f00e645b446b4c25875a002c0ef818b00a216ac03685c31dad024e9368092981f008c4574bcb9cce0e2c73447a583121e925d0c1b31cae0e2c72c4b919c8e514c7224b399722390a049c17d17262cbc342868f0d22187c00682c1057a0adc161829b06920d4407586351672024c5dd8ba11376269c4ef88b90e1e08e4131825517212e865dd800d01d60e142c58bad17961adc5d082d7171e06cc71e4bcb82a6060c2c5800d06b20d6c2a28115166a1acc71782db1c35024e4ac895712b625ac45784cd05de008c09287670f92024a59cc00d01d611ac1c2861f081a15c4257811516722f260fc93a103ed2f1e4af895b06f6258a5ddc021004e22e259cc38516722f1c4d393c317752f1e1c28bc7137625d44eb88b9031603dc0108e1c978f133401381250ece1f245dd8b3b03160bac1334bbb804e06247238e590366329a59cc38516712e4e59786850d1e1a4400682c1057a0adc161835101d6039c2398635070a2eec5c98bc588562f0259cc95712b62ddc59c8b329783002c1d34b938b1603340308b930d6e0d6c3594bbb91b62364469838511ba09545d64baf8a921ac25d6cb9717322e425d4c4c9099a27525c9cb93134a255c4d38027171e2e445d081b305023a4a5d0c18905b239925c8c18917212e4e5c9895912b609545cc8e671cd20e2c7364b99a2120e4c1ca90f8972f390c8458393211d2e5672882811c812e4e0c48b931702009c12a8975031651125c9c189171e062c4b98255172339540d98e6c971f54047214b8d826e3e925c4c955031625ba5c0c959004e26ea5bbc95901ee258a59dc97906f625f259ccb3b06f6257c59c89789677258c4be8b39804e062c70e47bb896a2cd459987ba966b2cd44e180f312792cde0068111070a0dcc46d88dd11be238c47288e111a2) (q (ReplayFast.packedGroup 6 0x27c08e868500ce054c00682c306a2195c59c81b301d60cac0c187b9070a26ec7238b910b2a370416c837b06e611a44e38ce51ca6270c6d180070fc218420e0c09f023a1a140a9800d05820af415b82c305360d442c786930d12060c1a387b90c4e00c406687a711b626944dd84cd01ce04940a2876b163e1ea40c5823303811e9e3d393331c592e5611d82331305189e04f806703120b0415e82b70586189c4d28b218062097a313c347023a054c34981830d12027c16082b705860d4401886268f8326544fd85cb14011ee600681110a960452313c00d0312032c72a8c5d1c3e05ac0884347823a054c34981830d12027c34280670312002c16082bd056e0b0c01583471caa097c4d28cf118ba45b43dc8e1e868f04740a986930306002c1a3862701351e9e0c48c5d050a39d21a3c685056e45b41a382b70d0a45b43d382c3058206f4015858f013e019c15e829b06920d4420a87c1134a263c03c8e191c12098470647c1847233c40ce8991099a0494914876b00921ea40fb8b8903811e9e4df819d132906f659088da813f0474342815305861b240c1809f037a099e5ca88a6837b04740a986c90306027c5dd8684813f0d4408e801d0196027c00586270bce062400583510686028410f87c10bbd027e67a868503120b0415b82c3013e024c0de8255170106f612a88da813f14a41a8811d003a032c0398cf50d0a019c0a9818900160adc161829b06920d0c2c7826711b623844738cf911da1c341898cfd0142234410f81790b8e17e437381f911d62354177818b0466027c3e987a7111e1dfc0de86f5050a059a67ec00b0c4f15141d542678d120d4408e801d019633d4342806705820adc161817d004e099c5c0862701ee03cc4eb854b125d189e67c89e106261c341c285290b1600340c4800b0c4e02844c8854b02d615140ce89d7088e2c8a313c07302a600340c4800b05360d241a88343043e02342fc86270dce07e40b389df12ea1dfc17782330fa533e60c4800b06a20d0c2a880a116b7176410f42678b1600340c489c716b60e2408a8a1501ee099c3278a310a86111c59181b1269933d634282bd058633d267bd24102cd2d6e0c4800b06a20d0c2a4854b0bbe087c050411d8d0a0af4161811d16b633d646c8027134d0476005811d04f710ac1d3411d85860af41608031023a23644d384cd13560adc4d2857f081a1a14033818905360d441a188b519e208e48b6821f00e6171c67380af0d2a2ce43a787530eae191c447876910c2048c8b5827b13621bd42ec89b699e322d44d581890016263404e819d00f2382a676c18906a20d0c8b6821f00e6171c9f54ce78bfe167a5adc2c3056e0b0434281b503122d6c66ec2550125335e470802713a5303e87681b921012d6e160800b19c2167a0dacb8111b504762b8868500ce00340c482b705860d441a1825f036a0454607821f19ca335c344870b16b6067408e4cd78312097c59c8ba904fe32f6105898e981f0adc0da818900ce097c2bf86850b16303c34a86570ce61bdc0d98b8e981f15fc0338689197906d6033857f0ae20d0c6078cd7023b1a140c482b706a20d0c08e81b513462ddc10f4cd78cbe335c34a4c69938e487c45b4c0f8312019c12f857f0ae21a141a18203033a2d6c32f86950fae1c2a5adc2b7023a273a3ebc5ff0bc5097e5ad8e54836b273c12a8b38823b019c342818900160adc161829b06a20d0c3eb865716722d6c0d981b519ba393c12f811d19ca33842ef411d8312171c10f820b11ae263c13f809f0ed204725adce6104c239023ebc70d00ce1a140c482b705860a6c1a883430b1e2ddc10f8ce516b626544df88e1061e08b40ce817d1caa398412f87d696b71c34342806702a60adc16183490b9e172446b898f133a0c4c21686051166264437384cd13420bbc5ad4b778bfe177a342c06703120b0415e82c306a20d0c4ab8c0f18d2339c34a868512be2ddc2b88cbd0062087c385895512da173c672ce4d19ca39c25bbc2c10d0a019c6738c0f05860af44ab82b702a60a6c1a881830a52234c4ac803112b62ddc26685490a9604944b6891b19b21d9418980f329061dfc03981668d0b339c63482bd0582255c03382b70586336c3424ce7981e0af4160895700ce0adc16184d300622dda66dc57f084a167c34a4c69981e0af416089570586234c03382b705360d241a8868b19b61a1421384250846103401588af12b6259c34784cd047a31a266dc2c1058600c466d868b0d12303c15e82c112ae019c0a9800d056e0b0c1a88b7701d6039c32f8ce70306033424e806319d30dcc23a4ce792da195c4af842d0856259c2ef8373070a256c2e48b91179633961308e9499b70b043458c0f057a255c033815300160adc1618351068600ac5bb865f19b633642a58ce38306338621483a699b322bc015895f11a62564006800b0222246c04d80f300ee38125bbc8d3001a04545bb8c6f9c3a38841308e2a981f0b0416182bd12ae0adc6378c0f0d12336266dc967115e257c0c4800b12da177c2e4821f12aa027403c925b1ea533664698c4d12b20e144ad8023115e10ac1b982551731303e16082c311a631bc36480670d2a167c4ad842d181d335e3858cbd8bfe4cba637c6c9057a0b044ab82c311a60adc4ac806702a6162c006818903061a146378cbd071204544b18b7704ce) (ReplayFast.packedGroup 6 0x105617f82fb12e2163417f82fb12e201fc20a8c390b322f842748c2906022d240bd862d093a191c343865b030630c4290851d0a2e12fc275cc2b185e30cc20b8bde893b0bfc17d8301169205ec1a482e125e61a645978c310976135c56c8535185e009c1558891024a01243b48ccb105d10561a0849d082913a617d82ff12e20d04389870d0e2230d461c8c37082a11e424ec68725961c1a23cc34b0692184436c858d0cb21a5a20ac34103061b54563870680ff0bfc17d8c2906022d24170834b0ada15bc20a8c2b08f201fc3868c39030e150c1d144798ade15b417f82fb0692131426584bf185e30dc618863519ca1274674407f882e3404294817b196e15ac039873b19fe2e2c2a28551186630e4353807e882b0bec17f8301169234042b785290ada30a40bd82e106961054545847917160c2c274889b09d6194c2b58411083a30b461a81870a8216d461c8c330c1a1a9c28c465385f60bfc1808b491a0215bc2b68c290e1a30e40c38549185a30c41bd83831ad513ae2b7852905fe0bec1a484c5099612fc6178c371862339429f85490c8e30cc61c86a70de113a6170834b0efa1cec0a68cff009201cc06444799a0205ec2a8854f0a9630e46168c310e1a194c5eb441585f60bfc1808b491a0230a4170814b083e2d24680856f0a5215b40bd87730efa10544128479171601dc61681870a8e30e4618870d097e15aa23cc5290a8a15442758c32882b1dcc412877f111e1df45a48d010a5205ec5d58c3119fe2e2c2a285510a9e30cc61c8c2d0e1a0c3435386f1082a13a423c856a9a0f336c0a587770ed2048442580f102ea2e2a682cb8b1846025c6164d01826e04ec5c5854518652eae294854b0a7e2e2c5d58cff861605922f6c14905fe0bec1808b49026e0b842f6414985fe0bec67a8149185a0c045a4850f0a0a30ac67ec39d186533d617f82fb06160c045a48137068215c467a850f0a0a30ac619842b0852108c6148a8b186a30b42c8807702ca1e1442e94430b8e172461c86ab0e1133d617f82fb06022d24206871102f633d48e087db19f3132c614440f826e1c440bd82e1185e131c964414985fe0bec1808b490e2205ec0a48c31081e33e43b991c1104a33f461784c70fb610446144cfd85fe0bec1808b49026e0d6405f8c330a9213ae61c86a709d5103e17d82ff029230c41808b490a16103c2688c2e99f30bec17f8301169233d609b82e102951fce2da860c82930bfc17d830b06022d2409b871102f60b841a581490e761fcc5eb8c288fe70d2c17082fb05fe0c045a48137061605243c1882309820d042858505185e30cc207856f09b22b6461480f506f6122c323864918721aac383440f85fe0bec1808b490a0a30cc27e840f03050526260816502c601cc03b80f515162b6406480cb0052012400e8be11852165c208837b07321fcc8e08148881f0bfc17d830b06022d2409b82e1069614fc2a18c3118721304324840f0dea224c44c91c10f0e05940398077151603240248148881f0bfc17d8301169204dc388817b05c20d2c2e385c9186a18342da8c2b0a1e103c9644cf18c921bc2672c6350d31336e09b813b171630cc2a2817299970bfc17d840d082e10746158c350a4216d41ba83da996f105c3ed91c1029a012402780c91515218e4318eb503da4052201c349080531be03a8b6b845e02ba5b1cc6f16d62d8427f8b6296d714042838b6a98df142c2878505196d31b607982a102451896263862498bb05e420a80770a7649125eac1370a6e332a5d3c2c309b604d21cbcbd50fea0e5a5c2c107170715440b84105820a003a00fc42b003d2cbe26d82c30d312c8632786f095772aec5908ad501f22b42590c0f301ea2fc255dcb85157603dc5c14b1f883217ca0bbc53302ed1ee60be84cf106d144e28987a9887613ea370c37b01ee122a364c65f25e50ca632f84d30a920ca2349c4210dc11a2e34490a903da3b42344c1e903ce3c32342c0f50245189e20f82a727a517161d685ab06ca17141b88f0088070d2c0e54347a1ca3d72133c5f90bbd097e22f818283830d7c919935a836b0a1424180fe8203109c0804067802a00646fd400785820af415b82c3001a162c0338685000e07042b8856f0a82153c2a685470f72111c12f81b50b1619cc1338b3511a203e4472426784ce0d1c01088d911da100c4724347919a230420188b484cf00740a983511656032c1a98267036206747e289a30c9e2662133c18916463edc7e48fd504c226ba12fc1c100ce0adc003854d0b16151c33982c30f72153c16082bd0062062413387a704be2e9c70f426791b6269459a8c6e83830af415b81c1134a0b0c46d80070d0a054c00682c105360d241a880310656060c2068427084a167c63641c1800e1a14033815305820af415b82c30d92060c2068427084a108c66d80310b3e0dcc08e81c1116a26c41338595134d099e11c81891cb633b40ce898c83832ce40a9800d0312097c13f80eb175211d42528114823b2eec133409f8312317459c40078d0a054c0068189056e0b0c08e809f0382001c5978b39068e060c34584d318ba04545d44347813e07043428b2f1672001c0338189057a0adc16187b917520e1413f825f1cb223649e180f30a96249a003c09f00ce062416082bd056e0b0c4d28b2105860b0401882b7137e0af44d288a10382)))) (q (q (ReplayFast.packedGroup 6 0x60c25d82ff05f630a40808c35083a13a41808b4905c20d2c1a08653186e164432e82230a6a103e28c8c308447168c0bd834b068220dc2078bd310c22a2c2f788390b8e172461186e50445194e25d817b09a6136c6188ad90a6a20bc2b5920f0ed21df4024814b026e2e2c0b880f1023e007401180cd1515099e17f82fb1852040461a841d00fe13a41808b4905c20d2c1a0858f04ce194c2d186d30dba1c240c18c390b3612ec0bd84d3186214d441b856b241e2f4c430877d00922a2c2f78839029603242e481370dc9194e13382ff05f630a40808c35083a01fc2748301169205ec17083410cca30dc3708c39061a14840c184bb0d1a134c36f8c310d3e14d441b856b11321df4379814b0b92172c09b8d0519b5148603f84e905fe0bec614830116920b841a585210a3a145c6158c2f1866131432946e186821c2438586d50cf31a1c0c1466584ce163c17f82fb00fe25c41a0865d0dda30e232ec2ff05f630a4265807f09d20c045a482e1069619740c185210a2e30ac3298c328cbb0bfc17d830d1852132c0808c35083a01fc2748301169205ec170834b068215dc32c8c3109aa2b6432e85390a7a30b45c58d77184e192c2d6804b047a08c44388a8b184647040488cdb02951976157817b105e295c9078769047a01240928a8b003a033232cc5350c9220dc44c88790de219e434f861f0dbd0e0e17f82fb1852040461a841d00fe147405f81831862136429a864917ba2b62133c2ff05f6040461a807f09d2099c28b8183070612ec2e3858f05fe0bec614841d06022d240bd83410b461b4c39185ef0d0e134c4308707186220dc29a8c3887070bec17f807f09d204041338517030612ec2e38c29186a10741808b4902f60d041c18c39061a166c34684d30dbe30c434f853525c1099e133858f05fe0bec61986590cb7171c17f82fb1852040461a841d00fe13a41808b4905c20d2c0c185210a3a30ac61784c50ca630e42ee8c2314f60b4a32cc2ff05f60c0413383dd0b8e163c080807f09d20b841a58341082a196426d859a8cb330bc25d8b49186604ec6148c35083a05ec56c8481251230c43bc91c109a621743ed8c3728860b4c298888515160074394441585fe0bec6148101186a107403f830116920b841a58341017e1962133c2ff05f630a40808c35083a01fc274897106022d24170834b068230b413384151866041428e80bf0306196661884d909022b62133c3410da6099c2c687230cb21c1a20ac5df0707145c35587070ab61b7a082cc2f098a10740bd865a820301fc27482ff05f630a41808b4902f625c41a08415186e132c0808c3908f2175c6168411020a0e0c2f68c330cb714b496d45ed8a2e1aac3838d630dbd0e0e17f82fb185e30b4614897106821b4c2da870718560dc42c683650cca30c41c1837b09d743e416c9136820b0bfc17d8c29020230e403f84790bae30b42088415186e132c2748301169205ec4b8834b0682147405f81831862136456c81050c2214cc369882f0e0e163441186470cce1b84613447986960d0438486d30c19041628e82ff05f625c42ec85d70e3618bc96586de82030bfc17d8415186e01fc1a5830d09d6060c32d8c2b0b6a1844306858f0b8e040405f84d918622b6429a8649238a4c0c025410186960bfc17d865b185616d430685c70c22163c03f84eb030611e41868c29082a30dc26584e906022d240bd897106920d042f68c3109ba14d43249209238a104420f8895185a2a2c439867d05460ab46138be1005204040658293008604122f6c2ff05f630bc186830116920b8426a8ad90cba192c6138d77171604dc29e85ed110a059400e802300e647dc545465d861a012c4378871111e470437a928919fa30b232dc07f09d6060c17f82fb0602197417f82fb1852105c03f830d082a30dc26584e906022d240bd87d9111e196c2e391c50c92192c6188c27017e103c6bb8b8a8cb7215418082ff05f62d240bd807f09d230a420a8c370996105c3ec888f09d6060c186834b0c1a183c2d1858f0eaa196c8e2475585fe0bec1808b4902f601fc2748c290996105c41888010dd62f743aa485586020bfc17d8b4902f601fc2748c29082a30dc26584170fb2223c2758183061a1bc432dc6490cb5194e20b817b02761a9c42a852f196e30b42b580730efa1cec67f814d1716013c0478a8a89d70bfc17d830d1852105461b84cb00fe13a41808b4902f60d2c29086dd0a2e30ac3068c33082e171c353849d8a5e4b8223cc2ff05f630a420a8c37099601fc1808b4902f6191c23c81830a42147428b84ea88f31ba420a807f05f611e4329849d2a0a184c05f866a8ca711e42c7864705fe0bec6148415186e132c03f84e906022d240bd834b0c1a168c2da8c2b082e194c618853510622f74400875595b2136461783b586ca0ed2329c2fb00fe0c04329465d8a6a196e6188653817e146626a80ee893b163c2bb864705fe0bec18686e9186e171c39186df0d3e47e437784d5112a52dc56c44798c8e0bfc17d830d1852105461b84cb00fe13a41808b4902f60d2c1a0860f0c22171c2da8c2b082e482429e85390a6a2e2c6168c31093210040ba441580fe13a417f82fb18520c045a4817b12e20d241a584150c2211e436c85b518721a745a98697185612ec2698ad90b1a197420b8c31184e14d415080f70ea9) (q (ReplayFast.packedGroup 6 0x142c206817b00fe15ac3be814b026e336c5c58087074d01fe17f82fb00be01c45458427185a30a42168c3506022d2406a8c2f0a1615c4206817b12e20d2417083410a7214cc296853b187230c46198b8b0d560ca46b987090e0e30dc61385c70c8e0a8c2c883070f9a46fc43882312382308c0a5808d19b501c617d82ff18520d04170830105f60bfc02f80d500e22d24617850b081a01fc66d814b0eee1de44398801020230d40828c2d084630ac0278365076d041602f857105f60bfc4b88349068214e4299852d0a7630e46188c3317161aac194810f0e0e30dc613864705461f32080c2e106020bfc17d8b4901aa30bc285805f068201fc66d814b0ef220043bb881900e203dc2128429185a30ac29c852d009e0d9461c8c330776117435585a30c3e489203fc34105c20d2418082fb05fe017c06a80710ae210345a4817b12e201cc03f8c2d0a7214cc2968c39186230cc35583291ae61c2461b8c270b8e0a8c1838101186a10a439e4101847a16448df407f884610946158c35009e4fd40a74071969203dc617850b0ae210340bd80ef00e230d4389920f0fb215ac027872f0efa30ac0a5813719b630a45c5807302e20424618807f06f60f92038c0a3169230bc285840d085230a4615807106ca013c90783711a1103de61784c51851035602f830105fe0bec5a4817b05c2035461a842d085230a45458c2b01ee158c26584bf186e30c431a8b5105aa309c5f0830704720a7c8e840f786020bfc17d8b4900be035461a84291856143c2128c2d085a2a2c6148571081a05ec170814f0ef21df439b80f70ad62f5c29c852d186230e461986ab0a2503de18082ff05f62d2402f80d5186a10a4615842d1516013c614840d0e220cf461b80b10c6a0b540128be081ab017c18082ff05f62d240bd871301aa30cc28280f7084630a4616810118621e5c5eb410185fe0bec06a8c3306022d2494482ff05f60354619805f01ee108c616852d18520c045a485050e2615fc206817b12e20d241a087732382223c3ed84cb186e33941948647065e30e207bc2ff05f60c045a480d5186604ec282805f081a0b841a08c2b01ee14ac2968531186230b45c58427151630a4027823d029a4fdc3bc80730e6e4a4c058802315b103de17f82fb06022d2406a8c330e26017c2b8840d068203dc61b8cf5171614140bd928923821f6c26084cf18622b64084817081ef0bfc17d8c2b01ee30e41808b4901aa30cc282871300be10340bd897106920d041948c31251247043ed84bf185103de17f82fb06022d2406a8c3300be15fc1a4830d0d4e14bc07b8c3719ca191c37892d9112503de29782ff05f60c045a4871300be0d241a08cf5171614bc353830d0a0a10340bd92890292470437887db0c8e192c2678c2715b2041c14940d580be15fc2bc830105fe0bec5a480f7186e040434f86d30d9e1aac61c830d01aa30ac2878105186210ec67441498a1e10340bd889919f220da06ac40d0856108c5458c29185a08f42c8853901a9040602f8579020205241df86de82930bfc17d89710c5d040617f82fb01ee017c2b8857906022d24615850f02021ea436c82ff05f630dc02f857112e20d0461881050c6230e2082c4c10e26017c206857906020bfc17d8b4902f60c3432c85911851040617f85e700be15e42e086de81ef179c02f857905fe18d407b86df077e170207bc34900be15fc67282ff05f625c48ee407f884630b202fc2fb05fe25c41808b490692017c27e85530aba142c2878505185e30ac61980f718720c3403f8c3709ae18d40c18ce50d3a1504323858f185a041461a85c9238a225c42e85ef0b460402082c5b502034774912407f85fe0bec07b8c39061a0c045a4805f0a0a30cc2858c2f06b230c42878c2b0abe154c27e897105c20d2c1a081490c922e2c2a2818309b22b640808c350b6a4da403f858f0d3e4f340254101855e30a46188649061a16443e685ad10de08f4118888f1516308c8e2808d23e501fe2da807e81ef0bfc17d83011692017c2828c330a1e30ac2858c2f12e20d042a1835b09ae13646148c3715b203dc61a85b50bd903de157834105fe0bec1808b490a0a30cc2a186ab0e121c1c32385c70a1630bc2ae89710b221f3443b885d0bde168c03fc62f2449017e18082ff05f62d241a48341185201fc2748101186a099c1118c3900be060c36a851d0db6145c384869d186630dc2c8865b020a30b202fc2ff05f6088c61c82671852040461a841d00fe0c045a4834905c20d2c1a084bb00be134c26d8c3115b2120435587090e0e171c3308c2701ee0a840908d070ed64e9c42e81cd22d62f8202fc2ff05f60e0c61784bb044630e46148101186a107403f84e906022d240bd8341186e164420788370fb221e44308825082a30c402f87090e0e171c32385f5066a19f202fc30105fe0bec5a4869f0d5630cc09d805e882b0c0417d8518881f0bfc17d8101186a0e0c1118c3900fe0c0420782ff05f630a461b859106022d240bd82e1068211dc29585330a6e13746198c2d17161aac38485dd184608c49098b85184d0e0e17f82fb044630e46148101186a107403f8341017e135c20a84d9186230dc3558ad90b221c2438385c70c8e4fc45ee82310a66308c2ee8c2c84470bfc17d8101186a01fc61485210306088c26b8c370b220e0a111c07f0a42) (ReplayFast.packedGroup 6 0x45a1dac50707692bce409876495e3107c3ed4aef86f601dc7c443e386f610441f14aeb86f62cca56ec1ab039916de2db94a925052b6e20f8ad6876b105c1da4ad78a6a200256acad515ae14242858b6495af2b545b0851119712b56283850d0a1e2dba569c08d27792b460bf8836951f18d428e847490031c3490440ef81de1dd617d8c2681df03bc003800d065601c40768775100121d61fe94188eeb054c0c180070d361dd41fe800b0c5a16d41d3486782f20352400c00d01da0c04005860f0c1616d49d195408fbb26dc4d58927131a106618a84188eeb0c040a9800b0df21c0c5a2860f0b6a4e8c0aa46e383160e52354c11b172e336234bc24f03991a5648f943f116118b6a0c860a872b159c5c88395071a429a2dbc4c910e9159e722909d036e41da2b0c3650a0e0a1a2accdfb1c0206cc8eb8dfc8a4b1c349ab449d898a133456943bb8c6a46ca161c4db05861a6a06ac4170a0e0352175c507098a20c440083ba8583156404a42b78716388a131c105181e397a082c1b103663a3a077c0ef23ba0412077c1050ace16343098b5301de0d2418087750d3903be5a985670dc6147429280ee820b041434b862d0b19041635d867506a20d2414d82c3057a0b0415b86110c1e16d42db85c70b1a18b434a85770976134c26b86e306e21a7c354861d0d5a2b6c08282eb04c62fb46418c87191e31fc6448c8d05ca0c1c11984170a020d9429584331b9e1f72131c56104c6326464d8ca3193a127465045619812307c60a8bff183a127620b8365151d098e119818b04aa364413142eb82fa2c0457c8ad7031609546c6410595ba12742b0810505d6193c6ce8df485d705f45688afb15fe062c2198d96820b0bac29a8105046615a6386830d280654f2082c70d061a1bcc44c889b256608ac08285690a02141c6084569980e13fc60141058e1a20dc0828417180237c45f245618a6a1c3418686f3113215844338beb17d2140420b88368ac305f42b0856915de2bcc57a8365185d219e1198535061a14be379889b0e1a13f617292b2893b1c3424e823309fa322c6428af70a5e140420b817d061a0b943ee449d8e1a2fc46028aeb15aa305c189841702fa127227ec2330316219c64f8afd061a14bc0be84fc90cf09548449095211a114c21a88670c512b763868add192a32045838bf702fa08cc0c5826295bb1c3429a8add18f62f9c578831305ca08cc0be935695bb2b745f78bf5185a2fe256ec2eb0466062c5848add19262f8c5824b09992e2c245f1c17d19a12b7629a84331b2e0c3427e4adb95b62b7256fc02702492b766218c3918d6319c62d8c5118c60954219836521f52b6e56d8c3b188e30a46248c2d18952b6e3868adb15be317c5f18c5518ca30c40be80270a0e105c297924310e92b6e38685351856105c56e84170e1a0d942838c2f15b631040be91ec985f14d438683130c9e374c9044c2b98a6315c61e8c2b185b10cc327825522312b7661f8add18c20c4c327817d0a024822613c2bd0c6e09b252fc3190de10d6e52f835a8e47134c39147e78ae215fc258436b86d61f9c9734c238852060a5f0c3bd03052f7e27b836897bb054c00584ab0932060c13b8b8297b715042a280a097af18546794bd387d60e125e7c04706992f2624d846388c6060a053c235014d2eae2c483e126392e2e35d86190dee1aca5c1c3ef074d0cde1c3833707091dde2138776923b51742f2824529b101fe2cb84cb00fe247493b4b4987162c8636e8ad985ae39b210bc2171b760c7c0d54ac79c1a0b5c7034a8b8312471a53dd1f70196295e21585c09243010c990405d838a0172448c23f179121c62a2938a90ab011ca0547cf89420e1a16fc2e304aa2f3c3e782de904b142c02682f1241d200e11a8511014d0d3e022834e8f7f1aac8fc47a98a82108c0c1432f8e0a150c2a4844081b301141a6408989ae530202ec1a706ea0dcc06c802f08564f14044805d065d1e5e1a0834b04391a4630a869108de4c7a3bec3870ba60e123bcc61b088a110c276849103051dde048924e8ee7098400b81e70f7d1d5612081cb06860872394c20b273d1c6e15882910ddb0d0413646e590462252144c007051219ba370c37306ea108c1b446dd8dba0e2c9ae46dd9c72414236dd2c50fce4dfa36cd37501d51b561a5835104d91a4e852826122a919969c780e887ef0fdc222465d89aa03a232dc0bb0135196627c84448ca7185c9ea4631864a2e0a317c53519e117b629a8b208ac7212c185853701ea1d942afc77f02c5157612782b3030114b62d1860c814f4a1402680a68a431bdc2f045198e1e0c2c9c04517826e052a289c41f18dd05de208817689fb1c3417186a726ad13a62c989210f39120694f80250b2a528a20cc53d00fa173ca854415857e072a207c2cd00fa0c5467b43e988264dba1dbc4130b9a0b3440183e8870715346d8840a86b7144417a814c867b0c4429d81668673008c15084cd02450cd62bf84d3070e102a197c24301910ca6191870685ab16f4a3b85c08527510c938869284cf4e4419c833d0b5d088e30b846b248d052617a8bda820b14e4208883682031c342e58419241103de0bd85112766211206ac4c506ca47aa043c3012a7d01fe154867e80e318d434e405f85fe0bec02f807115160354617842b085a30d4389842706820b841808b4901ee))) (q (ReplayFast.packedGroup 6 0x26a40bc85370ad1089e32380a704de0e1c1bb800d0c2a110c0a980210c3e1a7c11383b10df21bec33086410c7a0ac43df88870226198c09580df03062d8c20683e313aa22e44eb89dd13b205fc388873487c71b74494813b026e25021d8c38701fa0ec420d8a0312722794506853714be0e6c44b860b084a201c1f189f488370d94262844f1266279c45d89f102f22b6a1d8d1650716454a1cdc41706ca280c45f8939140e283425f817f0a6e297c56b8897076221745ce4227831244f48a1909f21b60d8411340fd93a2275445c892f13ae2784283817f083614dc25e8800814f0e1c1bb800d0c2a054c0c4802102320e6c5be86730cde1be437d86830306103407e80a713a2275445c89bb125e275c4ed850702fe03e429b84bd0e263fbc8018fff1fa63f04922801b0b521c5a07ec007001a04640c48697084a00bc5d380fc814f103400383770016008421786c1014e07ec03582fd0302091c0178e7d16923a1a053c00706ee0624005861500da029c31b802d005e037c0e686430696550231bc1890c6d1b060c4801d039e2e9c08e8c4d11a518de0e78b9104c61a3a053c007031217dc5d380a7005e08a40e645f7801a03a2053c00b00da001c00681890d3e2e9c076802f0c6e073456a8241014e22c445f88cb117622a402985c4814f17dc05388f7169a23e4487891511e2169c02880750ea1029e05386d7123e04dc76245f793de25dc40189008737062430f85f7039e007401682bf05861a5c0e686410452091c06f86c1073627944bb88bb1202107c28580a68737105c1cd897b117e241440dc50f014d0e6e20b83650a0e131422e881d103648d43fb839b104a02c436b805111ed2096463859111912046389871114551b064e8897513aa22e449788ff13ae276c2858537097a16a456545f7801a04641c3802f0bee0b0c32082bb01be04d440884bb03f617f436087d1137624bc62789d68fa30ddc30289290a1e105c1b2897b17e222fa360c00d023224cc4f38c4f137918160c483950c0a06e40d890d88c0b06242708e7a8bfb256c4ae8961123622bc4b1896911ea254c20b85370e2220922fbc02f001a04641bb85f712b625744b088af1576234c1b280231c4517de006811918290af60059465081503f6017800d02322cdc3548b351821008630a86cb01fa18f415e85fd05ee008412581810d96185435981fd0df61bfc2fb868d0c0a2f8a2fbc60f0afe1a6a2d7c3230d6513865d08b90876f0c3c1898c78830b08ec2fb40218d96185431e802101fa17f40c2859e84cf060c0fec6b70a861aca0c2c68d0d9616f430a818523c20d5c38086b282930dec1db403382f205fc53340218d9616f407e85fd05ee185431e82bd0b46187c34f8bd70d360b0ca7b857f0ade12ec60481fd183a49b41e6857323de16bc01091e10292171c385834503ed00868f781ad00660084270817d004e29243e88a4b10ca14cc20886c104ce2aa2432cb6910ca3302133c17d0a661b045bf8c770a1601e41334a4b96e63324432c865295221123e8caa716da331c6618cbf083e1c3c3e84a49804e165451ecad91c7913860d68033147a107c2708ab3162a2c5c5898b0f0e261f4629980f689c3107c0bf84e116362c645248b1089c3009420f823902fe1c4c2ca929f1d263a2471e8e7b10c2113c3ab87d1106e02bc1cc84e107be46a2010d1ef004228f45828b0d160e2c2c581817f149516be12480c90302011c160c325014100868eb817d23de29340108325284e0a441604021804232bc54f8cad195232c46398bb90e2614442d740218a1600845528cb3196a32ac63a8bbf0e1e16be18a80f518b90086389802115362a745378413062a01f4550817d0a6603d4922402184760aac0108b9b084216ba526ca5b16ba2d545ac8b5f16ae292e2108a498a6630120a4ca4d02922a045fe8bf717f62fcc2888a4882932944525841f0e1e052407b888910ba2e7460c8533181529465428a8317ca2a1a526cb3f167a29545a08b43168e14cc208817f0d81292e6098c1b181a30842858a498a662b2a51eca4d147a292c5248be514a1307636586150b7a305e1ce86b6982b0474608809f166a236a608c11d1751302636586150d652f5e36585bd0c2a18f434183bf0792060c27b86f917ad301e4878b3111fe23e448185cd0b2a4572602c4bd0d81300e03a8f929803055c23b8b3501f2236a5ffc91711f2106448146c18e1e14243604bf98496183a5fac53d01a91b063ed88830d812bc60bf84bf15e107f619181fc97e300940534bef8a2a14fc0c14bed872a2e8472d4beb88fe0a144e14be99e660b5c7ab4be7879a19922fed4710c2a16340a986cb0d6618540a086cb0b7e10a431e80fd057a150c0c1868d0d062f9c37f85fd04d606025f3d4b30c1d2f9629984110e1e03da5f1c18302a616325bac50b0a122dd25dbc237083a17da2b3c0270ace39ec0d98e568f7b3ed437b8fae8097012c26787bc972f13e41d14b6f9d3207b47a84b659d7a0b5c7764b6188524d82599d19b269d2c262ca94a48e7f1cfc5e648758ae221d2021c04301664f22551c24106362a8a3d8c03f27761ec49864b01a76a1ec43944aff807e53aa57dc035292d2be604d93df0139070e62c81330192070c0184af7841e4c349a58bb680af1cfc8c1805706de0514a364af5912a208c245411782e6) (q (ReplayFast.packedGroup 6 0x1f1c12b82a905c619ec6ce82612566081484240a9a7fa003449e84bd129e1c3429a80a703121a7c18680a9128e19243178893112a22648e0881710e61da431289270292044c4688295166a0abc090414985f6054c15d80df04da23c430f86cb02f60b9c285883724ba11742068049075e0d8c1ed89328153253c006893d014e062400381490c9e02a449541498eea249c006858b0892110c49e80a70292046449582551fce446423e8387222105260068007014e0624054c29505222aac0898341068a248c59786cb03f2075448f40a7801a1a7c32391f927fa1dd405480a7127a253c29a870d029e24e425e8149061a1bc444c832b0a82054c3d4818312661034213850715a222b20a7c0a7129e24f429a80a927fa47e42c586470d72135c3868775124e054c34f85410f52060c499830d05c6109421386f1128a22b4449889b047a05fc8e092b3029e0a9c47880e111a1029e05491f9000e162c3398153001a029c18d88870226136c0a485410202060a0a4c58b0d7104060c483ed07de0882053c0a923f24ff4003858b0ce6054c0068189014e0d0436788870d72044c2a084db16a6060c212859f024e100a053c0a723f24ff40548ae102f2001c32381530b16003434f86b90a8205240c187a9081a1094213837325822a3c08082270b1e1a0437385a30b82091c0fb8a6b0092007429c8a5f1126225c3fe873710ba1a3c486899718de22fa347c9eb1072264a29cca3113c227c4506871305d5089e054858b0d7215040a98183084a10343d491f927fa001c3398647001a1a7c34e86cb044e03c4089828b0302091c54695410a722874518898913e2283448b84bd0e262f5229cc7c10a7204dc48245398a72333425e85f987c6275a29cc50b0a0e2402080cae102f225b44b1895512b625844b3895d061612fc2838100844f109c212800703122b0c36081cd03f200bc34741498eea0436006832a814f02a49fe91f90b16054c35c8541014e109433c80ee814f02a48fc858b0ce6062400380a701e20a3c1c38305158606b49fe810d15c205e43ba86470d3e167c0a4857f0846109c34e807106e600bc3658227083207e43868a5f0dc6223c2e58556829347e40a9858b0d7215043ba800d0291029e054800b070e47e49fe810d014e0264213877502a60034a3a854102930cac0c1410d82a6148421280ef0d0217e437340a7a3f24ff4054810d035a2b840bc8775000e191c34f8149057a15fc213859f005e1a7403884190e1a0c6452f80a71132223c3c38557287e172c463441986e627c44f08a0d05a70d9430241498152162c1ce86b8821b054c21280ef0d021b9c1c385b5057902a62c586b923f24ff43ba858b0ce6191c0c4800b0d3e04341828341068a0a2c18d85e5014202a449e894f126e249c49185350de2173c44b885d0292246c11685691a6208246d34149800e06240e6858f0b320b344a240a98bca001c0c48ae1015247ec0e6801d0b1e166439a814914be225444b88990fea21743c38419132a274c4fd841d05a5106629c8999132212fc20880dc82932b8450e8a0113462784518807d029102a657081790bca1dd420c8a1d114a28044db896d13460b8c152822d00fa1e8ca9e92b3067e1dfc3fd875719fe059c09b80f5122e23b490d8ba701c2012400e8a0d0152233404389e114a627c23d1c1891a3a347c699818b03b631c220cc1790e1a297c44c888f0f0e106429c8557931a2554403823b0466267438c896e8a7301f42e78cff05ae3dba20cc9ab12be2654116953c821b4ff48fc8775000e162c339864703121a7c44380f10a7204340bc8ae10aae1e8c386831914be2264447878702ce01cc48e822117fe1f7418081810452201c20c953d12bd201ea9e89548f4726dc48b896d06160b8c18082a50f461c6421c87168f4728040bc818928ba28c4571877f02ce01cc03e82211345155e08693fd23f2001c34f8557122e0c040c0824704821c5e4c485f183aa268a2abcae10b1619cc003888701e2191c0a981890632297c44b889910ba1e1c0b38073240a2ffc18081810aba198c114824d0e6a073c2c786810dce168c2f888c700ee27ea086d1f927fa1dd4003858b0ce6191c34f893d129e23c449b8927061a14d418086f10302223c086891b048e090448f81d512450436114870d061a54f40bf87a3021a22b412889448a73162c33991f9000e221c07886470d3e14e450e894f1402278429b830b026e0dec25f81630916208c3c145398a72201c38b8557125d201e2ab893c8e2f12fc2ab8937061a0dec57a86f08aaf04dc3e045398aa6155c29a85390e2e275a400c93d126e24bc3ecc4bf06f61044a9387d88f832b8418c8ae48f7f16a42d58a2e8c6f18dc4c946e38312259c4ed89830dc626c239ac7c1276e173c2e68a308e2f27dc49b8a01097e33321d8c5ff076118de4aa898d12de22cc61289a08c2b22cc03b899488373e6475383b31ef90f8e26284bf14050ec60a981890a42517410e854107370fd40c140fd8a1a143c48a40a78c8e089c37b80fd16f6001c053838700421b3c613841b07c61484120802f16f60f8c290824104521bdc32383770d3e0e6c1d88605082e2584019896312da141c2628ad688371bdc0c0831b26ee14821cdc6f716f6191c34f822907c614841cd824107610f8e30180ee876324cc4f389f112ba) (ReplayFast.packedGroup 6 0x263c0ea89730e3217844e382310b96089c8554205829e05240548ae1014e162c00681890d3e03c4555811902260ad414886b3060a0d041a282050d9607e413282c30e2e1dd4386858f02f20b5c0b187850efe1e1c39b885d11321bcc1c0855712de47ec0148599003a2644459899d176e08d420f81ed01610e062e381d50b9e172c4bc93191305099629c82650c9217c2132c1d5133d08160c480a7001a046408982b505220d141828aab01e2053c0a480a915c205e4597871b0bf2198c0e582650e1a19244cf896905ae0812132c179134628dc4b682d70e220816116855f2a79053e0a480a915c205e4053800d03121a7c0a7826508f60e045558119022609bc15a829106820d1426485810e3615a433182048bf326dc32489b2840b0624864908d039639ac10281b112d915a600680a7015205240a78265070204640c485810e36044c15a82910682162c0bc8ae1155609bc1a284c90d3e110c2248663266203840e5856920ea402c1028137122d15a61af81890ad24bbc72a90c50b120e349f2456982f2081448b896d026e06c471a42058c92267c4b489b3041608142b44581814e02a40bc8ae10292053c132838115560034089811904de0ad40c4829106820d14264858b0d6611ec36581f90a7200342c086532229160600681e90ca6423229cc9890c922612264c58b0d6611ec1af800d03121a7c26d8b2f0eea33943658443222a07e484690c903d226244b78971041608142b49278870311ec241858b001a062414a8fdd08ba110c1d784d7000e194c34c4265829e052405480a704ca0e1c1c0445d8c9219344e743af946e193c4e4438183120a542c5800d1fb60e0423f8c01139e441c32484431392038c1619511165d09960a78149014e162c00681891556046408982b505221acc1a08345070e422c13289a30c92267c59786cb221607e40f4896e84cb06248638153041608248868f670bca10241fa8ac4829f0524053858b031209941d78aab13321acc1c390c703aa082c4be814f22190ebe0c4829513860e1c1c0c1891fb60a148634265815228740a480a702a6162c006818925820ebc1328aab0232044c4cc82b505221acc35c8341068a13dc0c181d512fa1c640fc81f70bc228549d085cb07de4de2132ca1d06321c34570817902a6162c0c4869f052a270c3258a17000e1a6430f838111ca04d42018a0304ca26bc94780df0d6228645ba890709ee07440c1888b081a17e441b42658042187c2c58259053a190c36782e304ca1f243ea822903f225f411a8233118200a44b144038c3e18d431c80e1143226bc483829d05de1f2c0e84381943a192c50b83190e1a2b842c580f3070218d4359438183123f2400692c11fba3ee44518179140600842648fe103d225f441f8847038207ec8bb8733281a0e049748fd90822113c92243af83120c5c14a89c30c96285c26b84db140623944eb837501e63f6438a838b1fca1a347ef4317801a09ce095811284af002c4eb818913ee0e0421184270fe20dcc4f380990f420d9c1018aab1fb24c1c862414981522b84053800d03121a7c0a490d304ae04647f38b35062e03e413988e5143a297c44a8873075e0e1c88884030082056422e8f728a4b10b42ef445d82a6002c22e887f07ba0eac1d3809b09ee10ac0c1445da12e006c00b9103281a3be2201c0a7029240fa1d7c4bb09b2136c1c3837513ae285c8889103071619f218bc0a70152052412b800d02323f9c4e18c010b1600341c3911108fa4464221903f026e038447d4257814e05240c480a90b16003434f829502260ad414886b9060a40fc0208137070e444407890970312434c570825714be22643c3816704122a4c3318e7484af00340898aab0312434c4d18917041608248928aad1ee604ac1fa8580840f01041be4149801a029c0c4814904de046416b94f48293162c00681490886029c12b820706c22b3212bc2d72036005c00d8ec9233e412a103c0a9014e062434f82d7205a081c7d482090f823ecc55589a2840f029c0c4902d01522b84005869f1e8233fc3c3889914be273c14a8aab0142268c200820b20d505260548ae1014e162c34f81490d66095c4e789c314be225444c889b111e21cc3c38ae71802038c4d282e306321c340bc82d7288e01cc18b829b057e45b495982070aad0c5e07189a509b233944e484c10552406c12dc2610cf5095e2c586b909be1acc0a484490152029c00681890d3e0a540788aab02260ad426c829119ca0c1416b8ae102f206243e08163143a268c51b87830efe1c4426088731046122421b88150f8e095c17182a90fa619ec10282612109089e12d825d0a49052605480a7001a09bc08c8149143a03e4113414995c21a7c52f889323822b9c224818901e603e413f88e5210a038c4d7826104ba43dc235847301c2533486e890705ae202c287814a815324f434f894f014e06240a4829512560c4c2f6889b0c9e02a449c870d0b161acc1868b3511a2038c49382e3053a09546e190d3212e4acc11481e1035e247c48d8719082a00a44a2823d11590c367f3822785ae3eca0a4c0a91272253c386893d0a6a029c2c5800d03121a7c0788aab0232044c491826f056a136418b86b30d72339426f89470c9213043178895113621cc41184890292434c10581d5224a247c0a7c7190bc105260c48437102a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22dca1f898f0646507c120809b043909d60a480a904ae003408c81ad006209760c48ba904ba09d212bcc01166a23420a4c0a9014e054c0068189063e05241a8829b000e0acc15882b502260a5432386f90dee060c10f85a10976183c12b8031041b062418b8263041a2ea412ec1b1151108360c48cdf10220cac116820b041a0f8c07a8947124e25142c990cb04ba16b21f1c8110312236447488e70b261e74865887b04ba4aca195c92301ea235a18bc18904ea0cac07a894712460c5c4a2432b831223a447388d7062f164c85c820b20f909d60c48ba91f6e06dc7df42579236234c07a88d312d229c40254149814e0c7c0a9800d03120a3c14881130df22b12054c0a702a600340c480a90232044c18f82b505221be40a4831703050526053800d015204640c4831f02260ad414886f7029224f418f81890522191c3308a1704ae266418a840d0e2205e413a818103960b844b182ad05861cc4959873710f616841958a150f9a275a195d5431182275c0128c6e84eb266413a832b12c60f8c20186090b39100e0c4833d0412083c607433d83120cf40db81b91e890f8e00580bd01310e06104820f21d90cf60c48f4f03623d7a195c34b133224f40c4800b0aba093412381cf142a230404c897d14fa01d44f385c100da16a40288ea484eb0d2c0c482750aba166c0e7427593320e1c49e81890016258c13a8609084a10a44eb89f701420dcc270807d1c2509d64b18a17031228542ce85931d1e09961058e5a84af103413781890016080c1108aa3043e090c12280730136258c11488c1142a275c1ee82ad0116132c012887d09d1084e109818904ae3d5a109c1890412083c867414b80160caa0a4c663015104360c48213043d02a649e8179014e054c2c5800d0312052405486f90df61bdc44389c30cde043407988e509b62e9c1c38183081a099413f825505ae26bc163877501c6037c35b8a190886280c48384df0e1e142481290230296469c8d291c10a760f8c3ed42658312002c13290cf04ea087c4cc820f1eae0cae05d809884eb0624867800b018a084c04c8999041e3d5a132c93d01e623940c4800b04ca087c4cc819d0412082c4b1927d1edd099600580c50426266404c820904af082c7b74213818a0904017410d8292029c05486fb110e270c37b893d061606240868fb91f923f8c1058999043e148c1208243048a25f44b188c1142a07a40f2829f03662f62086c2d70b1602a40a480a70df6221c33789c304aa26bc3ba8a1905d21c3c37b893d061605e40c4869f1f4609c408689070f7a14441058999043e08a42e8410d82f20be4136818101ca187c1148a030a121462054c0a703121a7c14a89c3021a285c05486ab04ca084c16b822684271a7c0868a17014e02a4355826514320ba4387838709be062414a89c3029224f418581791fce3ee47e48fdb04ea3e9409b890704ae084c3bf87d3045207840d7897d12c647bc17e81f9039a16642de4257831201cc10489990646507c10e824313ee01dc4604213808206247f38295138624f40a9858b001a3c9c19e89f710fe46a412b818704263f72132ca1905d2062414a89c3127a162c07988e5165e187c13284031406190c28480df0d8a241c445813727f109960c48295138609fc141814f85ae40b2054c189052a270c49e8a1101520cac132410d83120a544e18149127a029c0a7810d0d562844054832b827e53e2086c67503120a544e1858b14320cac4d7863f04aa188c086432b943224f40c48295138603cc47286750b16038c1758a030c7a241c310813729f240f20a7c675029224f405382650d560cac0a782eb171a241a0a7ca190cea162c0a789ae8657062414a89c3127a09544d782eb120e04dc11342eb8b160be491b826c84cb062414a89c3127a2844054813f044f3e8c1408fb2829324f41858179014e162c1a1835106920a6c0038a170292239411389af05620ae44e18b350cde258c161826505ce0b94174890712fa28640fb80610e3200ac2ce8b9285870624116823b13322d6c50a4265899e1c44a254227829223940038a170e220d441a1893d0616029c0c482e3044e0a5415986470dee258c10f8999045a16b42cb89d6844f09640a488e5000e285c053858b13862cd4337825501521aac50c814f8c7e508a0a4c007142e029c2c58189056a0aec4e1866f135e095405486ab143218fc3118fe5021b43441429128815324f40c48a11027e40fc7d28285203d029e2c58189014e05240a7810d143a02a414a89c30c96285c11389af0eea1aca113c189052a09544e140a98152043450e8319029e2b84053858b0d3e03c455589990d660b5c0ea816312fa1e1c38c8899142a172c3794205934619244cf410d8292029c0c48205052a11741d7814f0b161acc3ba810d139e09544db410d8292029c0c48205052a11741d7858b0d720e1c3598775000e053c0548ae102f2003434f870d0632193c45089a505ae089c132897303b20b0c30f86cb0c6a110c4e0810d0d3654545d3832b0de6171c11082eb00e608a4120816512b21dfca9e432b897a224c44c88170f0e058c23f848308b6356485242eb831208840a9800b137603544de87a92636026c014859e8587001c006832b0d310996003947705fe08fc02481f90b461b2c2dd8699137a135c4dd841705d62702113c189052a) (ReplayFast.packedGroup 6 0x2c18685390646155c5bd83f50bb2026c2cd80bb200209740e78a70861b03dc12d80a703120c341918221043a2dec2ee824104863f147eb8f2f0b4240040d9891b12be01dc457430d81ee096c18680f70152029c2c586fb0dee19bc44382b305360ad42d0803104ba246c469895504260b5c2b1455983123f5c1048f2e8aaf162c0c4870b043e2b0c33745398016026421380a081ef022407b84d9801651ca207c051077300942ac4145898212fc4ee40f7814e003408c8189063e044c15a82910cc21bdc078825b01121034054800b0d3e1aac26c85390abe103c1dc8145074e040453f8425084e116c0fd881101ee252c4f78bd5130d03de0a28ad501ee14dc49c8933125e22b448f804f0b8903de0bd856b01ee1cec95386950b56547a207c55f081a108c214842b052e157440885570b5a05e42c0840f141215a44fe45ad927222b4284817f1001103e0bc8581081e281c2b489fa8b0327544c889d31172142418a8c5c881f05e42c8840f132e26542b4c5090fb1103e0bc8315081e27d445e850900ea49122abc94b1466277c4ff8a2f1342164420743b98abe003408c8113056a10341dc894b1416245451989ef02f214dc28382eb0e2220bc4da88730c490ee62af800d0232044c15a8557077214dc2ae894711e224cc21282eb128a24bc49385a50b2220221dcc5570e1e0e1c206818900160e9c0808425084e116c1f7859b0ad2198c0e783b9126627b44c989eb135205e418a82a904624fa21dcc5570e1e06242d682e30b020ee42d280490d8e07ec4458637110220da2d6c70f136626b449389a70c42219a1dcc2e30b0216943638b2d0771160638789451456276c50381790c4603522b4c58b0c7a003408c8113056a062417586d523b6198c48088ff082a1f442fe455f898212f4504455d8a6e14cc49b45578a1214344f245398afe054c2c580e30c7e14660a4847489b30034960425b814e00340c4864704b6046455f811284b70034960825a88b7108c21285bc880701d4934425b8c8e062414a8089070e02a4053800b0326057c495825b080611ec22d89bf09b2026c050842b085a02dc16a868b03f625ca26cc1891e52082403b898f116e0c8c264c2430439116e0c482950016507c213898f0132082479444038312064c14a800b1fea26ec1bd89bf283e109c4c7809904123caa12dc8a101120e1c0548beb090642948838275225605261de8372811302a4053858b001a06240a4811901120e1c12d84db02da1364337837503260c5c0af88a108062fac24190a5225609d488344038b1600340b681890326057c4dd84d906ea136c2018ff51fda0e340998e26880727042c5847b08663fac4e284530d5618f47fc43178b16136c3378189001a05b41c3819309b20dd418b8fe71ff63ff47f88403026629dc3d385a1111a0e344ad4403937627041bd8365086626fc4de839d13890c5e26c83750b1600340b6831722ae44d490c9110862f13641ba858b001a05b41af847d216644648a0827580361d6a0c9cb230326438c23e90e684b7029c0a9800b0805064e23f848321c1057e1408285199d02261c38275014e0524044825b0b1e02a412b800d023216840af83170982064a18bc15f04ea02242cd80a70292096c0548257001a04640c484c908b60c5a264c089014e052412d80a904ae003408c8fe72582333a22dc2811ff629a4a0f85d7133e082c8024193835a062432682a31fce3f5c7fd867d04f221bc3bf804b11a2237429b837b02ce116c01f82090f35057e00681930292236c13a89c9055e02a4261892b0a6e26ec04485a10b36093c0d680a704b6163c12b800d0232062459184c90ade14644df941f0bae263c385840b062a0d0c03991e502ce00740af87828a330abc1bd84111fb63eec42982610f22004c65344c982a6060c0c389bf1256002c38086fd052e263c050807d0917082c79642978312002c14b4275814e02240a9800b04ea100e0c1854307b10a5e10f82210486026a13ac007001a135c34686d884b7054c2c586f90cf219ba044c0a90292003405381530b16096c00382750df2060c34180890db109d60038257001a04642c58189052e1a6c1c384d716460dd41f181cf04ba09d44ad8b991c410f8e0c4952c84eb06240e7825d12b2234c4ad87a705021eec1c68ff084b702a40a48257001a04642c581890cde09d412d81cf12b2246c4b488d30622130432682a31c5a3f5c7e283e30eca04821f1c5370efe204c0b3848b007e0824549425b8b16052433780a904ae003408c818904b60e1c18bd2c11645096e00e82750b16052433780a904ae003408c80a703120c5c1f18fe720020e1c018802d1ff609340e6829b0572132426181230eda21e428c84031392096c4d24519928e096c49344c991ba0dec1c588e11fe2153437044038a6e130c201868488b7059ca1f807711ae507c470440384f21d943bf82d702c50f8e0a48275062e02a412b800d0232029c0c48387006200b412681cd05720f8c7ed847b1fba064e9918ac903250f8e00582811256236c4e489bb134a09844298591138e550c2ec85d7131e02844df807d18f90c5e00e858b0cde02a412b800d0232029c0c48fc51f723efc140892b11b627244ac853709860abc34286770eca3f0c3bf8317049a07341c382b9258618fc7de86ab26450c5e49581890016)) (q (ReplayFast.packedGroup 6 0x17042f9842310ae178c45e88b90e5e45b403981768abb169c1798d7b10b2220c36188450c46188445488b501ca22fa046c42d0119156621294410a6f0274a13448b918222c445e88b907cf0dec345430380160c0c355947286b74fbc33f430f8b2646fa181c0f7000e162c134863e81ef15c4044918f064a00340c4829101ee17fc3189427012a02a40c4859f024e072a16fc24719cd0b0e2ff857f265d09f61ad81d10dae222496788c6811b109c0a5808d0bc5096e18382de81ef022407b9426841b165c877414b8312109c26485e281ef15fc34d818901120c941488571231e171c1c3840d00e60fd405481cd03020b840629441011a03dc4e18a1712c6285446082a30586164c0a5817f04f903de40880f7041a27244fe8a2b119214cc12d427da37e0a4c13e809284b705fc11d829f13fa10341f383070e6108be13c9490841b1034118820d137e08bc4fd4231855a062445b88c70c9a164c11d8de521de48c488e420d881a08344dd89db045f19340a5420d84720dec045414b8312164c87790bb03620a4a07bc95912d2257c32680f681f3160c28092fc81ef256c538837b22c103161fa800b013a10b42f140a987ea002c10a80bd0139029e13f909703664472044c189014e02a4044857f070e096c07b820d000e031414a869b0d3208c412b8ba7003a052c2cf8029038e03e4191941f021903e6206858b00161a7c29c822f0dfe1f5c0c0842305c21b3c13585bd0c86038403581fb01f222b44a588f11006247a07cc1790a6e03e44e389bb137a272c25f830284633fec11885391e5e1564491830f084a10b430a430f83123f5c7e2830f0846109c2f581f1152a167c7f8878d277d0c3e2f1899507c24012118c5710646507c3858ce7021b062400582410396196c10e40c5841a001c07b8089070e02a405381890df61bdc330810d0aae0314118830f0807090410f430f884e108c206800b0d3e14e4a3986ab0b7a0c3c4a28933129616947f082d71f590c3e18784030a6e05e493480751322264c4d084bf05d20c0a201c40313390c3e29b8179117622e446584bf05d2231c181c50d0e2616949d986c68463062414b8539060624dc4ca89fb0e2608c418788bd00ea122c792430f937e26541878179049a274c8f28181097e007401482e111c231b4150944886070a5c29c840d060601dc12691e515ba060400e80290b1e0b842ae807d131e264446b84bf01ba1dbc636455d9256248c4a288d1061e08c42e6817d054246fa03bc077124601e4456430383123ca47928f2d06f60ade1058990818b02241c380f7041a029c330810d0aae02a415b80c5005d01de03e80771165031607b820d011202a41c380a70cc2043437d8557056e00c4003857f0b1610ac06280c10b3e060434e86cf04d616f432181fb01c20c0a15bcba7056e10ac213859f06e609744ad8aeb12bd0ade2cf8c1111a622bc4ad830d0046108c7148e2506e60ada2abc00b0a271094670430d8d52234a121c00703120c320a5c42d000e0624a17928b0d2d0436053820d0cc21bdc37d800701ee02241c380a90312095c5d3801d021a052c1218029045e0c362cc8696845f0c34491892f115a251411789370b9a0dec03c8f86845f08bc206800b0d3e108c49994730d56252c28685a505d21b1c444873710ba02bc1078b1e861b103400581790a6e03e44c789c7137622dc38984bf00ea144c3a787370e5e20c418689bf084626f4a39850d0d56272a186c5cd02ed090e0a5801d081a1574a17824301f2263c4e3802f1376109c25f8595137e037491582cc848724ac491819d128a0624497859f0b2a0e047af420d81ee096c04483870152029c2c58189061a155c12186fb0dee19bc110888705660a6c15882b50b420cac018856301ea130c48d820d084a10b449b811d115a24bc1bd80791c21158e01885a10312234c47484c1041a1094214842d11c20dcc08e8a6d11ba0dec5d08e848487155c18680f704b602241c3857f0152029c0c4829504ae090c15f8135003a00a42b180f9137622dc2b4842515de26fa2b4c9bb139206242cd89c7039a164412090ef1f2e08244c74563828a06244958947125e0a8c2b4859b128a16442b190ee8ad310340c484250d2e24dc2c7855f86f648b2121c189052a16842ae855f003a090c4958947098215a4491819d21de165c4974569854606241918221043a176411489450b2613a42b1c27f2239090e00e85a1031203e44e484c10ac615a44c7832304420874a0f85c70bb2090c4df89c7116e164c03b82928ad30ab400e8571045a15a4170856b0e160d14a1889c70b2613a41048f968ad71bfc0c080c5005d15a61168315055a1c440bc840d0e624acc39b887b18de1e7445b842d138d158e0bc857103120d0c1a88349057645b438589a50ac6263a2afc189052a15742d0857f0ae204d41a1835106920aec8b6870b0abe05e407c898f139226942b1c3150ac625cc0c5908504123d522b1c40d03f2168c2fd89c705c632422afc1891256248c04f819d210a06e48774557861a03dc04483870afe15c405480a70312002c29c83230aae2dec1fa82150bb20a5404d859b04ae02ec21580b7026a073c1b982d5069207e42ae856301f224bc49b855f123d158e0c489bf137625cc2afc37b0d120e522aec95901f2246a186c0f704b602242b880a70312) (q (ReplayFast.packedGroup 6 0x51409144e98312239447488e711c2130421380970b3600b445388d7039e08f44698a6d023a0ab4131820b09d113662ce842b084e274c1b985c113fa257c4bc8177804e05da1f3c8e511ba0f9c46a430393fa23844fd895f055a164c02541d1801a002c2bd4149811603f433082f30b3605240e8426b967625d2029c2d100a623da0e8c00d258203f404483250afe054c00681d108ea0f4c1588887020e1b620e8c0fd01120c9400681d1170a039a0e8c61f09b20b4c179808b01fa198440886f701120c941c3840d001a062434f82b1110e041c01681cf0a6e09ac0c0825301d2088404b863b0b7e1564245855d06060474401851103a2220c2b1453785a6022419284d901161bdc005852303f61b2c22d853689b30b4c04586f701120c94005806900d6148c2119185284d0b4e005858081fb03f435584d885a30b4402685ea85a322a402889008373259c4ac89570e260b420cec377117622e416988be81fb162c045866f000e1bdc044832501fa509c0dc800b033a16062158427074d06760a981890016103c03681550696087c0ce440f82a606240058423013a087c1a583c102a906e6044942701161bdc192800b0a460bf40c08249033b0fbc04e4117875a16f40c483730b3e00bc08b89db1376277c4c885a5033a43ac72e81b920fd045e1d685bd0312181408b840f118e26744e38025033a2fb2207c5950b4a0ee68ad838d1d19045e0c48a2f1196272c4d08595004a067472d40fd8b16022c337800705e61bdc3238089064a0e1c2bf800b0d3e045c0d685ad0b560ee429181fb009201ac21380b70b3e301c5b3869d02f603c430f85c5143228bc4f789ff13be1c4c07e858087731a7c044808b0dee0bcc2c5866f022e16ac2d681ad001601bc2e884270b3e103c1dc86d70bd7014c45d43b9835a00bc2cf858b0bba08c462283b9117508c63df82308bbb06247738ed70362380a207c1ad005e002c037858b115223dc480840f11fd174634f808901161bdc179858b0cde045c2d58bc080a71b5c02988b08b8b144417a93a48b5716b40d68007070e15fc00584230856167c34e861f0b5601a4245855d06061c3c28881d11116220c3bd92850ac725f42b189788b570c9400585aa8b5b0c94005845b0b7a16fc21585ab8a4614da2c0c5330fb10c0e0fd830313fd045e179808900161a7c08b8423084e116c035942700e6025c2c0899303aa51aa2c0c00b00d607ec2d5858111ee2d3448a80510b5916060fd86d70b02261c3df886a8b0307ec36b80fd05ea16b44c185810b4a28122d6c2350f7e1d422d5c1fb116607544584581930623dc36b93f68ad322c401188d4822f162c045866f000e0bcc3238089064a15c42b4842b0b7a16045b3811701e2160c4b3896312ba257c4ad88f50e2614cc07e817b0fb1160e0c4824d0052072a2c0c387017a02ec05b91fb03f603da2b4c38701120c9404586f705e6156400585368ac725d42998af08abb23dc598868a8ab3062410f82210a46090449085bf01ed0c0e50c898707ce277a179c08b0dee0224192800b084a10b404685368513162c14441778312165c1ca80f983d23a3207bc96312a6257c1f3895a811b0624122821e8117022419285710016463c046855901120c0c07b8007011628ac07c834906a215c4044918f0b8e05dc4c281f903ee168c024882c82ef03dc003808b145603e404483250ae2463c04685c702ee27b41798a7d28862774199916b14e105de02885a91059022e04483250ae2463c046808b075a05dc1fa842e82ef509c0444129801a04a455881148117022c07c80f701120c942b8918f011a0d241a885c705e605dc4bb89eb03f207dc2d18049105a0c0e039942682ef21843ab88570e5e001c2e3840d084629f42f1916d00e60c0c199817712c50cce0c4855c86070d241a88239015a02bc024802503ee25d2179c859110621843ab80f901120c942b8918f011a0c0c07b8007069210340a981890d3e08d4179842314fa178c8b68073015a02bc024804d003a073c0aa88f5004a23fa0bbc95f02ee256a179c1df02a6002c4f5806d0b821b9c4f785a705e6211436389010a06486c4f4408b81f202242b8918f0b8e022c50a94430b22275a045c0f901120c942b8918f011a0c0c07b834906a2171c2bf83330116158c0fc81f70b460d5c5ce89ea8ac7260ca21859112e9022e1a485c7081a054c11a808b28862e746bd85910b461b9c4ef408b800e10340c489eb084629f42f189fb13b645b41bd80730116259c2aec2bf067700b40e7433381f203dc04483250ae2463c046830306920d442e3840d02a60624005869f075a0ccc2ae81df046a014419d806d0b82222437387370f7e02b45ce8ee700e6082410e899c8abb0eb41a4835102a615745ce85a50b4607e437389868abb0d241a8898314422adc0fc433b875a054c00581df00a201b42e086e70f7e2e7476b8a2f03ca143436343338016137ca394231930616944c340f981ee001c4088089064a15c48c7808d06060d241a885c70afe103434f88c1118e2324260855d116207e40fb85a306ae16f445d86ab118614ac280823110c22c7c42f85ef067622cc2c8916d283e274c03980f88463001c46484c11022103441b87b90666229c15a82bf0b4208c4457455d800e232446383490b8e10340a981df046e157446586e70b46) (ReplayFast.packedGroup 6 0xd442c593a105a2100438593410c1e1aec094811d075e392c32b8b391d223a24749862b152226da094c5a10062234c4ab895b14e222bc011865681bb162c365863e80ff0d0c044800d01ba154403f82b3012903761a480790112054c9fe86e70d2209e40c1407f80f2001c1a8807f0b42184203fc1b706920d440fc8007068601e404481530b16003403f86e727fa15440aa81730c62060c04a86b700920a2409484bb287211b455e82b12536112439e83ad00c60f9c45788d312a6255c4ad82350c4d01fe1a18089001a01fc1598279012901fe13480070b3a187c1a4835103f20fa40188403028a2e54003829b03160b3403f867f142a276c4fd88e710ee009c20887f701b90b3626084cb13ad062e1c48a1713ba23a453480271d0901fe16689d3135625e466b818b00fd0b3614d867f10ee21743fb83510686062420982cd06b6171c10f89911332235c01380dc8807001c14d88d312be254c4b4896714e2104c11b84cf06b60d441a181890b8e173410f895487d301e404481530a9e1a440c143e78062167408e83af1cf62f4472543af831229d45d08a7285e7239c46a85a711d50b460479482836f00340db82b101cd09e62c585450aa21ae20dbc1b7000e0d240448153058a09e42a893fd04d21b9a13cc3430112003404a41b7801a476207bc02d070e06242d080f7023a02be6fe84f51bf5022e18080e680f3155c2b88089001a0624057800700f2022c2cf8583049a072c05d80b881870f9c470408b836e022c04480af04f201e417984270e6a001c1c3857f0b16062434d869d0ce60b44367831d110e041c0c083e30492030c126810501ed06de04593fc820b098c0829081036e42e203cc089011615fc057800700f2163c2c5869b0ce60c744438107001a4ff43ba807101d50cb61a5821e85a30b241d7832c80f30b441df8078875f162c2dd86b280f30b441e0807886070d04a73407985a2108c044808b015e09e400383870afe162c0fd848b060601e419080bd0b3e00bc07b869b0d3a19cc20788870aba041c026811d1312260c4bc85c91d1d01e60448387011609e41688423060607ec245857102a6002c04e8079009a15740aa834102e501e639a898912fa260c4bc897512de14d411e8b3b00f20fa2181c1fb060602f439a8f0f076e09aa181c1fb0312167c01780f71daa38040d88ee485a3022404580af04f2001c2bf858b0d3e0c0c339869b0d320b2420181fb081e014c16883af076f3b640f48f16875f07ec02982d10b1619cc20683af08ba12e45188a15118e276c4f589c7076e243c386853502fe12fc2f6850f24e512e62d489f10b96264a22ec1891e323b9c779828119790ebe00582d3074d0b462c58673131225f44c189730c9e3c741d785c905a625e2029c2d100a625da207c1530b16055436786b28807002c036806b05fa07e4123859e8607002c1d38089063a15c41f7817285a70624201427987da177a057c08b0ae2022405785e10bbe0fd49c540af8112022c2c5866b015e0cec09182d306061a7c13c8735017a167419081890a460884005842f005e103c034845d097229c407e8a370b9228aa25cc18921de42ec7498f150362079c580445d801601a448188bd13a627f44fd8979009a164478a42798b1619ac19d812305a60c0c1c3818907ba108c13c8403812e088213cc59b06e6048c2c5866b031209e487790dd21c60e2c4f089db056f172c4c8427986e6048c2c5866b04f2100c85090ad07160ada13cc59b0246162c335911d0416268c4cc899f133a263c4c88535054609e49e687cc8807166c1b9800b036629c415f8add048e01b42e083af0d1632948a281ed1e0d0ebe4c489830b9625ba181c38722c60ebc18183dd08460dcc2cd914b194a459a1d7c18921e642fc05e859d22ce06cc538430380160274181433b83120c749c34303870e06247ce916321e608240d7c999132a0dec4c84123835e0ebc50b40af8b16022c3358387011202bc21584270b360dcc2ef812300620bcc39a826512da25a44b18a710c92459a179c18906424c42132c18904c629d485c41238ae200340c48149049a073c05e811515ba02ec97840af824602ba0d7c45d143a192c4e14149863a2ba205ec1890642100a057c031011602f4057814581fa28ac2ca89dc81fb164c2cb89da815f022c01880bd023a16742c5866b1d2602bc47288ed0c9223a2057ce4b0312396c0d783871d0a162c045866b1d261e94206808901fa28ac50b88c91392120c18e8291015e33b4104820481fb3a4c04580fd119a192446040fd8312396c74987a5081a022407e8a1513860c7414a829101e233b425c8209133103f61c38e85011615c4206808908ba120c18e84b900e605ca05ec59d0b1619ac4b68969115e258c4698a7112b619240118e92811702240a9818900160c9404586470dee0bcc07e8661029218c4a138b8501e20a240a280bd07ba099404e821f0a460d2c0aa83c100d9012e157804a820b062472681051cbd09961ee8bc4828b0624091824d2471048e0c4859b067502f62748073070e1034005859d006202f40a2809d024625a44578967189a08f425c4145812e0c0a091c073081a2eec05788c9118e22e4412823b02464fc205ec0b7017a03ec26c412380e610340c48bbb015e22e4459882504c902be1558239015e12e43a98a170ed2)))) (q (q (ReplayFast.packedGroup 6 0x39c00580af00d201ac0a9800d05e216ec0c592b685e301642c5800d0d661adca1382f106b203a2178c3d108460d6c9bd40af80b2152c0a9858b001a0c5c33284d1030602bc35b81bd88761462057c0590a96054c006890b062e19942688183005a0bc40de807f0eea0bec99e85a104da168c1a1817306720b3408e8145015e079c7254339801610942fd808d01390c5e485800d031601642a581bd03be0a74485802d05e201fc2c5800b0d661adc1929427062e0ce431e851306b10ce60a984d3014e060c2ec80c4862f167c155865f29ed0a860c4800709a60a82183c00705431d6434e422f8bb202720dec22f037a00b403f80590a96054c006897312ea22c42b482a1099a107c183890b05e2254c11c866524521344029818308520aac2cf8b78860f00b4006830712a60bc407343078b4622c44ba841f099a0a842b4805902a6003411c86652452049426880530ed6060c42e8429253e260a14ec05902a61b2c01081410b7e1344611422f801a0c5c07341bd805a0fa403f81890d3e236c46e88a7119e08bc46a81fb0b460c5c46c829d05da06f40fb83490da6072c475830711a61c3c422823926f906f61148247047e092c46981bd0902239a18bc1fb00b2152c0a9800b05ee07dc1a286d5047e092c0b9802128e20b2404e846f0f5108be46e88a7083e233c01683e9009a242c17888d3023a0a7c11742f182a600340c482b905e6072c36a86390cc908be66a822e85d309fc1409250845f06241788235009a02c46fe822f1bfd0b4e4e4859713750b360c4802d0b36073c4ac895b11a622bc53889670046489c72d8e6d10c209fc3b6833885570624016859b039e07ec155895b11a6254c4578a7111ea008c0268e00855707ec2cd802d031204745ca8b39015e0c5c0a28e5b1d1a07b44c2889d12ea260c4b9841d05024fc40f6803b18e102be0c480ae84f325e44c185c9131106de0fd81891d4e0edc1fc8ee8831718ec074417b9d4a3c5c7898f011e1a0f8465240a78cbe1c2a044c1890642087a03fcd7700b101e61f9838480b3054c0068189011201e403f818b0306016426d84d702f60c741d7829080b3016403c81530316060c03f808916f609a40bd812b026618c4053417b80b2062c044800d0172045420081078c624a540b840fd9592060a02cc387011201fc0c5807902a6060c0db82790c8e03c425d858b001a041c1929427080619bc5c2805902f611bc15586ab01fa0da44ee40fd8312012c2c783e3039e0b3407e8a70859b002c046860b0c1e09442da838301390aae0448107064a162c34f807f031601e40a98183036e09e400684030cde2e1402c817b08de509c32380f10976062415582af009604842c7876d07c6073c43c82cd13be256c6c080fd134e1b5430742cd8b1e16442cb896712d6183c6c086d512ad0aae0398a1713ba28cc17482ab02421d943b5872f0e6e0b34169808f133e232420f802316d50b364ee89fd14d2104429983e48557062415382ab136625a407286d505e6073400e858f0b3614b41664369801a0aa49b580e68553054c18080e5030205544d98229016a012431388c882f70224192858b00fe062c03c8153030606dc13c800d080619bc5c2864701e212ec36c861f0c7a1aac4138a23141213fc50b852b086605ea02cc0890b1601fc0c5807902a6060c0db8279001a100c337864701e201620bdc48908b2205c4104059864a2e14474871111ca509c0a981830976137446e836908de05ec179802d07c601640e384130afa166c0c082a911c211e446c853305d623ac3ec8511119d05ee46e88e9031200c42d088d30b2e2eb430283950972236413680e523b61b5417082fb043e183c0bd44b98cae09841c6915e8827237400e802d07c6023c2c788e10822157a179c18923f6073c127859a82f723a446b88dd119e234c47382f302f610741848c9088070c9426d86610129041e044807f031601e40a98183036e09e42c5800d0ce647e408384d7075d0a261c9895a84f300341348278836f01e40a9818b030602242c5800d031218c40b886b3063a0c8433984132582100c0db82892232434c8888fe7041611f44cc4289811201e40a9818b0306162c31886b302e20c7435c8413001a4b0426f8289036e0f7433982d71f6641548c5905c88db0b5c76441b78c6200340db4403801a4b042c580890c62062c0b8831d0ce61acc03c8153030611b425c81b7836e100c09142898c62162c0b8831d0ce60c841a2816f02a6060c0058af9074e021c3f9873508da0a2425cc2d720d50a2600681b70512048a236c189224a3f8c88b8beb219d11764df898f0b9e273a209c089031653140b7440389ae1dd407540a78246029a18bc8cf11aa013445340a789b629dc2d08189062e285c4e189d712c62e4c2cb80a721dd0fa60bf817d114d0ebe34186d886b7002c124823f01390cee005821526a50b3608f804b0ece28cc48888830a221b1a144c4d701d109e6095811484d30624a6741b78c8e136c19d8122831709e4044407f80fe0d0c03c808902a609e40c1812f02e101fe00380790112054c13c818309ba0da403f4129823a22bc39c88d280ff022413c807902a6060c564807e81bb06245cc809312b501fe006808906860d2413c80950562001c03f80dd00f2054c0c184dd2a9e112415985a100620e1c0b8828902e6) (q (ReplayFast.packedGroup 6 0x26744d08993133e26440a2850d0b4a20ea08bc0690016007c184804f00d60bf40fc823f0132091c1a882290606054c0c1804900b200340c4869f05be178c2f0852107e215ac1488d9b096e0bac08880e101f606741c18117126601d44c940fb923622bc4aa896b12ba259c4ab807501b70bbc2d28750809f0d5c2de401f80d2054c2c58189001607ec02785b90b760c2400f80db01f6060c22d809b0bc616bc19840fb83f6016426884d5004207f42fb86d501f507f6174805881b7092406d826701f60bdc0fe401f809e016417683e5003e484413343e585da013c0fd85bb0b16305c1f242eda3c20bb21f2c189001601a404d8221009e07ec2dc80590b3e0c5c00384d30d3a008431c82ec862f0c5c07443b98846102c1dbc49503050c5e017859d001602641b4838312aa259c2e6895e85db07ec02785bb06120c5c1764383828a047218bd1ef009d0c2602c858b0a7e2eba176c1fd009e07ec0a982e3877e060a133c1fb009e16ec0a9858b0856099a0fec059001a1344076404f83f601640a9858b009e1c64125889f01f60d040fe86b70d660bb4171842d169e060c1ac8a7885db176429142e38b161acc0fe806900b2054c0058099074e116c2eb818308161254385404f80b2162c02782d58a7e52d20fbc077126e22f403a8994809f07ec2de82ff03ee0d44164805902a60034027825b830602fc0bfc4d50db1013e0fd82c90b7a0bfc0fb86d5048e08a403482d500160c5c04c85a302a610342bf8155005e013c1c1830902fe22b445988c7116a05e4185820f0e260b8a0bfc5a302fe096c185807511f226344ce82ed054a2f642ca899084b701a402c869f128a249c389890b04b6492c4954309877205fc1db89451246249c389820f06120b8e15282e3237a17ca1dcc8ad026e22a21dbc137149d0e0e1c18247076e167c19e43b785ae38321c1c1891e66381c0d88f30809f246c457895512ba259c4ab88f500ea0b8c09b850f009e4fda1b4c077041e2652082c1890209098e0058099005e167c34e80e92772051408e820f131a264445980250cad047619e8e1281d3167c017818901d2051413190b881d3167c0058099123622bc4aa8a71180501a61b4806900b2152c0a9800b023a016426a84d30afe0da407480690a96162c0058ad302e6509c2f28343068a1acc06583a707c61fcc2cd43698afa01a2178c18309aa0324063824d0061047e0c484c881d30bc402c811f09aa1344034808f001a002c0748063074d0d6e0a98154862f0bfc06d42f180b2047c0a984d509a2003433242e989aa09ee268951484cb04c41f1418b867203aa0bac58b0cda17941c281890b361cd40e7826512b225a4538896d0c96459a08fc069011e01642a581530016047613d818282131dd407340ab8b3605141dc8604815306242cd81cf0bba29c4789406980b2152c0a9806909aa060c084800b1bda0fbc57c407f916a487c4d8406980b2152c0a9858b00d2062c17c80e500fe001c269877503061acc19280a7284e02a40c0407f831200b40c58339039e04a403482f900fe162c00580ab06860d14192826d0cda0084207830300da4da408e895914e21e9208ec175167102ae0c4802d03160ce40e7812900d20be403f80590a96054c2c5800b023a05540b881730d661ae402480f100e60bc40c184bb01562ce417482a90e32483431640ab8252234c4ad88af023e107c92a80aa85e30dd40c4802d039e04a4178831705d2256c24e822e862f002c214871900d90ba60c4802d039e04a40bac14505d10476006800b069a0dd40c4802d03160ce40e7812904b201642a58153001604740c1831702ea144c0a2835a82eb152c0a98183155e01e48c784ad02e90d6e7258e7b1cf2016425884af296238046ac803f17ba384a19dc55703050c5e1ba80590a96054c0c182f10312073c03f800b12b61274289822e85e306240e78b391cda256c5389359179504761ba8189005a062c19c81cf025209642c582f1023a18f435d83171cde399c59c8e4303d2006c4ad896106ca16ca19cd43d29a90c5e08e84bb0afe01a40c582f9005a01fc02c854b0d22060417483170c16175c19d8172862f051411742e985ae38f2117c189039e234c4ac896914e20abc1748e5a823b15fc034818b05f200b403f80590a96054c36a933d04da4dec15c943d02aa05c4308822f092e501c118811d028a0f9c7488e7b08a63a22178c06903160be403f805902a6168c010826d287a08bc0aa42cd83123a6c74e82811d5508be2a5800b009205c40b9849900e61c2c0de85d7045d0aa600587190b6a01b20dec02d059a04740a287a518d1062e034818b060201642a581530b160034005954101d602fc0de83250d7202bc1e086cb060601b20dec0590a96062c00680690602550407580bf09a2054c2c5817102e606f437380af06ae0ce41eb86b9085e11d41fa84a5231d06f602c854b0316003403480eb017e05cc03c817101e21344016807f0b160624005861f0d9611ac31a84af0c8e19b437b81bd039e02f4a8d809c837b0034075802d058a16840de811d16720aa446d825511b10aa65e189dd099a0aa20dec8d310b625a20c5c02d00b2152c0a9858b031254542688183031618fc00386b3064a509c053865f01521a6c0e58ce6831701642a5815309a2060c2c586b7015f13440de4069801a) (ReplayFast.packedGroup 6 0x7e617681f31319061e6df81828213002c050806f25aa07dc02982cc8197134c26a866d0222551205bc98d135601f4493406185ae41a2019c92b137e01f44c7401f803e00cc030800d016e032c08483e323b200c2084c01f006602dc060805902a6162c26a82d50305032e00f8033016e0304030805902a60034065859f0b3600a4269818302120c22065c01f006602dc060806100b2054c38c83090306134453c40b7803e00cc0658777030e02dc03080590b1600340fc852306860c0c19185af0d961ae48ed835901d907e606580330eee061c00f80b700c201640a9858b001a07e438c85d906121ac40c183590cb907e600f8033016e018402c8153001a36dc2a481b8830f06240c382208197007c01981f901950416107810512be01f448d41f9803e00cc030806900b2054c006800b0a7202842a381b983060616268865c819701841248a7f019501ae0c481cf14d6001c2cd404f8312082c7ad403380d2016400680330afe134426984d5005a01ac027818b0016080c04c8189039e2fe4074822f041e07ca027c069001601ac101809900b200cc26a802d0afe134c02785a1025206e40de822f049618440c285b9074d06f61048e128373016401984d5005a013c09484d30b4201a4005806b040602640c48e5b1c1607dc11781858b161c642eb86b280ef0d0c36c406b80b200cc26a802d09a613442bf80690312002c0dc8185009e01dc2d0812900d6396a0c2c02d031206f42d08129030a396a0dec02d031206f20dcc05900661354016856f0afe065c26984d10976007c0248069031207e40dc81bd848e073c53592150b360d0c38c860d011a26842d188b31322265c46b898d004616da0dcc02d03be162c0c485a1025206147258e7b00360d740dc823f0a460884307830306360c8c03985a30cda06f20c2c5a1030a08fc307822f828a29c20fcc0590066135401684d300d2002c027807703f201ae0358185028a176c04d818683f3016401984d5005a013c09484d30b4215bc2bf81970976007c02481df00d2002c7258e7b00360d740dc851f047e016401984d5005a013c094856f0afe065c26985a11cf60d74725801b1cda12ec034858b001a06240c38e130f2e0cc4a6c85db007e07e42d78111045e1b2c12e865725a506e62d08129005a392c00580991166264446b89551c2608e401f862722fd01de02c803309a61354016804f0b4201a400583dd0136061c4aa8077030a04720c3c58b03120cc42d786ff0e32177a0c2c991133e165c4aa406b92be25542ed8a70809f134c0c481cf14d61c8c2cd83490d9900ce00f806900b2054c2c581890016013c38c82ff006601ac0588185047e0cc419181f90f12151c23286b8830b054c2f185e10a42061c997842305be0b240fc411784163d1207dc20b1ec102b6491899d1166268c4c88993132e14f438984c5072d01ae02c804f0e3200cc0a9806b0b360bfc2cf824703f21b2c5a880070d92007c2a3818303ea0fbc034818904420c9a035c0690312002c04d822103ee013c38c806b00ff1cd47b7807185ae3cf2035c00b02a60164056804e8067062407d804f0e32007c02481df031200cc035807106860c0c2d186cb0d3a476c01783d7028a045c18d822100e601fc6348cdd0cad045e017810506861a740a280690312002c04c82630706061418f820f0126263c12a898c80e301ac019804f0e32077c034852300e200bc06d407180d2002c04c805902a6151c0178183020a108c08b8071067a083c4598025132101c61b9800b013206240c28145000e01c40ce8945118e27ac4ed8a31140e14f4270870d098a0de41cb419d8b2a0adc4f04185831204747258e5b1cf60d7400d9492822f054c02c800b015b1aac1d2406b8066013c38c801f03be01a402c81530b1600340c4800b015a02c419885e30bc214843558187005e2abc211929900d611141dd80e1028a0e0c09487a50f56396a058c09b08120e6a056c5c70066013c38c801f009201a402c81530b161a7c18283430dfe0c0c2f085df0b461b2c2dd831b0a8e1a7435c866d005e2abc0a28183095e103421d819d083208e405688970e6e21740588185004a276a056cdf70dde251c325892a8067013c17f8719003e01240348189006622bc4b3823d015a08fc0fc85a30d9616ec08b895d0b8e2c7c416885d00e645b4a6c91db037102b64b38421047a01a448d869f12aa01d4056874f111e1dfc13386ab12ca14c409f955284cf4ee46fb896c83e706247af820b1f25045e027871912ce22bc034891b003e012402c81890b4607cc365811712aa148c110834300e61a74538921e822f259c4578075243e00bc1508a7081b70624005809b044204141b4833d023a38240d98e0a809f013c0a983090675013e0a983090306007c03480590b160624005804f0606036c211809b0662178c08b80a70d65045e21185e3031229f418b80fb848e0ccc0e640db803e0c24027830302a6060c206804900d20164005869f00d60bf40fc822906a2091c11f811727fa029c17580fb001602642c5859d0c7e099c17482ef01b627b44d4859305d90bbe40889451456231c4d88a2f02f20c5415680ad05de524206dc58b0c7e036c4da89b30b4a164c7c840db85da164c46480db14650bb67b58f4f04c23e52174c98d133a268445980db1325099e074820f131a))) (q (ReplayFast.packedGroup 6 0xacc02c943700962d4400f80690056029c2da859d00fe151c0fe818280ff002c04c81f70e6a036c03f8f531f3609844ab40a7809e0d4401482b300de01645a8801f0b821684307408b847e060a037c04f06a206241a1821f00520ad41598349009601645a8801f00d2054c01885a10a7201bc37380df01161704212812903ee036c7048957014e2552045c5b508460c5a03bc3d100d901be02c8029286e4ff2027c059005250dc5a8801f00d2054c0c4804f068a0d2c56182910956042c24c818300de1b9c9fe406f868a062430380df0b8229f40168423039e0a5c18b404f8052007c02c81530b1600340278181047e1acc35c86e704b601dc0378385084610942e040778afe012c00f805902a60034005843b0db203b40aa933f249501be2bf87e7051612ba027c029009601640068341110e042c04593fc809701642c5818905621c6c136866905f61aca014c01f00b2054c006800b0052151c08b804f00da109c0c184d109aa012c07586d90daa0ae4a41404b80b200a42a38153003e002c08b804f00da109c0c184d500de003402582f90531012e027815300b200a42a3801f0016045c0368427030613549fd80b501520034034811109a60dcc2c58077030202dc19c82b928de1704117875d26e61c2c323849500960974066892f01e626ea025c959123625a4079804a819b06240138b210acd02de014801f0016045c027806d001a01642a38153084e061a03bc04f02a601640148547003e002c08b806d084e060c26a800d09a201da054c18901220882027c1890152013c36a8249043e50f4376404f80b2007c0148117009e02a40a983730a8e162c006818901ce03b426a8475030610ec21285c10d6e1ae43738323065902a6027815300b200a408b8547003e01a4054801d016e03ec0c140b7881a109c212853900a617040db80ad12de23e4459881b132502b60c4820f04163a6a054c04f022e0164014854702a6007c03480ad015203ec0c18427084a094a054c54702a602a4212946f0306134c2d040a986e6151c0c485c10b3e0a8405b822f084e14e402980e91daa3bfc7728ea301520d7401f81e918e102de0a98183019a135415540ad809e00340c480ad082a47640e540ad822e007c0a980590b160d2c1a8824f05e6170436486e70d65013e08b815300b2007c0bf804f027e0bcc8fd86c904860d2c9fe85c10dcd021e0c4824103960d0c10f404f82fe045c014801f00b2054c2c5800d0312021c21285c10262071c0278247043d013e02c817f02a600a4006801f022e021c213802d057e1094098859b0d9215fc00e837300d2049c07080b706f2013c05640b780b2151c006800b069a12c2027c4270016026421285c10312013c0db80b703c2079c0fcc2092101078648f8075116102de0db80b70836079c4bb404f884e002c04c820f07d6013a098c17f02a60164014800d010e109c01682bf031207840e640878a8e060c26884d5005a09340ff808702622b720bfc0590052151c0a9813f02fe134c34e8183084a167a0bfc00d02a60164014813f02fe045c00f80690016168411e824901320d6c17c83010c6e170c98c822f01d2083c0fc4249822e00a400f81530b1606246f8821f0b82091e1a086e70b5d08f60a981e1869605520bfc547084e060c0b2c4d102fd04fe0a9834902a9045e02c80290a8e054c00684230306134426a813f271e04fc00680590052151c0a984230306135426880630db201a40c4800b06860d44a308116827f003402c80290a8e054c21181b8822f01642a381530b160ee41ce870b0d7103ee26884d50bed00a600f806900b2054c2c5800d0312002c0148221052e026c1a08343064616bc11f86b90dce037c0c1835902fd037e2168a568183082c7be40b783123d147a380af159e3c8a053c21304c2029a057c189022e3d4a053c18901f63e6a03fcf4704262e244c64029801601a4050805902a6003411f802900fe07dc21691f704a2060c30784d109a613542d0808783921b6203fc00b00d2028400f807f1e8e084c4b781e903ce3db49d08e9c80ff002c03480a1003e01c403f896f124626544c7853b062205e4172818905ae3ccc7988d1902ca09c40f0930480ff062416b820b1e6500a600580690142007c014808700fe02bc0538070815f002c03480a1003e3d1c1098f3512de248c09f81e913363db435585be814f029c4bc81d51329029e40880a7130607544ce40a78b9a25bc491899f131e0b9411b81790a760c441518255067e33bc4c6878711ae059406f813711f1021e00580690142016400386c900fd00a6034805903ee029c014800709a61b2434e83270b3e09340c04029814e054c02c806903ee007c00681890b3602bc12681cf039a00a415c80b70dce170404380e6816f01a402c801f03ee029c057824d0b3606240e682b9001a073c014858b0d6e02dc060954e816f00341ac80ea815f166c1c2803303ee002c0508153001a08bc11e80b7221e1b54088803129061f9c53d810526624cf44c88955254e02aa053c059047e01a40fb800b0142162c1a0834b069202bc17d86b70d66029c2cd8add178210ac5f784d5290502be1a4815300b208fc0348033003e162c05b824709a61b240c186b30d7202bc18083d2848f0d241a5859b15ba08bc11e423f80b2162c16a423d83120e045c48255211d) (q (ReplayFast.packedGroup 6 0x3d2c704838d12e9027e101806900b2054c04f80a7030602b42138069003e07540f040ad8bc610b40fb40a78a8e15242f2409f80b2054c005807f0412027c1078029003e01a40a9818903060a7487881e9123e078403e842712f1013e02c81530016013c03fc53f0749013e03f8203009e01a402c847702a600340c4800b030614e4109834d074a137c053807104164f6c7ae40a784260624107820905ae40a204fc20f031207e203ac2030a72002c1d38427084a0dcc03689451306231c4f5807500a202b420d407f809e00a400f806900b2054c006800b00fe0d341d284f703060a7404f85131339027e0a981830a72002c1d2896f0bce027c4ca87a9084e0fac1b98993116601b425785a900a2156c0bd409f8bce054c0c1818900160f741d3842b070a12bc258855b26be073a03fc04f005201a402c81530b16062400582210482021c10f83430b5e073411f86cb030601e405d802d0136546c3db404f80d201640a981890016013c03f8547030603a421384250bc209048b68755039a00a402c8aaf005a156c3db407f809e01a40a9808b0bbe17940a98189001603a45bb916d0d2d013e034805902a600340c485490dfe1bdc55e8183009e0904a0f821d021a01e415f8111096d013e0a980590a92060c0c4804f0bc61f5c21683330d2d013e034815300b215240c186f7157a171c00681890bae109c21183f1253212dc088804f024e1052027c01f001601b40a9834b02aa08a40068069157a044400f800b00da054c02c854903061034014829d0c3e062434f80532502049c35581cf0b1e013c48f88f7130e04dc13e404f93f2281402782311265013e09b88051409012e0bc817d11a100a6071804f00fe037c02c84d5009e012c01481530312027c3738723039e029c2ef83e3005a2cac2f040a78312012c02c802902a6027c3738723039e1344006824f0f85027e9fe804f809600a4034805902a600342a486ff0dee013c1a882bf0572027a027c05900521bdc0258549001a05940a9818903060b0c0278603039e090405385e2813f027c95d818281d30fd429280b081c7016400680e3030a037e2c586b9047e012c014806900b2054c0c4818301be0d041a58349013e0ec40e640e3801a01a411f804b005201640a986ff0dee06e40c4857f013e0d4430182410586178c0e780a787e21edc1f1409f8afe2ba4006804f057e044455784b6809f062416181cc809700a400f806900b2054c2c5800d0d3e013c36a804b047e027c136834105c20be417d86b70d661bdc36480e909aa038c0c180a701e2045c49c891b128e24ac4a584c70a12188414f81091bd2164c4a24117881a171c08b81090b7e04844a9896911ea25ac1e58961026e18848324121862205e4092829f026204845ca830f130504860bc82330e621f4c19f885d0efe1dec09085930be90486090890e8213175c2ec8429021104c60bc8125122226145048a330466142453241258e1e1c445194121826e06240b181610aa601cc0ea8517043a23e208bc17912e627244ac88fb138208cc38882ad0616142c53240a780b20034034804f0096027c2c5826d05f61adc01486b30dee03a426a80a681d304445c386d8813f013c0258029003e01a400681890536001c15d80b7022200c4074943d022e027c450897312b20b4c46d8b8104ba39b472d8e4b031a1d6a04fc179003e0c44049895b12a625a446984cb0e2203cc090876d013e0b9419f409f846e08ac4b385d912a9024e0c4825d013e03cc04988e911ba0a0c13f820c822f003415d8111123624ac15d88d1287a24bc12e8027013d03a602782bb00620034034804b022200a400380b70536171c34f80e90aaa045c48d8947129e24ac468864b06261bbc44a876915be24ba08bc2bb0a7a25b44e788ed01e650f45c940e9809e08fc0a98059057600c4006802906861b540c480e900e608742f085e523ee1094a1e81830c22134407d93fd05524e3a074c69f0052171c027804b0536001c15d811701d208fc0a98031001a01a40888349003e162c06f937303062ca425d812512da273c47680f304b904960bc83191bee059c44a8769026203cc5c081248263234c46a82330a5d045e02782bb00d2012c014829b0b8e007c34f891f1236253c49588d104660c4c0be852e81d31e0c3c38769113237dc51b89cf11da03cc267812080df151c2a485de809f00a402c806f09aa2abc11f804f02a6060c6738b53016e12bc006800b0699039e017942f0176052a06fc029003e054c2c586b30dce17ec2ef84230b8102de2c5920a80df013c0348059001a044403786d909a2029e11f802900b2054c2c58aaf030612dc67386f7273901fe18093fc80df001c162404f805201640a9858b001a013c1a186ff06361acc2f085e5047e109412d404f80b200340378ab5009e03aa037c18900624b749e7404f80b213445a885a102a60034005924b01ce013c1a68474809f0164014804f02a64cc41b9806f0cd24ff418086e70b6a0f3c11285de80df016425792990ae2151c29f87e12831013e0c48aaf092a125c14a402980b200a4a1b93fd00de013c1a8834300520ad415983490096054c37380a700fd02d64d585cf1319029e0c4821f003e01a402c800b014e02840188a7a814f00342a380bf01d501fe027834902a61b9c037835103120d0c10f8029056a) (ReplayFast.packedGroup 6 0x44aa055c1e9015503e63a587c481e71684a45859a81d352ec2cd40c181d203047ac40e98412083c86d40e389da060a03ac68100ea19bc18f815a81b7007c90040d58a9e02e2066c31d2735032e75081e71e9902de01d884c815f00fc9b6408b8116089a056c57f038502ae01f8af6814f0d7c5d54093802a1eca045c0f129f101fe1af93aa80f3154453140758c2653fa038c61d0cb101b601f930c80d30914319406789ae339202cc01b00cd014e00d836c80a3211c399930c809f50cc0d3404b83de4afa014c3210636044200fc04b00a600a42c58059009e134c2688641003e15bc14e857f09aa1a44034877705e604a40284069805a0f8c05485db0b35014619c82f300a1012e029802900b2013c269801f0ade0a742bf819709aa12ec0a9800d0016012c4b7899f11ae2644157806913260f6c1ce80490aea22cc20f823527a501a602c804f09a2012c4cb850713220d9426a88d709a6267c15780290c3e1a44143801d004e0bcc4aa404b80a600a42c58059009e134c268863d0d9e01a426a804b0c82007c2b7829d0afe065c25d861f02a6003434f806d05720bcc0c2801d005a0f8c126858f0b364c640c085c70bae0c14038807500f225dc49989ed13e208ac6fb8711011501e603c89e1146e01fc50640798e1a01e4497897513ba37dc115808b855e0b948f3407980f2251c49c807f855e158203cc70d0a7a37dc06a8895141221cc157867e80eb012c46888dd11c62c744768bf511bd01c603183da80db01a402c804f09aa012c26984bb0052187c00f81890b4200c40368495092e1eb414a822b00ea20441178071123625a44698959062a0abc33f80f310f63efc0f292b280e300a400f804f0ade0a7403f822b00b21354269806900f2009c038407f81f2392a03cc189052a234404988da80eb013c02c801f09a616842b78029053a15fc6f3860a80db016402784d30b4200a400f856f053a13542bf8069001a002c03680750c220d3403c80b715d901e61a8834500b2013c26981891586517c148407580b2013c269858b00521344320863d09aa01a400681890bc2148437f86ab2a6212d408882b1052101b602c804f09a6168403484d5009600a400f856f053a12ec2bf861f0c16204411780751236254c4b488d3062a08ac0364075809e15fc2b7805909a61684014801f053a182c11784d50062065c03a8975019a235203ac22d00b2013c269822f09aa15bc01885a10052007c14e857f032e062403880ab03d20e52038c059009e134c408806909aa012c01484bb0c3e24bc4ee88dd062a01b6157867f09fa21ea029c0290b16016402784d309a2190400f856f053a15fc0cb84d500d20e14029806d00e601c403a85a1006247dc03c85e3020901e62d0896f133e235c4c8817712a901d6038805900d2007c02780290ade0a74269858b09a2190431e86cf00a615fc0c482b9049a07340c0859b239e4982038c059009e01a400f80290ade0a74269858b09a2190431e86cf00a601b4039800d0312002c110916d023e064437f807080db0164034801f009e00a42b7829d09a6162c26886410c7a1aec36780530afe1354006800b00da166c2d0943d049e49840c086ff0bca10e4038c34d019501b612c819708ee01b401882b907c501b61c281890016073c03680a10406505c408822f00e23a3487591b5216d01c60c481cf070a01c44a9897512f618141ca8365148101c61c2818903d2429c725907d213a07ac0f1838d125e274c46e8a3f0a7633ba036c189039e47dc03a822f1f2207a47a74053870a15bc2bf819709aa134c0c4800b013600b419c81cf0252014c0fb80751c2a07a470440538312134c19c81cf0afe0146a0b822f1479013e005804f074e014402c8153001610a45f783a480a301640a9800b00fe013c2b8807928ba0164006800b070a0d34257404f80a601cc038804f0052007c02c81530312002c2a38183053a109c212842300da00bc1f6822112aa25bc4c9899d116616a402885dc80a701c40278029003e01640a9800b00a6151c0c1829d084e1094211806d005e167c1b9806f07e20fd4053406f884a167c213802f03120fbc1108955133a26442ca811c80a7014c037823f00f301c4027806902a606240058183178210ac017859f0136036c110895480df054c005823f19c5014e0a9805300de10a4045406f80a60eb4027802900d2016423b8153001601bca2e85df03061bfc215838501ce167c05884af01be119c1178e131f0a1b6c7bd4053809e01640a98053015a01bca2e85df030601e42cf84af01be038c35580ae81c700a402c858b255a1ada06fc0071b3502be9408028815b002c034805302a602c4216808a80a7013c0a9808b0052007c0a0800b02a60624056945d0bbe178c37f916d0f2e047c148806d013e25cc166815500a5027e04f8b6e815b002ca17842d0bfe0e141b9806d014f02b403a809f83ce07a475240758312254c4ba811d067a1382038c05902a6002c101807100ea029c67185e280eb002c02c815300ea01fe03f818280eb002c034820300e2028404f80af009e007c2b88bc1085210ac2cf802f01b6254c4af896703ce173413b8ea680e3027c101804f0052007c034805902a60034005854703060a7429c84250846167c1f6821303e608bc1a6807507d612bc32f8071033a4ee2056cf4916de))))) (q (q (q (ReplayFast.packedGroup 6 0x4d24827400381820d841af839d04ba038409c904f01820e740708139020a15342b6825d06c20d7c001825b030d000e12e836106be04141ff80c1073a038409c8f83073e2ec48a883c70a9e15b421183dd075a03d48ac80030cc60dd47fa847302b21b7c125915480070d841af8f831e163a0c0638003014a22aa09cc469040103d61ce81050a9a153c11f80e107fe09741b0835f01ea4cc47c140f58d3e03841e3839f020a153c2a6856f0a5209741ce80c1028e04e4479890902b2057407a413986c20d7c09c8943127e141427288291046121425f8930827305640ae813901ea284a0a3c229028e24fc09c8a12828f08a4323801f06c20d7c324864f028e4cc48ca8ff502b205344a4400386be0d847858e83018e000c05281391189051e00f869f06c20d7c11184731e16051c11e94f3001d08a6323801f1212094c32788fd24024cea07ac36106be123437286f081c304142a7854d07fa14a412e839d01820d741af913106ba0d7c1b0912b01a2207c89a80e125821bac89b40e186ba0d7c1b0912b01a211045148a1f12a2038448c8139208503861b0835f01ca03844dc88ef054e03d4261884b15e6121a082c25d073a03041ae836106be1b84895822903fe0414131422986ba0d7c12e86e106c244ac068825d06ba1b841af912f06c244ac1ce842301824b0440f8447088244dc89a86170a3644cc36f81830d7a135c50d8a350c9a19244e68229147504161ae835f06c20412040c35f001e1a2c0fd889c800b023c0164003800a000c05280810e7e1d12131c46108810976060838684b71ad418081550f025072129c90912321924489423d86ba0d840ac8943127e24ec29584bd09ca115c40c882884030344220414da67624b2060c0c1047904ee17a850302761afc100814c84971af44a640c1877a08941c283c706ea146c26881830a920d640df80c106c20d7c234915922a23c2c0f681fb13021a9c4c54241847a174c120424989a2118a120c23d282a08f41248241077a2fbc1d5800b0b1a10f41ba4249847a09041d1843b06e9040e1c2849b091e040c1f58bc906ed0906120877d0479091e105834684830d7c1b081bf22b20d841af82d9220d08fe4a88919027228a211ec1bf045908de1a181ca841b06240e741bf80be036c0608de7037e083430e849b094213e411ad3290d7108360df805f17a608cc106818309520cda106d415041908ce25383b6841b08341c2805e841b0d8406d835d227e017c6f380c1037e151c1f5818309a612548a080e906c20d7489e913b285228b489c41bf86c20d740df861d041a43ec1ae8361268908362788579078608941d1405f80be187411986b909f2017e1af8361214a017c119856d0aee13c4a3a84ae80bf0d7c1b080c122a208d478581ef01b608cc11b820d0d6a017ca0e423786be0d8429f835d2256007c1ba91dd0b0908d61af836106ba503489542338a9205e4118858506be0d841ae8375225508361b0835f0d26441a0dfc01f0b190646142819082070f0c5f040c18466030460481be818308cc08180c10a9207fc1068b970c3a13e43fc83eb017e1ada106cba506ba0d849a341bf8182040c5d2835d06c206fc0ff849b268d06fe10681bf0466040c11a8b970c3a13e41f580bf0d6108d60608ba5046611d427886d10d6908361198ba506ba0d843fc904506ba0d843fc820c84672e941164231803e4c920dfc53f0a8e0e8a0c3c2dd22b1043e0238b8282072e941af835d262a410a060c4d106ea030411881bf091e125c26884d30ade15dc27d8103298a37b2081c36106ba008489f801f12762524310894d0d5a1632060c23106c20d740df848f092e379c89e8fed092a4504269856f0aee11dc0c3885507ba3de40608949208a083c1ee8cbb124a1d24a0f875f12a2192c08140c186c20d747bc8de71fda0014931810f0356435c0608285239908c61b0835d037e123c24b8fed04620fec7bc8159208908c61c281bf8ade15dc1ae836106be44ac0df818709f208b61ae81fc837f0d7c1ae904306c244ac248913509263fac26884d30976168c118822d037e1c8c200912d24ce3ddc0ac893b126a25244988507076a19dc3ff881908a906fe1af835d06c244ac26887f9226e124489a84bb2262543437589f3141e278c1da8507037e1ffa118c39d045b0d7c1ae836122561344116861d03f908b61af835d06c24cac89541878f020eac1d1800903fe13440c3422b892e060a114c6672835075e8db883d03ae1e2a0f5c019076607aa113c01b29dd087e84682d92169087616b8ebe81c713cc071420d85ae43ea0ffc3c905c507ce0f9941883fb523c0fcc2dd05b240c20f9c3290e0e178c1a2936883d74f1ca0441e5807e010479841e39c1a082472a41e185ae38ca0eacf65038f0b5c79b41c3841645c439441b983ce00ec3ca8733276106de00b87b50f5e1d0c3f1918900aa4f84012819481a7203c069419d808e1cf409e84010a2a02840b584fa8323056410486a080c30184891418789aa19920bfc03523e105f623d946682f711f40814179803e47720bbc01b06ba46420b2c4d517dd0586269815b88562fba0a5c3cd0e79050601f92d2827f07b48dd4131a3924212093c3ff0305049656194d882430f1c39e411f87fa060a08ec013002e37fa08bc67708fe0a0c32a92ec8213034482d410581a2) (ReplayFast.packedGroup 6 0x2c269818300c604e4087821280c7054c29f84d30306080c005839d02c210a404e85e30425015e0e980570b160624005806300f202a41d3822d0a8a0514033866b15560a5409180f280cf002c1d3822d0ae2074c02b801f01da038c07785b5244a2d14340806681c70e24071801f014a057c35181871431057e50e837b13c103b60e9800b074e08b42a284f30712015c00f858b0312177c110829701360d0418d953f112219cc03385bf14c203b43518a310b4e2622076c00d0232062450c89cb122a252c0c9815f026e40fa033c007001a1dd403380ec828b007c03c80a9071206bc05240a980f2018c0e98057003e054c2c5800d0a820e7427d84430152268c35189a1028a135c31a8183244a1094a94414580f2266403180570b1619ac10280f385ba40fa054c01f03a615040a984fb020203f203cc06303a6015c00f81530b1600340c484770a7e13ec21d837503f201e41ee839d047a04040c1811f02da123c24984d3014a0a5405481bf1be20e2c0a289e1137627740cf864b21a502a62cd85a10bb6021c054802c80f3015c0e98153003e14fc27d843b06ea07e4031806b00160e9c1c280a500f217944d189910d460e2c4d081bf169625bc07984d303fe07a453040f38b3616d40794079803e074c00583a7070a02941d6806b00ae054c29f84fb08760dd40fc801b08ee0dac0a981d30a7e01ac0318057003e13ec21d837503f2002c1d380790306134c1d6801b037e166c2d085e7035a07bc1e68a6103d21e3a0f7c15303a614fc0b2801f09f6003421d866480f3007c1c280a500160e9c0c4857f07820efc214842b044629140fd8a610bbe0e2c1c681ef130622c4110827900e60a4a031c06b03a6015c00f8153001a002c2a184fb045210ec1ba81f9047e0e9c1c280a500c60ca408f84910cbe088c53e838b037d018e02b81d302a6007c2a184fb045210ec1ba81f9047e002c1d38385014a26441c6807927b2265c16e82cb1e6a07dc21582f102c2018c0b2899f11f2221446b423f82a6007c2a184fb08760e74a78823d9326265c1b289908453000c0e98153003e150c27d80570b1600340c4800b070e029411683a729e208a41b9899103f20e2c16e9037203e08f40b68183084a07c441f423d9332003419581131f4908b600f81d302a613ec1c380a500d60e7456481ff04ee088c5308a4503f607bc59d4223803e07fc13b8a61148a07ec9aa41d380ae0b7400f822300d6002c1d483ab00ae054c0c4901f040225fc5a58a250d46289c1ec854d29e2074c4cd840104123cd2114c325284e10049ca422380160ea41d58057003e054c0c4806b0d4e1a9416e901f0402088c1ec854d29e2074c2008f35041226845a5896e8447007c51c8b4b1311080600f81e703d229143c08a6083a7074c00583ab003e162c0068705272a53241a184d70d06136c36c41d3801651cc02b801f02a606241118201298a379c11981d28447000c00583ab08ee45ea100c01f014907762c5800d00160fdc22341d3aa1a084c11089a30d4e266a0dfc05705ba40da0c3c01f13be0dec05240e394021a8c4ff406b803e297202bc01f2132015c00b801b1df650348824057803e015c77d8187224201ac9d085410f0101ae00f806b030e448402b8efb02a613ec3c0406b8006007c0c39121037e441402b8efb2082062486a800b27421e041e683dd09e6074c7ba91871fd201ac03b80e302724cfc213912703be00bc0d687b080ef162c006816d092602e4089406b8006007c02b8efb030e44849d083dd0312435482081bf220a074c7ba91871fd208243c084f32132054c73b81b100d607740c1406ba742002c0808427084a2554035807683bb162c8d541d38312007c86a90990b160034a6281dd0296444c0b6912727f6082c73b838d03622644043895a830f007c02b8efb2082074c88d8003003e42640f4818921aa061ca498f74830f000c00f80410312435484c858b001a07740b693fb030d07760a9800b024e0e9c1d584f304ed074e001801f213207a402b8efb208201040c490d529264ce47ba8e770166000c00f818921aa42640f494931eea010400595510f6a465c0ee91270406100404e41bf803e4104020877d292e444a0c3d3391ced015e00f8057220a0dcc00f8057220a41040c490d521320eb40df874122ea061c7ba820915fe0f1489041bf8006010439241878312007c86a904100ae44140c38041001601540519331223655443da8729224e04f4200943b2a8d015e001801f2132061c8208041001a06fc38e917f04b2015a0dfc01f20820ecc890930f003e061c0c490d521321e4c3da8195177a1ca40d6911f2942449a0c3c1e7213103861c9945527d9017ea72800380060d7c1b0805f01c1051e0e983432719017e12083868007000c02f81bf028d017e02f81030459047e30d8a990ef103d61d183ed023d017e02f835d06be03d4275412787de049a0aec5c7048d0536216809c80bf000c02f81479b7200249604139874e0ea41f680e2820b50e41b840f588d203d2081c103070d03d600183768183146c12f40818856493a001c003018203d40408573045903d61ae808106c2000c060835f071244aa040c0c100060e2404040a5814a0b5c16e9112814b40cc16c90568103030405283c5078e04e406883a101010386827836106be4d22052c35f06c2)) (q (ReplayFast.packedGroup 6 0xcc2a38153003e13ec1d4818309a61344006818905220d041a2806701d503b627781a081d701340a9800d031200b40e585a10c221e043324029809a00cc0a9800d031208848b6810100520ff40b981830226044424c829081ab0354089408b81e603ba026c04d0066055c07680fb07ba03bc001803f04125272026c04d01da00cc021801f02a6162c0c4822129e204042ed83fd0306135426d859b0cd62aac03c808b1392048c4e389bb0b224182026c00301da00cc021801f02a6162c00680fb007e03bc16c80f3124603ac0b6804d03ba060c1ce842507d60dcc4c98991014a07f41b3838b20c607c439040eb8006010c167801f14ba03bc005808101d60ea4100899b12de14c45a591ef134223e435f813b1056005c39d8fa902c503ee0768043003e03de16c8f4281e70b641048f4281df010c00f818929f903b616b804281d715040754081803e054c005857109f651ca026c58b001a4bd2019c0330086002c1d383ab009a020407583c1077e07ec4bc82d710c50206026800b0756010c00f818909e6150c2a2853f140224dc1c489f7014a00f404085e5132a031c0ae809f88fa11ec573404d80160eac1d38033003e01340b280eb071213cc2a18545014a00f404085e5018e057c2e781ae807b010c2c5800d031219cc08c8075007a010c00f847d281d013600583ab074e00cc00f8153031215c42bf83c1085210ac1df84fb03f629141c280a5013e08843cb916d10e2177c0aa8329064604340738135094a122c598804d04d5027e07681fb0bc625bc06383e1013d03b60fd82030bc6031c1f085cd013e260a075c01f02a6162c00684fb02da060a064c01f001a509c0898d730221031e021801f01870b5c16c906c81030624110879722da10e42ef40798312049203ac04305ae010c00f951680b30cac4cc403d93860b5c0454033803e002c03c923f001a0eac0a984fb0a8a044c2a18571074e010c2c5818900b2030c016824d01920f1c01e85df04421cd404080c700ea19cc01980e50502401203ac00d02a6007c27d8545022615bc2c58189052a0acc1f1888700ea0d0423a826d01d5031e021801f03120b6487a403d80160e9c061802d0756054c00f807909f615c402c824d01920f1c1e681ad247e00342a281130712150c021858b031218b42cc92610cd6179414a82030246031c0a7800d0226062414a804301ca3f147d98ffb1fe200f400d872c81cb2cd413f825715f9031e021818917d23e347c092191e5d030e02c801f001601e400683ab02a613ec2a285430ae2010c0c4820d0eaa1794a8781f701021cd42cc926105e64e842c34081803e0b647cf4059803e002c03c923f001a0eac0a984fb0a8a044c2a1856f0ae20e9c2c581890062016406391f70102520c1e3859f06a22b0c339869b02e90166018801f001601e491f800d0756054c27d85450226150c09480590b42167c00383890086007c2c58189158e07840fb8797087219cc3d380570149016600181290062007c0058079247e00341d5815309f615140898543008606240618ba501ca4e8456381e103ee0164110879722da177caa7843904b20c340a08c1081cb007c0fe40c380160eac2a285430ae2062443a860b04421cd40fb8e1680f3002c1d583a709e601e40a98183085600b413b81ff03f60e1400681890cca10ec23580b90186044c072954f06820d2c1a48797051e072c0fb8b3502523812072c42b005a07ec1c284290312039436a855d060e07ec2158385091600b4214818914fa073c07b8129045e01341358e8480f3002c1d584f3074e007c0a9800d031215fc03b816f15920614230866501d6124426981512a7e0f3401681a506720bac0f981cf0c1645b418b4057957226fa021c01f02a6002c0e980570406010c03c821301da0e9c2f185e50852150c0c18ac909f503b602b80790426010c0e9801f02a6002c2a0839d09f62b2409c40798086074c0a9801f00ae080c03184fb00f20376564812680f3010c0e98153003e015c101806309f6002c1d3809d085603f2031c00b17b5010e02b820303a6007c0a9800d001614fc27d8043073a018c050809d02b6124c0b8834100cf54fc0c2406383a6010c1ce805702a6007c29f84fb00c610ec101858b001a084c2f185e5085205945f7811f0e0e0d041a1951504da18f40c285b51689010e2c581d302a6007c29f84fb087600341ba805700ce060c0b6848f00861cf403c80dd04ca083206ec189006203740f1407983a6054c00f853f09f6162c006805700ce060c0b680630876062c00f81d302a614fc27d843b001a015c033811f0312060c24982950406010c39e816f00160e9c031859b0bae0c9c30085a10b1605b40e4802d03020bc40a880fa8087074c0a9801f0a7e13ec21d800d00ae019c08f81890306124c14a848f0b1605b400583a700c6080c15e950d00f202a4a3785a101c6023c193804303a6015c0a9801f0a7e13ec031800b074e01e410180670306124c24782bd015251bc2c5800d02da10ec0c540e38312002c9e4802d046d02a6005834504a24f2203cc1d302a6007c29f84fb0876003402b8067023e543400583a70306123c15e818909260a542c5816d00c6080c2cd8079011e0c9c0df822f041a010e021866480f3166c0c4802d039e08bc0948e6c80cf002c1d3810f07da084a031c53f02a6) (q (ReplayFast.packedGroup 6 0xf600f801d00520034005816b0232127c91f401d81aa0134031806b036600f40028029003a086c00f838512b602941c58393178e07f402c80e7032d018e021801f05ae547202cc043003e0b5c943403d809a0014014801d0436085406a8043001a06240e682b3057e016404a8115007901660a98059030606240028029003a085402681cd057e0ae413d405983120014014801d042a01340e682bf041a02ec016404d809a06b40018005040646dc06a404d809a001c2d0404d803a054c026805919ce060a02cc0050052086c00681890b42134c34384db05220252026c0050052007410d81530312339c0c1804d05221a1c2d0404d800a035402185a109a61a1c26d8aab007b039403a401d800a00a40a9800b007a0914046808906820d0c18d809b085a550c0c1808b0b42001406a80290086054c00680870b06007408880b300ea055413f806711f6236c4e4892b09a20b9c09b8885138100f6002804d052e0d141a1802900b2031c06a8043003e062416b82d914ba018c0e69063036600f2031c01f14ba001402682970686002c014809b0066031c06a8043001a167c0438583022202cc03a8a4504fe079c0e1404d80520164063800501aa010c00f8321017a148c0b88279007a0b5c16c8a5d0a4e29640d88a450b8238fc1aa8356807b259c4b685c912bd0016014800b000a00f405085e300c6031c02c8734807b00f403b80810052010c00f804d00c6151c2a68405124626644d1809f014901360018043058e007c52e82d7007a01dc040804d005201cc0a9800b09f602dc1d48201148a0eb44b783c700ca47bc0fe88b311f22f4422793f680ef007c026802902a6049c0ee839d06e607f403b8461047901de0148401018e0fbc0a9812701aa010c00f858b001a06242e580770886047c249832f00ea0a5413f89ce80ef00a40a98461024d0136002899d007b03540028029003e297410581db018e53742f181fd08121b82002c029003e054c06280b90306013403a803d000a2b240ce4005800a00f40058029013a0944050804d00ea054c06280b9030601e42c580592a8619ac2d0800d029204540978582807b002c0148005013a09440268075014205a40a980c50172060c03c8043003e135426884991aee2dc42f280c72a8611742d08255007a0ae40c082f90bed00f605a89b6800b013403a81530052031405c818300f2002c002809900ee124c01e400580521004014804d00ea031405c8079000a054c0c1812b003e162ca64800d022a09a40a483510b4251ba002c0d5018e00a404783dd009a01d40a980c50172060c03c801f001611dc26a8225092e124c00281fd014a020427d83a928ce4b5c5b087a108a602a40948b8f23a60742054c00d24c20bcc3c08586809b00a405c801f01520f7402694c5014902a606a804304fe03c4014800b0142041c3188171018e0c7422e404d81aa010c13f80f102a600a406280b90306162c006800b019211dc23e808102da02a4050804d0ac902a601480f1015201e400f858b03121004a64946f052a1684033808f01c5032606a8379008609fc07881530052031405c818300f2007c2c5800d0312002c0648763035a055c050809900ee00f4248816d044a0a5401885a103fa26ec16b86dc81ab010c16b80ee819309fc07640778052031403c80b90016028404c803d003e054c0c184fb09a21354128800d08020ea45f3860c807b007c2c5803d0bae5324382403d82a6060c2c5800d031219ac01e816d022601da01ec58b0cd6054c0c18029003e00340c480c9080e029401e8273052903260a9801f09f609440c1800d031218341c380a5007a1e0414a8b4f025a044a05cc02902a6002c2b78063024e0282031c02900c6002c06440798052002c03c80b900c603262a783aa817301e412180070052031400f81530b1600340c184d709a6136c05c837508860e1c01881fd010213ec05280c908fa01d408a83af04d1032600f8387014a010c5088a1d13ae1a9c1c682d71c7d03160058425029901e603c802902a6002c050809904a2550c093808b803e162c00681890ade135c26984db0d0e1c141c384430226029414a803c80f300a400580790052031400f81530b16003493d818309ae134c221808a8173134c00f800d08062dc2045c4fb027901e620080a080b3007c0058709245e0b02026c189052a162c318831d0cd6001c14740338016028418d82968053013423b802900660f74021801f02a6062403a82d7011603bc13f887d014a379c1f58233044241ca026c029009a00cc0c480790a9e0ff4110805900e901e6006804d017200a403a806700f2016602c808b8086007c16b808a8103010c00f940e80ef0a5403a8067966a095c4724029809a00cc00680d50066054c2a3802907d608aa014c04d006603cc018847707ba06240148427084a0204094859f094a037c1178e5b1d0a06f43d2887c805303cc0198547009a0034033811102e60d141a181530052032400f818305a2102c03b84d109a6178427d80ea81e700cc2a3804d001a019c0888173068a0d0c01491e50afa00b2033c03308ee01341ee80670afe109c21283eb010200b425280f3056647ec1a28ae881e700b413781890b3e04a49c9822f1cb63a140de887c80cf00cc2a3815300520134064800d030601dc24b849909a2102c2f08ab10016) (ReplayFast.packedGroup 6 0x2e9484881ed01a61ca4085909281a745d4069948481df529c076d19b0fde11ec6c240c98072002ca62908a80df006403940398072002c846940d010a422201cc03900163d1c767908900de024e0f680c880ab4eb40be909700f2015484a40398072002c8468f471d9e08249d6930f102a1ed4a04909102f2425c23d94ab24fe1124010909480df2e94848405580324eb43f24039801600e4845877d211100e6005908d0082002c84580db00e600641c394db1db5002e16b800b008a03ec0058055007201bc049801301dd024e0498041015e03b473581b1010e1e7c9da9117024243ea049c04501de01041c6809328221fa2077c0af1cd603b609993fa816b0a1424180ec815f011405783a7075613dc13b40af808a0ffc093827707a9015616b80390016503402a949b01b243ea02ac03900de006c02a80d1295a05e47b480af2231015600e800a80730b5c005806f01de364c03780ef00160154022806b0072006c0098e67009605e42009103016a4402077c00b281a002c022806b1fb2021603d801c80ab002ca06800b00de015401c80ef0072006c08781790e661d340208f8102b208240428aff07ba4e848a2410f808a11f4a3340ef803611f40c88f64807311f4022803880ab015400d8091800a3f6202ac045013a05f40bc80051fcd012e9f9807680730274a33400b81de002c01c9331024500e603780ef001605e408a400b822603bc087804700162e940f38039002e021c04887930e82015416b804a8233082c05b410f81de044c03780170072011c5d9817d02f2005c01c8bb3102a011c16b811880ab0dcc1ba80b9075a015405193e681df04a408781130252049403780410036011c0778122824b04a40878125022503be27c861d1b7203bc1d5412980de005c01c9496824b011c086404ba22a012c735400b8c3a002c6dc411986ea01ac224942b1fcd044e089811905ae3a7208cd4df02260464092933123a9049600b820682330b5c7b241138226046405881230c3a0dcc005c00b06e9048e16b8eee8233044c0bc806f0162045616b80671df1044ea6f80b1021f0b5c775400b877a146c1e284f9021e0024005410f89f24b04a5a824881df0eb41ee91a3087e21fa057c483015d01be087811501de006c0898de7281a01bc16b910080df01bc16b90fc8227004c00d834f0ade379c0cd91c3298a05bc110940d023239f40898e0e823f01ec03b4119869e470c2bf8de7070e531c26a84d3009a00c4074829503921e041e686af0d5a170c19381f4820b0f1c0824115821e03bca628de70efa005c00d8e9f1e06044e0838111831a0322077c20701dd043e080801b021e503498a410f8202005c5b2410d80f6003a085c73d027a0dd41de8bde8103098404041078416001a047c1e90f16023a080c04100e502c600b81e7016103f600d949a81d74b04075849b091e07fa07dc0d1069903ce06880d881e303445e740ef81de08c49a4817901e20d3c8e182d7223202d47ee40f1808203c404540eb80e24b0430e84f91746126c07540f1810e006c00b877d1df903be11893491bce0b5c88b40eb846a147435b40af850a02ba064c0c925d1017e140805e8177082c05d40e780364bfa072c01700e5038e1308013012a481a070c1b900b100f6130803c81bf025c02c40dd838a168206ac01300e5032639980588007000c0eb40c780064ce2062c0030f3101460018050800b001492b40bd8006463205bc003016d02ee00192a48173001492640b5800647a2058c003292502be0018f208153000ca34409f800602ba04ec00328f5026e001947c8133000ca2640978006464204ac003261502460018724811f000c41e408d80062102045c0030b110226001883e810f000c8d8408180061c7a03cc0051ac501de002917c801f001400740758cea18a2039c003235d01be00181b3270501ae002919480d3128c1c3406788f6050a032c5e70b81018e001875a80b3000c4234057800649e2026c0050b19010e08d81b4807b000c9014033800609d2017c00327b900a60018261258d008e0018d02803f000c23d928c803b00148ff400d8006210a005c61d07b6117c1ec86b8800f000c8db4005803e054c0c48043005203540028203000e0f74048800b00ea09fc006847710fa02941a983f30466135414a802d116e26ec46d802300b1003606a8043001601d413f8029000a001c1ee8203003e054c1c380a510fa11f406e8080801700a4002800701220f74035820301aa007c56080a5001611dc0cf81ad036200bc02c400b803a00a400280070122025c00f94f1040601cc0a9858b001a002c08c8113155619ac26d818301622a8c037401d803e00a40038ac1014a0014048809707ba080c06a800d0812151c08c831b154601a4017859f00b203840314007800a007c0c4801d070a029401e831b009a00cc02b84ab02162ba41488031000e01642d0839300c5015e0058029003a01340b5809b007a007c1c280a500d603540068113056a160c5e381b125ba0162019c029007a0074026816b0066171c078826f003e0e140528529000a080c06a8073125e274c51f830b02ce11dc3c38aab1132191c38186f502bd0136002803d0636007c1c280a500d603544438dc9000e0ad401885a100b2018c0d88288807b035400f8385014a0074021800b007a01d413f8b2500ad)))) (q (q (ReplayFast.packedGroup 6 0x4a8209cc039026e1dc403d8009025245bc09c80ef220504e608a940d0216112a01cc771007204a48b7813901b603b607680590f8e0b5c82a92ed20a503b616b8d74807304a409c803902522e9416b808b001245bc03d80ed209500e68b7813b00f6002408c808b01da00e209dd40d01b6002409d811905ae516a09dc1e900120b5c02c81190c8a1e547d8801725ed04e603f9316826f01fc84541298252503c81a82dd223504a63b8812900f607f2094c77d0ee201ec0fe940d025204dc09c810b05ba3ae209cc2d902531dc403d81fd026e2e9409c8efb2242005c09441398216291a09bc771026e033610c93a708024f6493d80cc826f01fc052412d825a022a09ac07f214904b601d8094825302348ba81e9011e06b40d38203273e291206ec0dd070e33ac5a88bb4824b025c40a80db269e4252027c04f049e50d2091c09320ed020e3a58082822f0a349e087de80ff048c068812300fe01eca76407f80fe045a091c07f003a045c091812500de3b3a092c07f022e007409180730032044a091c0410251047e16b8e30822f403416b908881830f84060407f80fe424c16b901680ff2e9403f411385ae3ad203fc11700fe0b5c80a407fa662045c096811300ba047c0bc940d0112022c02c91770e6601fc09a8125008e003c16b8122826b0f84107938528123b7203fced300fe392208fc05d281a047c09a877105ae520408a9010826b0494045411f80b21ccc16c820f28123b7a089d331022e5034044884f023e011c035933705ae044a08fc0590e66047c7a78ed503da01b208fc5e9023e02fa099c2d92179045e0969091022e07b4a068ece822f4cc484680511e8e045c3b8412d825a41d416c9087266205e483d812f80ce4212096c00b020e290c16c810682570b5c80c412980763ad2093c3e12709049674c8e0900ff00ec03f411f87c2522208cc08b233611f46c192ae822f0454a424113822a3e82088d075020f402c00595128183500406087ea82073a7c07ec1e7018503ae1308e7e8187005c3938772816f079c028409f8bd204fa04cd1491fde452c08b91428127006c00c8ecc810f07b404c4035806a01d606880b880e3034400e4069807e021a01ac1030069013685180191dbd00d66f3837900e2027c01a912705ba024a01ac09f00e200d47ba82dd1e6900d604f807101e6027c01a80c3009a01d400d80a900d23e9203ac4312986007408c8eea809b01d405b801b0152013481f40b7886202dc07e80ea816f084400e80b68187431400d80a9203d027e038809f01a502fe16b8f3081770b5c806409f80e2027c061404d8c36013204fc071013e02fa057c2dd1e65027e16c803500e2027c00d80af00d202a47da40af803600fc05d80a9205d027e86f87cf015d00d60388035013e03ce06b9098813f027c88080d1003a038477a409f81a2027a075c0a92061027e00e809f1eca038474e409f813e083c05b82dd01c23ae205bc0b71dd5027e8828efb0036027a069c2d91485032616b904c817f0b6405ec2d71e8500d603882d901a2003c01a8a4329ba07f203ac285017901c6068861d09f201c4960849b0d6e02fc1f583a308d601d2063c1bb028e06a2060c20f0e8d02d67a3801b1ec902c683b80171dc50056058801b002a390a058d0890026399a057c05f229d01d66f380ea80c708ec584405b8ade0cd2028c03f00a1014e00d80171df9001e104800680871f8c8cd93cb00a610d421b852b0a0212fc20b805a8073033c7f840078222001a015c07516f5002e118800b005600e4808400b815e03c4005802b00864114085940d1d7d010e02180af001600ac00d8047001e018c7d54043815e011c005802b016213e45e78db9075651cc42a94bf07fe010c81880c106e9010e81983dd075a4e6471a8179207e2e7c05a87ed035a00c43af80428163002c0159034815f02bc079800b005602c479d40b3a0de0072058c02b001602bc81a803f0162006c02680870c321e7c395905c8163503482240af801600ac1188f3b01623afa02bc1b10026000c0394055a3860d3a015c057008a034c0158055201e02bc80683c727ae2a5c1ee806b09be462c7d040af810a015a02ac0d30056015c0228055021a4032015c057281a034c02b8113024a047c05780c90056039c71b81b1020e41240a5904703d2000c063402b9f4e11f4059804b07ba1004a0090490fd61fc410588510f42067c43e85d5260e06b413786e9209619c401540c98192044a092c11301a60494a629042824b015c08f811380ae011406981130002006c0738f37000a3e9c092847d1b0e4c240bc904a824b410c087834f042204cc0168031014606b495a879a8227034c02b80df010a3cda087d0431bce4122049d0331bce40ea02bc093021e015c0698113201a02e4091d481022b11f40a1411381a6015c75a803b00dd043e02b80d3012653148074093821e015c0698f311d6a2e940499014821f015c069900d1d6a079400c837c80af043c02380d300d6042c75c8ead04fe018c017818f00ad043e08580d31d2e3ae40bc805f1d91042e01d80e4806f00dc039409f83ce027a082c0171d7503ee01d8e9681a710c401c40c9808e01aa02ac105069d00e616b800b0072011c064908d00aa047c84483c727ae2a5c1ee806b09be462c7dc4055801642340648039008e3b3c02a90890172) (q (ReplayFast.packedGroup 6 0xfc02a804d06f9015601f908908a60434006919909c601bc924404f8efa034c00a908a805701340394029821a428a00ac0190022005483d800b043d00560088015005201e4842806720ee00fc039805b25f63eda00ac00b01e600a403c801480530064008802900aa014c0088029009e41dc84184530262420c03f907708a600aa02dc005024500ae0068cd3106a2e2c23b802a809f00a400c8011009e0156005907a809f0044029804f025d014e0058028809f05e4014403da64e0214091402981a600a200cd331003100a600881108033004400c8a5c803f0b6484540198016187483b8059265a402406c80930135005602f82d92185004e16e90108023004c00a8011046203ca008c013002a423400890891e8e00a403d9499003200747674011802a004c079803d00260054846802900fe036c84a869f1e8e36342e3940d1d9e0044721805d211e05e4a53909701121fbc434801e807b00a4009801529323d1a00ac015002602fa00ac013007a005402782d7201a00640388eb4809f004c02780a92a69013e118803d802a004c01f80730176006416b9011010a3ad200ac01301a608c400a805d0052004c03f817901b61a7c2e3808b01121fbc43482d72022355480c901b003e404a00ad40d01be004c084811f002700a400a8013007a02d400b8e9d003a001406880531ed10056009803d002a006c0e34015802600f4a06801705ae3a5a009c03d009e004c0478015008a2a2a00ac03d0036013c00990fb005200f400d804f0026023c04880450231004e9988013009e00f400b8029281a005200fc47b0382472400f93850ca20e441c7845107be4b8a00aca45015a01747788eef011a022c8ba87ef2336015477a80db002a05e477b8ef31df22bfc95e801e80ab3ae406081271d62112c08b8ef8809f00f400d804f046207f4a068050809f00f4027805505b2006c0644055a81a00f40278051802e2912027d16f007a006c014804f0252011402882d7209501460779344809f1a7c01e8017002600a402e8ba5281a013c2e380db08da003404482d7233221b48bb8ebf1d8233ec76394ab26b64e1423d867708a211341c783df25c9013e0288f1d1e2a013c78c405180a211ec10e4051814e0b5c762403d8052015402880df007a538c79a403d80a2037c01e805b05b23e3a02dc07b003a0b5c0708e96807b33ac01e405181be01440ea405595f62a2a029c1151e4d00f606f803d00c10146a0680df00e6010407d404f87c202aa00ac3c506ee112402840138026013c00a940d0239013e00981011e6a00fca4b802880270b5c0298013002e00a4073804f1bf24cc49eb94871c75014e06f810100a63cfc67580f680a701cc0ec8080809f386c0028df8805f20348454029805200bc02780f2806b00d4a0680b32145013e16c802f0052290a017c02f00520292017c04f005e00d4029940d01f20072029ce9d0efa03847b2404f85b200bc01480bc805f00a4a4a877d03f900a6014802f21163d1c0278035211a422403d801d1d9e0064092404f805e00a43be908a805f00a4017804f21f2006c7b380a92065013e014802f009e0174734940d025a3bb2027c02f00523d9c027813680a310dc23884df01e9013e0f485a300a2443410b8179011a01648ba879515fe080c0d392d1000a06b49488eec805b0ecc016402f81b600a401780351ed2379c88b820f00b20234399885115fe01b488a81df03ce3bbc9d083cd07ba0194a44402f9bce00a40178f71001a46643be934f1ec900be0178029174a013c06e8053007e0354733404f974a013c02a807b003a022c02c8b3303723bda029c03f00a5015688080b700a23bac0ef83cd0b8100be014802e80a7022c59980951ce500be046805922ea1df40bb910121fe07a4036402d807e083c04f4029805200b416b8f38805b00a498b80db005a45bc01480ec805b00a498b80db0052007401f82d71d7a03f4829402980a600d4837877d038e00d467581790efa41bc05d802d22820b5c014402d807e00d46758179070a0fac1ee877d1bce41bc04b834f00b600bc06e91c3070e135401680a30132083c041808a805f00fc6758de70186083c0178ceb02f2379c02a838701d211dc06687810026139a017c0c704de00ba061ce7d01c64522017c08b005e025407540978efa00d483782d700b2041404b405380a6040c67580351f16007401a8f4d1d42032c01d80c28207014c05f80530efa33ac00e812b1d3e00ec081412ba9ae0384754410382063dfa030c2d71e7d014e3be803500c2014c84d801d044e5232029c0611bce00d402982d720b1014e01a8061003a014c675801d007a00d405b8f10822700fc0f381b700d901860308ceb02560b5c6bc900c80c333ac6f3811300c2535c9a140619bce0182089c01d022604a600d801705ae3aea089c03d003a0b5c05b8ec68213004408940c7818e06aa07ccf6900f63d92066ce811cfe388c71b8cbb01f24bb2047c01b002e3baa025c0750073531409481790072023c88387712232423402c808b0fde40d4a5680cf008202545cf809d1cd60f7400b804b1ddd023e3b880cd00721dc409a808f02f204a2047c08f05ae532c014cfab00520422047d533025100e63b880cd00721dc403d813921f2023c09bcba52215023e09b81e900f643e4a068eed002e00ec02c808f0e66) (ReplayFast.packedGroup 5 0x3f2201bc01d05ae007c00880371d6d00d6003803380824322018c007006a000c81182d7218d006e00c806917d1001e00d8055000e006c02280750016012c7a1402b801e008e16c804c802300445f4401b8026006c0098231009d002601180088037007400d800d803e003200dc2d900562fa401f82d701ca3ada00ac01500360032015c0f1001d000600090c4802b006400a40278056015c077807921a5003e81782d721a90026004800e803f002405c401d8012007200cc07700130064019801f022a00641ba8449004e1df4004805f007600cc00f90790062015c13094d302f2438a018d26d0031009e013805f001200ec16b902e804f0b6401d40198066002402f803d00750026062803b003e09fc0d1820b00760064004803300f6009c02382db2085009e00c8009001600ec019807b1bce043c16d914c801300ec00f827f018a068c0d0808b035a080c00f803308fa00ec13f807b00121fbc3b0837f280205ec07f83dd02ae01f408d8027014200c4707403b803e00cc02f805b0efa045401d405b806610c4000800300b5017e02f803381a2018400194e100c20b5c00c8061003e4114019901080c3000c00090c8803f033c030801f2662000c7e482d72979018600c801f803e01847d3401f803e018616b94ad00f63f6402f8fcb00160b6c7f9405f8862000a02ec2d72189016e864807b218900ee00090c6805f00ec0174057a0560b5c868405580ea0032029c1e90965013e86a804d85ba407a025c2d70002004411880af1ec500de00b8036808f002c89b404585b2000201ec07b0079010616b9024807b0b5c810403985ae409a015c453005500d600580a4805f079c8ce4001805e041c000803529b9000601781070072015c02c801b29ba027400081ad25be38d201cc02f020e016400d810b013a3ae201ac03f00823cd2017c019001607f2015d193275e01cc26f884880534ebc6f79192803f01ec7d5401980164cc400c4007807e001a00cc019281a042c5224007800e01ca00cc01903362e940998110803349b43be8019001a42c485a813502421cf476983ad010d00663be800d008e01ac00c801f00fe048439e83ad02323f0c0438eae803f0034023806b003e00660068047215e04647e34015812602c2009c04b0021000e01c801080030004001400d802200340298f44801b0064006801120f6002c00c800d216a003400c8012801b0034008803f002a41e46f39081041e00a401e907680530164a0687331d9a50245d2907e801b0054006800b005d0036005800d24da035c84c803f006a00aa006c00b01a6013c84a804d008a00a400691992112114c271900a809b))) (q (ReplayFast.packedGroup 3 0x137ca38401785ae003c00290211abe356c04580430892114c0108056802302dc5f44003800a000c00b4005800a1df4018400586f20012001c00301160b5c0088363002a006c75b4003805600447708363000500461b1801503da00441d9808b011a01649548d890e8620cc3ca85b1032a0a9403180251799004602485a30002014c1bc8363002a0064a62801080330ecc107806d005a044c0178cc503d61ed43d78239083e1f8c8c4836f033213141528b270731000e003800b000600645f49495002f01748104001806e00140008015006200d4045817f004d001600f8037006200d4008803f00e6005c7708005022a) (q (ReplayFast.packedGroup 1 0x2c009800d000e00cc0118003000200e48664001801e001400b90c5002a00046f390cf0032015c8d0845309be00a442a80111dc1006601084492326) (ReplayFast.packedGroup 0 0x74004800d00a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39605 : (runProg 6 (evenMask 217) (s39605,get4 s39605 0) p39605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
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
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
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
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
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
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h50 h51 h53 h57 h66 h67 h74 h77 h82 h85 h89 h100 h101 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u93 := (R u29 Z1466 29)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s39605 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7386,(R u1 Z4 1)⟩,⟨(R Z1147 u82 82),Z4646,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z2019 101),Z5382,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2873,Z6725,Z2873,Z2873⟩⟩,⟨⟨(R Z322 u3 3),Z3873,(R Z7497 u82 82),(R Z322 u3 3)⟩,⟨Z1375,(R Z4789 u100 100),Z1375,Z1375⟩,⟨Z2206,(R Z5611 u100 100),Z2206,Z2206⟩,⟨Z3080,Z6846,Z3080,Z3080⟩⟩,⟨⟨(R Z537 u3 3),Z4154,(R Z7693 u89 89),(R Z537 u3 3)⟩,⟨(R u96 Z1561 96),Z5001,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R Z6046 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3253,Z6996,Z3253,Z3253⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4351,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5195,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2482 112),(R Z6340 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3462,Z7135,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z158,Z3718,(R Z7413 u77 77),Z158⟩,⟨(R Z1197 u85 85),Z4694,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2050 48),Z5413,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,(R Z6768 u89 89),Z2958,Z2958⟩⟩,⟨⟨(R Z352 u67 67),Z3927,(R Z7529 u82 82),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),(R Z4862 u100 100),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z5697,Z2229,Z2229⟩,⟨Z3108,Z6894,Z3108,Z3108⟩⟩,⟨⟨(R Z588 u10 10),Z4195,(R Z7726 u89 89),(R Z588 u10 10)⟩,⟨(R u96 Z1606 96),Z5058,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),(R Z6126 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3319,(R Z7053 u77 77),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4414,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1906 101),Z5231,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z6406 u89 89),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3506,(R (R Z7293 u77 77) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3769,(R (R Z7443 u77 77) u89 89),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1232 96),Z4735,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2131 u97 97),Z5449,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z2996 u114 114),(R Z6793 u82 82),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z392,Z4026,(R Z7565 u82 82),Z392⟩,⟨(R u96 Z1457 96),Z4924,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z5833,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3179,(R Z6940 u77 77),Z3179,Z3179⟩⟩,⟨⟨(R u29 Z638 29),Z4234,Z7752,(R u29 Z638 29)⟩,⟨(R u96 Z1643 96),Z5081,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z6253,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3375,(R Z7080 u77 77),Z3375,Z3375⟩⟩,⟨⟨Z1015,Z4486,Z1015,Z1015⟩,⟨(R u101 Z1954 101),Z5279,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6524 u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3555,(R Z7316 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z287,Z3831,(R Z7477 u77 77),Z287⟩,⟨Z1316,Z4762,Z1316,Z1316⟩,⟨(R u74 Z2166 74),Z5489,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3032,Z6815,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z498 74),Z4090,Z7598,(R u74 Z498 74)⟩,⟨Z1519,Z4961,Z1519,Z1519⟩,⟨Z2308,Z5979,Z2308,Z2308⟩,⟨Z3206,(R Z6960 u89 89),Z3206,Z3206⟩⟩,⟨⟨Z745,Z4286,Z7785,Z745⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5158,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2464 48),(R (R Z6306 u77 77) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3428,Z7104,Z3428,Z3428⟩⟩,⟨⟨(R u21 Z1096 21),(R Z4586 u100 100),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1996,Z5314,Z1996,Z1996⟩,⟨(R (R Z2835 u115 115) u117 117),Z6646,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3632,(R Z7348 u89 89),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R (R Z7398 u77 77) u82 82),(R u65 Z28 65)⟩,⟨(R u21 Z1160 21),Z4662,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2023,Z5389,Z2023,Z2023⟩,⟨Z2885,(R Z6734 u82 82),Z2885,Z2885⟩⟩,⟨⟨Z329,Z3877,(R (R Z7512 u82 82) u89 89),Z329⟩,⟨Z1396,Z4799,Z1396,Z1396⟩,⟨Z2212,Z5637,Z2212,Z2212⟩,⟨Z3087,Z6863,Z3087,Z3087⟩⟩,⟨⟨Z545,Z4167,(R Z7699 u89 89),Z545⟩,⟨(R u32 (R u29 Z1574 29) 32),(R Z5016 u100 100),(R u32 (R u29 Z1574 29) 32),(R u32 (R u29 Z1574 29) 32)⟩,⟨(R u48 Z2360 48),Z6063,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3261,Z7000,Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4366,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5208,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6348 u77 77),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3467,Z7143,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z184,Z3737,(R Z7419 u77 77),Z184⟩,⟨Z1201,Z4707,Z1201,Z1201⟩,⟨(R u112 Z2070 112),(R Z5433 u100 100),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6773,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z374,Z3978,(R Z7534 u82 82),Z374⟩,⟨(R u32 Z1426 32),Z4899,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2233,(R Z5761 u100 100),Z2233,Z2233⟩,⟨Z3132,Z6898,Z3132,Z3132⟩⟩,⟨⟨(R u74 Z594 74),Z4203,(R Z7730 u89 89),(R u74 Z594 74)⟩,⟨(R u32 Z1628 32),(R Z5063 u100 100),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,Z6134,Z2401,Z2401⟩,⟨Z3323,Z7059,Z3323,Z3323⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4434,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),Z5241,(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,⟨Z2750,Z6434,Z2750,Z2750⟩,⟨Z3512,(R Z7298 u77 77),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z247,Z3810,(R Z7449 u77 77),Z247⟩,⟨(R u96 Z1241 96),(R Z4741 u100 100),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R Z5467 u100 100),Z2136,Z2136⟩,⟨Z3005,(R Z6799 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z403,Z4038,(R Z7581 u89 89),Z403⟩,⟨(R u29 (R u21 Z1474 21) 29),Z4933,(R u29 (R u21 Z1474 21) 29),(R u29 (R u21 Z1474 21) 29)⟩,⟨(R u48 Z2255 48),Z5858,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,(R Z6944 u77 77),Z3184,Z3184⟩⟩,⟨⟨(R Z692 u10 10),Z4243,Z7763,(R Z692 u10 10)⟩,⟨(R u96 Z1648 96),Z5089,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),Z6266,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3386,(R Z7085 u82 82),Z3386,Z3386⟩⟩,⟨⟨Z1035,Z4502,Z1035,Z1035⟩,⟨(R u101 Z1958 101),Z5288,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2795,(R Z6532 u89 89),Z2795,Z2795⟩,⟨Z3564,(R Z7321 u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3852,(R Z7483 u77 77),(R Z294 u66 66)⟩,⟨(R u74 Z1349 74),Z4769,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2171 74),Z5499,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3044,(R Z6830 u89 89),Z3044,Z3044⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4110,Z7617,(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 (R u29 Z1523 29) 32),Z4973,(R u32 (R u29 Z1523 29) 32),(R u32 (R u29 Z1523 29) 32)⟩,⟨Z2318,Z6002,Z2318,Z2318⟩,⟨Z3211,Z6967,Z3211,Z3211⟩⟩,⟨⟨Z767,Z4302,Z7847,Z767⟩,⟨Z1727,Z5168,Z1727,Z1727⟩,⟨(R u48 Z2469 48),(R Z6314 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3434,(R Z7121 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u21 Z1102 21),Z4602,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2002,Z5343,Z2002,Z2002⟩,⟨Z2841,Z6670,Z2841,Z2841⟩,⟨Z3644,(R Z7352 u89 89),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3703,(R (R Z7404 u77 77) u82 82),(R u1 Z36 1)⟩,⟨Z1167,Z4674,Z1167,Z1167⟩,⟨(R u48 Z2035 48),Z5398,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2892,Z6739,Z2892,Z2892⟩⟩,⟨⟨Z336,Z3881,(R (R Z7517 u82 82) u89 89),Z336⟩,⟨(R Z1408 u89 89),Z4808,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2218,Z5647,Z2218,Z2218⟩,⟨Z3094,Z6871,Z3094,Z3094⟩⟩,⟨⟨(R Z559 u67 67),Z4178,(R Z7703 u89 89),(R Z559 u67 67)⟩,⟨(R u32 Z1578 32),Z5032,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z6105,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7019,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z900,(R Z4382 u100 100),Z900,Z900⟩,⟨Z1826,Z5214,Z1826,Z1826⟩,⟨Z2645,(R (R Z6359 u82 82) u89 89),Z2645,Z2645⟩,⟨Z3493,Z7158,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3759,(R (R Z7434 u77 77) u89 89),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1210 32),Z4718,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2083,Z5437,Z2083,Z2083⟩,⟨Z2979,(R (R Z6779 u77 77) u82 82),Z2979,Z2979⟩⟩,⟨⟨Z379,Z3990,(R Z7549 u82 82),Z379⟩,⟨(R u96 Z1440 96),Z4913,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,(R Z5772 u100 100),Z2237,Z2237⟩,⟨(R Z3152 u117 117),(R Z6921 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4215 u100 100),Z7737,(R u74 Z605 74)⟩,⟨(R u32 Z1633 32),Z5067,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),Z6153,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3327,(R (R Z7068 u77 77) u82 82),Z3327,Z3327⟩⟩,⟨⟨Z992,Z4454,Z992,Z992⟩,⟨Z1941,Z5253,Z1941,Z1941⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6500 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3519,(R Z7304 u77 77),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z263,Z3821,(R Z7455 u77 77),Z263⟩,⟨(R u96 Z1247 96),Z4749,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2142,(R Z5472 u100 100),Z2142,Z2142⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6804 u82 82),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4054,(R Z7585 u89 89),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u29 (R u21 Z1480 21) 29),Z4940,(R u29 (R u21 Z1480 21) 29),(R u29 (R u21 Z1480 21) 29)⟩,⟨(R u112 Z2269 112),(R Z5895 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3192,(R Z6950 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u74 Z714 74),Z4251,Z7777,(R u74 Z714 74)⟩,⟨(R u96 Z1652 96),Z5122,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),Z6286,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,(R Z7090 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R Z1039 u82 82),(R Z4554 u100 100),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1966,Z5303,Z1966,Z1966⟩,⟨(R (R Z2808 u51 51) u53 53),Z6546,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3613,Z7326,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3859,(R Z7487 u77 77),(R Z299 u66 66)⟩,⟨Z1362,Z4775,Z1362,Z1362⟩,⟨(R u74 Z2180 74),(R Z5543 u100 100),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3050 u115 115),(R Z6835 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z512,Z4122,Z7623,Z512⟩,⟨(R u32 Z1533 32),(R Z4981 u100 100),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u101 Z2329 101),Z6022,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3234,(R Z6986 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z773 u77 77),Z4318,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u114 114),Z5178,(R (R (R Z1759 u97 97) u100 100) u114 114),(R (R (R Z1759 u97 97) u100 100) u114 114)⟩,⟨(R u112 Z2474 112),(R Z6322 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3445,(R Z7125 u89 89),Z3445,Z3445⟩⟩,⟨⟨Z1121,Z4618,Z1121,Z1121⟩,⟨Z2009,Z5357,Z2009,Z2009⟩,⟨Z2862,Z6696,Z2862,Z2862⟩,⟨Z3651,Z7360,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3710,(R (R Z7408 u77 77) u82 82),(R u1 Z42 1)⟩,⟨Z1193,Z4686,Z1193,Z1193⟩,⟨(R u48 Z2044 48),Z5404,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),Z6745,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3885,(R (R Z7521 u82 82) u89 89),(R Z347 u67 67)⟩,⟨(R Z1412 u89 89),Z4814,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2225,(R Z5671 u100 100),Z2225,Z2225⟩,⟨Z3101,(R Z6887 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R Z564 u67 67),Z4187,(R Z7716 u89 89),(R Z564 u67 67)⟩,⟨(R u32 Z1582 32),Z5043,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R Z6111 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7029,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4398,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1843,Z5223,Z1843,Z1843⟩,⟨Z2672,(R Z6384 u82 82),Z2672,Z2672⟩,⟨Z3500,Z7163,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3763,(R (R Z7439 u77 77) u89 89),(R u1 Z199 1)⟩,⟨(R u32 Z1218 32),Z4730,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5442,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2988,(R Z6784 u77 77),Z2988,Z2988⟩⟩,⟨⟨Z385,(R Z4010 u100 100),(R Z7553 u82 82),Z385⟩,⟨(R u96 Z1450 96),Z4920,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2241,Z5800,Z2241,Z2241⟩,⟨(R (R Z3157 u93 93) u117 117),(R (R Z6935 u77 77) u89 89),(R (R Z3157 u93 93) u117 117),(R (R Z3157 u93 93) u117 117)⟩⟩,⟨⟨Z622,Z4226,Z7748,Z622⟩,⟨(R u32 Z1638 32),Z5071,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2409 48),(R Z6237 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3337,(R Z7073 u77 77),Z3337,Z3337⟩⟩,⟨⟨Z1005,Z4467,Z1005,Z1005⟩,⟨(R Z1948 u37 37),(R Z5270 u100 100),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2776,(R Z6512 u89 89),Z2776,Z2776⟩,⟨Z3528,(R (R Z7309 u82 82) u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z275,Z3827,(R Z7470 u77 77),Z275⟩,⟨Z1307,Z4754,Z1307,Z1307⟩,⟨(R Z2159 u10 10),Z5478,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3026,Z6809,Z3026,Z3026⟩⟩,⟨⟨(R u74 Z489 74),Z4070,Z7591,(R u74 Z489 74)⟩,⟨(R u29 (R u21 Z1484 21) 29),Z4953,(R u29 (R u21 Z1484 21) 29),(R u29 (R u21 Z1484 21) 29)⟩,⟨(R u112 Z2281 112),Z5966,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3202,(R Z6955 u82 82),Z3202,Z3202⟩⟩,⟨⟨Z735,Z4266,Z7781,Z735⟩,⟨(R u96 Z1656 96),(R Z5151 u100 100),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2460 48),(R (R Z6296 u77 77) u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3399,Z7097,Z3399,Z3399⟩⟩,⟨⟨(R u29 (R u21 Z1050 21) 29),(R Z4570 u100 100),(R u29 (R u21 Z1050 21) 29),(R u29 (R u21 Z1050 21) 29)⟩,⟨Z1970,Z5307,Z1970,Z1970⟩,⟨Z2822,Z6594,Z2822,Z2822⟩,⟨Z3617,(R Z7343 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z310,Z3863,(R Z7492 u82 82),Z310⟩,⟨Z1371,Z4779,Z1371,Z1371⟩,⟨Z2192,Z5583,Z2192,Z2192⟩,⟨Z3073,Z6841,Z3073,Z3073⟩⟩,⟨⟨Z531,Z4134,(R Z7688 u89 89),Z531⟩,⟨(R u96 Z1557 96),Z4990,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u101 Z2338 101),Z6038,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3249,(R Z6990 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4338,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1765,Z5184,Z1765,Z1765⟩,⟨(R u112 Z2478 112),(R Z6330 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3455,Z7130,Z3455,Z3455⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4630,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z2015 101),(R Z5377 u100 100),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2867,(R Z6716 u77 77),Z2867,Z2867⟩,⟨Z3658,Z7367,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3680,Z7388,(R u1 Z7 1)⟩,⟨Z1148,Z4650,Z1148,Z1148⟩,⟨Z2020,Z5383,Z2020,Z2020⟩,⟨Z2876,Z6726,Z2876,Z2876⟩⟩,⟨⟨(R Z323 u3 3),Z3874,(R Z7498 u82 82),(R Z323 u3 3)⟩,⟨Z1376,Z4791,Z1376,Z1376⟩,⟨Z2209,(R Z5616 u100 100),Z2209,Z2209⟩,⟨Z3081,Z6849,Z3081,Z3081⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4158,(R Z7695 u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1570 u93 93),(R Z5013 u100 100),(R Z1570 u93 93),(R Z1570 u93 93)⟩,⟨(R u48 Z2351 48),(R Z6048 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3254,Z6997,Z3254,Z3254⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4354,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),Z5196,(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,⟨(R u112 Z2483 112),(R Z6342 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3463,Z7138,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z159,Z3719,(R Z7414 u77 77),Z159⟩,⟨(R Z1198 u85 85),Z4698,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2058 112),Z5418,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,Z6769,Z2959,Z2959⟩⟩,⟨⟨Z353,Z3951,(R Z7530 u82 82),Z353⟩,⟨(R u32 Z1420 32),(R Z4863 u100 100),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2230,Z5701,Z2230,Z2230⟩,⟨(R u29 Z3109 29),Z6895,(R u29 Z3109 29),(R u29 Z3109 29)⟩⟩,⟨⟨Z590,Z4198,(R Z7727 u89 89),Z590⟩,⟨(R u96 Z1607 96),Z5059,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),Z6129,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3320,(R Z7054 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4418,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5232,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2734,Z6425,Z2734,Z2734⟩,⟨Z3508,(R Z7294 u77 77),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3771,(R Z7444 u77 77),(R u65 Z221 65)⟩,⟨(R u96 Z1235 96),Z4736,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2133 u97 97),Z5453,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2997 u114 114),(R (R Z6795 u82 82) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z395,Z4030,(R Z7566 u82 82),Z395⟩,⟨(R u96 Z1458 96),Z4929,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),Z5839,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3180,(R Z6941 u77 77),Z3180,Z3180⟩⟩,⟨⟨(R Z640 u9 9),Z4235,Z7755,(R Z640 u9 9)⟩,⟨(R u96 Z1644 96),Z5082,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),Z6254,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3378,(R Z7081 u77 77),Z3378,Z3378⟩⟩,⟨⟨Z1021,Z4490,Z1021,Z1021⟩,⟨(R u101 Z1955 101),Z5280,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z6525 u89 89),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3559,(R Z7317 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z288,Z3832,(R Z7478 u77 77),Z288⟩,⟨(R Z1328 u10 10),Z4763,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2167,Z5493,Z2167,Z2167⟩,⟨Z3035,Z6816,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z501 74),Z4094,Z7603,(R u74 Z501 74)⟩,⟨(R u32 (R u29 Z1520 29) 32),Z4965,(R u32 (R u29 Z1520 29) 32),(R u32 (R u29 Z1520 29) 32)⟩,⟨Z2314,(R Z5986 u89 89),Z2314,Z2314⟩,⟨Z3207,Z6961,Z3207,Z3207⟩⟩,⟨⟨Z747,Z4290,Z7792,Z747⟩,⟨Z1712,Z5160,Z1712,Z1712⟩,⟨(R u48 Z2466 48),(R (R Z6308 u77 77) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3430,Z7106,Z3430,Z3430⟩⟩,⟨⟨(R u21 Z1099 21),(R Z4587 u100 100),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1998 u37 37),Z5321,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6649,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3639,(R Z7349 u89 89),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3697,(R (R (R Z7400 u77 77) u82 82) u89 89),(R u65 Z29 65)⟩,⟨(R u21 Z1161 21),Z4666,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2028,Z5393,Z2028,Z2028⟩,⟨Z2887,Z6735,Z2887,Z2887⟩⟩,⟨⟨Z330,Z3878,(R (R Z7513 u82 82) u89 89),Z330⟩,⟨Z1405,Z4800,Z1405,Z1405⟩,⟨Z2214,Z5638,Z2214,Z2214⟩,⟨Z3088,Z6868,Z3088,Z3088⟩⟩,⟨⟨Z548,Z4170,(R Z7700 u89 89),Z548⟩,⟨(R u32 (R u29 Z1575 29) 32),(R Z5017 u100 100),(R u32 (R u29 Z1575 29) 32),(R u32 (R u29 Z1575 29) 32)⟩,⟨(R u48 Z2361 48),Z6073,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3262,Z7002,Z3262,Z3262⟩⟩,⟨⟨Z894,Z4367,Z894,Z894⟩,⟨Z1821,Z5209,Z1821,Z1821⟩,⟨(R u113 Z2519 113),(R Z6349 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,Z7155,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3741,(R Z7420 u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1203 32),Z4710,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),Z5434,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6776,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z375,Z3979,(R Z7535 u82 82),Z375⟩,⟨(R u32 Z1430 32),Z4904,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2234,(R Z5764 u100 100),Z2234,Z2234⟩,⟨Z3134,Z6899,Z3134,Z3134⟩⟩,⟨⟨(R u74 Z595 74),Z4206,Z7734,(R u74 Z595 74)⟩,⟨(R u32 Z1630 32),Z5064,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2402 48),Z6142,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3324,Z7061,Z3324,Z3324⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4438,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),Z5242,(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,⟨Z2754,(R Z6494 u89 89),Z2754,Z2754⟩,⟨Z3514,(R Z7300 u77 77),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z258,Z3813,(R Z7451 u77 77),Z258⟩,⟨(R u96 Z1242 96),Z4743,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2138,(R Z5468 u100 100),Z2138,Z2138⟩,⟨Z3006,(R Z6800 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z404,Z4042,(R Z7582 u89 89),Z404⟩,⟨(R u29 (R u21 Z1475 21) 29),Z4934,(R u29 (R u21 Z1475 21) 29),(R u29 (R u21 Z1475 21) 29)⟩,⟨(R u48 Z2259 48),Z5869,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3189,(R Z6945 u77 77),Z3189,Z3189⟩⟩,⟨⟨(R Z694 u10 10),Z4246,Z7764,(R Z694 u10 10)⟩,⟨(R u96 Z1649 96),Z5097,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z6274,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3388,(R Z7086 u82 82),Z3388,Z3388⟩⟩,⟨⟨(R Z1036 u82 82),Z4506,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1959 101),Z5289,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2796,Z6534,Z2796,Z2796⟩,⟨Z3566,Z7322,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3854,(R Z7484 u77 77),(R Z295 u66 66)⟩,⟨(R u74 Z1352 74),Z4770,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2172 74),Z5502,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3046 u115 115),(R Z6832 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4114,Z7618,(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1530 32),Z4974,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2319 u37 37),Z6005,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3222,(R Z6982 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z768,Z4306,Z768,Z768⟩,⟨(R Z1735 u50 50),Z5173,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2471 48),(R Z6315 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3436,(R Z7122 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u21 Z1104 21),Z4606,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z2004 101),Z5347,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2852,Z6682,Z2852,Z2852⟩,⟨Z3645,Z7353,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3704,(R (R Z7405 u77 77) u82 82),(R u1 Z38 1)⟩,⟨Z1173,Z4675,Z1173,Z1173⟩,⟨(R u48 Z2038 48),Z5401,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2921 113),Z6742,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z340,Z3882,(R (R Z7518 u82 82) u89 89),Z340⟩,⟨(R Z1409 u89 89),Z4809,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2219,(R Z5665 u100 100),Z2219,Z2219⟩,⟨Z3098,Z6872,Z3098,Z3098⟩⟩,⟨⟨(R Z560 u67 67),Z4179,(R Z7704 u89 89),(R Z560 u67 67)⟩,⟨(R u32 Z1579 32),Z5036,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z6106,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7022,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4386,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1828,Z5215,Z1828,Z1828⟩,⟨Z2646,(R (R Z6360 u82 82) u89 89),Z2646,Z2646⟩,⟨Z3495,Z7159,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3760,(R (R Z7435 u77 77) u89 89),(R (R Z192 u67 67) u100 100)⟩,⟨(R u32 Z1212 32),Z4722,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2084,Z5438,Z2084,Z2084⟩,⟨Z2982,(R Z6780 u77 77),Z2982,Z2982⟩⟩,⟨⟨Z380,Z3994,(R Z7550 u82 82),Z380⟩,⟨(R u96 Z1444 96),Z4914,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2238,(R Z5775 u100 100),Z2238,Z2238⟩,⟨(R (R Z3153 u93 93) u117 117),Z6930,(R (R Z3153 u93 93) u117 117),(R (R Z3153 u93 93) u117 117)⟩⟩,⟨⟨(R u74 Z606 74),Z4218,Z7738,(R u74 Z606 74)⟩,⟨(R u32 Z1634 32),Z5068,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2406 48),Z6155,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3328,(R Z7069 u77 77),Z3328,Z3328⟩⟩,⟨⟨Z993,Z4458,Z993,Z993⟩,⟨Z1943,Z5254,Z1943,Z1943⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6505 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3521,(R Z7305 u77 77),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z267,Z3823,(R Z7458 u77 77),Z267⟩,⟨Z1250,Z4751,Z1250,Z1250⟩,⟨Z2144,Z5474,Z2144,Z2144⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6805 u82 82),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4058,(R Z7586 u89 89),(R u65 Z447 65)⟩,⟨(R u29 (R u21 Z1481 21) 29),Z4945,(R u29 (R u21 Z1481 21) 29),(R u29 (R u21 Z1481 21) 29)⟩,⟨(R u112 Z2274 112),Z5951,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3193,(R Z6952 u82 82),Z3193,Z3193⟩⟩,⟨⟨(R u74 Z715 74),Z4254,Z7778,(R u74 Z715 74)⟩,⟨(R u96 Z1653 96),Z5133,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),Z6290,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3394,(R Z7091 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R Z1041 u82 82),(R Z4558 u100 100),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1967,Z5304,Z1967,Z1967⟩,⟨(R (R Z2810 u51 51) u53 53),Z6561,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3614,Z7328,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z300,Z3860,(R Z7488 u77 77),Z300⟩,⟨Z1368,Z4776,Z1368,Z1368⟩,⟨(R u74 Z2182 74),(R Z5544 u100 100),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3051 u115 115),(R Z6836 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z518,Z4123,Z7628,Z518⟩,⟨(R u32 Z1534 32),Z4982,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2332 101),Z6026,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3235,(R Z6987 u89 89),Z3235,Z3235⟩⟩,⟨⟨(R Z774 u77 77),Z4322,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),Z5179,(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114)⟩,⟨(R u112 Z2475 112),(R Z6324 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3451,(R Z7126 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z1137,Z4619,Z1137,Z1137⟩,⟨Z2010,(R Z5374 u100 100),Z2010,Z2010⟩,⟨Z2864,Z6697,Z2864,Z2864⟩,⟨Z3653,Z7361,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3712,(R (R Z7409 u77 77) u82 82),(R u1 Z45 1)⟩,⟨Z1194,Z4687,Z1194,Z1194⟩,⟨(R u48 Z2045 48),Z5406,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),(R Z6764 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3886,(R Z7524 u82 82),(R Z348 u67 67)⟩,⟨Z1413,(R Z4816 u100 100),Z1413,Z1413⟩,⟨Z2226,Z5679,Z2226,Z2226⟩,⟨Z3103,Z6888,Z3103,Z3103⟩⟩,⟨⟨Z565,Z4190,(R Z7717 u89 89),Z565⟩,⟨(R u96 Z1603 96),Z5052,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),(R Z6113 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7030,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z936,Z4402,Z936,Z936⟩,⟨Z1844,(R Z5225 u100 100),Z1844,Z1844⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z6388 u82 82),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,⟨Z3501,Z7167,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3764,(R (R Z7440 u77 77) u89 89),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1219 32),Z4731,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2110,(R Z5444 u100 100),Z2110,Z2110⟩,⟨Z2991,(R Z6786 u77 77),Z2991,Z2991⟩⟩,⟨⟨Z386,Z4014,(R Z7555 u82 82),Z386⟩,⟨(R u96 Z1451 96),Z4921,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,Z5811,Z2242,Z2242⟩,⟨Z3158,(R Z6936 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u29 Z628 29),Z4227,Z7749,(R u29 Z628 29)⟩,⟨(R u32 Z1639 32),Z5072,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2410 48),(R Z6238 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3339,(R Z7075 u77 77),Z3339,Z3339⟩⟩,⟨⟨Z1010,(R Z4474 u100 100),Z1010,Z1010⟩,⟨Z1950,(R Z5271 u100 100),Z1950,Z1950⟩,⟨Z2780,(R Z6516 u89 89),Z2780,Z2780⟩,⟨Z3536,(R Z7311 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z276,Z3828,(R Z7471 u77 77),Z276⟩,⟨Z1309,(R Z4758 u100 100),Z1309,Z1309⟩,⟨(R Z2160 u10 10),Z5480,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3028,Z6812,Z3028,Z3028⟩⟩,⟨⟨(R u74 Z491 74),Z4074,Z7593,(R u74 Z491 74)⟩,⟨(R u29 Z1485 29),Z4954,(R u29 Z1485 29),(R u29 Z1485 29)⟩,⟨(R u112 Z2287 112),(R Z5970 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3203,(R Z6956 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z737,(R Z4274 u100 100),Z7782,Z737⟩,⟨(R u96 Z1658 96),(R Z5152 u100 100),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2461 48),(R Z6297 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3424,Z7098,Z3424,Z3424⟩⟩,⟨⟨(R u29 (R u21 Z1056 21) 29),(R Z4574 u100 100),(R u29 (R u21 Z1056 21) 29),(R u29 (R u21 Z1056 21) 29)⟩,⟨Z1976,Z5308,Z1976,Z1976⟩,⟨Z2823,Z6597,Z2823,Z2823⟩,⟨Z3618,(R Z7344 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z315,Z3864,(R Z7494 u82 82),Z315⟩,⟨Z1372,Z4780,Z1372,Z1372⟩,⟨Z2203,(R Z5588 u100 100),Z2203,Z2203⟩,⟨Z3075,Z6842,Z3075,Z3075⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4142,(R Z7690 u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z4995,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2344 u77 77),(R Z6041 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3250,(R Z6991 u89 89),Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4342,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1770,Z5185,Z1770,Z1770⟩,⟨(R u112 Z2479 112),(R Z6332 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3456,Z7131,Z3456,Z3456⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4634,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z2016 101),(R Z5378 u100 100),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2869,(R Z6717 u82 82),Z2869,Z2869⟩,⟨Z3660,Z7368,Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3683,Z7393,(R u1 Z14 1)⟩,⟨(R u21 Z1149 21),Z4654,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2021,Z5384,Z2021,Z2021⟩,⟨Z2878,Z6732,Z2878,Z2878⟩⟩,⟨⟨(R Z326 u3 3),Z3875,(R Z7499 u82 82),(R Z326 u3 3)⟩,⟨Z1380,Z4793,Z1380,Z1380⟩,⟨Z2210,Z5619,Z2210,Z2210⟩,⟨Z3082,Z6850,Z3082,Z3082⟩⟩,⟨⟨Z541,Z4162,(R Z7696 u89 89),Z541⟩,⟨Z1572,(R Z5014 u100 100),Z1572,Z1572⟩,⟨(R u48 Z2352 48),(R Z6058 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3258,Z6998,Z3258,Z3258⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4358,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z5202,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R u112 Z2485 112),(R Z6344 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3464,Z7139,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z160,Z3733,(R Z7416 u77 77),Z160⟩,⟨Z1199,Z4702,Z1199,Z1199⟩,⟨(R u112 Z2064 112),Z5423,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,Z6770,Z2962,Z2962⟩⟩,⟨⟨Z354,Z3971,(R Z7532 u82 82),Z354⟩,⟨(R u32 Z1424 32),(R Z4864 u100 100),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2231,(R Z5757 u100 100),Z2231,Z2231⟩,⟨(R u29 Z3115 29),Z6896,(R u29 Z3115 29),(R u29 Z3115 29)⟩⟩,⟨⟨(R Z591 u10 10),Z4199,(R Z7728 u89 89),(R Z591 u10 10)⟩,⟨(R u96 Z1608 96),Z5060,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),Z6130,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3321,Z7055,Z3321,Z3321⟩⟩,⟨⟨Z967,Z4422,Z967,Z967⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5233,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2748,Z6429,Z2748,Z2748⟩,⟨Z3509,(R (R Z7296 u77 77) u89 89),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3773,(R Z7446 u77 77),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u96 Z1236 96),Z4737,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2134 u97 97),(R Z5464 u100 100),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z2998 u114 114),(R Z6796 u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z398,Z4031,(R Z7578 u89 89),Z398⟩,⟨Z1463,Z4931,Z1463,Z1463⟩,⟨(R u48 Z2253 48),Z5847,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3181,(R Z6942 u77 77),Z3181,Z3181⟩⟩,⟨⟨Z671,Z4238,Z7761,Z671⟩,⟨(R u96 Z1645 96),Z5083,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),Z6258,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3382,(R Z7082 u82 82),Z3382,Z3382⟩⟩,⟨⟨Z1025,Z4494,Z1025,Z1025⟩,⟨(R u101 Z1956 101),Z5286,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨(R Z2786 u114 114),(R Z6528 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3560,(R Z7318 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z289,Z3847,(R Z7480 u77 77),Z289⟩,⟨(R Z1330 u10 10),Z4767,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2168,Z5494,Z2168,Z2168⟩,⟨Z3037,Z6817,Z3037,Z3037⟩⟩,⟨⟨(R u74 Z504 74),Z4098,Z7614,(R u74 Z504 74)⟩,⟨(R u32 (R u29 Z1521 29) 32),(R Z4969 u100 100),(R u32 (R u29 Z1521 29) 32),(R u32 (R u29 Z1521 29) 32)⟩,⟨(R Z2316 u37 37),Z5990,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3208,Z6965,Z3208,Z3208⟩⟩,⟨⟨Z748,Z4294,Z7819,Z748⟩,⟨Z1723,Z5163,Z1723,Z1723⟩,⟨(R u48 Z2467 48),(R Z6310 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3432,(R Z7118 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u21 Z1100 21),Z4594,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1999 u37 37),Z5331,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R (R Z2839 u115 115) u117 117),Z6665,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3641,(R Z7350 u89 89),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3699,(R (R Z7401 u77 77) u82 82),(R u65 Z31 65)⟩,⟨(R u21 Z1163 21),Z4670,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2030,Z5395,Z2030,Z2030⟩,⟨Z2890,(R Z6737 u89 89),Z2890,Z2890⟩⟩,⟨⟨Z334,Z3879,(R (R Z7515 u82 82) u89 89),Z334⟩,⟨Z1406,(R Z4803 u100 100),Z1406,Z1406⟩,⟨Z2215,Z5642,Z2215,Z2215⟩,⟨Z3092,Z6869,Z3092,Z3092⟩⟩,⟨⟨Z550,Z4171,(R Z7701 u89 89),Z550⟩,⟨(R u32 (R u29 Z1576 29) 32),(R Z5019 u100 100),(R u32 (R u29 Z1576 29) 32),(R u32 (R u29 Z1576 29) 32)⟩,⟨(R u48 Z2362 48),Z6084,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7004,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z895,Z4370,Z895,Z895⟩,⟨Z1822,(R Z5212 u100 100),Z1822,Z1822⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R Z6357 u82 82) u89 89),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,⟨Z3489,Z7156,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3756,(R Z7421 u77 77),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1206 32),Z4711,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2076 112),Z5435,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2973,Z6777,Z2973,Z2973⟩⟩,⟨⟨Z377,Z3982,(R Z7537 u82 82),Z377⟩,⟨(R u32 Z1431 32),Z4906,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2235,(R Z5768 u100 100),Z2235,Z2235⟩,⟨Z3137,(R Z6917 u77 77),Z3137,Z3137⟩⟩,⟨⟨Z600,Z4207,Z7735,Z600⟩,⟨(R u32 Z1631 32),Z5065,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2403 48),Z6145,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3325,Z7064,Z3325,Z3325⟩⟩,⟨⟨Z989,Z4442,Z989,Z989⟩,⟨Z1924,(R Z5248 u100 100),Z1924,Z1924⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6497 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3515,(R Z7302 u77 77),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z261,Z3818,(R Z7452 u77 77),Z261⟩,⟨(R u96 Z1244 96),Z4745,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2139,(R Z5469 u100 100),Z2139,Z2139⟩,⟨Z3009,(R Z6802 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z405,Z4046,(R Z7583 u89 89),Z405⟩,⟨(R u29 Z1476 29),Z4935,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u48 Z2260 48),Z5879,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3190,(R Z6946 u82 82),Z3190,Z3190⟩⟩,⟨⟨Z695,Z4247,Z7765,Z695⟩,⟨(R u96 Z1650 96),Z5100,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),Z6278,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3390,(R Z7088 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R Z1037 u82 82),Z4507,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1960 101),Z5290,(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨Z2797,Z6542,Z2797,Z2797⟩,⟨Z3572,Z7323,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3855,(R Z7485 u77 77),(R Z296 u66 66)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4771,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u74 Z2177 74),Z5503,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3047 u115 115),(R Z6833 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4118,Z7619,(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1531 32),Z4977,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u101 Z2326 101),Z6006,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3228,(R Z6983 u89 89),Z3228,Z3228⟩⟩,⟨⟨(R Z771 u77 77),Z4310,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1736 u50 50),Z5174,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2472 112),(R Z6316 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3437,(R Z7123 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R u21 Z1105 21),Z4610,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2006 101),Z5351,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2853,Z6684,Z2853,Z2853⟩,⟨Z3647,Z7355,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3706,(R (R Z7406 u77 77) u82 82),(R u1 Z39 1)⟩,⟨Z1184,Z4678,Z1184,Z1184⟩,⟨(R u48 Z2039 48),Z5402,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2924 113),Z6743,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z341,Z3883,(R (R Z7519 u82 82) u89 89),Z341⟩,⟨(R Z1410 u89 89),Z4810,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2223,(R Z5666 u100 100),Z2223,Z2223⟩,⟨Z3099,Z6878,Z3099,Z3099⟩⟩,⟨⟨(R Z562 u67 67),Z4182,(R Z7713 u89 89),(R Z562 u67 67)⟩,⟨(R u32 Z1580 32),Z5038,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R Z6109 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7025,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4390,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1834,Z5216,Z1834,Z1834⟩,⟨Z2647,(R Z6361 u82 82),Z2647,Z2647⟩,⟨Z3496,Z7160,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z194,Z3761,(R (R Z7437 u77 77) u89 89),Z194⟩,⟨(R u32 Z1215 32),Z4723,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5439,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2984,(R (R Z6782 u77 77) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z382,Z3998,(R Z7551 u82 82),Z382⟩,⟨(R u96 Z1445 96),Z4916,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2239,(R Z5784 u100 100),Z2239,Z2239⟩,⟨(R (R Z3155 u93 93) u117 117),(R (R Z6932 u77 77) u82 82),(R (R Z3155 u93 93) u117 117),(R (R Z3155 u93 93) u117 117)⟩⟩,⟨⟨Z616,Z4219,Z7739,Z616⟩,⟨(R u32 Z1636 32),Z5069,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),Z6162,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3333,(R (R Z7071 u77 77) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z996,Z4462,Z996,Z996⟩,⟨(R Z1945 u37 37),Z5256,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2774,(R Z6506 u89 89),Z2774,Z2774⟩,⟨Z3524,(R Z7306 u77 77),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z270,Z3825,(R Z7459 u77 77),Z270⟩,⟨(R u29 Z1255 29),Z4752,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,Z5475,Z2157,Z2157⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6807 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z486 74),Z4062,(R Z7587 u89 89),(R u74 Z486 74)⟩,⟨(R u29 Z1482 29),Z4946,(R u29 Z1482 29),(R u29 Z1482 29)⟩,⟨(R u112 Z2275 112),Z5955,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3194,(R Z6953 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R Z721 u77 77),Z4258,Z7779,(R Z721 u77 77)⟩,⟨(R u96 Z1654 96),(R Z5149 u100 100),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),(R (R Z6293 u77 77) u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3395,(R Z7093 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u29 (R u21 Z1044 21) 29),(R Z4562 u100 100),(R u29 (R u21 Z1044 21) 29),(R u29 (R u21 Z1044 21) 29)⟩,⟨Z1968,Z5305,Z1968,Z1968⟩,⟨(R (R Z2813 u51 51) u53 53),Z6574,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3615,Z7329,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z308,Z3861,(R (R Z7490 u82 82) u89 89),Z308⟩,⟨Z1369,Z4777,Z1369,Z1369⟩,⟨Z2183,(R Z5547 u100 100),Z2183,Z2183⟩,⟨Z3052,(R Z6837 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z519,Z4126,Z7629,Z519⟩,⟨(R u32 Z1535 32),Z4984,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,Z6029,Z2333,Z2333⟩,⟨Z3236,(R Z6988 u89 89),Z3236,Z3236⟩⟩,⟨⟨Z775,(R Z4330 u100 100),Z775,Z775⟩,⟨(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),Z5181,(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114)⟩,⟨(R u112 Z2476 112),(R Z6326 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3452,(R Z7127 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z1141,Z4622,Z1141,Z1141⟩,⟨Z2013,(R Z5375 u100 100),Z2013,Z2013⟩,⟨Z2865,Z6701,Z2865,Z2865⟩,⟨Z3654,Z7363,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3715,(R (R Z7410 u77 77) u82 82),Z141⟩,⟨(R Z1195 u85 85),Z4690,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2047 48),Z5407,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2936 113),(R Z6765 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3915,(R Z7525 u82 82),(R Z349 u67 67)⟩,⟨(R u32 Z1414 32),(R Z4860 u100 100),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2227,Z5692,Z2227,Z2227⟩,⟨Z3104,(R Z6890 u89 89),Z3104,Z3104⟩⟩,⟨⟨(R Z586 u10 10),Z4191,(R Z7721 u89 89),(R Z586 u10 10)⟩,⟨(R u96 Z1604 96),Z5055,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),(R Z6115 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3317,Z7032,Z3317,Z3317⟩⟩,⟨⟨Z941,Z4406,Z941,Z941⟩,⟨(R u101 Z1899 101),Z5227,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6393 u82 82),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3503,Z7168,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3765,(R (R Z7441 u77 77) u89 89),(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z4733,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2112,Z5445,Z2112,Z2112⟩,⟨(R Z2993 u114 114),(R Z6787 u77 77),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z389,Z4018,(R Z7560 u82 82),Z389⟩,⟨(R u96 Z1452 96),Z4922,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),Z5814,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3163,(R Z6937 u77 77),Z3163,Z3163⟩⟩,⟨⟨(R u29 Z632 29),Z4230,Z7750,(R u29 Z632 29)⟩,⟨(R u32 Z1640 32),(R Z5078 u100 100),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2411 48),Z6242,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3341,(R Z7078 u77 77),Z3341,Z3341⟩⟩,⟨⟨Z1011,Z4478,Z1011,Z1011⟩,⟨(R u101 Z1951 101),(R Z5272 u100 100),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6518 u89 89),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3543,(R Z7313 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z277,Z3829,(R Z7472 u77 77),Z277⟩,⟨Z1312,Z4760,Z1312,Z1312⟩,⟨(R Z2162 u10 10),Z5483,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3029,Z6813,Z3029,Z3029⟩⟩,⟨⟨(R u74 Z492 74),(R Z4082 u100 100),Z7595,(R u74 Z492 74)⟩,⟨(R u29 (R u21 Z1486 21) 29),Z4959,(R u29 (R u21 Z1486 21) 29),(R u29 (R u21 Z1486 21) 29)⟩,⟨(R Z2292 u100 100),(R Z5973 u82 82),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3204,(R Z6957 u82 82),Z3204,Z3204⟩⟩,⟨⟨Z738,Z4278,Z7783,Z738⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5153 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2462 48),(R Z6298 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3425,Z7100,Z3425,Z3425⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z4578 u100 100),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1977,Z5310,Z1977,Z1977⟩,⟨Z2833,Z6630,Z2833,Z2833⟩,⟨Z3619,(R Z7346 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z320,Z3866,(R Z7495 u82 82),Z320⟩,⟨Z1373,Z4781,Z1373,Z1373⟩,⟨Z2204,Z5592,Z2204,Z2204⟩,⟨Z3077,Z6844,Z3077,Z3077⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4143,(R Z7691 u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z4996,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2348,(R Z6042 u77 77),Z2348,Z2348⟩,⟨Z3251,Z6994,Z3251,Z3251⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4346,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5186,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2480 112),(R Z6334 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3458,Z7133,Z3458,Z3458⟩⟩,⟨⟨(R Z1145 u85 85),Z4638,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z2017 101),(R Z5380 u100 100),(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z2870,Z6718,Z2870,Z2870⟩,⟨Z3672,Z7381,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3684,Z7395,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1151 21),Z4658,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2022,Z5385,Z2022,Z2022⟩,⟨Z2882,(R Z6733 u77 77),Z2882,Z2882⟩⟩,⟨⟨Z328,Z3876,(R Z7500 u82 82),Z328⟩,⟨Z1383,Z4797,Z1383,Z1383⟩,⟨Z2211,Z5624,Z2211,Z2211⟩,⟨Z3086,Z6852,Z3086,Z3086⟩⟩,⟨⟨Z544,Z4166,(R Z7698 u89 89),Z544⟩,⟨(R u32 (R u29 Z1573 29) 32),(R Z5015 u100 100),(R u32 (R u29 Z1573 29) 32),(R u32 (R u29 Z1573 29) 32)⟩,⟨(R u48 Z2359 48),Z6061,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3260,Z6999,Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4362,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z5203,(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R u112 Z2487 112),(R Z6346 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3465,Z7141,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,Z3735,(R Z7418 u77 77),Z161⟩,⟨(R Z1200 u85 85),Z4706,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2065 112),Z5431,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,Z6772,Z2965,Z2965⟩⟩,⟨⟨Z357,Z3974,(R Z7533 u82 82),Z357⟩,⟨(R u32 Z1425 32),Z4885,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2232,(R Z5759 u100 100),Z2232,Z2232⟩,⟨(R u29 Z3121 29),Z6897,(R u29 Z3121 29),(R u29 Z3121 29)⟩⟩,⟨⟨(R u74 Z593 74),Z4202,(R Z7729 u89 89),(R u74 Z593 74)⟩,⟨(R Z1624 u93 93),Z5061,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨Z2399,Z6133,Z2399,Z2399⟩,⟨Z3322,(R Z7057 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z4430 u100 100),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),Z5235,(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,⟨Z2749,Z6433,Z2749,Z2749⟩,⟨Z3510,(R Z7297 u77 77),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3774,(R Z7448 u77 77),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u96 Z1238 96),Z4738,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2135 u97 97),(R Z5466 u100 100),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2999,(R Z6797 u82 82),Z2999,Z2999⟩⟩,⟨⟨Z401,Z4034,(R Z7579 u89 89),Z401⟩,⟨(R u29 (R u21 Z1471 21) 29),Z4932,(R u29 (R u21 Z1471 21) 29),(R u29 (R u21 Z1471 21) 29)⟩,⟨(R u48 Z2254 48),Z5848,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,(R Z6943 u77 77),Z3182,Z3182⟩⟩,⟨⟨Z680,Z4242,Z7762,Z680⟩,⟨(R u96 Z1646 96),Z5086,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),Z6265,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3385,(R (R Z7084 u82 82) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z1034,Z4498,Z1034,Z1034⟩,⟨(R u101 Z1957 101),Z5287,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2787,(R Z6530 u89 89),Z2787,Z2787⟩,⟨Z3561,(R Z7319 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z293,Z3848,(R Z7482 u77 77),Z293⟩,⟨(R Z1333 u10 10),Z4768,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2170,Z5498,Z2170,Z2170⟩,⟨Z3038,(R Z6829 u89 89),Z3038,Z3038⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4106,Z7616,(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 (R u29 Z1522 29) 32),Z4971,(R u32 (R u29 Z1522 29) 32),(R u32 (R u29 Z1522 29) 32)⟩,⟨(R Z2317 u37 37),Z5994,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3210,Z6966,Z3210,Z3210⟩⟩,⟨⟨Z749,Z4298,Z7838,Z749⟩,⟨Z1725,Z5167,Z1725,Z1725⟩,⟨(R u48 Z2468 48),(R Z6313 u77 77),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3433,(R Z7119 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u21 Z1101 21),Z4598,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2001 u37 37),(R Z5342 u100 100),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2840,Z6668,Z2840,Z2840⟩,⟨Z3642,(R Z7351 u89 89),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3701,(R (R Z7402 u77 77) u82 82),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R u21 Z1164 21),Z4671,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2032 48),Z5397,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2891,Z6738,Z2891,Z2891⟩⟩,⟨⟨Z335,Z3880,(R (R Z7516 u82 82) u89 89),Z335⟩,⟨(R Z1407 u89 89),Z4807,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2217,Z5646,Z2217,Z2217⟩,⟨Z3093,Z6870,Z3093,Z3093⟩⟩,⟨⟨Z557,Z4174,(R Z7702 u89 89),Z557⟩,⟨(R u32 Z1577 32),Z5029,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z6094,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7005,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z897,Z4374,Z897,Z897⟩,⟨Z1824,Z5213,Z1824,Z1824⟩,⟨Z2628,(R (R Z6358 u82 82) u89 89),Z2628,Z2628⟩,⟨Z3491,Z7157,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3758,(R Z7422 u77 77),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1209 32),Z4714,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2079 u100 100),Z5436,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2978,Z6778,Z2978,Z2978⟩⟩,⟨⟨Z378,Z3986,(R Z7538 u82 82),Z378⟩,⟨(R u32 Z1432 32),Z4907,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,(R Z5770 u100 100),Z2236,Z2236⟩,⟨Z3143,(R Z6918 u82 82),Z3143,Z3143⟩⟩,⟨⟨Z601,(R Z4214 u100 100),Z7736,Z601⟩,⟨(R u32 Z1632 32),Z5066,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2404 48),Z6149,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3326,Z7066,Z3326,Z3326⟩⟩,⟨⟨Z990,Z4446,Z990,Z990⟩,⟨Z1937,Z5250,Z1937,Z1937⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6498 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3517,(R Z7303 u77 77),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z262,Z3820,(R Z7454 u77 77),Z262⟩,⟨(R u96 Z1245 96),Z4746,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2141,(R Z5470 u100 100),Z2141,Z2141⟩,⟨Z3018,(R Z6803 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4050,(R Z7584 u89 89),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u29 (R u21 Z1477 21) 29),Z4936,(R u29 (R u21 Z1477 21) 29),(R u29 (R u21 Z1477 21) 29)⟩,⟨(R u48 Z2261 48),Z5883,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3191,(R (R Z6948 u82 82) u89 89),Z3191,Z3191⟩⟩,⟨⟨(R Z697 u10 10),Z4250,Z7768,(R Z697 u10 10)⟩,⟨(R u96 Z1651 96),Z5110,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),Z6282,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3392,(R Z7089 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R Z1038 u82 82),Z4510,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1962,Z5298,Z1962,Z1962⟩,⟨Z2807,Z6543,Z2807,Z2807⟩,⟨Z3591,Z7325,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3858,(R Z7486 u77 77),(R Z298 u66 66)⟩,⟨Z1360,(R Z4774 u100 100),Z1360,Z1360⟩,⟨(R u74 Z2178 74),Z5524,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3049 u115 115),(R Z6834 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4119,Z7621,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1532 32),Z4979,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2327,Z6014,Z2327,Z2327⟩,⟨Z3233,(R Z6985 u89 89),Z3233,Z3233⟩⟩,⟨⟨(R Z772 u77 77),Z4314,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1737 u50 50),Z5176,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2473 112),(R Z6321 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3439,(R Z7124 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z1114,Z4614,Z1114,Z1114⟩,⟨(R u101 Z2007 101),(R Z5353 u100 100),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2861,Z6686,Z2861,Z2861⟩,⟨Z3649,Z7358,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3708,(R (R Z7407 u77 77) u82 82),(R u1 Z41 1)⟩,⟨Z1192,Z4682,Z1192,Z1192⟩,⟨(R u48 Z2041 48),Z5403,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2927 113),Z6744,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z346,Z3884,(R (R Z7520 u82 82) u89 89),Z346⟩,⟨Z1411,Z4811,Z1411,Z1411⟩,⟨Z2224,(R Z5667 u100 100),Z2224,Z2224⟩,⟨Z3100,(R Z6886 u77 77),Z3100,Z3100⟩⟩,⟨⟨(R Z563 u67 67),Z4186,(R Z7714 u89 89),(R Z563 u67 67)⟩,⟨(R u32 Z1581 32),Z5040,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R Z6110 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7027,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4394,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1840,Z5217,Z1840,Z1840⟩,⟨Z2648,(R Z6373 u82 82),Z2648,Z2648⟩,⟨Z3498,Z7161,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3762,(R (R Z7438 u77 77) u89 89),(R u1 Z195 1)⟩,⟨(R u32 Z1216 32),Z4726,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5440,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2985,(R Z6783 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z383,Z4002,(R Z7552 u82 82),Z383⟩,⟨(R u96 Z1446 96),Z4919,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2240,Z5797,Z2240,Z2240⟩,⟨(R (R Z3156 u93 93) u117 117),(R Z6933 u77 77),(R (R Z3156 u93 93) u117 117),(R (R Z3156 u93 93) u117 117)⟩⟩,⟨⟨(R u29 Z621 29),Z4222,Z7740,(R u29 Z621 29)⟩,⟨(R u32 Z1637 32),Z5070,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2408 48),(R Z6234 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3335,(R Z7072 u77 77),Z3335,Z3335⟩⟩,⟨⟨Z999,Z4466,Z999,Z999⟩,⟨(R Z1946 u37 37),(R Z5269 u100 100),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2775,(R Z6508 u89 89),Z2775,Z2775⟩,⟨Z3525,(R Z7307 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z272,Z3826,(R Z7460 u77 77),Z272⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4753,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2158 u10 10),Z5476,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6808,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4066,Z7590,(R u74 Z488 74)⟩,⟨(R u29 (R u21 Z1483 21) 29),Z4951,(R u29 (R u21 Z1483 21) 29),(R u29 (R u21 Z1483 21) 29)⟩,⟨(R u112 Z2280 112),Z5958,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3201,(R Z6954 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z724,Z4262,Z7780,Z724⟩,⟨(R u96 Z1655 96),(R Z5150 u100 100),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R (R Z6294 u77 77) u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3397,(R Z7096 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1045 21),(R Z4566 u100 100),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1969,Z5306,Z1969,Z1969⟩,⟨Z2821,Z6578,Z2821,Z2821⟩,⟨Z3616,Z7330,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z309,Z3862,(R Z7491 u82 82),Z309⟩,⟨Z1370,Z4778,Z1370,Z1370⟩,⟨Z2189,Z5582,Z2189,Z2189⟩,⟨Z3054,(R Z6838 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z522,Z4130,Z7630,Z522⟩,⟨(R u96 Z1556 96),Z4985,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u101 Z2335 101),Z6037,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3248,(R Z6989 u89 89),Z3248,Z3248⟩⟩,⟨⟨Z777,Z4334,Z777,Z777⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5183,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2477 112),(R Z6328 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3454,Z7128,Z3454,Z3454⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4626,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z2014 101),(R Z5376 u100 100),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2866,Z6710,Z2866,Z2866⟩,⟨Z3656,Z7364,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3716,(R (R Z7412 u77 77) u89 89),Z152⟩,⟨(R Z1196 u85 85),Z4691,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2048 48),Z5411,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z6766,Z2946,Z2946⟩⟩,⟨⟨(R Z351 u67 67),Z3919,(R Z7527 u82 82),(R Z351 u67 67)⟩,⟨(R u32 Z1418 32),(R Z4861 u100 100),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2228,Z5693,Z2228,Z2228⟩,⟨Z3105,Z6891,Z3105,Z3105⟩⟩,⟨⟨(R Z587 u10 10),Z4194,(R Z7722 u89 89),(R Z587 u10 10)⟩,⟨(R u96 Z1605 96),Z5057,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),Z6119,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3318,Z7035,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4410,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1901 101),Z5230,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R Z6396 u82 82),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,⟨Z3505,Z7169,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3767,(R (R Z7442 u77 77) u89 89),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1229 96),Z4734,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2130 u97 97),Z5447,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2994 u114 114),(R Z6792 u77 77),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z391,Z4022,(R Z7562 u82 82),Z391⟩,⟨(R u96 Z1456 96),Z4923,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),Z5819,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3175,(R Z6939 u77 77),Z3175,Z3175⟩⟩,⟨⟨(R u29 Z634 29),Z4231,Z7751,(R u29 Z634 29)⟩,⟨(R u32 Z1642 32),Z5080,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R Z6250 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3372,(R Z7079 u77 77),Z3372,Z3372⟩⟩,⟨⟨Z1014,Z4482,Z1014,Z1014⟩,⟨(R u101 Z1953 101),(R Z5273 u100 100),(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6520 u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3553,(R Z7314 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z281,Z3830,(R Z7473 u77 77),Z281⟩,⟨Z1314,Z4761,Z1314,Z1314⟩,⟨Z2164,Z5488,Z2164,Z2164⟩,⟨Z3031,Z6814,Z3031,Z3031⟩⟩,⟨⟨(R u74 Z497 74),Z4086,Z7596,(R u74 Z497 74)⟩,⟨(R u29 Z1489 29),Z4960,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨Z2295,Z5977,Z2295,Z2295⟩,⟨Z3205,(R Z6958 u82 82),Z3205,Z3205⟩⟩,⟨⟨Z739,Z4282,Z7784,Z739⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5155 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2463 48),(R Z6299 u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3427,Z7101,Z3427,Z3427⟩⟩,⟨⟨Z1095,(R Z4582 u100 100),Z1095,Z1095⟩,⟨Z1995,Z5312,Z1995,Z1995⟩,⟨(R (R Z2834 u115 115) u117 117),Z6638,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3620,(R Z7347 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3868,(R Z7496 u82 82),(R Z321 u3 3)⟩,⟨Z1374,Z4782,Z1374,Z1374⟩,⟨Z2205,Z5597,Z2205,Z2205⟩,⟨Z3078,Z6845,Z3078,Z3078⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4150 u100 100),(R Z7692 u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),Z4997,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),(R Z6045 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3252,Z6995,Z3252,Z3252⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4350,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5188,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6338 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3460,Z7134,Z3460,Z3460⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4642,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z2018 101),(R Z5381 u100 100),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2872,(R Z6720 u89 89),Z2872,Z2872⟩,⟨Z3674,Z7384,Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39605 ok39605)
