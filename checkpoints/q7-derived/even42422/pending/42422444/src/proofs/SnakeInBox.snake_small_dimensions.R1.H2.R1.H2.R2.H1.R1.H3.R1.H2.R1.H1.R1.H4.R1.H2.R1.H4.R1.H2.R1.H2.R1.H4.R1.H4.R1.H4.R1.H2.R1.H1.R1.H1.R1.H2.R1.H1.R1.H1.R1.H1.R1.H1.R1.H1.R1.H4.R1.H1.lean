import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s36600 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878287699444989976) (lf 90117) (lf 90117)) (node (lf 3288703017) (lf 6420151563962208682000) (lf 3288703017) (lf 3288703017)) (node (lf 1089990970954113218) (lf 90169080578056) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1139548161054703804) (lf 9224254827052323602458) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 112711552966797) (lf 927848736225869854) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655849) (lf 9150368770466037219352) (lf 3825655849) (lf 3825655849)) (node (lf 6241820701) (lf 891789696731234316) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 15972810790) (lf 3375385) (lf 3375385))) (node (node (lf 101165338640520) (lf 918841538044854318) (lf 101165338640520) (lf 101165338640520)) (node (lf 8523341871) (lf 9150422816960100646942) (lf 8523341871) (lf 8523341871)) (node (lf 1135039063399415980) (lf 16509747214) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3227973) (lf 129757942218856) (lf 3227973) (lf 3227973))) (node (node (lf 94569275629730) (lf 963880282359513160) (lf 94569275629730) (lf 94569275629730)) (node (lf 110514274869385) (lf 127550328455201) (lf 110514274869385) (lf 110514274869385)) (node (lf 69827109511223) (lf 1107967979624480790) (lf 69827109511223) (lf 69827109511223)) (lf 3441009))) (node (node (node (lf 22541666230281) (lf 963859940656201752) (lf 22541666230281) (lf 22541666230281)) (node (lf 8855234388183685070992) (lf 6862891440528599253016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106587207) (lf 107761266884616) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114816703) (lf 945846087204519972) (lf 17114816703) (lf 17114816703))) (node (node (lf 9346855575561) (lf 878300894658461736) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622825) (lf 7379535382582227583000) (lf 16711622825) (lf 16711622825)) (node (lf 1056861) (lf 1107962482066341900) (lf 1056861) (lf 1056861)) (node (lf 3359007) (lf 1071964470836232230) (lf 3359007) (lf 3359007))) (node (node (lf 120409073885339) (lf 918833290969448500) (lf 120409073885339) (lf 120409073885339)) (node (lf 401441) (lf 7822257249148155150376) (lf 401441) (lf 401441)) (node (lf 1144046262788374702) (lf 1126015363751493646) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3293515) (lf 945863679390810162) (lf 3293515) (lf 3293515))) (node (node (lf 57727112241161) (lf 1080976071694614604) (lf 57727112241161) (lf 57727112241161)) (node (lf 181425459019786) (lf 891820487016497220) (lf 181425459019786) (lf 181425459019786)) (node (lf 2039929) (lf 8781713111068560949270) (lf 2039929) (lf 2039929)) (lf 3506553))) (node (node (node (lf 109962438312073) (lf 878301993364799516) (lf 109962438312073) (lf 109962438312073)) (node (lf 11363716799950966136868) (lf 8043492068447412797464) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14430036119) (lf 9076680864566774104072) (lf 14430036119) (lf 14430036119)) (node (lf 3285391) (lf 1044925280483164196) (lf 3285391) (lf 3285391))) (node (node (lf 14295670941) (lf 1116985077504344104) (lf 14295670941) (lf 14295670941)) (node (lf 137451705688218) (lf 8043744270026546003992) (lf 137451705688218) (lf 137451705688218)) (node (lf 66527500509225) (lf 10334978062) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 1108019656671526950) (lf 3309863) (lf 3309863))) (node (node (lf 12684861595) (lf 900827140072210486) (lf 12684861595) (lf 12684861595)) (node (lf 46734412128261) (lf 8043708256622689763380) (lf 46734412128261) (lf 46734412128261)) (node (lf 132507124957360) (lf 9076491721079005593622) (lf 132507124957360) (lf 132507124957360)) (node (lf 3490135) (lf 1108019656671526962) (lf 3490135) (lf 3490135))) (node (node (lf 8560118009301034107016) (lf 981901277938794580) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 129756131000460) (lf 74770146246664) (lf 129756131000460) (lf 129756131000460)) (node (lf 69827377979451) (lf 882790193923670042) (lf 69827377979451) (lf 69827377979451)) (lf 3408255))) (node (node (node (lf 42334217707533) (lf 1135014318951071772) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258007) (lf 8855193843688383250456) (lf 65424633258007) (lf 65424633258007)) (node (lf 8255135827) (lf 9076473701182937939980) (lf 8255135827) (lf 8255135827)) (node (lf 3178765) (lf 9224317882944665042980) (lf 3178765) (lf 3178765))) (node (node (lf 118208171548823) (lf 963864889196724268) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058221) (lf 6420223629252828135454) (lf 12685058221) (lf 12685058221)) (node (lf 1941613) (lf 107756703236110) (lf 1941613) (lf 1941613)) (node (lf 3326259) (lf 134153572876356) (lf 3326259) (lf 3326259))) (node (node (lf 270353) (lf 918836589504331834) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 8657453070) (lf 118211393167559) (lf 118211393167559)) (node (lf 1675405039931916340) (lf 10066739222) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3228003) (lf 8781695123058330501190) (lf 3228003) (lf 3228003))) (node (node (lf 1062952877965025420) (lf 1117012565295038554) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965261) (lf 8781325793804024987656) (lf 7583965261) (lf 7583965261)) (node (lf 9372081034555501134010) (lf 135250265948186) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 900809545336029200)))) (node (node (node (node (lf 1597579) (lf 878294296514854936) (lf 1597579) (lf 1597579)) (node (lf 7583703081) (lf 7895891089861657165840) (lf 7583703081) (lf 7583703081)) (node (lf 51132995625029) (lf 8560027915313891016712) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089087) (lf 9224263834251578359834) (lf 2089087) (lf 2089087))) (node (node (lf 918828892453707914) (lf 963877533244899358) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825639449) (lf 7379508360984463310872) (lf 3825639449) (lf 3825639449)) (node (lf 1794263) (lf 9395650572) (lf 1794263) (lf 1794263)) (node (lf 3490073) (lf 107756703334438) (lf 3490073) (lf 3490073))) (node (node (lf 50031738724379) (lf 963865988708352046) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 6715398561528040243240) (lf 12819325087) (lf 12819325087)) (node (lf 1957999) (lf 115454224252942) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 137454523727976) (lf 3162439) (lf 3162439))) (node (node (lf 10846928735012546469922) (lf 1117002669690388552) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 110514207752328) (lf 13288128545) (lf 110514207752328) (lf 110514207752328)) (node (lf 1684415537923153974) (lf 8707745990788493377558) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3539313))) (node (node (node (lf 9740061028098951421956) (lf 1080953530968047640) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1378133375302656034) (lf 9297861658262689251352) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 65426781003799) (lf 129751499767816) (lf 65426781003799) (lf 65426781003799)) (node (lf 1148555360443678910) (lf 107763145932836) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 82209907429036952849072140) (lf 878304193193394216) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67624059232307) (lf 7896107267041817853976) (lf 67624059232307) (lf 67624059232307)) (node (lf 2900002) (lf 8707908114877520871436) (lf 2900002) (lf 2900002)) (node (lf 3490079) (lf 1044943972181000230) (lf 3490079) (lf 3490079))) (node (node (lf 837756402579759242) (lf 954862087988478004) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564849) (lf 8043699242826365239336) (lf 1564849) (lf 1564849)) (node (lf 62129856946281) (lf 1108016358136594446) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490125) (lf 945864778902454322) (lf 3490125) (lf 3490125))) (node (node (lf 97318121808009) (lf 954876383787122766) (lf 97318121808009) (lf 97318121808009)) (node (lf 7315497029) (lf 630578715562180616) (lf 7315497029) (lf 7315497029)) (node (lf 113643749955257345633878072) (lf 9224480004834669281302) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 3277179))) (node (node (node (lf 1006739467) (lf 918841536836894748) (lf 1006739467) (lf 1006739467)) (node (lf 16443220149) (lf 9371657641756916432920) (lf 16443220149) (lf 16443220149)) (node (lf 5973401685) (lf 9076842994153359736840) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 1125990074983792676) (lf 3350935) (lf 3350935))) (node (node (lf 14228553884) (lf 783720904101576748) (lf 14228553884) (lf 14228553884)) (node (lf 4094124061) (lf 9372062965723380514840) (lf 4094124061) (lf 4094124061)) (node (lf 1621361843598065704) (lf 1062934181702746126) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522857) (lf 14093533234) (lf 3522857) (lf 3522857))) (node (node (lf 1302559) (lf 927848737836482614) (lf 1302559) (lf 1302559)) (node (lf 1459212463857246212) (lf 8855401037858544992332) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16443662547) (lf 738672805616582678) (lf 16443662547) (lf 16443662547)) (node (lf 3440987) (lf 8781541999571487998020) (lf 3440987) (lf 3440987))) (node (node (lf 11068532865974057410572) (lf 1135023665269669972) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7449731143) (lf 1071931485486956552) (lf 7449731143) (lf 7449731143)) (node (lf 1702429936701104186) (lf 1062934181702844442) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 3539327))) (node (node (node (lf 81000834017446539126980612) (lf 878296495940796446) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633159703) (lf 6420241640352802766872) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696388745191374874) (lf 693631311784656908) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3211535) (lf 9076861023945032040484) (lf 3211535) (lf 3211535))) (node (node (lf 117658348617879) (lf 1080958479508570156) (lf 117658348617879) (lf 117658348617879)) (node (lf 16980091053) (lf 7527028273677414498334) (lf 16980091053) (lf 16980091053)) (node (lf 68726792233005) (lf 130849265991694) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359035) (lf 127556637229126) (lf 3359035) (lf 3359035))) (node (node (lf 417827) (lf 981886984287633466) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 84665751052314) (lf 1646665) (lf 1646665)) (node (lf 134706483601589) (lf 127553416003606) (lf 134706483601589) (lf 134706483601589)) (node (lf 3178857) (lf 9076870049835984470086) (lf 3178857) (lf 3178857))) (node (node (lf 61026184060967) (lf 1144034165206794330) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965201) (lf 6051225685288554807304) (lf 7583965201) (lf 7583965201)) (node (lf 9372076526007534436538) (lf 945840589646479386) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 927831143100301328)))) (node (node (node (node (lf 4630585349) (lf 819744752580083736) (lf 4630585349) (lf 4630585349)) (node (lf 11879702673) (lf 7379400270195359711248) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262509879364) (lf 74770146443272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14093889002893577470014) (lf 9003056027753991962650) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 43433863553039) (lf 1116982328389730334) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 7379517368183718068248) (lf 12416639157) (lf 12416639157)) (node (lf 1761487) (lf 127552744914956) (lf 1761487) (lf 1761487)) (node (lf 3277083) (lf 129749620244518) (lf 3277083) (lf 3277083))) (node (node (lf 10404368998033204142090) (lf 1080959579020197934) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 17114325175) (lf 7600869298665473605672) (lf 17114325175) (lf 17114325175)) (node (lf 69826438094895) (lf 135247849472014) (lf 69826438094895) (lf 69826438094895)) (node (lf 3293511) (lf 137454792163436) (lf 3293511) (lf 3293511))) (node (node (lf 1384489) (lf 1144024269602144328) (lf 1384489) (lf 1384489)) (node (lf 6107553869) (lf 15838576673) (lf 6107553869) (lf 6107553869)) (node (lf 140204444672183) (lf 8781541974282720559126) (lf 140204444672183) (lf 140204444672183)) (lf 3342709))) (node (node (node (lf 9740205152083657228297) (lf 1144003925751349272) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 64325255864371) (lf 6641539518842936737816) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104419557713690646) (lf 137448081276936) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1056881) (lf 129753378816036) (lf 1056881) (lf 1056881))) (node (node (lf 96766755176584) (lf 918841537642201128) (lf 96766755176584) (lf 96766755176584)) (node (lf 94905178124558541550665754) (lf 9371846792941266337816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 693636807732150286) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 1071972167417741350) (lf 3227941) (lf 3227941))) (node (node (lf 981886983952621706) (lf 981891933230809140) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 104466222612656) (lf 9372062974519473537064) (lf 104466222612656) (lf 104466222612656)) (node (lf 111225898279995991730552880) (lf 84672461881366) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3227987) (lf 1126008766681628722) (lf 3227987) (lf 3227987))) (node (node (lf 128104447385737) (lf 981897981551394894) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 7305541231908302716936) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905641238713) (lf 7305649328194964455450) (lf 136905641238713) (lf 136905641238713)) (lf 3391869))) (node (node (node (lf 122891) (lf 963859940924637212) (lf 122891) (lf 122891)) (node (lf 31339772796967) (lf 6715371531134182948888) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 76968364195852) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 9002893903664964468772) (lf 3514795) (lf 3514795))) (node (node (lf 47832447000599) (lf 900814494413422636) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107765) (lf 9150296715071022415900) (lf 8389107765) (lf 8389107765)) (node (lf 136904835670185) (lf 882795691481792526) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457325) (lf 16375513138) (lf 3457325) (lf 3457325))) (node (node (lf 10551816850933027127310) (lf 981884785264377910) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 116561655931074) (lf 9127075848) (lf 116561655931074) (lf 116561655931074)) (node (lf 1126035163149394130) (lf 10066640918) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3408225) (lf 8707908145663846449220) (lf 3408225) (lf 3408225))) (node (node (lf 130304007577741) (lf 981902379597906006) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920481182758518798) (lf 5682272789415183171592) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140204713140459) (lf 10335174682) (lf 140204713140459) (lf 140204713140459)) (lf 734173610343907344))) (node (node (node (lf 95117487743115) (lf 819744752982736926) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802505322647) (lf 6715398552731947221016) (lf 135802505322647) (lf 135802505322647)) (node (lf 138003407855771) (lf 7748371178268217606156) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375377) (lf 9224471005331995918372) (lf 3375377) (lf 3375377))) (node (node (lf 10330428900450345598984) (lf 1144021519279570988) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4228341815) (lf 8043537107742221467678) (lf 4228341815) (lf 4228341815)) (node (lf 1639378441399271468) (lf 409614) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3408193) (lf 135253218738246) (lf 3408193) (lf 3408193))) (node (node (lf 24741763391493) (lf 1135009371618508858) (lf 24741763391493) (lf 24741763391493)) (node (lf 40136939708425) (lf 1125984577896005658) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104664330421) (lf 135249997512726) (lf 139104664330421) (lf 139104664330421)) (node (lf 3178861) (lf 9076897093423981297774) (lf 3178861) (lf 3178861))) (node (node (lf 12752126127) (lf 1144046257687216240) (lf 12752126127) (lf 12752126127)) (node (lf 185823237144659) (lf 7305604282303086018568) (lf 185823237144659) (lf 185823237144659)) (node (lf 114852675792889672658288700) (lf 1098962979258777626) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963877532305375248)))) (node (node (node (node (lf 1122313) (lf 918823944382414872) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 9298275985030361579536) (lf 16174686381) (lf 16174686381)) (node (lf 16443416787) (lf 1071931485487153160) (lf 16443416787) (lf 16443416787)) (node (lf 17114816759) (lf 9224470999834437779482) (lf 17114816759) (lf 17114816759))) (node (node (lf 9961593097067841052682) (lf 774711505823563816) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416622761) (lf 8043600154838469885976) (lf 12416622761) (lf 12416622761)) (node (lf 1695903) (lf 135249326424076) (lf 1695903) (lf 1695903)) (node (lf 3391773) (lf 137447141163046) (lf 3391773) (lf 3391773))) (node (node (lf 102815008792731) (lf 819754099167117364) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371806279240076607646) (lf 7822239234749645635624) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140203907735727) (lf 945864778902454286) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162443) (lf 135256305746036) (lf 3162443) (lf 3162443))) (node (node (lf 26940786663433) (lf 963882481382768716) (lf 26940786663433) (lf 26940786663433)) (node (lf 181425459019852) (lf 16509747233) (lf 181425459019852) (lf 181425459019852)) (node (lf 1144050661371822262) (lf 9076743922658138800150) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3342711))) (node (node (node (lf 110512261243017) (lf 783715955829489692) (lf 110512261243017) (lf 110512261243017)) (node (lf 64325524299813) (lf 7526983234382605828120) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116164807) (lf 1071931485487251464) (lf 135804116164807) (lf 135804116164807)) (node (lf 3219847) (lf 137449960325156) (lf 3219847) (lf 3219847))) (node (node (lf 96766755176584) (lf 963862690173468712) (lf 96766755176584) (lf 96766755176584)) (node (lf 104466222637210) (lf 9150512885654113337368) (lf 104466222637210) (lf 104466222637210)) (node (lf 1908841) (lf 891795194289242126) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 1108015258624950310) (lf 3162407) (lf 3162407))) (node (node (lf 10478164998020239958042) (lf 1144013272338382900) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1613893) (lf 7379508373079091216430) (lf 1613893) (lf 1613893)) (node (lf 132507192074417) (lf 8559982887014198624278) (lf 132507192074417) (lf 132507192074417)) (node (lf 3391829) (lf 1108013059601662002) (lf 3391829) (lf 3391829))) (node (node (lf 1044936280432255140) (lf 1135020368882270286) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 130305886822541) (lf 693629111150690312) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905708339384) (lf 9076536759274302636058) (lf 136905708339384) (lf 136905708339384)) (lf 3506557))) (node (node (node (lf 1155085) (lf 1080971123422527516) (lf 1155085) (lf 1155085)) (node (lf 34638307680295) (lf 7600815246673852039192) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 1071933684510212108) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 9076689887159191650340) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044239291973655) (lf 927836092177694764) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12685107381) (lf 7822338307344378200092) (lf 12685107381) (lf 12685107381)) (node (lf 136355079848104) (lf 1098968476816801806) (lf 136355079848104) (lf 136355079848104)) (node (lf 3195187) (lf 115461874925636) (lf 3195187) (lf 3195187))) (node (node (lf 104464276209814) (lf 1135007172595253302) (lf 104464276209814) (lf 104464276209814)) (node (lf 1468220762757857351) (lf 9395511308) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528305913909) (lf 1062931982679588886) (lf 66528305913909) (lf 66528305913909)) (node (lf 3514795) (lf 9076870048736472842308) (lf 3514795) (lf 3514795))) (node (node (lf 130304812884109) (lf 1135024766928781398) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465225) (lf 675614714251886600) (lf 5436465225) (lf 5436465225)) (node (lf 139105067032763) (lf 127553684439066) (lf 139105067032763) (lf 139105067032763)) (lf 783715955024183312))) (node (node (node (lf 112711552835723) (lf 900827138461597726) (lf 112711552835723) (lf 112711552835723)) (node (lf 135252279746710) (lf 7822203197156533583896) (lf 135252279746710) (lf 135252279746710)) (node (lf 8389369947) (lf 9224110704167666089996) (lf 8389369947) (lf 8389369947)) (node (lf 3162391) (lf 13288128550) (lf 3162391) (lf 3162391))) (node (node (lf 10268893321) (lf 837765199141748782) (lf 10268893321) (lf 10268893321)) (node (lf 4228309039) (lf 6863008537417445982238) (lf 4228309039) (lf 4228309039)) (node (lf 139104396091565) (lf 15570108430) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 130855977467986) (lf 3522881) (lf 3522881))) (node (node (lf 10773132750418740527108) (lf 927851485340483656) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259970569) (lf 90163309215777) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135041812513849524) (lf 945838390623223830) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3244399)) (node (node (lf 1450033) (lf 1144052854756982908) (lf 1450033) (lf 1450033)) (node (lf 133605092925651) (lf 8781343808202534502408) (lf 133605092925651) (lf 133605092925651)) (node (lf 139105067245757) (lf 7748515301152875118618) (lf 139105067245757) (lf 139105067245757)) (lf 1134996725959720976))))) (node (node (node (node (node (lf 286725) (lf 734173610880778264) (lf 286725) (lf 286725)) (node (lf 3288702993) (lf 6641512492847125954576) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 738665109035188232) (lf 1744981) (lf 1744981)) (node (lf 139105000128700) (lf 7748524308352129875994) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 774704907479523466) (lf 954852741804097566) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825655833) (lf 9297942723055982067736) (lf 3825655833) (lf 3825655833)) (node (lf 8389369933) (lf 1044912086343532556) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 16375513126) (lf 3408153) (lf 3408153))) (node (node (lf 1269787) (lf 927837191689322542) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 9371783745845017919518) (lf 8523341855) (lf 8523341855)) (node (lf 1080994218401956012) (lf 16778215438) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3260741) (lf 130857453863016) (lf 3260741) (lf 3260741))) (node (node (lf 98967322140834) (lf 963880284506996808) (lf 98967322140834) (lf 98967322140834)) (node (lf 128106595147913) (lf 409633) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528440148023) (lf 1125982378402398230) (lf 66528440148023) (lf 66528440148023)) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 963877532842246168) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284441139) (lf 7379400274593406222360) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587159) (lf 108860778528776) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783983) (lf 1071946878649942052) (lf 17114783983) (lf 17114783983))) (node (node (lf 26939175854089) (lf 819747502097350696) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622809) (lf 7600896311467144855576) (lf 16711622809) (lf 16711622809)) (node (lf 729169) (lf 9076680866765797359628) (lf 729169) (lf 729169)) (node (lf 3408159) (lf 1107993268392067110) (lf 3408159) (lf 3408159))) (node (node (lf 102815008776331) (lf 918841538447507508) (lf 102815008776331) (lf 102815008776331)) (node (lf 96718788214909369626001440) (lf 7896044225443127574568) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1080995317913600174) (lf 1071984262045827086) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3342667) (lf 1044942872669356082) (lf 3342667) (lf 3342667))) (node (node (lf 57727112224777) (lf 1135019267223158860) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1062957271447273505) (lf 1679437) (lf 1679437)) (node (lf 66528440393833) (lf 9224434968838395494422) (lf 66528440393833) (lf 66528440393833)) (lf 3187075))) (node (node (node (lf 900812294652559497) (lf 837759151358033948) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622757) (lf 8855148807692109463576) (lf 12416622757) (lf 12416622757)) (node (lf 16577650839) (lf 9224263824355973709832) (lf 16577650839) (lf 16577650839)) (node (lf 3293443) (lf 1062939679261081636) (lf 3293443) (lf 3293443))) (node (node (lf 12080873624) (lf 1134999476013858856) (lf 12080873624) (lf 12080873624)) (node (lf 1548349) (lf 9150548914451132366872) (lf 1548349) (lf 1548349)) (node (lf 1621361844068098120) (lf 84665750994958) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3326247) (lf 1126035154961088550) (lf 3326247) (lf 3326247))) (node (node (lf 103914386186381) (lf 918834390481076278) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459212463857270853) (lf 7896107283534492270646) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 132506990739632) (lf 9224065673668950442006) (lf 132506990739632) (lf 132506990739632)) (node (lf 3539287) (lf 1126034055449444402) (lf 3539287) (lf 3539287))) (node (node (lf 1417261) (lf 981901280086278228) (lf 1417261) (lf 1417261)) (node (lf 129756131000460) (lf 882780298318823432) (lf 129756131000460) (lf 129756131000460)) (node (lf 68727731871803) (lf 891797393312628762) (lf 68727731871803) (lf 68727731871803)) (lf 3441023))) (node (node (node (lf 42334217805837) (lf 1144003926019784732) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307581975) (lf 9150341748868272947224) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586587) (lf 6051225687487578062860) (lf 6107586587) (lf 6107586587)) (node (lf 3244301) (lf 8781695104366632828964) (lf 3244301) (lf 3244301))) (node (node (lf 118209782161559) (lf 963877534184423468) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058205) (lf 6641584558137745408030) (lf 12685058205) (lf 12685058205)) (node (lf 68727060930637) (lf 108856349081614) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391797) (lf 135253084520516) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 927843788759089210) (lf 1335331) (lf 1335331)) (node (lf 113263121064130) (lf 134149076582414) (lf 113263121064130) (lf 113263121064130)) (node (lf 1675407238955171892) (lf 107762206408726) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3260771) (lf 9003056051943247773766) (lf 3260771) (lf 3260771))) (node (node (lf 1062952877763625100) (lf 1117012567442522202) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436448785) (lf 9002686722688942260232) (lf 5436448785) (lf 5436448785)) (node (lf 9372081034555501002938) (lf 137449289236506) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 900827137522073616)))) (node (node (node (node (lf 13020446858) (lf 774708756306296856) (lf 13020446858) (lf 13020446858)) (node (lf 7583703057) (lf 8043465042451602014224) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158341) (lf 8781388844198808289288) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243729007) (lf 8560235090792355086362) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 918828892453732493) (lf 981874339568369694) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639541) (lf 7600869289869380583448) (lf 8120639541) (lf 8120639541)) (node (lf 1794255) (lf 107761535320076) (lf 1794255) (lf 1794255)) (node (lf 3522841) (lf 108856349179942) (lf 3522841) (lf 3522841))) (node (node (lf 32437673615371) (lf 963877534318641198) (lf 32437673615371) (lf 32437673615371)) (node (lf 17114325179) (lf 7600842277067709333544) (lf 17114325179) (lf 17114325179)) (node (lf 69826572574799) (lf 127550328553486) (lf 69826572574799) (lf 69826572574799)) (node (lf 3211591) (lf 130857722298476) (lf 3211591) (lf 3211591))) (node (node (lf 1324083581899038754) (lf 1135017068199903304) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1044945627757707400) (lf 13288611910) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1684412239320891446) (lf 8781532967083465801750) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3178869))) (node (node (node (lf 9740205143287027277828) (lf 1116982327987077144) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1378133375436873762) (lf 6198817661073102192664) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 65426780905495) (lf 130851011411976) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056895) (lf 108862657576996) (lf 1056895) (lf 1056895))) (node (node (lf 82209907429036952849072136) (lf 900812295390167080) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67624193450035) (lf 8043681219631762702360) (lf 67624193450035) (lf 67624193450035)) (node (lf 1990891) (lf 9076842996352382992396) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 1071965570347876390) (lf 3522847) (lf 3522847))) (node (node (lf 981871590655615114) (lf 954870335466537012) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548473) (lf 8043735271623384268840) (lf 1548473) (lf 1548473)) (node (lf 62129722695729) (lf 1108019656671526926) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359055) (lf 1044943972181000242) (lf 3359055) (lf 3359055))) (node (node (lf 128104984289445) (lf 963883580894396494) (lf 128104984289445) (lf 128104984289445)) (node (lf 5167947789) (lf 630578717172793352) (lf 5167947789) (lf 5167947789)) (node (lf 136905775554793) (lf 90170288537626) (lf 136905775554793) (lf 136905775554793)) (lf 3309947))) (node (node (node (lf 1812045835) (lf 927831143905607708) (lf 1812045835) (lf 1812045835)) (node (lf 16443154597) (lf 6346436649659320827928) (lf 16443154597) (lf 16443154597)) (node (lf 5973401673) (lf 9003083039456151584776) (lf 5973401673) (lf 5973401673)) (node (lf 3416479) (lf 7305793448880598712356) (lf 3416479) (lf 3416479))) (node (node (lf 1237015) (lf 810742501865848876) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 6198817663272125448220) (lf 8389107771) (lf 8389107771)) (node (lf 136905372803273) (lf 90162503909390) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375405) (lf 15570108466) (lf 3375405) (lf 3375405))) (node (node (lf 17044242358287) (lf 954863187500105782) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747322053) (lf 9371909871923351961676) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846348531) (lf 7305649325995941199894) (lf 16846348531) (lf 16846348531)) (node (lf 3539291) (lf 9076689904751377694788) (lf 3539291) (lf 3539291))) (node (node (lf 90673421238059478307602444) (lf 1135023667417153620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302181903) (lf 1098953083653832712) (lf 5302181903) (lf 5302181903)) (node (lf 1702428837122097210) (lf 1098962979258679322) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 734170311808974864))) (node (node (node (lf 81000834017453136398098442) (lf 783715955963707422) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 93696104730989123407855638) (lf 7600833261072361553944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16846119123) (lf 90169349013516) (lf 16846119123) (lf 16846119123)) (node (lf 3244303) (lf 9003083054849314373668) (lf 3244303) (lf 3244303))) (node (node (lf 117659959230615) (lf 1116987276527599660) (lf 117659959230615) (lf 117659959230615)) (node (lf 16980091037) (lf 7600815249972386922526) (lf 16980091037) (lf 16980091037)) (node (lf 1639378441600868428) (lf 134148203528206) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3506491) (lf 129755660517446) (lf 3506491) (lf 3506491))) (node (node (lf 1351843) (lf 981891933633462330) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 84671052791834) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104933028053) (lf 129752439291926) (lf 139104933028053) (lf 139104933028053)) (node (lf 3211625) (lf 9224471024023693590598) (lf 3211625) (lf 3211625))) (node (node (lf 34637770711055) (lf 1117024659922944112) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 84671522357256) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 1044919782925025306) (lf 2072701) (lf 2072701)) (lf 927848735286345744)))) (node (node (node (node (lf 2483134469) (lf 837759151089598488) (lf 2483134469) (lf 2483134469)) (node (lf 16174686383) (lf 7600761199080276983824) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230532) (lf 882780298319020040) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 14093889002893577404478) (lf 9224416956638909235226) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 25840603750411) (lf 1134996726899245086) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416639145) (lf 7600878297068635340824) (lf 12416639145) (lf 12416639145)) (node (lf 2089175) (lf 129751768203276) (lf 2089175) (lf 2089175)) (node (lf 3293467) (lf 130849266090022) (lf 3293467) (lf 3293467))) (node (node (lf 10404369013426366930954) (lf 1116988376039227438) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819226783) (lf 7822230227550390878248) (lf 12819226783) (lf 12819226783)) (node (lf 1648386740367253582) (lf 137447141163022) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3342663) (lf 134156391448686) (lf 3342663) (lf 3342663))) (node (node (lf 26940786663461) (lf 927853684363739212) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302231051) (lf 15972810785) (lf 5302231051) (lf 5302231051)) (node (lf 136905775308983) (lf 9076689879462610255894) (lf 136905775308983) (lf 136905775308983)) (lf 3211639))) (node (node (node (lf 92919001391241) (lf 734173611149213724) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538661834789) (lf 6715326495137909162008) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134471) (lf 882780298319118344) (lf 14430134471) (lf 14430134471)) (node (lf 3162371) (lf 130852890460196) (lf 3162371) (lf 3162371))) (node (node (lf 9731932296) (lf 927833893154439208) (lf 9731932296) (lf 9731932296)) (node (lf 11585104751533025091610) (lf 7822347312344609701912) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1990819) (lf 10066509838) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 1108000964973576230) (lf 3260709) (lf 3260709))) (node (node (lf 1286173) (lf 1080962877555081268) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 7896026213243641315372) (lf 1614019) (lf 1614019)) (node (lf 111225898279994892218925104) (lf 693636809342795798) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3277139) (lf 1108000964973576242) (lf 3277139) (lf 3277139))) (node (node (lf 128104984289417) (lf 1080977171206242382) (lf 128104984289417) (lf 128104984289417)) (node (lf 59929625468997) (lf 8707493781512778776584) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905708437736) (lf 7748371185964799000602) (lf 136905708437736) (lf 136905708437736)) (lf 3416479))) (node (node (node (lf 221195) (lf 963877533110681628) (lf 221195) (lf 221195)) (node (lf 31339772796951) (lf 6862945483724127797272) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901717) (lf 9395355660) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 9076680879959936892964) (lf 3547567) (lf 3547567))) (node (node (lf 47832447049751) (lf 900827139401121836) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 9297870667660967264284) (lf 4094009373) (lf 4094009373)) (node (lf 136355549880520) (lf 945846087204503566) (lf 136355549880520) (lf 136355549880520)) (node (lf 3506477) (lf 16509747250) (lf 3506477) (lf 3506477))) (node (node (lf 10551816850933027094542) (lf 981891933365026870) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 116561924366530) (lf 1044909887320236040) (lf 116561924366530) (lf 116561924366530)) (node (lf 2007157) (lf 891795194289373206) (lf 2007157) (lf 2007157)) (node (lf 3440993) (lf 8781695121958818873412) (lf 3440993) (lf 3440993))) (node (node (lf 103915460010125) (lf 1080981569252753494) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 6051207670890045292552) (lf 16040714439) (lf 16040714439)) (node (lf 140204713140443) (lf 107762474844186) (lf 140204713140443) (lf 140204713140443)) (lf 878288798419763216))) (node (node (node (lf 112709673787531) (lf 837759151492251678) (lf 112709673787531) (lf 112709673787531)) (node (lf 104465954168982) (lf 6862972505321892069400) (lf 104465954168982) (lf 104465954168982)) (node (lf 137453652033690) (lf 8707601870102859120652) (lf 137453652033690) (lf 137453652033690)) (node (lf 3440913) (lf 9224480012531250675748) (lf 3440913) (lf 3440913))) (node (node (lf 10330573028833030774806) (lf 810743601377476654) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228341807) (lf 9150341752166807830558) (lf 4228341807) (lf 4228341807)) (node (lf 139104396091627) (lf 13153894414) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 137452242026566) (lf 3440961) (lf 3440961))) (node (node (lf 29139809902597) (lf 1144016570873266234) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729796874311) (lf 90162503909409) (lf 57729796874311) (lf 57729796874311)) (node (lf 1135043461982863572) (lf 137449020801046) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3244397)) (node (node (lf 130854635831471) (lf 1135043456478969976) (lf 130854635831471) (lf 130854635831471)) (node (lf 185823505580115) (lf 7748326140072920563720) (lf 185823505580115) (lf 185823505580115)) (node (lf 114852675792889672121417788) (lf 1107970178647736346) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 981874338628845584)))) (node (node (node (node (lf 13745036271621) (lf 927831143637172248) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879653521) (lf 5829873772398985314328) (lf 11879653521) (lf 11879653521)) (node (lf 16443416773) (lf 1098953083654029320) (lf 16443416773) (lf 16443416773)) (node (lf 140204578889919) (lf 11006165028) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 9961593105863934074890) (lf 783718705078321192) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416622745) (lf 9150404799263056248856) (lf 12416622745) (lf 12416622745)) (node (lf 2089119) (lf 137448349712396) (lf 2089119) (lf 2089119)) (node (lf 3440925) (lf 891820483057057830) (lf 3440925) (lf 3440925))) (node (node (lf 120407194837147) (lf 837768497676632116) (lf 120407194837147) (lf 120407194837147)) (node (lf 516129) (lf 7896026211044618059816) (lf 516129) (lf 516129)) (node (lf 132507191861423) (lf 1107994367903711246) (lf 132507191861423) (lf 132507191861423)) (node (lf 3195211) (lf 137455329034356) (lf 3195211) (lf 3195211))) (node (node (lf 57727649128487) (lf 963882483530252364) (lf 57727649128487) (lf 57727649128487)) (node (lf 1486237360290627594) (lf 16778215457) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1117028513516011702) (lf 9224317875248083648534) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3408249))) (node (node (node (lf 92369178460297) (lf 878297595318222876) (lf 92369178460297) (lf 92369178460297)) (node (lf 11363464596172608782372) (lf 7600770210677578252312) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 118211661586583) (lf 1107960283043086344) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227907) (lf 882795691481907236) (lf 3227907) (lf 3227907))) (node (node (lf 12147990681) (lf 981877088682983464) (lf 12147990681) (lf 12147990681)) (node (lf 137451705696443) (lf 9298086838244058185752) (lf 137451705696443) (lf 137451705696443)) (node (lf 66528037642313) (lf 1071939182068416526) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 1099009158747635750) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736280076) (lf 1144021519816441908) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412161093) (lf 7896026217641687826484) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507057856689) (lf 8707556839604143472662) (lf 132507057856689) (lf 132507057856689)) (node (lf 3424597) (lf 1126027458379579442) (lf 3424597) (lf 3424597))) (node (node (lf 1044931881915941000) (lf 1144027565989544014) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15839371460) (lf 738665108095483912) (lf 15839371460) (lf 15839371460)) (node (lf 136905574121656) (lf 9224110711864247484442) (lf 136905574121656) (lf 136905574121656)) (lf 3539325))) (node (node (node (lf 24740152582149) (lf 1116982328255512604) (lf 24740152582149) (lf 24740152582149)) (node (lf 34638307680279) (lf 7822176175558769311768) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901657) (lf 1107962482066046988) (lf 8120901657) (lf 8120901657)) (node (lf 3260681) (lf 8560235096289913225252) (lf 3260681) (lf 3260681))) (node (node (lf 1252047979033067543) (lf 927848737165393964) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107373) (lf 9298077833243826683932) (lf 12685107373) (lf 12685107373)) (node (lf 16040960235) (lf 1125990074983677966) (lf 16040960235) (lf 16040960235)) (node (lf 3227955) (lf 127556503011396) (lf 3227955) (lf 3227955))) (node (node (lf 270367) (lf 1144014371850010678) (lf 270367) (lf 270367)) (node (lf 179225630408775) (lf 90168610816014) (lf 179225630408775) (lf 179225630408775)) (node (lf 68727329169461) (lf 1071939182068547606) (lf 68727329169461) (lf 68727329169461)) (node (lf 3539297) (lf 9076897070334237114436) (lf 3539297) (lf 3539297))) (node (node (lf 846773498580074636) (lf 1144031964036055126) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965263) (lf 7305586267904576503816) (lf 7583965263) (lf 7583965263)) (node (lf 140204578660539) (lf 129752707727386) (lf 140204578660539) (lf 140204578660539)) (lf 810737552788455440))) (node (node (node (lf 95118293082253) (lf 918823944785068062) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252682399894) (lf 7895990173451506008088) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241869853) (lf 9395552268) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 14093533222) (lf 3211543) (lf 3211543))) (node (node (lf 12416393367) (lf 900815593925050414) (lf 12416393367) (lf 12416393367)) (node (lf 4228309023) (lf 7379517371482252951582) (lf 4228309023) (lf 4228309023)) (node (lf 132507057627309) (lf 15838576654) (lf 132507057627309) (lf 132507057627309)) (node (lf 3547567) (lf 134154512400466) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 927851487487967304) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135164195684672269221896) (lf 90168610930724) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1135043461982617780) (lf 1044917583901769750) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3285391)) (node (node (lf 3288719405) (lf 1144052856904466556) (lf 3288719405) (lf 3288719405)) (node (lf 981902380739748034) (lf 9002704737087451774984) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139105067180221) (lf 8560172040397571784730) (lf 139105067180221) (lf 139105067180221)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 141839281766404) (lf 878288798956634136) (lf 141839281766404) (lf 141839281766404)) (node (lf 7583703085) (lf 7600743184681767469072) (lf 7583703085) (lf 7583703085)) (node (lf 48933972369477) (lf 7231862342004387381256) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105000063164) (lf 8560181047596826542106) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 918820095555379338) (lf 954870333990141982) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639543) (lf 9371729699350954491928) (lf 8120639543) (lf 8120639543)) (node (lf 6241755165) (lf 1062926485121449996) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 16509747238) (lf 3424537) (lf 3424537))) (node (node (lf 32437673631771) (lf 927848737299611694) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 7896107270340352737310) (lf 12819325111) (lf 12819325111)) (node (lf 1135037413930401964) (lf 107756703334414) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3293509) (lf 134155988795496) (lf 3293509) (lf 3293509))) (node (node (lf 98967590576290) (lf 981894680869027912) (lf 98967590576290) (lf 98967590576290)) (node (lf 128106595131529) (lf 1056818) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826975031351) (lf 7305793441184017317910) (lf 69826975031351) (lf 69826975031351)) (lf 3482023))) (node (node (node (lf 40134926016521) (lf 981874339165716504) (lf 40134926016521) (lf 40134926016521)) (node (lf 11289668611578937106466) (lf 7600761203478323494936) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 65426781003847) (lf 115457848393736) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310388927) (lf 1107975676205776932) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 44531361898505) (lf 878301994170105896) (lf 44531361898505) (lf 44531361898505)) (node (lf 9150418326558640242840) (lf 7896044216647034552344) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 663585) (lf 8560181039900245147660) (lf 663585) (lf 663585)) (node (lf 3440927) (lf 1126007667169984550) (lf 3440927) (lf 3440927))) (node (node (lf 120407194820747) (lf 927840490224205876) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564861) (lf 8043618178033072422952) (lf 1564861) (lf 1564861)) (node (lf 1144045712696787118) (lf 1071986461069115406) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3391821) (lf 1107993268392067122) (lf 3391821) (lf 3391821))) (node (node (lf 89464347826477860678582280) (lf 1135019269370642508) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436448837) (lf 1107993268392067105) (lf 5436448837) (lf 5436448837)) (node (lf 113643749955258445950812216) (lf 9076870023447705403414) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3219847))) (node (node (node (lf 900812294652559497) (lf 900809546141335580) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443187381) (lf 9150296712871999160344) (lf 16443187381) (lf 16443187381)) (node (lf 135804116066455) (lf 8781695088973470040072) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 1071946878650040356) (lf 3318163) (lf 3318163))) (node (node (lf 14228357272) (lf 1144006675268616232) (lf 14228357272) (lf 14228357272)) (node (lf 4094124085) (lf 9371909843336049639448) (lf 4094124085) (lf 4094124085)) (node (lf 1621361844068098088) (lf 945840589646282766) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424553) (lf 13153894450) (lf 3424553) (lf 3424553))) (node (node (lf 12684861581) (lf 918841538581725238) (lf 12684861581) (lf 12684861581)) (node (lf 1459208065542299652) (lf 9298122893429356281928) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16577896691) (lf 738672804811276310) (lf 16577896691) (lf 16577896691)) (node (lf 3359067) (lf 1126035154961088562) (lf 3359067) (lf 3359067))) (node (node (lf 59926403915789) (lf 1080980469741125716) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 891787497707782152) (lf 1695823) (lf 1695823)) (node (lf 69827243499579) (lf 945840589646381082) (lf 69827243499579) (lf 69827243499579)) (lf 3473791))) (node (node (node (lf 80999653353768227677749252) (lf 756694358199435294) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65425170161703) (lf 9297915701458217795608) (lf 65425170161703) (lf 65425170161703)) (node (lf 67626072694811) (lf 693631310979350540) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293453) (lf 9076843009546522525732) (lf 3293453) (lf 3293453))) (node (node (lf 118209782210711) (lf 981879287706239020) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 6715371534432717832222) (lf 16980091061) (lf 16980091061)) (node (lf 68727060930605) (lf 115454224154638) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424565) (lf 137452107808836) (lf 3424565) (lf 3424565))) (node (node (lf 303139) (lf 954865386523361338) (lf 303139) (lf 303139)) (node (lf 117661167575234) (lf 10066599958) (lf 117661167575234) (lf 117661167575234)) (node (lf 139104933028083) (lf 108861718052886) (lf 139104933028083) (lf 139104933028083)) (node (lf 3309923) (lf 9224416980828165046342) (lf 3309923) (lf 3309923))) (node (node (lf 1433647) (lf 1135026963804553306) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 9076473698983914684424) (lf 7583965257) (lf 7583965257)) (node (lf 9372081034554964132026) (lf 882790193923768346) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 918823943845543952)))) (node (node (node (node (lf 872488965) (lf 783715955561054232) (lf 872488965) (lf 872488965)) (node (lf 11879702701) (lf 9150269686876188377104) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731908) (lf 9076536749378697986056) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 14093889002893577470062) (lf 8707809043382299934746) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 25840603766799) (lf 981891931754414110) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 7896017195049270280216) (lf 3825541145) (lf 3825541145)) (node (lf 2089179) (lf 108861046964236) (lf 2089179) (lf 2089179)) (node (lf 3195163) (lf 115454224252966) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 981880387217866798) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 7895990182247599030312) (lf 12819292335) (lf 12819292335)) (node (lf 69826572574767) (lf 129749620244494) (lf 69826572574767) (lf 69826572574767)) (node (lf 3227975) (lf 134156257230956) (lf 3227975) (lf 3227975))) (node (node (lf 1324087979945549858) (lf 1135017070347386952) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 127556839325832) (lf 14093533217) (lf 127556839325832) (lf 127556839325832)) (node (lf 1684415537855774774) (lf 9076680872263355498518) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3277173))) (node (node (node (lf 9740205152083120300036) (lf 1134996726496591896) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1482805) (lf 6346391613663047041048) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788998) (lf 134149546344456) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1056893) (lf 115459727441956) (lf 1056893) (lf 1056893))) (node (node (lf 82209907429036952849055752) (lf 900827139132686376) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67623924949019) (lf 9150485864056349065240) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925315) (lf 8781713105571002810380) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 1107994367903711270) (lf 3178789) (lf 3178789))) (node (node (lf 981886983952629915) (lf 963869287243235380) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548465) (lf 9150566937645734903848) (lf 1548465) (lf 1548465)) (node (lf 111225898279995991999184944) (lf 6051225692985136201750) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3162451) (lf 1071965570347876402) (lf 3162451) (lf 3162451))) (node (node (lf 101716168319113) (lf 963883583041880142) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315628109) (lf 76974940848136) (lf 7315628109) (lf 7315628109)) (node (lf 136905775554745) (lf 738675004639838234) (lf 136905775554745) (lf 136905775554745)) (lf 3342715))) (node (node (node (lf 106507) (lf 927848736091652124) (lf 106507) (lf 106507)) (node (lf 1098981675520925860) (lf 6420223625954293252120) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901719) (lf 9224479997138087886856) (lf 8120901719) (lf 8120901719)) (node (lf 3449251) (lf 8560172045895129923620) (lf 3449251) (lf 3449251))) (node (node (lf 30238650343447) (lf 819749701120606252) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074925) (lf 6641539521041959993372) (lf 4094074925) (lf 4094074925)) (node (lf 136905372803241) (lf 11006148622) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391789) (lf 15838576690) (lf 3391789) (lf 3391789))) (node (node (lf 34636696838159) (lf 963870386754863158) (lf 34636696838159) (lf 34636696838159)) (node (lf 954875284611965122) (lf 738665108095639560) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16577880275) (lf 8781388851895389683734) (lf 16577880275) (lf 16577880275)) (node (lf 3318163) (lf 9076743947946906239044) (lf 3318163) (lf 3318163))) (node (node (lf 97318390243469) (lf 1144030864524427348) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731087) (lf 1107960283042791432) (lf 7449731087) (lf 7449731087)) (node (lf 1702429936633724986) (lf 1107970178647638042) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 878285499884830736))) (node (node (node (lf 81000834017453136196747268) (lf 810737553727979550) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93696104730989123407757334) (lf 7895981166252251250712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698569883) (lf 7231862344203410636812) (lf 14698569883) (lf 14698569883)) (node (lf 3260687) (lf 9076870031144286797860) (lf 3260687) (lf 3260687))) (node (node (lf 117659959279767) (lf 1135001675037114412) (lf 117659959279767) (lf 117659959279767)) (node (lf 9298010295745849426076) (lf 7822176178857304195102) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1639378441600868396) (lf 135247849373710) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3350935) (lf 130855172161606) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 1080966176089964602) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1071941381091762202) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104933028021) (lf 130851950936086) (lf 139104933028021) (lf 139104933028021)) (node (lf 3309929) (lf 9003083092232709718120) (lf 3309929) (lf 3309929))) (node (node (lf 61026049777679) (lf 1135039058432458864) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033618231379) (lf 693629112761401352) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727732084845) (lf 1062934181702942746) (lf 68727732084845) (lf 68727732084845)) (lf 954852740864573456)))) (node (node (node (node (lf 4630618117) (lf 878304192119652376) (lf 4630618117) (lf 4630618117)) (node (lf 11879686313) (lf 6198817656675055681552) (lf 11879686313) (lf 11879686313)) (node (lf 134704470319301) (lf 891787497707978760) (lf 134704470319301) (lf 134704470319301)) (node (lf 14093889002893308969022) (lf 9224434971037418749978) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 43433863536651) (lf 1135014319085289502) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416639129) (lf 7822239225953552613400) (lf 12416639129) (lf 12416639129)) (node (lf 1761439) (lf 130851279847436) (lf 1761439) (lf 1761439)) (node (lf 3326235) (lf 134148203626534) (lf 3326235) (lf 3326235))) (node (node (lf 10404369013426501148682) (lf 1135002774548742190) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325167) (lf 7896017203845363302440) (lf 17114325167) (lf 17114325167)) (node (lf 1648379043718479918) (lf 1062957271447273486) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3424585) (lf 135255903092846) (lf 3424585) (lf 3424585))) (node (node (lf 22542605918217) (lf 927853686511222860) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107537419) (lf 16375513121) (lf 6107537419) (lf 6107537419)) (node (lf 140204310192311) (lf 9224263832052555104278) (lf 140204310192311) (lf 140204310192311)) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 878288799225069596) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325524299827) (lf 6862900447727854010392) (lf 64325524299827) (lf 64325524299827)) (node (lf 16577650899) (lf 891787497708077064) (lf 16577650899) (lf 16577650899)) (node (lf 3187075) (lf 134151425392676) (lf 3187075) (lf 3187075))) (node (node (lf 11812348044) (lf 954855490918711336) (lf 11812348044) (lf 11812348044)) (node (lf 138001394393243) (lf 7896134288639582126104) (lf 138001394393243) (lf 138001394393243)) (node (lf 1597603) (lf 82466727706638) (lf 1597603) (lf 1597603)) (node (lf 3309861) (lf 1126015363751493670) (lf 3309861) (lf 3309861))) (node (node (lf 10478020867438799962124) (lf 1116991674574110772) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630403) (lf 9150548925446248644652) (lf 1630403) (lf 1630403)) (node (lf 132507192107241) (lf 7231817313704694988822) (lf 132507192107241) (lf 132507192107241)) (node (lf 3293523) (lf 1126015363751493682) (lf 3293523) (lf 3293523))) (node (node (lf 128105521160329) (lf 1117005968225271886) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 9076428662987640897544) (lf 59928551661581) (lf 59928551661581)) (node (lf 1121531563521933496) (lf 8560027925209495666714) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 3441021))) (node (node (node (lf 10403029131) (lf 981874339434151964) (lf 10403029131) (lf 10403029131)) (node (lf 31339772698647) (lf 7379454317788934766616) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385241) (lf 76969169502220) (lf 5973385241) (lf 5973385241)) (node (lf 3383707) (lf 9224254832549881741348) (lf 3383707) (lf 3383707))) (node (node (lf 1252030385236410391) (lf 918828892922937388) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107757) (lf 6420223628153316507676) (lf 8389107757) (lf 8389107757)) (node (lf 136355549880488) (lf 1044925280483049486) (lf 136355549880488) (lf 136355549880488)) (node (lf 3457327) (lf 16778215474) (lf 3457327) (lf 3457327))) (node (node (lf 10671579287) (lf 1080963977066709046) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 675616918576742412) (lf 1630279) (lf 1630279)) (node (lf 68727597867093) (lf 945838390623125526) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473761) (lf 9076843027138708570180) (lf 3473761) (lf 3473761))) (node (node (lf 130304812884133) (lf 1117010366271782998) (lf 130304812884133) (lf 130304812884133)) (node (lf 15973605574) (lf 675614713446580232) (lf 15973605574) (lf 15973605574)) (node (lf 140204713140411) (lf 108861986488346) (lf 140204713140411) (lf 140204713140411)) (lf 756694357259911184))) (node (node (node (lf 95118293049483) (lf 878304192522305566) (lf 95118293049483) (lf 95118293049483)) (node (lf 135252682408119) (lf 7379481339386699038744) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241869909) (lf 9002749775282748817420) (lf 6241869909) (lf 6241869909)) (node (lf 3457297) (lf 409638) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210760) (lf 819750800632234030) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341791) (lf 6715425577628246376478) (lf 4228341791) (lf 4228341791)) (node (lf 139104127639757) (lf 13288128526) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473729) (lf 127557442535506) (lf 3473729) (lf 3473729))) (node (node (lf 10773096719422698307588) (lf 918844286085726280) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333745223) (lf 11006148641) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135043461982863540) (lf 882787994900512790) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3342701)) (node (node (lf 15973351599) (lf 1135043458626453624) (lf 15973351599) (lf 15973351599)) (node (lf 185823505596499) (lf 8559982879317617229832) (lf 185823505596499) (lf 185823505596499)) (node (lf 114852675792886373586534460) (lf 1125984577425653786) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 981891930814890000)))) (node (node (node (node (lf 22541129293829) (lf 927848735823216664) (lf 22541129293829) (lf 22541129293829)) (node (lf 16174686377) (lf 6198808653873847435288) (lf 16174686377) (lf 16174686377)) (node (lf 134154714497220) (lf 1107960283042988040) (lf 134154714497220) (lf 134154714497220)) (node (lf 17114816751) (lf 90163309232164) (lf 17114816751) (lf 17114816751))) (node (node (lf 9961593105864873598986) (lf 878297596123529256) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16711622837) (lf 9297978751853001097240) (lf 16711622837) (lf 16711622837)) (node (lf 1144034166482518174) (lf 882782497342373900) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3473693) (lf 945863679390810150) (lf 3473693) (lf 3473693))) (node (node (lf 102814874558603) (lf 900818892459933748) (lf 102814874558603) (lf 102814874558603)) (node (lf 499769) (lf 8043600163634562908200) (lf 499769) (lf 499769)) (node (lf 140203773255855) (lf 1071972167417741326) (lf 140203773255855) (lf 140203773255855)) (node (lf 3244363) (lf 137455463252086) (lf 3244363) (lf 3244363))) (node (node (lf 31338833174537) (lf 981896879892283468) (lf 31338833174537) (lf 31338833174537)) (node (lf 181424653697034) (lf 16778272890) (lf 181424653697034) (lf 181424653697034)) (node (lf 1144050661371592886) (lf 8781695096670051434518) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3424633))) (node (node (node (lf 109961364504713) (lf 810737553593761820) (lf 109961364504713) (lf 109961364504713)) (node (lf 93091568025198314593337380) (lf 7822131139562495524888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164759) (lf 1125974681821003784) (lf 135804116164759) (lf 135804116164759)) (node (lf 3252619) (lf 891802890870865956) (lf 3252619) (lf 3252619))) (node (node (lf 14295474329) (lf 981891932425502760) (lf 14295474329) (lf 14295474329)) (node (lf 1126004373065261210) (lf 9371873814539030609944) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 66528037642281) (lf 1107967979624251406) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 1108016358136594470) (lf 3227943) (lf 3227943))) (node (node (lf 10478164998020239958028) (lf 837769597188259894) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 42336097181701) (lf 7600959377255090946100) (lf 42336097181701) (lf 42336097181701)) (node (lf 132507124990184) (lf 8781343815899115896854) (lf 132507124990184) (lf 132507124990184)) (node (lf 3359063) (lf 1126029657402867762) (lf 3359063) (lf 3359063))) (node (node (lf 1044936279962452104) (lf 963886879429279828) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13758922892) (lf 74769340940296) (lf 13758922892) (lf 13758922892)) (node (lf 2056315) (lf 10335076378) (lf 2056315) (lf 2056315)) (lf 3359103))) (node (node (node (lf 24740957921293) (lf 1116999920441557020) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239992635415) (lf 7895963151853741735960) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 82472767504396) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 8781596025174830497828) (lf 3293449) (lf 3293449))) (node (node (lf 1252047979033116695) (lf 954857689941966892) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107357) (lf 9298113862040845713436) (lf 12685107357) (lf 12685107357)) (node (lf 16846266603) (lf 311310) (lf 16846266603) (lf 16846266603)) (node (lf 3277107) (lf 129755526299716) (lf 3277107) (lf 3277107))) (node (node (lf 270365) (lf 900822190994817082) (lf 270365) (lf 270365)) (node (lf 179226167279687) (lf 270350) (lf 179226167279687) (lf 179226167279687)) (node (lf 1675407239156768852) (lf 1107967979624382486) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3162467) (lf 9224480030123436720196) (lf 3162467) (lf 3162467))) (node (node (lf 1062952877965025444) (lf 1080983768276009050) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465169) (lf 7748308125674411048968) (lf 5436465169) (lf 5436465169)) (node (lf 138004481663163) (lf 130852219371546) (lf 138004481663163) (lf 138004481663163)) (lf 819744752043212816))) (node (node (node (lf 112710479126669) (lf 918841536971112478) (lf 112710479126669) (lf 112710479126669)) (node (lf 1515577) (lf 8043564126041450856472) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 76969169698828) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 15570108454) (lf 3277079) (lf 3277079))) (node (node (lf 101715094462601) (lf 900827139535339566) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341879) (lf 7896026205547059920926) (lf 8523341879) (lf 8523341879)) (node (lf 139104127393965) (lf 15972810766) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178821) (lf 135254024044626) (lf 3178821) (lf 3178821))) (node (node (lf 810742502202319010) (lf 954873083104755784) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99135754527527676485877768) (lf 311329) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2023543) (lf 1071939182068645910) (lf 2023543) (lf 2023543)) (lf 3309935)) (node (node (lf 3288719401) (lf 5756068777307456864272) (lf 3288719401) (lf 3288719401)) (node (lf 1089988771796639938) (lf 9224065665972369047560) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104664527037) (lf 9002893898167406329882) (lf 139104664527037) (lf 139104664527037)) (lf 1144003925214478352))))) (node (node (node (node (node (lf 1335435) (lf 756694357796782104) (lf 1335435) (lf 1335435)) (node (lf 3288670225) (lf 7822104113566684741648) (lf 3288670225) (lf 3288670225)) (node (lf 64327403610195) (lf 7305649318299359805448) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104597409980) (lf 9002902905366661087258) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 918828891648401546) (lf 963859941058854942) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825639465) (lf 6715425574329711493144) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 1107962482066243596) (lf 8389369885) (lf 8389369885)) (node (lf 3473689) (lf 16778215462) (lf 3473689) (lf 3473689))) (node (node (lf 50029859676187) (lf 954858789453594670) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 6641611585233067819048) (lf 12819325103) (lf 12819325103)) (node (lf 1135039063399170220) (lf 108856349179918) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3342661) (lf 135255500439656) (lf 3342661) (lf 3342661))) (node (node (lf 30239724216359) (lf 1080973872671359048) (lf 30239724216359) (lf 30239724216359)) (node (lf 127556839325892) (lf 13153894433) (lf 127556839325892) (lf 127556839325892)) (node (lf 1684415537923154006) (lf 8560172038198548529174) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3506545))) (node (node (node (lf 40134926082057) (lf 981891931351760920) (lf 40134926082057) (lf 40134926082057)) (node (lf 1378131176279400482) (lf 8043483061248158040088) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 47834326425623) (lf 127552476479496) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783935) (lf 11006263332) (lf 17114783935) (lf 17114783935))) (node (node (lf 82208726765350394861289480) (lf 837761900606865448) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1531963) (lf 7600959361861928157208) (lf 1531963) (lf 1531963)) (node (lf 12987084339227268874272) (lf 9002902897670079692812) (lf 12987084339227268874272) (lf 12987084339227268874272)) (node (lf 3473695) (lf 945864778902454310) (lf 3473695) (lf 3473695))) (node (node (lf 120409073901723) (lf 927848737702264884) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 7822338313941447966760) (lf 1564857) (lf 1564857)) (node (lf 1974385) (lf 1099009158747635726) (lf 1974385) (lf 1974385)) (node (lf 3457357) (lf 1126007667169984562) (lf 3457357) (lf 3457357))) (node (node (lf 89464347826477860678565896) (lf 1144026466477916236) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6241755205) (lf 1071965570347876385) (lf 6241755205) (lf 6241755205)) (node (lf 113643749955258445145505848) (lf 9076897045045469675542) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3244411))) (node (node (node (lf 1138699) (lf 918823944650850332) (lf 1138699) (lf 1138699)) (node (lf 12685058213) (lf 9297870665461944008728) (lf 12685058213) (lf 12685058213)) (node (lf 1108003719927611542) (lf 9003056017858387312648) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326211) (lf 1107975676205875236) (lf 3326211) (lf 3326211))) (node (node (lf 14228553880) (lf 1144021519011135528) (lf 14228553880) (lf 14228553880)) (node (lf 4094124077) (lf 9150566928849641881624) (lf 4094124077) (lf 4094124077)) (node (lf 1621357445551554600) (lf 1044919782924828686) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457321) (lf 13288128562) (lf 3457321) (lf 3457321))) (node (node (lf 103364630364300) (lf 927841589735833654) (lf 103364630364300) (lf 103364630364300)) (node (lf 1459212463588810756) (lf 9298113888429124780108) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16846332147) (lf 90170020102166) (lf 16846332147) (lf 16846332147)) (node (lf 3391835) (lf 8707755023276515573828) (lf 3391835) (lf 3391835))) (node (node (lf 11068316686594672459788) (lf 1117009266760155220) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465223) (lf 1044909887320080392) (lf 5436465223) (lf 5436465223)) (node (lf 1702429936701104218) (lf 1044919782924927002) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 3506559))) (node (node (node (lf 81000833945388945089052676) (lf 774708756708950046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65425170161687) (lf 9371702677753190219800) (lf 65425170161687) (lf 65425170161687)) (node (lf 8255135771) (lf 84671790792716) (lf 8255135771) (lf 8255135771)) (node (lf 3162383) (lf 9224416962136467374116) (lf 3162383) (lf 3162383))) (node (node (lf 100066162573463) (lf 981891932693938220) (lf 100066162573463) (lf 100066162573463)) (node (lf 12684992669) (lf 6862945487022662680606) (lf 12684992669) (lf 12684992669)) (node (lf 62129722466349) (lf 127550328455182) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359031) (lf 115462009143366) (lf 3359031) (lf 3359031))) (node (node (lf 319523) (lf 963872585778118714) (lf 319523) (lf 319523)) (node (lf 117661570228418) (lf 10335035418) (lf 117661570228418) (lf 117661570228418)) (node (lf 136905641320629) (lf 115458787917846) (lf 136905641320629) (lf 136905641320629)) (node (lf 3342691) (lf 9003083073541012045894) (lf 3342691) (lf 3342691))) (node (node (lf 26941189316623) (lf 1144034163059310682) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416017) (lf 9224047651573859532808) (lf 5436416017) (lf 5436416017)) (node (lf 9298289549712696230074) (lf 891797393312727066) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 918841536031588368)))) (node (node (node (node (lf 2483101701) (lf 810737553325326360) (lf 2483101701) (lf 2483101701)) (node (lf 11879702697) (lf 5829873768000938803216) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262711230546) (lf 9127116808) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 115457138711704186634747966) (lf 9002956948562189631514) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 43432789811215) (lf 1080953531370700830) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639513) (lf 6863008534118911098904) (lf 8120639513) (lf 8120639513)) (node (lf 1794207) (lf 115458116829196) (lf 1794207) (lf 1794207)) (node (lf 3244315) (lf 127550328553510) (lf 3244315) (lf 3244315))) (node (node (lf 10404224882845128286218) (lf 981891932828155950) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819292319) (lf 9150368779262130241576) (lf 12819292319) (lf 12819292319)) (node (lf 62129856700463) (lf 130849266089998) (lf 62129856700463) (lf 62129856700463)) (node (lf 3260743) (lf 135255768875116) (lf 3260743) (lf 3260743))) (node (node (lf 1324087980348203042) (lf 1144024267454660680) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127556839309448) (lf 15570108449) (lf 127556839309448) (lf 127556839309448)) (node (lf 140204444672215) (lf 8560181045397803286550) (lf 140204444672215) (lf 140204444672215)) (lf 3309941))) (node (node (node (lf 9740205152083657170948) (lf 1135014318682636312) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 31339638579237) (lf 6420178589958019465240) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104419557713788950) (lf 135249057988616) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1056889) (lf 127554355527716) (lf 1056889) (lf 1056889))) (node (node (lf 97316510998665) (lf 918826693899681832) (lf 97316510998665) (lf 97316510998665)) (node (lf 11585104751533025091634) (lf 9298059816646293913624) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1925283) (lf 9076897039547911536652) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 1062964968028782630) (lf 3195173) (lf 3195173))) (node (node (lf 981886983818403978) (lf 981883685752750132) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1515697) (lf 9298140890235679752232) (lf 1515697) (lf 1515697)) (node (lf 111225898279995991998988336) (lf 693636808537489430) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3195219) (lf 1107994367903711282) (lf 3195219) (lf 3195219))) (node (node (lf 128105521160357) (lf 981897979403911246) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315496973) (lf 630578717978099720) (lf 7315496973) (lf 7315496973)) (node (lf 136905775456441) (lf 7231862351899992031258) (lf 136905775456441) (lf 136905775456441)) (lf 3375485))) (node (node (node (lf 1812062219) (lf 954852741669879836) (lf 1812062219) (lf 1812062219)) (node (lf 1499191) (lf 6641584554839210524696) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 738667307118739468) (lf 5973401625) (lf 5973401625)) (node (lf 3482023) (lf 8781532974780047196196) (lf 3482023) (lf 3482023))) (node (node (lf 47830836387863) (lf 837764099630121004) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074909) (lf 6862900449926877265948) (lf 4094074909) (lf 4094074909)) (node (lf 132506789159081) (lf 90163309215758) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440941) (lf 15972810802) (lf 3440941) (lf 3440941))) (node (node (lf 10551816850933027127318) (lf 963877534855512118) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 112163609419970) (lf 74769341095944) (lf 112163609419970) (lf 112163609419970)) (node (lf 16846315731) (lf 9076536757075279380502) (lf 16846315731) (lf 16846315731)) (node (lf 3375457) (lf 9224317900536851087428) (lf 3375457) (lf 3375457))) (node (node (lf 130304007577765) (lf 981902377450422358) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197523471) (lf 1125974681820708872) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204713140467) (lf 1125984577425555482) (lf 140204713140467) (lf 140204713140467)) (lf 734172510832263184))) (node (node (node (lf 86321394720907) (lf 878300893987373086) (lf 86321394720907) (lf 86321394720907)) (node (lf 135802102669463) (lf 6641611576436974796824) (lf 135802102669463) (lf 135802102669463)) (node (lf 16846119067) (lf 7305649320498383061004) (lf 16846119067) (lf 16846119067)) (node (lf 3293455) (lf 9224443983734231646244) (lf 3293455) (lf 3293455))) (node (node (lf 1253401) (lf 1144008874291871788) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 7895963155152276619294) (lf 1564735) (lf 1564735)) (node (lf 1639371844329504812) (lf 137447141064718) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3375425) (lf 134153707094086) (lf 3375425) (lf 3375425))) (node (node (lf 29140078370853) (lf 1116994973108994106) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 1125984577425514522) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905641074869) (lf 134150485868566) (lf 136905641074869) (lf 136905641074869)) (node (lf 3342697) (lf 9076870068527682142312) (lf 3342697) (lf 3342697))) (node (node (lf 11142328850567662002190) (lf 1135039060579942512) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1522266157846528083) (lf 7231817306008113594376) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 114852675792889672658419804) (lf 1071941381091901466) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 963859940119330832)))) (node (node (node (node (lf 4630814725) (lf 900809545872900120) (lf 4630814725) (lf 4630814725)) (node (lf 11879686289) (lf 6715326490739862650896) (lf 11879686289) (lf 11879686289)) (node (lf 14295916741) (lf 1044909887320277000) (lf 14295916741) (lf 14295916741)) (node (lf 140204578889967) (lf 9224443978236673507354) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 43433863667727) (lf 1144003926154002462) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 7896026202248525037592) (lf 16711622839) (lf 16711622839)) (node (lf 2089167) (lf 134149814779916) (lf 2089167) (lf 2089167)) (node (lf 3375389) (lf 135247849472038) (lf 3375389) (lf 3375389))) (node (node (lf 87421711769739) (lf 1144009973803499566) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325151) (lf 8043591156435308150824) (lf 17114325151) (lf 17114325151)) (node (lf 1648386740299874350) (lf 1071964470836232206) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3539273) (lf 137454926381166) (lf 3539273) (lf 3539273))) (node (node (lf 57727112241189) (lf 954875282128011340) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107553803) (lf 16375619700) (lf 6107553803) (lf 6107553803)) (node (lf 1144050661371822294) (lf 8781596017478249103382) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3277175))) (node (node (node (lf 110512261177481) (lf 774708756574732316) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987412517) (lf 7379409281792660979736) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134423) (lf 1044909887320375304) (lf 14430134423) (lf 14430134423)) (node (lf 3195139) (lf 135250937036836) (lf 3195139) (lf 3195139))) (node (node (lf 11812348040) (lf 954870334661230632) (lf 11812348040) (lf 11812348040)) (node (lf 138001528610971) (lf 8043708241229526974488) (lf 138001528610971) (lf 138001528610971)) (node (lf 133056612024482) (lf 882787994900283406) (lf 133056612024482) (lf 133056612024482)) (node (lf 3326245) (lf 1071984262045827110) (lf 3326245) (lf 3326245))) (node (node (lf 10478164982626875817996) (lf 1135006073083625524) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1728707) (lf 9371909854331165917228) (lf 1728707) (lf 1728707)) (node (lf 132507192107185) (lf 7305604289999667413014) (lf 132507192107185) (lf 132507192107185)) (node (lf 3342675) (lf 1071984262045827122) (lf 3342675) (lf 3342675))) (node (node (lf 828759099802157192) (lf 1135020366734786638) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 100344827939109294114897932) (lf 675614712372772872) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905708437688) (lf 9002749782979330211866) (lf 136905708437688) (lf 136905708437688)) (lf 3473789))) (node (node (node (lf 10335912075) (lf 1080953531236483100) (lf 10335912075) (lf 10335912075)) (node (lf 65424767508519) (lf 7527028270378879615000) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901705) (lf 1062926485121253388) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 8560181053094384680996) (lf 3178761) (lf 3178761))) (node (node (lf 1252047977422454807) (lf 918841537910636588) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107741) (lf 7600815248872875294748) (lf 8389107741) (lf 8389107741)) (node (lf 131957033337000) (lf 1071946878649925646) (lf 131957033337000) (lf 131957033337000)) (node (lf 3162419) (lf 108864805060676) (lf 3162419) (lf 3162419))) (node (node (lf 12819095707) (lf 1116992774085738550) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 693631317086257164) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727597867061) (lf 1044917583901671446) (lf 68727597867061) (lf 68727597867061)) (node (lf 3490145) (lf 9003083072441500418116) (lf 3490145) (lf 3490145))) (node (node (lf 130303739076749) (lf 1135024764781297750) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465229) (lf 82472499068936) (lf 5436465229) (lf 5436465229)) (node (lf 139105067163867) (lf 115459056353306) (lf 139105067163867) (lf 139105067163867)) (lf 774708755769425936))) (node (node (node (lf 112710479093899) (lf 900809546275553310) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107989974287310998) (lf 7600842268271616311320) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6241869901) (lf 9076536751577721241612) (lf 6241869901) (lf 6241869901)) (node (lf 3490065) (lf 13153894438) (lf 3490065) (lf 3490065))) (node (node (lf 10330573028833030774792) (lf 878301994572759086) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341883) (lf 7896017198347805163550) (lf 8523341883) (lf 8523341883)) (node (lf 139104396091597) (lf 14093533198) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506497) (lf 129756465823826) (lf 3506497) (lf 3506497))) (node (node (lf 10773132748219717271556) (lf 918844288233209928) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 57729259986953) (lf 11006910500) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117027414004367540) (lf 891795194289471510) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3211631)) (node (node (lf 15973466287) (lf 1144050655733727352) (lf 15973466287) (lf 15973466287)) (node (lf 120410953392339) (lf 8707556831907562078216) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067245805) (lf 7305793443383040573466) (lf 139105067245805) (lf 139105067245805)) (lf 1080953530431176720)))) (node (node (node (node (lf 40133315338245) (lf 954852741401444376) (lf 40133315338245) (lf 40133315338245)) (node (lf 16174686353) (lf 6420169582758764707864) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 9127215112) (lf 1761367) (lf 1761367)) (node (lf 140204578824383) (lf 882795691481808932) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1187857) (lf 810740302842593320) (lf 1187857) (lf 1187857)) (node (lf 12416524441) (lf 9371765728147973521432) (lf 12416524441) (lf 12416524441)) (node (lf 761945) (lf 891789696731332620) (lf 761945) (lf 761945)) (node (lf 3490077) (lf 1044942872669356070) (lf 3490077) (lf 3490077))) (node (node (lf 120407060603019) (lf 900827139937992756) (lf 120407060603019) (lf 120407060603019)) (node (lf 1056829) (lf 9371765736944066543656) (lf 1056829) (lf 1056829)) (node (lf 1144046262788374734) (lf 1108000964973576206) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3260747) (lf 891820483057057842) (lf 3260747) (lf 3260747))) (node (node (lf 57728185999399) (lf 981896882039767116) (lf 57728185999399) (lf 57728185999399)) (node (lf 181425459003402) (lf 891820483057057825) (lf 181425459003402) (lf 181425459003402)) (node (lf 1144050111280234678) (lf 9076843001849941131286) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 3449251))) (node (node (node (lf 109962438246537) (lf 819744752848519196) (lf 109962438246537) (lf 109962438246537)) (node (lf 11363716799950966136882) (lf 7895918115857467949080) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16577650887) (lf 8560172030501967134728) (lf 16577650887) (lf 16577650887)) (node (lf 3260675) (lf 945846087204618276) (lf 3260675) (lf 3260675))) (node (node (lf 14295670937) (lf 1080956280485314600) (lf 14295670937) (lf 14295670937)) (node (lf 137451571470490) (lf 7896161310237346398232) (lf 137451571470490) (lf 137451571470490)) (node (lf 62129453998121) (lf 84664945688590) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260711) (lf 1126030756914511910) (lf 3260711) (lf 3260711))) (node (node (lf 10537361549) (lf 900819991971561526) (lf 10537361549) (lf 10537361549)) (node (lf 46734143692805) (lf 7896107282434980642868) (lf 46734143692805) (lf 46734143692805)) (node (lf 132507124990128) (lf 9002704744784033169430) (lf 132507124990128) (lf 132507124990128)) (node (lf 3424599) (lf 1108016358136594482) (lf 3424599) (lf 3424599))) (node (node (lf 1044936280432255112) (lf 963886881576763476) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 15839371404) (lf 9126920200) (lf 15839371404) (lf 15839371404)) (node (lf 69827377979483) (lf 84665751093274) (lf 69827377979483) (lf 69827377979483)) (lf 3383707))) (node (node (node (lf 42333143965709) (lf 1134996726765027356) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258023) (lf 8043537104443686584344) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869851) (lf 7305586270103599759372) (lf 6241869851) (lf 6241869851)) (node (lf 3326217) (lf 9076743930354720194596) (lf 3326217) (lf 3326217))) (node (node (lf 100615985504407) (lf 954870334929666092) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091067) (lf 6346436652957855711262) (lf 16980091067) (lf 16980091067)) (node (lf 16846282987) (lf 3355754510) (lf 16846282987) (lf 16846282987)) (node (lf 3309875) (lf 130855037943876) (lf 3309875) (lf 3309875))) (node (node (lf 270361) (lf 900827140340645946) (lf 270361) (lf 270361)) (node (lf 179226167328839) (lf 1056782) (lf 179226167328839) (lf 179226167328839)) (node (lf 1675407239156768820) (lf 1125982378402299926) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3195235) (lf 9224317901636362715206) (lf 3195235) (lf 3195235))) (node (node (lf 1062946280693858444) (lf 1080983770423492698) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436448841) (lf 8559964864919107715080) (lf 5436448841) (lf 5436448841)) (node (lf 9372081034555501134042) (lf 134150754304026) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 837759150552727568))) (node (node (node (lf 112711552868493) (lf 927831144039825438) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655861) (lf 8855220865286147522584) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 882782497342275596) (lf 8389369941) (lf 8389369941)) (node (lf 3326231) (lf 15838576678) (lf 3326231) (lf 3326231))) (node (node (lf 12416393353) (lf 918829992434565166) (lf 12416393353) (lf 12416393353)) (node (lf 4228243487) (lf 8043618172535514284062) (lf 4228243487) (lf 4228243487)) (node (lf 1135039063399416012) (lf 16375513102) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3195205) (lf 137453047332946) (lf 3195205) (lf 3195205))) (node (node (lf 810742502202319010) (lf 954873085252239432) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 128106595147973) (lf 1056806) (lf 128106595147973) (lf 128106595147973)) (node (lf 69827109511255) (lf 1098960780235522070) (lf 69827109511255) (lf 69827109511255)) (lf 3375473)) (node (node (lf 7583703087) (lf 5829855753602429288464) (lf 7583703087) (lf 7583703087)) (node (lf 1089990970819895490) (lf 738665108229881864) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139105000128748) (lf 9076680874462378754074) (lf 139105000128748) (lf 139105000128748)) (lf 734172511369134104))))))
set_option maxRecDepth 524288 in
private def p36600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28ac14c829314623f84519407980f20954099814b0196007c00d801d013e004400c83f90202406c5158a37018a030c2b4901d01160d2c20e854f1d49406e804810920350fe60998103019605640808a2b146e03140618569203a022c1a5841d071e15342a783f909a209dc7ae8a3f148a160c519501d82f6405e170824c80f304cc0a581030196006c00e80a302c200340078079064e0cac0ac82b90e7a404451590138532030a808c2c904fa0a6c14f829515c62b947f0c22305e23f8411d407980f204cc0a580cb003e006c00e809f0022003c00c90130116020c003800920220c9480b901981960402808c1330206056408080c5146e0d2c8088e54a027040c80983250202405e06280c3049a106c714501382b2040406280c3100a28ac40182e1042a09340ee841b096e137472a477185c20854198407984aa04cc00f801b0022006403c87710266027c0418009011604cc0a580cb2026042480c901720370c4c2478499020229f40488ab6a033040c0ac90178202031451b834b1ced404e0659007048e052c0818b2f2012032c803824702d6404a80ac34b071d404e08080c5146a28dc15f834b20230eec807c4dd096d40261848313093204047ffcaa3012229ca597c2b902b2040451a473d95ce0a7c51a42af8d3e0c8c32886f680f3074c0b582550266052c00d801d00220064157800900f21cf4065810302663ffc084900702f639dc1a980bf14be123c51542af839a074c099814b0196006c00e80190ee2401c157817b20120cc23b8c16b0e7b090c061829f03050abe04f8133010a0e8c00c801d0036032c081814b03a63ffc08482c9039a075c0e180a302c20034803824b02f60cc41778607055e032c59786350e7a094c2478ae48c6b040453242af859200340008ecd055e1ba41cf86550e321a5c31a813d0ee2121c2785009861e403a597cb2f163a094c39e4fff9ffe4024193824302b2030c14f8ae69fff0ae47ff8327200e05ec807c1011455403618282b8a0170cd40055009a00e05ec0808a52a00f04040615005820228ba801c29f02014006199800a9fff0c240ac467d866612da12ac14b0036007400682550cfa32227fdc5ed1ff53ff638e87309ff7000408a85cb0d261d343d54ff99fe61c3233ec0030cf93fde04e8ff58d7a3fce3ca866a8847108c2534ff1866a10e42004fef8f7e1ba231ec00304d218f27f5c4df096d3f8e30b859e8c2b18ac30a473d8c5a121c191813d0de21aee3d98698894318c4298826386461e0c3c286f484ab052c00d801d0146000c13184a103da07ac04882550cfb097431e42558266007c00d801d02c2027c001825505920b5c320845d08c618f40078011013e3fbc00082690cfa02141d1839d1fd61c6233ec0091d8a3b4c764854d082e0ffa320c001022a1a44320871f07410956007801102663fbc5c2800304aa18f606a867d0c821afc0c64255801a09a412a86ef0de2195432586e90e7a1ef434c813d093e11ec2408485090e1854000863d06b61aec15781150d1a3f8c34746bb9fe210b435d4ff187e6171c39887a78f2a1e9a31ecfeb0e1112860a582630266006c00e809f0022003c0c4825d170a128416b863d1fdf3fbc0458ec507723b327f7ce2703ae3b3231ec01d0036062412e80030316027c00d80010d721af435f86350c7a19043b8866b0cfa027406b841f078a0f2c7f78085074613c27f7c00906ce3b1a250c01d0036052c0c480a302c2003400182550de2192c34c813d08f61214250818a9fc718e431e867b0e623f8c06b46bb89e2035c3b887a30cf1128600086bb0c721c6c1cf42638266006c00e80a302c2027c006800f0002070c169808b038e0e8c36686d10c96193c378869d027a128423d825501aa062433d80910c721c6c1cd425584aa098c19147358f7e1cf2395c77f0f7e1caa322c7350ac619143c74fed8f461dc27f5c6350ee213c27f4c24b03093f9e7dd818a8ebf1d7c2544fe58b3632827f1c3f308593f8637186e50c961934378869b0646128409e41898006062406a86bf1fbf1dec33e4fd39fa60d6a388c74d0e2118ee31d80049fbb0014321c6450c85192632486c29fb71b0c1af8fd98c921c4a7ebc6390e160d7a334c7a50cd13f561e58f809f57059c7d5818e9f53059c12f8fa91f493f4e388874d0d813f462128fcf86be3f361fa8fcb8e161e94397471d8f2a1c727e4c3491f8f1bf431a86338c6600127e2c6fd0f461b5a7e1c01702f13e960b38fa48d6f192435b4fc19f121cb27c3c0051f0e05e27dac1671f693efe3a687348ec712a41f987631f7b1dec3994fbb89521aec3d2875e9f730fd41158fb78e6a1d3436f4fb583da063a7d9c7a50db13ec60cb818c9f5f059c12f8f9589523e541154fad80a63e3a7d5c6bb0c721b641154fa9831e3e9e7bd86d8844f089c36c86390d7606327d2c25f04553e8e3b184a89f431b5c7cfc7a30d593e767cc8f9b9f2a12a27ccc237045119863d186609f2f3df438e4f958ec61b763bd86dc9f271e5431d4f91866e105c1a94f819f020e82390c74d0e413e3e1cf8f819f021c727c6cf830e353e2e38c8f898f461bf27c3c6ad0f4618ca7c2c75f1f071e943854f818c7a1d863b084a89eff10ec2004f7d8f2a1d827bdc7a50d753de60b3818e9eef0a9c112c16904493dd60b482269ee70f9410484bf0a61) (ReplayFast.packedGroup 6 0x1a6432a864b0e8a1d442538423089a11a453185bd0b8a16fc2b78a5314ca0b6430141c78936126424a823b003e006c00c81c70cf718ac3ad867b1561071e06586d309361254247823b00f2007c00d80a302c200340078a39038e09cc54441c78032003c00680a30036032c03c823b0da6056424c849500221dc40b081c7013e1dc45558331018a091c0e08c6d06fe105c6378c71084e0f2c55a4aab80aa020a2b3c4d1204a16e42b3859e95132aa45118aab15622a84548858508f60bdc2e281370c2240fc34b4a398932058416c8331042a071e1078a1f14720b4c09a869d0c9e1b440e34a6b8a96165a51cca69012229aa33dc4d1071a0cd433d475b8c5618bc56447578ca61d6a369c23b01851a6e2b586028c7b18ac31e467b89a20d9c1c6463d95222a242bd8aa08477032c00e80a3014a0584008800f0032406413e8327065e0a6c14f82950546056424784950932126c31e823b023202f433d869b0af62c7458d831f16311a6e5918b25063e2c8233dcb1716260c7c58a423b803a18f403c80a3001a003c0f8823a8c7b18ac3178b308c733ecc33d440d8c9a1e7212dc4a70d321ecc3a8423b82c2103431c82cf026a1a6434d864b0c9a1bc437283230476096c58f8301161118e656b809115a91036583809116210c7e23a840c855f0abc09a42678f661b3203cc161014a028c00e801b029601e418f80cb02060c9c0ac826714560a84522800f053228c41498a330c5e15ec39e832b057115ee1788ae687f301d440188050015099e195827d02060044007829b053e0a541518acb15ca2b8c57980bd15da15642298267059a2b7c8228ae908fa0fe2133c62f04821b8c32586f10f360c8c13385a4863f1d5c2bd8329064a052c00d8019001e003400880a50146007400f8079203218f450d8a371456030451e904b145a31d451c831f08fa411c52184cf0a861384369431f98ea0064007800d0022006c0b080a5003a052c03c90190c7a286c515857b064a1d5c82580c1147a28e423e8a2d0196000418f82c7146a043c183868d200a18e4048867b1476035c206848b148131d60a5801b0032040c03c90190c7a286c2bd83251006201463a504b8182052c4018805020605ec8228353209631b2822c081028d1d5e00c800f02c2028c00e801b003e052c03c90190c7a28dc065857b14624124802809114760ca45158803209a28b43ab904514851d5e26781850381103622483ed094e10343a887398f661ce2328c6510eae129a824c307209228d2826c57b064a052c00d8019020601e480c863d1436200c4028147209701d4005504985de0c3418a8a3314922cbe3158ae68af7052c00d8019001e003400880a5014600740818079203218f450d857b05c628ac4018805018228f43b88a2d066208745218b2f208e28e463acc75028d411e23e84e70da531d603b800a965f006400d80cb003a28ac50d82e30ee228b408182c7165d15ee0a5801b0032003c0068011014a028c00e801f00f2406431e8a31146e28ac4018a1b208e0b0c19682e705d605145168a470e5228e4824834b147a06142ad81c118ea13442bd5049830a31b2394c48309d21b4e0e583b70da61d64394504782c2028c00d814b00f2006400e90190c7a28c451580cb0662085410e820f145a290c80280911476411631882cd001a003c000848b092e12445208a49147e0c04286904501aa19ec31c868d021e17140e38613207e1b2a822c27f0b0a410e191861520831bbc81fc7bf0f7940263d2867a8c7b006400781610146007400d801f0206052c03c9019019605641878313062e40241778325092a126450f8147206640d43158ae7144a40f431e8a4d0122296281eca7501222a9a31ec3290036003c00c863d038213442ce8e37207716042c28ac29cc3118c730463d8182006c00e80110496409481c859d1cee18f412e8f24a0730ccc813807706a52b9e162827f04460c8c573823aa06f1ecc3715035950a024455e503394e20244549502782d64002512ca6f01222a2a50fca1f01222892808c2411fc30c8c573c6e30f661bc21fcc62f057b104c39c864b04ab1d4425340798296040c065801b003a028c0b0800d001e01e42de825504fa0c9c195815907f228ac14c8293146228cc7f082bd0e790fe61958327053e404415e8ae684ab09541fc9026a05f0ab451a5027801a31ea347c7950d1d0fe600c801b01960fe40a5801f001e00340088161014a007403c9019146e28ac8199027064a0ca481a85bd026603147148329064a106c817860305ae291a81ac5bd0266040c0bd8a2d057e0b4c51a80c5205e40c2819c01900360fe400f801d0266027c008800f018640cc81a82d9146a0ab471350358b7a04cc0628e290206105c15e8473146a04245205033946e28ac099817b0116040c12380c5165e0d2c818c2ad1d8940be1a5841b1472121409e869d0c9e1c9c1db84e10c0e291c2718a43099e150a03cc00d04aa01e463d502d89ba1412815cc6d08360932814c2d3069628e4242813d0d3a193c36881cb09c213a43038a46a04f04cc061502589a216ea811ca470aae2912810c4dd0a05407e1708330a0370854170817b03b53f861678fe09d4b1e7c37245698a9612da1fcc1032036056203cc14b0206032c00d801d01460584006800f00f209f4193832b02b20ae439e82c92022)) (q (ReplayFast.packedGroup 6 0xa2c317869a94cb02340a6816109a2409424885b90aa629ec2be80d30916289453e8591150a18ac18f8a790ad629945414a2d8032003c00680110146006c0e3808b203201e40b08a31145a412453841c189a20cc40e082e7030928b6065816114ee28b48024a6585a211e42df8a398c2217c43de87bf0f5d28b65188a39148a124451f8a65051618bc2458497148229242bf8301145a2ac451a869b858a171434d4ab185ba290e1828330945b0c04145862f042a08745168a43059a14348214a65946228e4522862f146615ec51a8a45146628fc2c18803092e167416e8a65151304fc08e8c77204e328a532c1471b7237fc8138075030928e62689025055f0e3c0c4c41b018d022e045832f064e071c03c801b003a028c0068189055e28ac04681f1149928be2658540855f09f414d829505460abc50ec32f0e8b0c9c0f842af82c20abc046814d160e2b543a28b0e855f2b2c5718af315ca2b84167862f05f20aba3a2c2cf0c5e0aba211c091011e28ba0c4c08b053e404a045c0cb003e006c00e80190312022c0808a54811706240e380790196006c00e80a3014a058404f8011001a003c00c8101145602340a6808f149a022c52c41378a8e12da045c0cb020228744038a2b0116108c06180c515be295c24281370d3a193c39383b709c21d1463682470da206023a2c0c50186287420d8ad70da2292c16987290c0e2992368c20d03c1108e4038c6316ae060c0c0848b048e083452f833118d211ec18a8307061a04dc5338a5314a21a5c2e282610caa1ef4308408b8196040440386d10116015421180c48da30c3452880d309222972045c0cb02022874061874514a60b2409a869d0c9e1b440658101143a030c3a28a53059203143a88a4b0116072c1a584e107751d46106901e8e8b0b6415c4423a0160214129c34b071106260e38079003e006c0518161001a108c0c48a37011a053453a80c314e20c9418a8307061a094a1b0c055001506261b087450846071c065801b0022003400c8b1100aa28e4183812d0916108c3a280c5038e0d8400c800d0022006c0658ab11622015451c8307025a406c1948325014605840078189038231b41bf841708362ba46378c71011e12243a8418988461d1406281c706c2006400680110036032c5588b1100aa28e4183812d061a079480d8325003a028c0078a89193a062463f4a89849605842448a8915d3286c8148a2c9513023c54980d3156928e60658a7715120ca4182830b144a06fc26784d11472327412e8c7e94730dfc1ea84910a4216742558ae904c228e2574cae91fc92c46094812b060e122c53bca7714752b5e16c8a8886c32ac43a28423038e006c008800d001e0064538836086a30ccc107835086c3032c53b8a3b06c22a26245812c86c3027c0628ad705b22b9c81580cb049606ac8128273071a28941b084970b3a2a241308ae984d231f2573c2d906612b7e1a583bc95af1dc45554a778122023c802463d862a0c1c186863c947728ec0468a7695931bc419147458846071c03c801f0036028c0b0800d001e1d141778325159228dc0468a75062a0c1c18682530c79062612e8189011e2a4a564c423156201e4008800d18ce031404f8dd308360d2c80e808a9563108c0614aaf8a521452556c0d315251d1621181c7003e006c3a28a37011a29d4538c20f03e11d1621181c700f2006c008800d001e006406180cb013e03143a28c63048e0cc4634820f18ca09cc12e8a259466023453847458ee21d140454751884e2ad23a2c34b1b5e0e3c12381ab066119ee0e983308847032c00c810086a3287c00542b185b20aea11dc33306a1071e03c80cb0036007405180a502c20044006800f0476071c13e832702b2123c24a849909360ac408c842314ce297c52e8a530c560bdc2e2867b052e0a445318a4f0afe0b1434dc6110d334104191467b94ce18ac52e831f14b629442bd80c1149d108e197832705320a4c150875b03e2058451290330af63ffa158c49b092a123c1958161202628745338a5f14ba18ac23d831f026e296c34b86990caa192c3a28751094e108c226846914c616f42df869b14c9071e11d801b003a071c18982b10cf52a8608b800a8563126415881c7062e0c4c1878309064a08ec03c801f0036028c0b08011001e40cc81e90351ffe18ac2bd8a25092a055c2b3903b0b3a051c0608a239bfe40e46dc4a1f82d606da374c0c1027e328c369c33306a50ac60e383130476006c00e82b10cf72934048849914b10ac60e3823b00f2007c00d80a3001a00643698499062e0c4c187830906520bbc33d425394462ac45508a910c560b2409a86970d32195432586e90de20c8c1428253155a0ac42de85c1155e15b4301467b82c240cc81e90351ffe287c31582c9026a1a6432586f106460a1433d84d10382092c812467b95720244540463d8c7a2ac20e3c23b0196007c00d801d014602940b08011001a003c00c8159091e125424c849b038e045c08c867b1592299c52f8a5d0c560c7c0608a5a95930b8c19880cb041e40f4139820f206a40cc2b3903b027e1674544cca114730974643467b8cf6201c404800a8cf719ec0b08a39041e28947ff857b04e640ca51cc1410661071e24d8495091e08ec03c801b003a02940b08011001a1b4c0e38a1d14ce297c52e862b08f60c7c09b8a5b0d2e) (q (ReplayFast.packedGroup 6 0x59c0e0418f831e190e00286430d8128de0b48a36952b182c3ca87790a2d2a4e25480050c861d92548c35f151f001438587a50c6d2a2e7dd818c9513182c28b47778f4a1dda3b3c7670951299e0b38fe68cd7052c04e80051f2619aa345c0f706fa299c3454a85842e02d23bec515073a1c843be4a8381fe031a540c21f016d29fe17586048a6318c42984a7d8ae2180a53dc4db0a4929e626584cd007d29de19d83df076d19d6253867502a51d2e08685c3044637d21bdc45106760dea355c14f08d21d2c355435389fa0d4a53ac44f019e03ca09ec15d05a6017409e4a738c5a11fc2ad85f494df152419b841907fd29a60be818c94cf1bec38b4a658696031a531c7870cef1d6433b4a6184160fa40544a3d890e28f452d85f494bf0cd41c0834e94bb121c16b85f50272296e3dc869f8eb21a7a52cc545096d295e19a85491efd194e32986aa84c7098c299464d870200f2207c7b50c9a1cec2074045817e011252ac2d7090e294e0ae813c8d8f1e143634a51840e1ca2527c32301ea1bcc342c79f0d091efe3798322803f007c191472982be1ca2373c7bf0dcd096e12d813a949b0a3c2d280f70f421a263ac8688949705ac0054a4989b6147a51ec2d7027919d6350874e8c9f193c33a474b8ca61d2a3bfc77f0d431efc350469b8d361cea51cc6d90f271e943c94a37855a3e5231fc63f00091ae635c823e844f059c1134a3381f203aa512c3331449060e0b58182945f15d4515c0c10ae5289620d835294470e141a747b186921b340bb470582c2082c1f480ad08b60a3c38247839f0a12a23aec75d09511d6e2548f9707391cf632787828e6701c400546c98ca61b22394c0ad0e0b19cc326868501ed1bf67c487088dcb082c1f485328dc71ecc3d846cd8d6a1b0e3a687048d731b9434dc79f0f69195e329868a8cab00e4063463d82f606e231ac4a90dfa159e3d1875c87f301441ce4367857604c21a8c3f5000a1ccc3bd863e863f1ae40e3c7a30cad07067dd818e82fb1b0c7ec835c829b10ec00e40a5823e051a051c4cd0b75022e226862f050a0be42c180798646169c00fc40d0de5007619a83668037006c00e80a3014a0584008800d001e01e40e3808b003e05f40e08a2b029a023c52c8809100e122c24b849114be299c52e80d314a20a5c1488a63149e15fc34d8a53023a0cac80641c1943a070208ec11d00150706149817d0846289451d81c1011a034c2488a7a838305f41498a2505420a640b08a31148a18bc2bd873d084628ec1498a250542124424b8a3f149216742c28a8910060a6419581471b720fe40c2417d853e0a541518a1d02fa058405e81c1011a2c240698491161907062458af315da2bc4248862f063e2bba0bec17d011a023c585417d95c20244575401f8116071c03c801f0036007405180a502c20044006800f0032070480c8a2b14aa02340a6808f149a29640be83510182159a0beca5506a205f42b3ca5b0916124452f831f14b90d463178a630c5618c45338a610a3a084c517417d949e295440380cb092e12445338a5d0c56034c528830d06a20cc4106821302fa292c53082cd0ace298c145857f089a19522b3c567027e31b420d84170b7631c41bf842718dd159e6d78417083636cc2dd842706fe36c21a8c80714aa0b0c17382eb02fa292c31a872914ae0d2c0a08dae8383022c0e3801f0036028c0b0800f003240640e08a37011a023c53a8aa706a20b8c1078331061a2a44069849115510d4631e8a7083830064007800d0022029400d81c70116406403c80cb03820d44047814d02c21b3410782e306620c54183830d0ace1b8c2488abd15462a4c55c858101822acc2298a3909122ada371c2e3041e0cc418a8307061a159c3ad86e3091603045118a9715862b145528abf1582114c81d8a389447034c54a831f1531159e26890250ade159c2dc85530ada12442be8abb157a2a8c55986e98c5a1ba2366c08d0196058453b849114f6030453c848b14fa0c7c316862f15062a042b6902486a3058436687bd1466083c171833105de0c541838a49146a0d445118a450b02030451e8453147212245204a398c5611d42e2879d894e1e743084a238c561344812856f0b72154c2b68a3d0afa291c374c2cb0b8211fc51c435185c6083c1988315149218ac3de8a33147e16142b3859d018228f418f8a411446047c3748351027e0ef2511c2e31446051a516c4a70c2a1e7681f874e8d9b058453b8491147e1b34812856f091615b451e8a41148e18b418f46cd948a18bc2458a41063e030451e41c18032003c0068011014a028c00d81c7011640640b08a2d029a023c0e086cc8dc72ad43de8aac8383083c53281c10f3a12443de86e3152e2b0c317857b154a0b74378c30706611b8e0698a9b0dc60cc418a8307153e2a3c2bf869b09162a62371c28b0c5e0b0c1758323153a1bc42ab864b8c961b8c12041c1841e287c3de8a9314d2070455c862f0af62a8c16e833094d30c541838abd165e2a8a532ca8b09222a340698a870f7b0c34538479d841e287c2689025038212442dc8545062a0c342cf46cd811a032c53b8a6f011a05340b08a651502124453d80d3144a1134145862f0916125c53e8a850afe1a6c5398ab1042a08745348a7f059a195619186ef0de21bcc32a864b0c9a1ef4366879d0c2a072c29485a68d37) (ReplayFast.packedGroup 6 0x292a869c3c907394346212835e955b2ab47ba50cf86d20d92866c2cb0be21b8c56450cb87520d241cf90c9880611741ff50c789a215da862c25f0319430e18482b8a18309a40c650bf883e100c1fe50bd8386061411683a309d242ee36984030ac542e6238904ca16f09a465a50b5857217a2859c261045542c619b8360a15f18fc3488110a15b41b42f050ab86ee1322854c5a309913fa60b58fe8a14f102c2b150a584be3dd2851c5a30abd42861d783a918fd427e1168182a08f097c0c68191208d42760d88182a1371e5c35f5047a08e060a84cc0f9018d425e0c8824f031942560e18180a12703e401e509186e22fd2847c42506b91a6634c8612a11b0de4632508b8e3a0e7a844c2430305421e201845d07e542160d8838309ad420e1f8908186d241fe20f8364a0fb107c1af507b86d208ea83cc3a9069141de235904ca0eb18ec7e3871d15bd3f167e28228a0e71b7431f50718bce41be24685e0a0db0b94303506b852e16da53ad06b010909ee1e58a7484f309ec193827894eb29d41ad506b85ce0772834c10d0139419e20f835ca0cb11ac219904ca0c706840c6506186fe0d3a82fc54f20bb105c23583fe95bf0da456f505b84d2097c65a505984be2f6282bc4170475415626b84d3054216da829c1b50b6d41467f6875ca09f10541fe504d8a9e1002585c13f1476031406482b5056e2c2a7e3cfc70689412e1e590498e220d7a823c22d1ee941161d090439ffa0fca579c4df15e5410629484c69633118c58c503d84c23f6281dc385047540e620183f29f173e2c1a25035870208ea2f2c37f06c5178e2f284ab0bc52c8e0ca8b22a0671e0c815c3c906bd40a61e48358a03f003c7ee501d84d23de280cc6a906453e367c683a08dd71aa4375500586fe0d927ffc78306b93f9e1d4875a9fcb005c0078c129fb308dc7ba4fd584ea3f0e14a80e89f730da47d9c40304753ec62c584c103193e861b7835c95cb162c2c3862b05fa2b943094f9981f201027cbc37917e13e562d18560958b2b142544f9387960e747c6835e9f0b0d3c369836908063dfe1ae8f7d9f960fc27b9c0db1bff3f7c31f4db981f200ea6d8c0111fb931d67ee8c718dbe3dd2637c2b518dd17e62a384df0bd2179c30f85f9066131be15b833098d3091c0c24c678c3a147a3cdc79b0dc617c2632c3a900220d12034c0a100d1318e116822896af0da41ae4b4186e20d7256fcadf06c52cc622e8a3a965f068c591c00f02e92c861d08b1f883e2c761e2801c9637118c1b18365078a107c58cc3a11ffa1e5258bc3f1162b3edc7ba4b13878a0d8a588c3a308060d32587c0a1001a18ec3318068961b3e840bc4b0b85360cc2584c01302e92c1e02a900095e70ccc09b4af18ebe2bbe3c9858a95db137c19a8a3c95d70b6c0f04ae981f20312572c6510f8d13ae2f5852709d52b8e09f808895c30cd40b5836095bf0f141ce4ac59f7e0fc253bcf8d073929d61ce836907460d3a52ecffd073d29362ad8228947b05ac09b4a3b80aa2b123d9c33506c11e961d7839c8f471b84391479f8c12161a3cac46307e91e361e5835e8f171cf42534785806a02da3bdc58d07ea182422e85e88d171164345456782ca159a355c15b0d551dce0ae8a3c8ee318bc526476b82ba2972211c42314750d4e199835286f70f7c1bd475982be29d23a6c47d14ed1d0614c87708b5318bc2d445a78c5e169a09dc15d027504e60ae8138826b057409a46118c561842309c62b0c251836315860c8c1f18ac30740a782c2029a2d2c62f0b4905d60b2817482f305940bc417782ca05da056c161015902a60b080a88a5b18c429645338c6214ca07bc15f01ed03ce0af80f281e3057c07840f582be03d22f8c62d0be117d631685f48bdf18b42f745f38c5a17ca297c6310a5d1bb63ac87408d531d6435440058dda0012370c6ed0dc11a5637686948cff1bb433f465f8dda197a349c74d0d2519963a686648cbb1d3432e47278f0a1c9a36ac7850da91cfe3cf873e8e771e7c39d47158f3e1c523a3c7b30e8d1c963d987248ed31dec3c646918ef61a423b2c7950ee5198e3ca86628eab1e943b546598f4a19623a9c7a30f151d3e3d1876889531d9425444a78eaa129a37bc753094d1bd63a784a686471bdc19146478dea0c8a002c647000918de31b8004829f056c0a7415182b60542055c16101552b5e0b48f98845305a4114418d82ce06320c5c1670315054e0ad815294e70b445394a6182c22982372c6310dc92b5614c901c869f0ccc1a743fd866e0ff21fdc33707f52b2e3188f72869b0ccc1a64365866a0d921b1c33506c50ffe19b83fe88030cdc200418182d606020bfc16b02fd06160b5818494470ccc511475785ce4112379c1a506461bcc362c79f0d891be619184a70eae1be2562c13f025d1bbe37783228df70c8c37d86f89583059c7d84ab3884a2aca3bcc4a91efa1de20fbc1ed1cf107d60fa832903ed19ae027866a957f014c55ec3a91f1d2aee0288fd494d3059c5344ab9846e2d0255bc1691f712ace2308fce955b3e0c36c4aa9849e107c54f466f8e9a19ba553c42b06bd2a962d1858a95470d7c2c5870f0f2f1dec3cb47a982ca3f0a385c77b0f5108ae0b4822a8d5b1e94385835a8acf05e425485670d591ec60b287b0953f3f6c7bc4a9d9fa63de254dc7950ef12a660b48f948383)))) (q (q (ReplayFast.packedGroup 6 0x407e0b2901e9f2701447c9477385ae1dca3b8c15f0ee1413e2a4904ea497082c92546e783fe1b9a8f6c29323d9481e0b5920680d30034034522f89be15a209dc2d502751dae316876aa3ef0fa491741bd890e47da0ddc1bd065e06ea901c4df2405478622d91e0a2cf136c8b3516b89b645aa8bcc05322f13f8e2a58fe2a2fb152c8be40a38542028a92cc2a30b7545de8bb84c8a4af117420f8400a4ab00441bc8346a4a70ba430252518a6a1352927c36f22694936194832f04e5492e1f480a914c648ba924ca9b0d79491e10681f0a48b075c0c0524383fe14c2920c2c504fe191a373c50f0a6109b6180844f01a216140c380f504da1b9c340523f888a0d92527c45b051e293a91ec4870be948ee2a784b684c7082c1f48262a47311e42f7478b87d21e2c372523789b6296291acfa70319191611b864507e1173e2e7867ca4670f147c0523189b614d42904ff18a9a3fc2917c20b0a5d48b6305858c8d3b1a74056522b83620602914c5ab09a5489e2d584d4a33346641cf4079851e116c03c479b8f3616a2135c6ef0dce09aa912c6f724471cfc2175019819a0a0c80c8152a053486c389835a94ef0f2411d86d306d20e8c53b9028a15f057c0ad842701ad3ffe0ae815b215d2e06347811096a70dbc7ff4b4f97022d4c0cb8b4e970306540d18b80876f004c00b83b6a443010405b521f842e02e290ec04f0009486e0b380049633014c58c521985d2485e10681daa42b152c26e85e8a4271a3c08a521189ba151c2fb85e6a317075c8f983b90a06462c282520f87020d92906c7230741482e36d873104520fcc116920988060322903c1df11a946562058f948ccf0c140c2919503050196024800d0142026c3338064955f1d8454d8aaea40b0bd415986eb02a13f5e7eb872e9613071458452038c2e147a900c2a704512ade2148ab6a31f00048c751ff884e097455b51fd86d2064426c4b0d961a08a28fdc5ab0ae941462f690508d2f04e40a786a10d2d444600b9110a3f303cc3dfc6850f7d47de16b85f08ce710343395073a0e608aa8fac3790b460d1c3b684c8a3e7075c0c251f187060d8a0f1ca850075077e0ef832d03c547be1e58a90a3db0a440c151eb84160fa429851e9811a0bfc0a951e786660cd41c351e5874a0e9c37b51e3866617dc1dd51e1851e1692232c46507e5477e239848b086600728eec1d5039e0cc233dc1cd0cf53f061f88fc1068d29f61728a7c8edb1b0c3b651db875632228ecc07b0185475e0e3802ca3ab109c1f851d3827e04a28e8c38f06c947268e48f2d879a0f2c79651cf8806031a8e6c24302fd472e2ab8d7ea393343c1e48d06a38f05a40b38e74a38b126409551c386de0d128c7c40b231d47062f185e90a8e181a8dfc51f0a4a46f61098542a3770a5413951b98bda158a822c461208946de32c86ff068d46d60c28299030146ce12191b08ccf198433351b1835a060a8d7cf2b06e23c8a8d6c7090e9e41028d5c44501d546a62dd8598a34f0a7406351a588c2466a8d1c4350801468624584910801467e1b78346a33b0f341d0519b874246667fe83f4a32f0ef42815195852646428c9c499093614928c8c21505b60cc28c7c3491f820fca8c6c4271f9d462e17284f714fa1b4a8c4c2e50c05461e28d82130a81461620b918387fa460624483fea2ff03741af867f0e2545f630b8596a2f7093c075517988ce0e828bbcf7b1f060d742c1818ca1df059c12e90ee8b27164c835517589be04da812c43d0a9a0ff252dc2a1204904ee243806309d204ec52d85f2a2e70814297517185d213f4302476f834213243b7818c828b0514061516f888a00728b6c3b9069d45ae29a916722d30c5428f51678a6a148a8b2c089010a458e10b80b6a2c3032406282c18536040215fc2bf064a0b024b2c84f138204244b24afd8296098457e515f80923f728aec6c30f1d456e3708228a2b3005c1a386cd02ed455e0c881828f3b0c0c3ce51558606184a8a9c3030df1451e8a38348a2a31d7c3aa9040a29f40fc309514d82420ae28a5c7b922931a7c09c469d8c9e1a728a3c1650c692a2e0b38a8aa28b06840c5514384ba3dd2889c04f2225450621d8400a27f19a404d513d832e299a89dc41d018d44e623183f2a26f014c1d05135802e0d123bcc779151144ce2058346a2633e8c897c6dd1ee944b602a8ae2a25704fc06447a99f3e1ea2894c13f0255449e20c83fc8d5b0f2c35683f8a24b106c11d4b1b80a62c6a578c26115e1448e023800a84b70574169806304b5414682884f0a243005c1a4511f832e062a88ecfc107e143d687a82288edf19243b7511b8dc22b5a84fc191213d446626d84b6a22f059400b91089efb3df41af51158b46161a889c14b013944461a286cd02f1443e388835aa21b1c2c2e6510b83da062a884c635068d441e45f88c50a1a226a882c9170a162442881c16b096d44063718254a1ff1b945318a60a1fb11841fa50fb8202031a2c5c41f0b1543e612e8a9880d3012403450f7802e05d2587c049161d43d67db83f2a1e71abc7bd818ca1e31d5426450ef8c860632876c39d0d5b1ab438d50eb8e7a1f12874c2970b71439e05a80b304360102872c14705c6031a871c2e703c14386109853ea1bf14a482884eea1bb153c23883fe951f2a3c1ad50db86d2135a86cc30d21af0a5413a50d5866a) (ReplayFast.packedGroup 6 0x4e96029816982d22a4a9d1c2db05714e862fb85de831f05a40c7539f809e33729cec0ef2737100c11680c6a6c309749b05399802e386a941c22d25054e5e804872f07e94e560b5900e8007118c0014c7582d231d2932c40b046e15841f892651ee9499e20f9266a72708b406453918922167a9c7c14b111947ee2a291faa6b34d6486d502d8bee40b29c6c53509a54e2e1b78ecaa71317dc28053878e1e1c4c36e90478c92411a8abc42522ad436e7c18f7b06b6436c0c5538586520ae27e0c0171f814e0e1258578a6ab151c9aa5381895249e45494003800600043b183411f1d4dfe125909ca2af4a641f8872f0e6e3dec370915721493fbe7f782b2a6fb15942805157845a088c8ab5299884a4a647d2537b809a32329bcc15b02be03522e4c62b0c5a17229bbc4d926eb087429f53739c6e3c3c8f98c98a6e31a840a9536f8a8a16ac2b953238dba1c2c11493230b952ade1308ab6a69f118c0298763269e3e3a9b6c3c915654dae2fb84fea6d3118c89b53679f6a33029b2c21b016d4d8e29a84d6a36315d48d885b8a1b7064486d5361a3e649149afc22d0322089a9aec29304e94d6e020803d043606e258bc26108522c5a9acc5270a294d5e2a3900ea6ab17dc2bc535384be3ed29a8c3ab1909119615684651f6e3e92919c4a91f7e48ca9a7c341152548ce3ca846300a648ca08ac14b02294d361568efea087118c821921c8ee3116c3b8507382d241ca9a5c2ad1e214ac602892b09643102c980435182d200141a8872316414d2611692c70aed420e2059082a68f064492247358e6a10c2919c41f2466007257ad25d15e94d162058762a4ab1b0c92a5343803e16929a0cd5104c23a1299fc2291eea0ab46b9825d1d0d4c9e1309326a477137c91d533d84ba09847595305809e052c982863ea677125c2cb533988524a64859533780a23372999c54526654cd626885b88f9318540a986538ca61f22999c5ab0aed4cc61e2916ea65f16ac2cb532b88ce0e7a929c5ab030a494c2ba5157a2ae06327ddc1691f764caa996c05119ed4cae12e9131213e0632994c573053a16e2965c16725954c9e6a0825d1b994c8e2f59322a64b0ab471c5323845a15e2990c5a10ae9063e12e818e8c8705940cb8642949f18bc52752bb876a071495d4c7584ba31d298fc1ed01394c760578330a0e7097483946438c86442a56fc6c30e422b7c89a52d9a5b208aa93cc0010d863efc93c8348a6370ca40ee531980a6376a380c70106914c5e1e68f80a62b10fc989c3d300394c46360818ca61f0ba42f0530d88163b42985c3cd0ef94c2600b8e26a60f118c55f53058d220452981c30d03e12bc62d1842915e14c0639b87072107420c1a352ff84ba3ed2947c2ad1de548b6130922ca43b014c9474a5d87522972906c0530796487490652fd852e16ea7c6c3cb1f1a1e3297dc427152612a43888fbf21164be61cb83f4a5ef107c3c652f59ae635b47f18d70a5e7105c73d52f1879619aa58cc3cb16314bbe2058ac4a5db0dbc9594a5d80a6118c52e840b227141f61e2907ca5d7185c2f452e9881647527e5d2b31f964752973cc6b002a38a2972c21b01694b8e05a803aa5c301240024acb959606943648788a5bf0ed48e1519f8816467a96ece7f038a31ea7d3d1431f4e473296dc66901314b6608a86930dbd4b5e215826122fd4b561e781ed0cd54b4e07780d4a5a30a9c54c52cf8c6a470a966c25d21e706548798176a597013c54952c9809e422c0a592c8a58f168426451cd832e4b1a0d6c1ad23994b267fc8098a58f09740c6511da23a4482962c0d701ba0a0c07b52c384be29a27e6c4271f9a4aca820c19720814b061b78c08a57f0a640dc52bd9c82068470e5275834649d28d6d1ad06b54aee25487610eba1b0c3b28f9f226a13bc25f90f6a5730ab492f52b786e20d6a95ac2110661422e213835e9faf109c7eb91d48e03422c38052b3884e0d72958c05319814abe0cb8195178d4ab609f80c4a55745742b052a98432087c04352a787e233da952c0b701054a8e17081dca543093417180c4822704cc089529f85b20932948c0172521454e0ad9152a53b17b42e546b182f213c43b286b0a537429494ccfb707e14a5e389835ca52b0eec044526d8b462bc259dc16524d92bde30b85de95eb1c1c1a34a8796762bd40678a86951b4a5457b80cd15194a5606980d11461343e68782371a4d4a4e10880b6a25f05dc89786b283b307640e88330a5233e7c7c4875302ee0d1c2608560a51f118c1cf528782ca1d9c00b9286a51b1094562528b87520e6284dc19721354a2607f8040a50f014c002509b84d2063484d8aa4a50b08dc852528381de031a940c41f07f949fe0e3927d8e120d7237ec3470dfa0d7293dc38306c949e61ca83f2a28708dc8a15277a0860e7a93ac1770ab21322939c23702ed49c61d49146a4df486c3b3526d802e2a4a935c24f083e3f8a884c36f221149a62308762a4cf093c2cd5265883e093c2d0859aa4c708dc67f5261842607c213dc05104f5454e3159152a033057c80c51f5802247d2898c16922612bc60b48af08f1718c43c54a4f82be293a131c16104c501e60af807886a305a41a851ef80a247ba92fc1651f391e760ad879c84b7121412d468b82be1a2a920c2f1248109b6140826ca4bb05a490e5147802e451a92dc1651f45)) (q (ReplayFast.packedGroup 6 0x5ac70d8e751d060dcc1b48397083e1b5c73d8017046e0d1c38387030dc21da42b18fcb15ae0e5c1fb85eb1cea05ac70d8e83046e12cc25782a70bce3a1c2e18965125d3f2e1cb84b3230125961538e750966001c25780c107ee04bc2f3917a8daf102c7e0439786e60da40b58e1b1d0639d411b83971cee005c36b8e7b08163f041a387070e061b847de876912ca158236bc16b0dae386c1cb8e77002e0dcc1b48e831cea08dc25983fd0802100c05f846b068e123c236870701d236f4370933e8daf05ac70d83971cee005c1b983691d0639d411b84b3125a1b5c20183470e0e1c0c3708fbd0ed215842d089651cf6100424689390b2e15fc742496582d6386c73a8237096649947ba85831d091b5e73a816b1c3608dc25983fd1252102c73d4397872e1b5c73a84b307fa39ec0b58e1b1d0608dc4b2892d0916123c00e8e79084e35440768f9b849e44c24b2c3970dae12cc1fe8e7b02d625941268291053a0a6c7cd80eb0b3635442148e8492cb12cc00384af05c60b9416c848d091e178409484728daf12cc1fe8e7b1cea05ac70d8e83046e001c25789651f9624bc36b824d05c60b9416c812f0bce25a48bdcdbd055a3a1a36bce7509660a4414e829b01d61b5c4a84fcb87da3f2a4b2ce7502d6386c7418237096624a44b2824d05220a7414d80eb0dae252a4b2c00705c60b6409789651b793f2e73a816b1c363a0c11b8007125a3e6c12682e305b221440978967021236f27cdce7509660a4414e829b129a03ac36bc59b26810e5e74181630dae093c7cd83968daf0dcc36b83811cf2100c1b48a331aa23f2c97946d786e60d2c73a816b1c363a0c11b84b3000e303c0078ad50dae0e5c127917b2682167c56b849b0c3212341538131267e36f28bdc0ed01d6126424780bf1f2b2494497839112412b56201816b1c363a0c73a8237000e12bc7cf875302f2158c0e185eb0a0a39fc27481c5124231ec0608088872f39d40b58fd91c350dce0b58e1b1d0639d411b84b306e6247456a8c0f072e0d944968e79277a0dc473b823b08063e521cbc16b1c362b54607800f1cea3a0c11b837302c612442448925125e0e5c5494ad586e639d40b58e1b1d0608dc56a849106c6249473c83cb19b92b5656a8e770476100c1b9816b1c363a0c73a823709660d944968e79277a3e5681e8e7b084e10946a88e85278e093c7ba86d70ea615842d0933a95ab0dcc0b58e1b1d0639d411b84b315aa0d9473c93bd1f2a39ec81ec48b08013e5656a83651cf20dcc73a816b1c363a0c11b892d002e109c6a88a3301f2093c0208191225d2b5673a816b1c363a0c11b837315aa24a419c841d1cea05ac70d8e83046e0dcc56a892907ee24bc7ca804103221ec41c8849112493e5673a816b1c363a0c11b80f9086a09e49a0891895ab3a0c25984030816460c73d437386e639e43c8c3650d6712441b1437382d60dcc73e8f95049a0cb470d8e831cea08dc3598a1f09b2168456a8e770476100c05f84170ac239ec3c787911f7e1b848ea83f11eea354420f917a95ab0dcc73e8f950d6605ac126832d143e13642d08e1b181e003c1718e831cea08dc1b88ad5018a100c95583469f2b0a6414e84d895ab05ac1b98e7d1d060a6c05f824d12fa0cb42058a1f1cf613642db902505811ace74186b315aa39da359c16b1c3639d411b823b080602fc20b80411cf606447ca81770d6a1acc7df86dd07e2107c9e24f95869e0e8c0b1800119ba0f2c3ad4ad582d60dcc73e8e1b1d0639d411b84b3002e2b5414d80f9017e40f47cf875302ee064426c85a10b6e15842058f951cf540f673a8d5102d6386c74184b30dae1cb4974903d1cf63a147cac43507f92b560b58e1b002e0dcc73e8e831cea08dc257804103222b540da8177049a1ad417182e50d860314201834907464eec2828e7e86e73a0c259929106c639e41b9823b1cee0dbc4be840b1cf60ff420f927d1cea05ac70d8e83046e4a441b18e7906e608ec73b836f123a005c9e184af1f3e3e240bb8179249e06440e183a327764efa1b9d29106c639e49e184b91cea05ac70d8e83046e100c95f891d277a0dd41b98e7502d6386c11b816309261254244893910da24bc3ae87530ac63e542df84790f394f0e25c816b1c3606ec6078377034622aa9dec91d124a0d5c496529182d6386c7418e75046e12cc24892911cee08ec20193bd0ea615847ca85a126763a129ded2911cee08ec24893bd1cf20f1425c8e7502d6386c74182370dae4f0c1bb8c0f257e4f1449653c7893203b29e2ce7502d6386c11b84171cf6109c7ba93c11aa14afe0b580bf007a010410d92bea52312449de8e79078a3a0c1b7929127871c241ad53c1849e28ca948c16b1c36005c73a823709663e24948919f08060ff473d53bf808239fc14d850505ca09329dec49106c9319631a8c64a7770e8c1a783a91ced4ee6094848f025d4ede76f81ed1ced4ed648888c909ca24529d9c1ed1d9d02760a4809ca763092c0c153af827e4a92534c371032a29a298bc051262d406617d90189f1b01447c652d582ce4b5296fc01525bd1e2e0b0878a84c718c4131479d8c561e723b9c62d0ee51ec600b87b08dcf0f6c3735011833a066480853ad83da226a9d5c29b0499036e06d92831ee94ea609f80c2a74b03bc8e7400380064e929afc18526be06029d3c0151919) (q (ReplayFast.packedGroup 6 0x106473b8e7b050239d423780031b790a061b9816b1c3612cc1ca839908060fdc20d84191cee39ec2308e87050208b42ba85f724e239fa140c4af05020fdc1b98399083239ec2308e871cea05ac70d841b1cee005c1ca84b30c8e15d42f380c1054e161c586464785020fdc1b98399083239ec2308e87083639dc2b885f70f5624822c3c16b1c36001c25781c30112141496e43f7872a0a044ce8399095e0dcc259841b1cee0eac1d48c7b1cfe0fdc74385f7242215d428285df048a0c2c0ec43f786e60e6420c8e7b0806058c9344399872a0a041b984b30da615cc2bb8e7705ca0e641d583a918f639fc2fb83f71476259418482ba87ef0a0425983ff1cf60dcc1ca85730da639dc1cc83a91cfe17dc74384610c8e39d21ccc16b1c360a043698e77002e12cc1ca83730aee08b42b985eb07fe39ec4ce846108c63a1c6de85f71cfe1ac40e181c5225a31ea1cac28106e639d40b58e1b072a0da41cc86d31cee161c116856d0d1226744d1913507ee3f12344c587053a0dcc2b6828107321b4c73b8395095e0eac1d48c7b1cfe141427f81d1099615041c393150b71161e259839907fe39ec14086d31cee0dcc73a85790b0e0eac1d48c7b1cfe17dc74384612256191e6de82bf0d11161e259839907fe39ec140899d08c2118c74387a71b790e6614083730aa639d40b58e1b080615ac2b78399133a268c49083f708f208bc11989610836106473b8e7b223a118423185f11b7a1ed43dc86850d3e04e442380bd023220643ac887a87330dcc2b58403072a0da4257828102d6386c20d84191cee39ec1d583a918f639fc7e0850509fe107c0e884cb0a824c4c1c3439586e60e545378e7a872b0e5420f8281069e39dc2d084af06e639d425983991d0a1c0c23084631d0e36f432383f10806161c2fb87a70f570ea473f45878af2177c2f3822d0c120a9c2c38a3904511e9e1b9816b1c3615b42fb912b1cfe31ec0e292068c8f058c3234703872a107c0b58e1b05020d3c73b8017095e0dcc2a983f5133a2614396833b07560ea47cf89c118f639fc2b5850513ca070c0ba87730322215403d803f0fe600946074399872a107c0b1839907ea191e7df84a887330dcc2d58e7d072a163c0b58e1b05020d3c73b84af0966058c23084631d0e36f42ef85f70ad615b473f92bb225631ea1cac16b1c360a041a78e77002e0dcc259816308020d9473d8e7907323a142d58e7d06de26144ba839515250e660b184251302266419d8ac4850312cc14084011cf60e647428647050212cc2008e7b073219fc73a8007095e03b4074829504ea0c4418281310bd236f474384630d130ab44b446478932007466e8e79079610944d54645861e09d21ccc4b305020e642cf824f1cea12bc32292d10bd119161b984b305020e642cb85ad0b56167c32284011cf605ac70d8e8708c227942b5856d22e224bc472816f1176031c0dd81b901f249321ccc64509660a042008e7b0746182430c8e870c8e11843d5872107320f1400e8e790792188c740464788c2171a322ce750966001c25785eb0c8a0a9c1fb85e71d0e0ab42e08dbd13ce126c09846458bd612cc14084011cf612bc32385e70c8a25a2323c5eb0c8e3a1c34485eb0c8e3a1c25984af0bbe0c2c14083730e061e9c13a8291052e15d23d3c49b01d91c0e2f586471d0e12cc25786190bbd1a2625984af0bbe0a042008e7b0c3219fe6a88e751d0a09e49a0867e8c8f12cc14084011cf639d400385bd057e191c09582dd05760c2c182859f01da3a149a08d510cff10a44a646478b7a0afc73a84b30502100473d837306120aec19582d90af2100c0aa849b1aa209cc2cf93391d0918d615f82f185760c240954281883e0e8c1b98e7502d6386c25987030f4e39ec140822d224a39dc88e8403019215e424983bb077a18d49088a3b22f60bc231ac3bb077a17dc09f82be85e312cc2578ad512d10a0638183730502449473b428182c61d9c38183a30f4e39ec73a841f02d6386c88e8405002e2df45bf80070cfe1adc370817902ee08a47ba8201054e0b1c17882810646191c34486c70c6a3e746a880031b7a04c40a492c5004e035a7cec19102d6386c7ce81a31f32303a7cec1a506e2110473c463582c618d41a247a794de0dca381c41f074605ac70d83690f4e100c1a58e7722421bfc3818f831f7a0fc473d84331f951e9e2578493083e0dcc73a84b307fe39ec3d385790bbe08b4743846107ea279c4f287370b82456a3d3c007092a107c1d185eb1f3a3a1c23083f513c21cc46de87a702620a9c2e54f9d892a107c1d183730bee0efc4f089651b7927863ca8ffd24392596003912886e739d40b58e1b02c63a0c1b98f9c872f124c2ef437386e60e5c2448e7502d6386c7418237096612bc1538965125e493c4f285e70aaa3a1c4f085c1053a279c2c785b6a49f0b943019181892617a24b2c2a7072e12244b28e7b096612bc2498ad58bd219162308e8687ef0a9c25984af0bd60fda1b9c39706e6122473a89651cf6107c741816b1c3612cc25783f10c8a270439b85eb0dc22b5c15383f78b86179c743437392ca39ec1fb8e77072e107c1b9836902d6386c201834b07e21cbc3968f8315aa003c60783811f970d7473c496587ee39dc1cb84b3082e46021fbc373072e107c1b48e8302d6386c25986d71cf60fdc201918087ef) (ReplayFast.packedGroup 6 0x1b0c7df83f1083e10945c48365241e0da41a38b868d27029412581850cf205fc06c8b6501f22a142e146798cf22e0a347c15f02c2056c4ff87cd06c22d9c2478463141519e606c8b6501f205fc2e180a516ba18e41878275048a0a4c06380c30306010420d813f16ea0da45c38b67002e2bd231cc15f02ba056c401880515a2286a2e1c15f02c2056c4ff803b0b6b0c3c9ae417f814a03645b28075171a057c0b0824f04de09c48e38b8301f205fc5ba85b5024a281c2e1841b1f390496057812504920cc22e1c15f02c21f2c3e6800b06c2011c75a8b668b6b03e40bf8b7516b2004c2da822d1eea1b7c8af8b5c8b6b03e40bf8b7516b2004c06380c308362e1c173833105d647ec0dc92e285cf03e40618b5902be05840ad832d161a0b9c10d87cb13fe1f3455042e780820da41a38b5d25c21c1a0bfc24b1fd2060c06191dd0cf6048e10a90e2814b2e5406c8b6500ea2e34091840308162e1c07c80c7018a0ccc14882e320762e3c0528b9904e2093419881a90076039610b8180814b03e40af816102b615f42da85a3148a283441580e500162b0c03780a507da2b1a0b3cb810e61048e5ca80d916ca057c0b0815b170603e4091822d046e030c5ba817f100a27fc525816700de02d20bfc0d916ca2e545c180f9024608b4061823716ea47b418782e7007606a40bf42e78186059c0bfc2e70661059e10b821b02fd04960a2931c824703645b2824f170601d45c680f916fa3dd436f8fbf07e20fcc20f80e9049e2e0c7ba86d90cd2057c0ae816102b6048c40087ff0016011c5ae8099078a00741e58b888247093c5c18f750dba059c091813f022e2d745ac80490c7e00540098b87204e2dd2091c46316cd036603a8b8d049e048c023812501b237fc9bc40d981b22e1c00a8b5900aa06b65b38003170504960b38b7c81b303645c490af084e3f7c3878b57215e40243978fb323a903660af815b070241fc06c90090e5e3ecc1f84123849e2df40918b9517064de480486d91eea450c116812516e9048e127937920121b64091822d1eea2e0a091c24f00ea2e349bc90090e5e1b640658b83024608ac06480c3054e100c20d80ff07e62e1c139845d00060c3c0968b668247093c03a8b8d26f24024397815f02b6048c0d68403017a0fc48ea841f1712402c00e8499100506b603a8b8d049e2df49bc90090db208ac15380cb249a09e433c874f150609cc187813116ce000c1568b871736449490885f9266604941b48b9117262e3c8208b74824711741fa841f084e2e24087c48b003901d65c1812300ea2dd411b86b1172901d6127810f00ea2d94092c18303222df49bc8fdf0d7e063203ac123021e2e0c8e3833701f2031c061841708322e1c5ca823716ea292c09285c3061e0b9c0a3806f00ea00ec0d681a906610b9e17381848b87030c063815f02c2056c4ff80e900de164c58682eb1599049609f811716b22d740748015083e10ec8f78b888247093c5c1810f066e057c0b0815b0c722d9407c880f018628c4501800b00de045c02b410f845a2e0c19b815f02ba056c127810f0d1e1a4c06087ff143618e45b2800b01ca048c09290b91442289c5cd8a7d0b8628a2349c24f1706043c3478291045a43740628b9b05c61a4c31c8b648d27031486e815f02b64094349864510051a4e09f833702be056c005811d022e029451a8a4114de170c3018a468c73057c0ad86388d1f08b40af815b01f218e45b2410f845a2e0c0ae815b049e2d9c08780bf01761a4c22e868f1e9e0442347c68f0db63dd2349cb67170605740ad83ff07f6153c24a82bf17360ab4567410f97062d9c116815f02ba056c1278ad314363d3c24a8f750dbe1a4c0878111055a11748268b9a95a72e0c19b80c105c640347d68147091e057c0b0815b10062b4a7d6cb6702be056c1ff83fb0a9e12548178b9a9f3b005c5c34ad393fe2b46037800a959b05740ad8f9d017a2b34569855715a13e760af815b204628c27a7c04f16b93ad62318ffe8f0705941b7878306b5398617f815094870a445214df98bee1374837921098cf1e4c7bd8f83084a097c7d8908e962b1974361802f274a0d1a0f1c0f903c51ac620c86b10a9212241fe46399eea18e406a4b0d828e030a546c42525852a1e5468a86822b013c08a4ad595aa2bde23184671e9d2b5670084611bf12afe55f8dbb08c236ca55fc4671cc12a3e5478eb508ce3712547c46108c6373a51cc429272e03723d5c2c5050e1bba3d3c0f901d11c0e10f80b48d6315241ff4689861a19fe10983308c8f0f4c6334587802e059488443f78a6a140c27f82e90c050dce26f8af685030ddc547416386e60a04244816287331b4c1c341639cea12cc1fe8e7b02c60a0422e848b091e007473c83f71d0a19fc212839901d90fde140848d1cea12cc0b18f9b0b3d0e661fa824f16290e564d1920709ca26820b1c395073239dc116828108ba12cc0b1848906e60ff4239876122561c7463d83c1809a0eac1cf4373850211741b98163080610643b18e7a87330e54116828108ba0dcc2598163083615e406486d314fe0e8c1dc8c7b009a3e3a1cac28108ba058c1ca83991cee1b4c1d1846f1f5a36f21ccc3991b7a0dcc259822d072a15e42fb8e7f050211740b18abe87330ce41b984b3045a0e542bc85f71cfe15dc89583c107521e9a1cac3730836))))) (q (q (q (ReplayFast.packedGroup 6 0x3f9c1ad534582d638dc0b1801d241e40141e98c2f03763c540fa8d01032a4eb298bc16b1c6e005c839935d1dfa4ce41b481630eba3e2489a83ab19324c5c778801d1ee6122c24c89651bc14c5e3af8f831f020e4c1ad5073883e3b4c9ae8efd26720da40b1848920e6118c3ca872f1f060d747788441262d41ce24a8489083e3b4c99c836902c6001c6f08131054e34040289345000a41cc3898d7106ba1104778534582d638dc0099344a6bb12cc8c28ee302d638dc00b933906d212a436183470806460a99ccd0100a24ce41e2816b1c6e2cec771834f269f0e8c3ad534592ca32629a0c4af01d243640768525052a0c4413a533986c63bc499c83cb1a014cfe4a68357127d4ce61b18ef1263a3c540b181f5120607b4680531d895e4c744d7933f2672149299fc4b30c3a124c78e840108c23bf299cc1e5263a26bc2848ed302c612bc28f89bb04264ce420f8495153e21fc12c825d0c2a35c43e384370d523bf4231814ea673127418981f0a63b12bc2468489091e14944d590d910fe09e46b880d3128d4c5e13c8d7104ba2542989c3b90da54c467f3835ca1b303a486c80eca30712cc8c15307896610cc982d03d00394bee0b580190046008448e889f25e713440dd46cd802e05e4366834693e727cc4e48559126d4bc60038969020e170a977c8bf118212ec45552eb842a287a970c2df05754b3e4b9851111f14afe003816b03be0b6c95f52c589c207141d79206a587005c83c52bf810a085c0ee52bb9d9a08dc78652ab82d6085495552b582d64aae16d81daa52f0a7c0038089010a08540198a1ea5230ba40b584f90432077231ac0070c694a36981890ca4fb118c77f527788c2375a937c00705b218d21bdc35706f531b61d48c6c92c305ac4b089a70b823c4464d81c51c711e6e0cb879aa4d30ea4645526591aa0cec46e524f909e0cec42352378072287a02fc05d00be2352919c4af02d6077c27f821903b5305e1d58edc96e7305c624825f186d2d3625c816b00ea2d3c5b981a11699487e10580aa80e303e40f180710075450600480071fd53fde80e814b1fed311e09582dd057505360a6848b228130266238c09046e30da906c54b09be4baa8f7c4152305471e19b854f201d1cce19a816b245606c439991a5870600fa8ccc461159d25264a38949001546461b78342a31f01441e591a492ef3f6c0c5497592ea25dc25b517ba31e102c93b515f80a200128adc4612331454603f921ea25f073c10e8180a24310947c95109869243ae7c4875ca1cb0f2c1fc50e3866648ba845cfe72115437e3ee81870fb142be1cf8723002a001283fc40314193f2e2138fcaa0eb10a47e54b81970218ea837c369143541462018f7c8cc71adc3b3406780ce198c31d504d9ef61d7a820c3a915851e9602687a4a067071c319502f859a454a0bec17d1ef1408e1e693689fff3dec31b4ffd9f7a2a427f3cf830ebd3f7600b81769f973f1c1fa4c71950631c27d8c00f032a3ec40bb4fc986fe08ea7e3c0050e6d17762ee81369687001494b4b058a964e5257dcb051686033c57d4b0581a20334582476f8b461dba7e2c79715213f061ad80050e253ece1e5835a9f632a0c35a417fa38e05fa7d6d1c722bd0a068e38280957b471c55e4c65a38e31927d1d1c725193e768e390329f1f471c9774f87a38e4e027c0d1c724dd3dce8e392329e9f471c9344eb5a38e4d3a6ffd1c7260d36c68e393449737471c98b4b93a38e48325c8d1c725752d5e8e392fa96a7471c9674b0fa38e3e1a586d1c725e12bd68e38b5295a7471c8284a93a38e2a4a568d1c723dd1d8e8e38762955f471c5574acfa38e3e02566d1c722a12b168e38ac48ef3471c3bc4ac7a38e437a561d1c720e91d6e8e3875a9577471c7f34aa1a38e3dca31bd1c70c6d18ce8e386328c77471c31d463fa38e18fa3b3d1c70ecd2a468e38fa28ebb471c3ae4761a38e1d82254d1c709511d7e8e3875e9507471c7ee4005a38e0012335d1c70cd5291e8e38a90948b471c55d4a41a38e3e3a51ac3cf06bd28c68e38db08f63031411684030f6128a68e3930486e7152c1b94a27a38e2c3a510c12b0571286e8e38fc6941b471c7e44a0b8542281e10a81be81cb06a407280428dfb0dbc37e487590ea060a501c45d14dd145e1e7851690eb46440c2486999d20f24671482b82f615e23dfc541246e150a078c15b019a0a0c3df80f0902b09fc111823e894b12947af84671c05129623184611c110df61ab837c86371294190831b0a1614c4409d0eb0c252016409881500151b6e18692b48d27085c0ed468f90ee21e400546798f6a3a94120463990ce21a400545c390e621d400542e780f62a120b2c07d028d049603e83be81b305bc55f40a58352060203ac0d916ca03e405281650806057c0ae816102b6093c063822d04962dd45c18f750dbe199403a8803100a27fc0058639008e2d64009806707461b4c1d58b8680eb093c03a8b8d014a059420180d916ca031c5c1822d1eea1b7c361824b16ea0a4418782e7170e005c8978191008200ec1b48125068a0eac5ac42e7818a1b4c0af816102aa439403e87cb0d1d05fe8af931082cb05fc3498b75014a03645b280f90db6031c20d8b870cf22d6400981650b860b9c05a473186ca2e2236dc24f170601d45c6817f17321a4c5ba867916b2004c1168f750dbe) (ReplayFast.packedGroup 6 0x97c6a2cd77084a35e2011c0d9183a16cc15082a3052e0a7444f8c071166201c45184af092a124c0738865118a033401188ab099622fc28f850b1b4a35f461bc25f1ab5008e00c83690046135c54087d4983b0a8c14b82a101b20a7444f8c070032201c195832f064e16bc60e843f071a22ac01180b70fa9307645984b3000e00742cf88b9071a1864246849b11560aec45d840106ae04c42524c078966125c9c88807114605ac24b8499092223140738d851172202e2c282419b02353c11b8da681b30a8414b82a30b5a090440580d91146201c24c849101ce361445c85851ae1300e3ea8bdf804622aa06cc24101b216b42d8829705460cbc5ef4be784c2097460e4bdf893212440738bdf1022200c41080d30f752f7e24884991b0a1eec40c8b73804202dc3ee481982d620645ef47bb82d61eec5b9881997a6065c5ea47bb82d617d43dd8d450346355a3ddc1950f75202e12080d90b5a16c415082970546202c259849709161264248883112b6039c2008d8513b620641c68d53131e009c20a825f17c9206624c8897065e0c9c1e981f3016e245c3fe8187011a00845de480b892e23123ddc1a104be39922fad2bd032a068c747424182d60a74151832b065e4f3c12085f510321eec40581db0102030a416c025102d1eee1518241279e1f2c2fa88190542201c14e880f052e204406c85ad0b6212cc0b5816f0f7615e480a8363102e00949e593cc8f770a8c14e87ba8beb0a8c1508807053a203c14b88110aa617d43ddc56b018d17d63e5820702c205ac13e832b065e20b431682d109060abc40581dd09c217d43dd86fb05f2287440642af8746001c257816b038605bc03084e9010e14146394241848203642d8829d05460aba4b0c8d512c2268a528c951125e088c4b4441582d61052120d125048120560cb8c028d07065c609836f1829119660392c1180910569e38c0284830d8c0af93cf01b216b42d8855302d60a8414e8297054609f4195832f064e031c06184190ad61a0c57d8415127e24744bc898b0fc218b41ee820708ca257415c813f0232076c0738447048111969e4857a882b2bec06180c706c612cc25784592776105440a814700b211942f38be70fbe258c1ee8a5097cf058c5ee93c5032e2fd25eec2ad1861119620184b3095e1224246848f01d636142f08be717ca2f745e8846517a9205625984af02d604fc0ed8c3708de179a20ac0c306c605ac15c813f023204840ed83bd01ce10547ca84471b0a3afa341c15f1146227c45988ab11861f5422c83d90c5a0b4401180f70d061a1481b86f7102a11e4453914d1175469e45988ab06ae22e257dc021004e1f82120c36315f6090448e93bd27a109061b1816b048224fc46889810fc205bc068802117a5090622c802701ee1a0c81b93d1234e05bc1668240a7a3009c0b58c07182a065c3454afb86c62bea9e7c0d90b5a16c4150829d052e0a8c195832f064e031c061841b0ad60e3c1b193d1279d2bee44f88ab272e3afc57d53d1871e12cc25780b9027e01ec15c9071186d4f3e0618811101e201c0038363102e4eec11180b9100a04fc15c53bba79a46bc9e34c49858a205261bc2bb186e246444f891d004e4f149e38163032e097c6244c37a776228c45588a7044630d68d78c33186a0dbc61b51afa35e0ddc1bc8f1ea79b05ac6018e3d06ee39029ddc16b2776233c49e895d02de009c60193cb981a097c5ff53bb82d64f2c9dd8027044623440b792bca7974f140b788cd2793088c9e3cc11032e30da9e2c16b18014f0e0828d32a77f226c0b788c8a777228c013893ea72f228c06888b8a34f23641ab88e09d7f05ac8d3835711663afc46c51a782d622e44708ebf804e05bc5e94415888e361457d84149b0b3afc4a680cd110d207e0738363069e204440b8819103e208440d880306760d5c0698d849d7f033c068887095f736146c7837917b51056223816b15f622ac4c08d531a9606545ed426d908a21441ab884a81e30b24082869681b316b42d882a1053a0a5c1518041234e15ac20a80d908360e1a06cc03b00320cac1978327143a030c09980d9113623d440689150c5a0b44136801d093202d4435939705f60804078426d922a12cc25784910912125424984410a4a177c486886b122e15042df80b505ce03349da807d0a0a368a06cc133260e12cc00384af04da122424a84930bbe0aec05a813101b2058c0c38ebe81b305ac06c426d82664c1c25984af02d600742458499092e02d42ef82e700fa44b415d826d01b3228c9d280d912a109b625784b30bbe09b475fc8c3117621943a588a684db061c54789e7104a09b44e744158082006413e8919101e227c49b8415070e287447981871d7e0074496849704da24e275fc8f3126e12cc25784910912124c29289250bbe24bc49c85110b7e3afa20ac62d101e057c48c801906960e0420a89212702120c075892d01a2113c07a86851aa61bdc0c383d707c223cc49291871265354e6a98d5d084a35528d3c2a3234d4eb6403818710194e96466807b107d4e5e464807b10714e0624a80e7088d194e0a786530c214d1631882090ddd4ce62ac828b0b49435e18290d6a63b001c15f8307188d4c5e930851ea0e7058c83993171dc64d1477893391a020f2c98e8f1503ea07b44815339a0e64c5c77193451de24ce41b483c526bb)) (q (ReplayFast.packedGroup 6 0x433290cc03502011f2604b85110f911dfe14f81b68e571b9c04b82ff0efd0f461ed850f0dce1cac1e851eb89fe486428151d985be0cc2531c41d019120b68f58a631059468e24c849101d1453600a804d1419449e1508330a21b152489350df85ae48f2267c21d099e150282cc45106760af282ac4cb0b7140de1758164a02b15ac2dd4f6d85ea054209ac05902693aee2bf86109ccb15ac2db46f186561bc2625c453267130ee1f6922497a70a8c0804b73854616da57dc5850c212b261f0852e950f18c417b850b0b821a62416c3e9243d202e7158eeb038a3232207cee91dd614a47764267881e17c20e5c16f1592099c0e5474b8a9a468a378c32d05ca0ba40c281b68d8b16ec0dd81bf042a3fa2343c1ed1a05116616c86f0882b118452041a78dba3ef4385822907e6156c2e540f58a6a292206ccfe7211d008e8868a9080430a7414b82a301b2008c07a8499092e124453281a7082a12cc2cf80211b0a200c0698820804305ac62584590042203c418880b104111660b587fd0fde202c3ed441580320cbc5b98810834f036414b80f5092e12cc248859f0b66122c20082a314ca1264150829d034e01041c2913a834f05ac0d3820708be2a1c5ea41a782d6204448c8d8517a503de57d882d0f9503d63a580f50046069c20a80f701b205ac14e829705462994732881906c6097422f8c15101e4ef4066849510d9069e07b80f500460364150829d052e0a8c197803b0b66069c532832b065e0c9c34081f3016a11644078925126623cc28781871ab60334068886d092a24b222cc68103e605ac22c86870d8a1b1e0c381628d8b12bc0b58911277e240c28581dd00fe245c27f86190c051a1e0b184b3000e05ac0c38bb71222142c48b86190926123424d82bb121a10040988abe88b30b3c7118e4504ba3532167c2cf032e3db411b8f36859f0b3c75d40f781ea03640b5829d052e0cbc1938919128e03dc2d9845912aa1a040f988f50a1e3aec71182cf846e3a4a07bc2a3052e251c14e80f50e96008c06c816b054209f4195832f064e03dc01d85b308b2255434081f311ea0b3c0cb850f1c651a0625786230a3d116619781a78a8615043118a1d14f503de14b829d123203d43a5802301b205ac34040f58e96008c150829d052e0a8c13e832f097216bc07a8a6502c61b1426580410172081c4088919127e116406180f702661a1c9d286c702de08040d34207840e41645f246c5865e03d41518297053a0a8406c80230e9616bc0b180b720aa12e425984af04fa0cac1978327070a1b1428f849318751e06104820111d11b160b581f3176e0b3c0c3891104120f6c80a81a70d8a1e0429984e10c0e07749da5015830e23cc0b593bf23b2076a167c16b1232255447a82090dce1e1c3c4869f0d92069c0b788cd03b601fc02c93a512860b3c2428a529f2b240c4d9850d137530ee2468c3a9d7f025c4344c3b880244ea532c0e7092a03aa07ac74b004603640b582a1053a0a5c151803b01ea117c48c8a1d14c9081e5f38269187503d60118297143a437c14b8023143a2edc15182a117c600ec25c874b01b205ac14e827d06560cbc1ee80f50996081c48c88f501222f2c5dd82371781081e103816b14ca061c47d845901ee1ca434380590d8e076c9df81a681eb2edc257852301ea24440c38954976f251c0c3890281eb05ac5db891911ea143c07a4bb782d629940c380f50a16245c249849b01d636145db886a97c74eb4408474b804603641508297054600646258be31022206c3e58025102e39942658829143a4eb42578a1d0a461d2c287809119d12f8e6258be30032008c06c84af052e0a8c0108afb0fba1fa473285af09961fdc75f8493092a147c3fe80e70fa2287428580cd0e96061c6ad4ebf80421f74259816b003a03ac3f780d1048216143fe848d0802354c50e81870e9539962d98da5871a35f621f801c98970cbc00c80b698370b141688970980f14640f94bff84be35225f1c019053a0a8c197880f25f602dc3ed477f8efe054a532c7db124a23cc0c3809117791d2e40680210fb11bde75b81a31c451a063408c0888bf117c6084681832e300222fcc1b046e2ffa07acc0b189630e2011c2a114ca22cc3a580d90b66008c151880702be0a7444f8297114605ac13e832f17c6132c45f863107b6301c07588b9272e113c12080f50b0a1a0434288c50d421bdc246849b1176219422f82fb029d301e45f88b3100e228c257816b09261254462851f01ce219428580cd1afa356c12f824097c701045f184952442343a532c29d0542227c06c82970546301a3a5c29d0542227c15180d9052e301c14e82a1113e0a5c45180d9000e0cac1938a650c32123424d8603057622ec43288c3114e04c43a54a6585460a846d28041116616bc14e82970966167c21f8489070e22ec1c88a65115d36966d285af00460a74150889f01b20a5c151832f17c6031c06180b9087e10d403e838d069e1072625c237189536961508023053a227c06c8297054600ec5f184951a1f1f5401d88b3100e228c0738865019a2ede0478bb697c7201c0b580eb272e2f4e5e98bd9046e2f8a60ec8bf0faa22cc257816b118a147c28581f3113602446878cd680470a74150889f0546201c14b88a301b212cc0b58c07183a008c00e80eb11724e5c1208585118a12342008d531aaf) (q (ReplayFast.packedGroup 6 0x6b41b48031170e03545a8801102be058420191b681ab035c03a8a3316ca2df4a01815f02b6038406a41ad80562e2406b83648063035c0158b89241e2df406b802b171200c45b29005171e019c5c6904f172a2d4420b8067171a035c0158b89204a2e0c5cc90cf279100c65a880d700562e240338b8d082e0ff42a68b8304762e6413093790061035e0158b8900ce2e3421d8b65083e057c06b402ba8162df40ad802b16a22d740b083cb013219b47ef8075063e501c20f8a3316c900ae0d68b8702be058400883710055196e07c80e6805740cc01541ad80ce2e3420b81ac871f11b43a541ad84761b4c1b483a30d5a2d72033c15f00ce2d940d680d782b6035c070cfdf1521019e0d680e11712019c5c3815f02ba05841c7816b16ea3e1432d800f00262d445ac80f907721f2c09287fe8cb7019c5c380e1171206b45be838f096612bc199815f02c2196c1b4835d0e121c4c0e3864900562ab49768b508cb7019c5c381ad16fa2e0c1c7816b16ea449411d8b95080608dc1f8872d1f3e1d4c0bb85610322065c2d084d9171d0e3e0338b870666002c02381ad01c22e245ae83cb063f05840ad80991ff20d7a0d6c067170e057c0b08b7d063e0e3c5ba81ad16a2003c0ca80290cb21abc8928b9502ee08dc5c141ad81c22e242138b65083e06b21c7c0e11712109c5b2841f035a0c7c0338b8704760e3c0c08185017e03040af815d02c24d944fe438f96a2019c5c3834f01c22e240ae816102b645441c78a0f14220d5c24c8a12871f070c1d1808116b2289c5ae431f86d203845c4838f1fe61c3418f438f81c22e248818b5c863f0d6c0708b8907962d72070c067170e057c0ad80e116ca1e441c08b510062196c7ef8b8082231acc907403182be05841b4837f00622e3c0d08b7c81c3019c5c380e1088240140758b8f049e01d45a8836506d22df40af81610342418c18f803081c30e3c5b38067170e056c07c811102d62dd49f08b4f03762194070816789320072088c067170e0ccc00580470222107c0ae815b08c6059c3ca411180ce2e1c199800b008e05740b0815b16ba118c088868d0cd22c7404c438f82b603e45a8838f0cba037c37f873116b22d7458e92da8e6305740ad87b3027e20ca37fc00d001e2d645708b748cbb0554076438f81f2019c5c38b8302c2056c22280e301c22e645be825f10e2285c58380b2812b0f2c8cc406796fa4dfc5a8801102be05845908b95012a2dd40ca80290cb2071c37f86370e12019c5c48371256e0e4c89a4067a6fe2d440338b6516422e5404a8b7502be00440b08195005219643578fdd045a49fc3988403067219745cc923f26660e3a32ecb21172a4dfc97440958022057c0b093b1032200a432c8637008e025486a8b88812b057c00881610052071c384865d0d82062c95b809516b92c869bf8b5124fe00440af816108161cc45ba8b2117120dc48dbd1b700552c869bf8b5100220cd45258047000a2c82398c01102be05840ca80290cb21bfc1a3836906e21cc293fd37f16a200440338b6502be058420f927f17120cd42228b9916fa4ba45ca840b07e21cbc39b8659000a00a4023819514962dd2974cb510022057c0b0940527622dd40ca92e8a80b2d440af816103224ba6014865d0d824ba40c6527fa6fe2d44008815f02c20dc493f802aa6ff019c5b2807525db28cc07c849501cd4ba612f8b82835b01d45194067a80a2dd40b58067002a2d649748b89066a0d840d652e980ce00445a8940516ea057c0ad842701ae3f7c804870f0e5e4bb49748b8f26fe2e525c0c0d5170609745be4067a80a2dd40b5815d02b6502ca068b89066a019c5b38463170150360af815b084e18dc80480d6a6f3196c7ef9378a80b005c0af815b16fa502c31b90092809502e0288b5c80cf05740b0836116b20eac033540988163d3aa03c15f02b6501606a940384ba2e0a881c3cb02c2056c0288098955b01d45a8824f031a06548818b7495471094551835f1efa1564556540189be480c292821326054ffe22e8f8ca7fb004400b8c00a0cf419c1fd53fb860a0c3c094535d86de4d729c8c3a927214fe61b7908ea7ef0d043b153f5835606027f5c54f066e3faa9f9ceeb1dce37547778a5d1dad4fc61e58051269e1b4a9f7c7110e4209ea8cec051233928e61308a38a5b7012405092db0c6d4c1621c9304a7db0804166832285070a0c06880f2a7d7041c09c5293806a4a4a521c2d9148529ce5f58dd506ee376233cc55b0cf229ca9f4d27b092247c206dcfdf0dba036a7e3cfc707e14f9e1dc8a22a7cb0c9419681f0a7c74834547529d95221c2c94e53e1a00a12442f24745841e1d140db50f18b4643c43af53df879a0eac1fc53dd852209d4192824ca7b7119c52052c1a582062a9ecc25f20c54f5e220801ca7ab0a7c0df53d38e7e1f0a326c02104de166a072c34b01f21934072807301694f4603b82e3028d424624787a69f2f3e5c1b790909f2f3e5c70253cf81f24f32534c25f14d14f361c38040a5434a8406353cb86f24f2612f876ea78f0cb4197824c96a70ea45a953c587924d729ddc3c915754eb692c859aa74b065c7ee539187961d6a99cc5610ea61d7297dc41721b94b06048802ca57b125c00e523d843a0a4c198469d85d6032209ec13d00ba1a72912c1e1272a076a90fc61709be1482866c62d05ea) (ReplayFast.packedGroup 6 0xddc45b88b1173e2e84253464b80ea0ccc19b823d0ada0a8c06345fd80ea0ccc19b823d0ada4964063423d8ad6107204fc809043a01d419a8333070e15b44548185102a228411e85bb013e087c01f8b4e847b0a8c14b864a813f150c2fb85fd0a8201d42b6821d101222a44508185066e002425685b916ba188c04f8689061e14942458131157e267c19d89c2813f202403a856d1152061419b84b1013e14642cf8e5b1cce1224230823c9153086427c854291432054450816f12560cec49148a191be0cec46b4815916e0cec458474786660cd41bb83791c95192e0c18333066a4f345a787471141146604f821d0ada01d42588009095a146445488dd0c9604c424d849523262052325c075013e15b410e84b1091a1224325881491bb0cdc2fa8473047922a625884ad114a17a424584890a4a20562cf8814914b186430e88158b720cbc2a045f5866e0ccc19a85f48a33027c10e80750ada084c2a085190c97192c59e8b3f018d192e19b833309620cd4004859f092a12249068131047a17d656a836f094908f6498896b0446254a04fc0750ada060c10e833506660e1c2588009047a4f3401f82a324b22cf404f821f0a822d742a186250b3e124424a8489088629ec09881e50bea20543258e3c902b0cdc199836f1a0a35d46f28f2107964b22325c335227a3a2a2fac333066a3cac7918d0b1c8235ec6f5845f802e2c3211ec333066a30d210ec075066a0ccc1c3856d12be247c32589410446087492c80a3279a060c45685f51812205422f421d80ea0cd419983870ada247c4af864b1282088c162856b12fe08742a9833506660e1c48f894104fe0cdc25884ad030622b42fa88a50a8613dc27c897511a605bc71d8b79047a38fc5bd84051d4a4792452c8ad0426087c47e803f030e3042325c075066a0ccc1c3856d123e257c162829721d216ec2c8899105ee20240c188ad0c96086410f88d3007e05bc7178e1b03423002325c0750ada247c40488ad050e16444c885530afa150c2a084f90a12234c30a816f0c961f02404c56d043b08742a184f916711d1e1998335169e11943a388088e9b0ccc19a88df16ea22da3a3c333066a46bc01388a9044622922b6c29d0ada16ea355c6f7169d13ce3158a2c80eb13cc0b5807503970b9450b407589e6008425985b9202a031c0648b7d00ea12542cf80df061e09ca03ac0210b7240540648b7d05d6031c2dd855303964c54355838700ea24a449c891d10da18ac0ad84a70a6e2482355d315095e1b4c11d84f70a860e348df8605065203e424882731fc501d601085b9262a2df41759015230616ec1c38b83230e124424580750a6f13dc1dd40758966167c28482eb0afa05ac0108b652522001c25780750a8618148e08329043e493495485bd057200fc06581030a6e1d3439288dd0e8e23944ce87f30d56261246ec16b12fa2dd446e474d8f821a8c3068897122e47a43fe474788ea05ac392874708d20fb4470899913021fbc355c16f00c231b43a64537918a22d445c8aad1176219444d830107da1aaa03ac55302d600845b29291000e17dc29b8b5d156209c40988bd300ea2e645c788c5116a22ac5ca88ae9733279c4ce89c1130a2e5631584a69707460c2a9857d02d62d9494884b3000e2d6453d84f70bee14dc3448b5d0b3e0c1c244813117062e3c4f3899d1382222c4c2862b02b6129a5c7c16b15aa2afc0b7926511a12e0e46288b5115622cc55688bb10ca22bc453845107ae17143ce41cb81922df4175857d02d62d9494884b3000e150429e832903f2084c10f84e109ee17dc36992a90576051c098848b091200742cf839904e6032c3f081cb118a22cc43287c911351f8649c892510da1f2447941cb807e007425984af02d60a1c5c08b4f11a2263c4be87e112ea23ec315830103952e069df816f10ce23bc46c87c985fe1f225bec2eb000e1864311848d0936189c53f82bb0a8213dc09892a9028d2dd60b78b4e96cf03bc6018d0e96cb08740dc4b5d8a8617f41984b59895e46fc29e4b5187b218ac3934b4f969e11941bc83711cad2d3e6028e4d0342387a34cc62b0d312cfe2b585b2967b0a8c2dc4b39854206140dc46f98c560c0437c44a787be11f482c41cb82c211f41f180610e4e129c2248b3f059a072a253c06107c6058425386510c9e4fb40548b3901220f5459e472788fa114425387270e992cae0ca8197184d2ca60f68cb28def2c9c37b8c18964f06540cb8c4496433974727840b1cd513ce593832f0b7613cc59085f7245e14f2593c4f3164248bc2a044f3964213cc2a28603065616ea3dfc2fd0c2918069e9842e89e71efc30084f3096d18062a1832d0c011efe59087bf096e0cb42798604964316e4197854309e612dc2b285b2963b18ac17b914f0f552ab6556847708fa2caa556cb2908ea2c9a526c62b05fa16145d28a2c89eb13d43024a17853a15b41264a1386061842508c4930f95283e7c1902a94170cdc88c49fd8b5648a426c821d036d1ffe0f68aae8f97151c26e93a08e631534982472d882e0fea37fc24b1fd24ec450585768d67166c357c4930b3104f6101813c8d5b15248c2468d883215249c1466d895615da0d6c4a9079e4122070c5eb1f7a1b7426f854b0c2e0dcc2f0845d054e29341f940d786fe0e0c61040d581ae00ac5c48067171a035408783fa81ab)))) (q (q (ReplayFast.packedGroup 6 0x154c15c900d06161f2c0218757018a099c2cf8b3c804f151c2fb93550ae60a740b282e109c2154c2de936f04ee13ec10c84cd09960cc42c781db0f160c2c1848a43060e1f2c013804389121a7a013c043083e03b40134043910a225443e887908a20cec34d4027804e23f44568991128216140c380d31ab9009e0ad8027139627ec5ca89a4804f112c0ad80590ee620d448088491162251405d807b004e061c069804317a920d631683df09061fee12a86e30bdd1a7e444899b13b226fc4c1815b0d3d1e2e2a38df88e571374838469f8c5a129a2c7c24b26a909de2a385f702ca0ccc26e84ff04ee20ac92283bc84ef17dc26e84ff0a8e15cc199816526aa0a742c785470bee15cc26e84ff26aa0a740b2826702f61d5c25c82e109c2154c19481db00b201fc43786210916123c2f08a43060e09dc3b989cb13de27643fd844909021e2a13bc83510b220ec42688531082034c395417ba6aa059417085470bee15cc14e84dd04ee13fc34f88a505c21d040bd88a0914b151c2fb857326aa0a740b282e109ba09dc27f869f27620ccc2c788a180120ca4185831703b60204094469f866613742fb85470bc20adc2c7c1d9077909de26e85f70a8e086463783310c4217820b2c1650d3e123c3e541658a8e17dc2b984dd04ce4d5414e858f02ca20542f083110b2209da40ac30504e5163e40a80ec84cf122450841658a8e17dc2b9816504ce0cdc19a84470912163c3e5426789ba17dc28085470ae64d5414e88a10a7621bc237826691432294251c59f0b71099e0b2833706660cd481683a309ba17dc28085470ae64d5414e84e10aa616f49b78535099614ec1ea886f08ba12342f082a704ce128c6a888a1115228a40a58879110a2254444844b067e1a6a251c48d0bc20a9c22e8335094632cc46391c91a223f4468348c7956e47fc68d44a3891a178422c82a708ba0cd425188c7156e09748ff88f703ee3da2463c33507aa47249d9890490df1f2c908862115cd128e116845d091a17841538051073e1c7c36e82291ac1059681684dd0bee14041d185470ae64d5414e81650d3e17843e582a708ba128c9b78535099a132c29d900f0916205422c8363091e1224076886f0176058c46b88c71965235e83988d3885209a44a648c780a241cc1cf91210e3a482c6bb48a99b8644846e648a1997e337c0018ce090df0104910873b17c6206c21188688e7736145b380f717ad108e2118a0513fe025c500469b88fe104c34d85ee89471a7c3e593550bee13742a385e105b2140423784a28d3f17dc2a3857326aa123426e85f70a020a7434f416589ba17dc28085470ae64d5414e81650f961a7e908830b05b222820b2c54709ba12dc0b2841f07fa17dc9aa848d0bc20b6423782b909164034184801d0b3e03b48398d670c0310ac77344a38572122c45b830714f5115623782b88823364c1e58cbc843b1614300821c82cb13742fb85010a8e15cc9aa829d049222a44379355049240b426e85f70a02151c2b984e1091205944de84b682cb1224247846f0916128c24f85470aa616f42288455118e17bc3da87b70f721cec327869f08220ce41de805914aa234c05d816514da28fc55a8a09011e080c05448d390a212da463c29d168a275c2b4905490df4d54124886e916f4e142a0486f89ba17dc28085470ae64d5414e886f11531f2c31088a1914a14ec198486f89ba17dc2a385530b7a122425b89bd13ae21bc47042679142260c47189d9137e0b5423f845104cd2286450844b11520d5c77348a9937226a443788da914325fc4c688d3089221be16a847f04cd205626e85f70a8e2054237848d0bc20b648064815853a1f2c404c3110fcf186413a44eba6de13ac9144045870a40ec84e81b100891f8e0f68ff68ba30f34834919c8b9f17442e747d3875e2b1a3e6c6c31f7e420a3dfc54d08011d361b883c91f811d1e1d4917a8df312fc565464b809a18361d5875a8bfb083c18681f28beb04fc555456d8bee0efa29ec3370a9a44621a4c6611f1201b41a48133241114663e1873f086108762c287be813f027c10e847f09022b6a10ec09f15b2121c5a3409f88fa120c2428adc80eb027c16f8075066615b419b8335070e202411e821d0a3200fc29e80c6804f009401387cc8a7b2cf45e9844301920afc08c80ed04e20aea28cc09f05be087428c85b9064e0aea28cc21f0a82027c16f821d0c06181403a84b10b5a188c5ae8305060e167c2488a7a843b01d41998337047a202419a8387013e14dc2b688a9030a12b42de88a50bb217f42fb91bd0a8614f48df919303f20cbc10f8509092216e401f857d043a14643a6897e8a3300fc25884ad0c1a14644698975115a23f43f1899113060b34143816107c6112437c451988a217d428c83df07ce1f9a306c47d08ea267a2fac333066a231c5ba88f08a3318ac306879d0f8e1f4c0b08650843b247c4958923127621bc22883df08fa1e7204fc075066614dc19b823d013e3b6c2fe880900ea0cd419983870e8e00fc10f85430bee192c2dc85410c462d7419b823d043a14dc454856d001212b428c830d061e149424581310bea243c49888bd133e239c4e1888d13d207f4166828707be11f422891528e8f17f42a98075066614dc19b823d013e2024454821d0ada061419a8edb102a1d1c23248158666308419983350346) (ReplayFast.packedGroup 6 0x269c47f87c91325027e25784b30bbe11ac04f40a3913623cc46487d9055e245204fc5bd14d612bc25985e10b3e0c1401082730196177c27d809f0146141405c8165265e11bc15c832d0a861a3a0b2c021095e12cc2f085df09f616ec13b832102ca1a3c265897d11a2262c48e848b05ba211403184e90ab60d32190c16b253d09de01085bb083a0d3c265848b0d0102e62578a6b004212cc2f085df0b3e0c1427d850504e603a4065857d000e05ac190834f0da628942dd8a5b04ee288c05e80bf091611bc04482b9065a07cc05c87e1183a0dd65c08e32864316f453584af096617842cf8305004209cc06585df09f6027c0518321265e11542578505000e0b7404487a723a20e2c468898b108a018c2748cac864329ac25784b30bc2167c18285df083a059416c82dd01910596010816b049a0c82051c021096612bc0b5897510f623544d182d50d06154c52d929f0765027e53584b30b3e008425785e1060a09cc06585df0afa16f4051809f0aa64cbc1ba81650d0621ea0b2c553095e13ec282800702ca0ae408181210112119425b84f302f7219c449813b106505962a9836906ca0d3c2578505000e05ac19682dd0372022423284b709e61e9c3558864813f0da41a784af0966177c04f846b0839027e53584b30b3e008425785e1060a09cc07485bb01460da41a785df09f614142be85bd04ee135c2fe85dd1562287c04f80331dbe05944d083e502f5059619d8165139a0c0448345dd82d60cb49e3832185720484064427784ee14fa051c369069e12bc5358021096617842ef859f060a13ec282857d000e16f434d83210b5617741988ab114861a3c1618089014612dc1d9846b07be0cec232841d11061e744e6469b86d20d3c5358021095e12cc2f085df0b3e0dd42dd85dd148611ac5588a6288a3114422589bc8d1f122c90145dd8a72135c107921e86eb29ac01084af096617842ef859f060a13ec13980e9019615f4997837489f74e8c16d81212466076495f43758aa60da41b2834f095e12cc2f085bd205a13ec34185dd0896275c47084e91e8e0dd47a84683934e268c18191550f821f1c37186a9037a053c42381030c7b0b7415c45dd89e611f42418465017a272227dc369069e219c449888710f613a42258ba310690c8653584b30b3e008425785e1060a16ec2a9836906ca15f4003816b0b7a0c8419881b91562290c16182db205a02241d98465096e13cc43388331126202c03184e906de32a2279c3df02b61e7447789f909d220d225bc36906ca05ac1b6844b10162382232c483090a217a1d9c87b134e22bc49088d502b60c0c14382010d310c86259859f095e178418285df04ef0cb422a417b932e21ec34d89a682134bc40848105111505961ef833b137a1fb444189c5139a112c0b08a1309e61f141d9873d23ed010e0b58b4f0086068c0ca8e9e808705ac13b8c3e804f151c2fb93550ae60a740b282e100860864198878b06161f2c245804326aa059410c85470bee15cc14e802705c20cc43c58a4306120c840bd912506161f2c26e826709f613842a984b714f648942a0805900f64dbc04f8489069a211442788391096218c41f8851249e0f64228851114990d360ae87731392262c4db89a316a227e2190d35502ca0b842a385f70ae60a74021821906621e2c18584dd04ce132c53d854082f7151c2fb84dd26aa05941708573053a010c10c833102f60d34013878b061613ec270863d108212dc1909224869b4d540b282e10a8e17dc2b9829d0086086419880270f160c2c3e584fb09c213342ee922510820c8645788b3116a22ac462805916a1099e18a83070bc105ee0c885f726aa0594170804309f605ec003923306c600fc04280bb01ee039c13383212306111a190c0e7000e05ac0b2804309f60d342fb936f1032309c13b868f127e033440b42778d061192133c0e7032200fc39d881e82f7151c013900e8087151c26e8027096e17dc26e84ff0a8e15cc13b802726de21249aa81650e820c8425c82e1053a13842a9826720e21d448b3817b1076010c4db89ed0ff2256448a80910dcb061c2878ce882f705ac03f8692808716f40bd87b70e7a010c3f486e51365010e2de817b0f6e1cf43da86850e56010c10485328087215c4e987f7138a05741ee80428e571d5c05d8c6f023207e4299882913a6223c14687588a670f6c299417ba47205ec86f89c10e56213a3a0c4b90bee137427f829d09c2151c2a98741096e406c02c807f010218842f0875110b21dcc41c87cf1096214c42b4859936e27b43fc891510a7024487f48498916125c3e5432184ce09dc25c80270a8e17dc26e84e10aa616f425b88b31172230c45a88bf07b6010c0bd83210f6e1cf429943d186ae0f42420c15b02c2285241dd0710ff70c1413a4751860e1d4213bc5f704ee4d542a393288e5704843ab4277a6aa151c2fb8573053a059426e872b05c20cc430d85e10f96122413b472b82ca0ca42a385f709ba18642f087cb08de4e8a021c44900851a7e0468d228d3711443ce458f8292107c6c280d31021128e43188390f92212a0bdc47f0bdd010e316847f0ff5009e9aa816505c2151c2fb8573066a0ccc0bd8027070e1cac021841f04ee0ca49d14277853a151c1988a430616128a021c16502f6010c18493a28087009c2a385f726aa15cc0b2817b05c2)) (q (ReplayFast.packedGroup 6 0x5ac0e5886d000e17642e184b308060ff4443809f014e03b443882231b023ccc6c2842710063cbc136cb3d24f62f4a053c5bd112e001c2ec85c305ee18443e2873d02d6072c4368021013e09e413a80cb21b203a4192832910d62dcc2fb848b03ba4d0443f826d0a220dd4432409f896615f42cf8a6b0042027c05382ff110e0d34441848b089212cc25785bd0bd2222c16f8305057211d41f68273020611a406592230e910d36053809f14d60084259859f000e12bc24585e905be0c1415c8273025602f407442ff814e122c2be84b30b3e29ac010809f014e0bfc186827301d20f441bd80cb000e12bc2de85e905be0ae4081812b069a0df21e8c30d04e6032c25984af0b7a122c2f482df05721b6c3448103069a27c41f487fc86f712cc2cf8a6b00420bfc18682730196056c04f857d095e16f41bd85e905be0ae43448103069a276c4f389f1089211d43188c3a86f7122c05342ff814e027c25984af05fe0b7c1ec42ff814e29ac01084b30b3e12bc17f80cb04e60c141ec42ff94d6027c1e882ff06f50f6624585e887a3487c03a85ab0a6a181a17fc0a714d60084259859f0afa001c25785bd06aa122c2f48305057209cc081812b01d20d344ed891705fe053c352873f086211241bec0bd13990dee1ea80a686470d3c4d3898f139a0cec02140a7814e127209ac19519d1029e00e816b14d6027c0e584b30b3e15f400384af0b7a176409a82ef064a0ca4138830d0a4a029c2e1889710fe21b443586110a221f1439e826d10ca07f458e802b174d09b6010816b037212e426686e7111d029e2578525004205ac0538a1f0372006425c84d1099a09dc1368a130f861f1438a873d0646240c4bc89b307ca490a191c31b121223ec22583d906f909b64ed89bb122e263c4f8809707a1029e0ad84af0a4a05ac0e5826d13b625cc4dd8939118a245c162828703fa025c5af87ab0df60c8c35087170cee3db40a98103020a033c4318831028e2f4c05e80590032273405387fd006a40dc4c7837b134d09b60ad862b142640fc136831b11e6226c23282090402244494888c88637025c2888cfc84db258c49288b3120607f43d54135813e17640b58a6b03960084259859f0afa16f413980cb026a09b40ad831b08aa18ac1818a13207e50040fa84a30fc20bac19881f908ca1f244b187ab1165119647c87ab113511562be816b12e626ec49c8863118a0bd416282eb050e11549488689122e2e0404b8ccc88ab26ec0ad920313e24d143508153012e07d448b431b84da027c53580210966167c2de831b1376218c1758331247a083c9018277122e0ece04b8cfc863712cc2cf802104e6032c2be816b0606284c3e287c70e7a1aa40a987bd09460bac198923d0f4e07e410d8277037612e42d5860709c214b43fb808f136509b60b58a6b013e072c01084b30b3e15f400385bd0b86225c419887f10da0bdc1758611066240fc1368865247a083c10d920304ee21ac3e8809119f909b60fc862b05ee1eac0b08b4d06361f4410f888e827305ac97941358966167c535802104e603a4065809f0bb205ac0e5857d000e16f4099815d04da04d4315813908aa170c17b8611207e0ecc06444558afa04144b187c911f250040fa43b3804215ac80a80bf14b6132c4368865111e08243d541398b7a15f4065826d003a001c1a685c305920bdc30887c10d761e9c09c8485090221ec1298882826b15f404f85d90966167c535802104e6032c2de826d003a225c4b989bb05ea0b240828135093e1a5a09ac5d912e6041417a82c90966167c535802104e6032c0a786a30d4e1cf439c86bb026a269c2428696826b29ac01084b3026a0cc40fc83b30aa64cbc2b58387139a0ce42408412876700842dd86070972132c270853313e104d62ec8973059217ec09a83be84db09b44ed889712e626ec4c782f5020a0d5c225814f08621cfc352426d88aa09b44ae83b310ed11564438967076704141a6426d800e112c13685c310fe0bdc1ab85190c2109b6225834d142604143e189630e7e0d5c218409f94d60084259859f0afa12bc2de85e10bbe0c1413980cb013e122c00e83b3096e115413684651316275c44989b708960d5c28c8a1284db20cc428826d108a284c2258518896f048431e446594d612bc25985e10bbe167c182802104e603a404f848b003a04cc22a848705ae05741d9862b019615f42de8465069a0c0c50987c10f8e1b8c35481bd0be6054c2a985bb2802040c15c93a3065a13840b593030a7e4ed426b87c9011a06dc01987e888cb221c43f817b10ed115601084b308de0ae49d1832d05b211542dd8387069615e222ac007095e132c28083bf07760d2c81d92a4876712bc25985df14d6167c01085e1060a09cc074809f09160074065857d13b6225c4fc89bb02b618b423782b927460cb416182d905ba23bc49c8863090e05ec4c7923708d62314143816f076619e44e6834b083a4cbc1c343b389c213944f884cb0a8505ee225835707b204ee39a86f4813f12cc2cf8a6b004212bc2f0830504e6032c2ef857d0b7a13ec04f832d0572040c09083b302f60d344778863027627e21d9c87b134e0d361818652813f027c28484af14d6008425985e10bbe167c18284fb0a0a07cc29f848b04ed0abe27384e913d9028e05188fe84ef3e540b2d1050a22143c4f840b990f6) (q (ReplayFast.packedGroup 6 0x27c44380930616176c4e780a70baa275c23c84b302d616f40b180f1020e2754085894d249a09cc1498a4304fa0a5445c892d0aea20841688e3508b61e6a085c1630966093c12e82690b363b4a083c1630966001c0108273129a361412e88211ba23b4409580bb017a15e2078c163013e024c2ea89d701e2253412e82690c323b4a078c279249a164452189d50aae24b204fc88701260c2c2ed89cf014e17544eb847909661004153800702d616f46b38d611a8e34c409580f10aa6027a078c9d7096635bc078894d04f2164451740f19ade05ac6a38d6102c612cc12782fb04be053c6b892f50d46166c2d586e30b4235a42f781970a521d743a784c4814f040c08382b905ba214204fc23715ae24b436f83211f7e00841f8855513a9024e053810b13b60c0c1bd809302b6027c25984af02d616f40b1825f129a09e406590d901d2242414a87fb04ea17842f489670652117408780f1125a0b140b882b31c56041442887a7017a06dc1fe88b91c5a07f458e85111fa103c614a87fb12ce09e4065816b27ba02ec2b88851137a12040784171813e042c049837b02c6097c4a6827901d20a5413a8329064a12bc25987fb0bc2436448480a713b60c0c0b585bd045e08dc94881dd13a614842fb850d1e25042e1bd8093014e027c25984af02d616f40b1825f093e09e486c80e9052a1fec13a85e10bd20bbc1928329021e13a41918b730396154c2fb81dd05fe0e2c08588f3090a4efa085c0cb02d608bc48d88cb058e0acc0858f750dba1e9c0db889f02e218fa117c0cb02c608bc11988cf0566042c1ba8899090b1e9c50f437582e62a4a117c22f0c56056c16681fb06ea1bbc0f69370871705ac71584251c590bfe0b1815b02d623bc49c82cd0f4e06dc462816f16ee0bfa191c0e9021e032c0b184b302d613ec28c80bb07ca0b141598103028e1e9c05e8059036e15dc30384e10bba0c8c24281fb03921b2c81f86a102a647a40f680b722aa1ff2191c5dd095e4a441a9808100f61354290838b0a661aa43e385fd064623122fec57f0c2614344f545dd922e15fc489453382a6056c0b591e903da079c3fe87ed06ea2c82159c14f0dd60aca28cc4fb000e04a4279810510c615fc42d44fb92e615fc4b744f39baa10946eb44e9a21a027c24f827921b20dec279857f122e03a414a87fb12e618bc25983fd095e1784732827506520bbc053815b02d616f49ee87a707ca06dc05e82c5118a13a443144f3813e12cc1fe849f04f203a414a84af0ff61784732827506520bbc86c837b014e056c0b585bd12de27dc489862b221a4f743d383e5036e02f416288c110b613a60fe87ab020a3fba24fc09306f6058c12f80a7013e12cc25780ed08ca115401084e90b6e39942ef810f09e6443424f44f3884a10a46b244e989660ff44a5849f084a10a41f68d65021e254224fcd670856163c234c26d1dcd104e214860087cb24e42bf89348127027c1bd809307ca104c07680e9052a09d43fd832908d205ac0b18e270f4e06dc60f8195118a15fc460448591de15fc4754469895e12cc2f084251cca0ff47644413884a10ac13c8d7908ca1154010910d0b6d0f96049837b014e027c209827907ca119422a826d0b1e3582232c57f0b06256a22ac9f70b0a255a1f2c2791aee0f94214858f12b63ca42bf89570d622dca209c09f096612bc22a409386f6027c25984af0126104c22ac0ed01d20a543fd85e9021e3b1a209c9db096612bc0b58279129a16041f289d5021e00842dc85df1cca49ec0e590fa87cb35dc1348e8a87a3154c2b5856f017a275c496885104fe0b4435c81bc869b42dc66f40938126027c86c8d61013e024c86c8279129a0dec13481628127029c4848cf10126027c053837b12120d5425984af012e26ac52383d50916177c2f48401069a12bc29089db04f225342c089d5004216e482a8e6524620f4411d83ba87b30a6419043d193020d3c4cc833d1aea3a244698f20876302f441f434d869a03b21bec0bd02550dee04f907286eb08bc11986988603034c6b8415d860e4f9415c40a7813e225c053815d110e09e443885851ae20a0e12e816282bb221c13c88710b0a3b4a053c0a71106225c443809f096612bc2de80cb21b203b4074886b049e0a5418087fb0bc217a4732845d112215fc2268ebb0f86103439f842f1da605ac1f987370dc23dd414585a5046e38da053c897110e027c25984af08060ff40ae80a70bd2222c1f6828304f20d367e187fa8507221c07688710b0a3ccc759825d1b31057644b8887013e12cc25785bd0bc2224c0ae80210ff603b443882fd0b0a2bec3e087c30dc61a1414185530ab60c8443642838ff621c44498449080612cc1a68579037a20cc05d8283100505764498403110e12cc2b988910aaa15fc0ae834d21ae03b21a6cf411d8209e46d3825d10e10576074880304f236146d340a7910e112444b862b013e001c2de85d90b860bdc05388910afe3aec3e087c30f8e1aec39c840d0d0a312c436815d01d2200c13c8d85051e03ca0aec2e502d60a6c05d824d1066154c2fb815d059212043288a53082601641d88339078621ea053c897000e17642e182f70c56221c04f816b0042072c43682c5014e1614438827904ea03a4192832916e6154c2fb81dd10ce035407c8163004205ac0db886502de0bfe8088c00814f) (ReplayFast.packedGroup 6 0x176c8f582e90c9a489419481f9065e08549e384910912124c29185e904ee009415c836902560ff434d80bd23061b4c34f837586ea21fc3f4808d12051a7e6938d1719ae1b5c68e469b895e148c01d869b0b26108a1fec7d5115e0f8c1fe442381ce05ac1918423026a335a211c375084621fc06689468d3700ec26a85dd09f51a5e1ba868f8982240a164c3751a460b2467442cf82d6249423282cf1cc504d609a8bc887fb09dc43287d51166226c46288af117e455404b83fd0f8917760b585dc804b05ac01f84d70b761a3c88384bf0d2e130447988fb0fb200946044697814e2f1a347c4d7007e05ac34784bf0dee398a347c4d710ca1f5444d92ef0d3d1a1624a80788d070c242f4464d82d60ba4349461198a2315412f8c5a89f713ec4594601928e23d4288895a8b1f163c08345ef8396031a2c7c0930a33318412e8ca089cb09741e844c183da058a075c21f0a8101e60758079096612bc0b5848f093613942ef830905be0ae408c815504e6167c83984550c2216da075c0790966008407582950b36126c152c45520e503ae195807901d61a1207bc0f70faa2f7c40340eb8c9a01e407585f709361802075c4c121721934010832f064e01e42598007095e05ac15282910b3603ac28c80c1083a126424d834b0c0211540f88d712326163c896916525224f9c13b8f711e7e3af47368fa71edd163e197832b02d6076c05a805f1931146603c80c50936163a152c5ef004201e434182a4898313040aa8078898301e424d80210bde1364020864d065e0c9c03c84b3095e18042cb858f0bee09e422a81f1244212648c9868f098209dc07b85188d1f05ac94884f70bea017c6308cab18ee32846578fa7190d17be03c82990bde126c03c464d80f2193424d832b00f2163c342d0c309c9193632682910185139625984af091e126c2f44063800e020c465883d113e24cc49b87db00ba139403146838966126c33cc1550ca7165c13c464da02600841958079054a126c30082450c0d18f649689190126041a308c1cb0ad60322300c32b064e12cc25785e10bbe049c15c45fd82d64eaa2f7c58f0185177637b85191c460684731447f82d60c9498d405f88fe017c46a45db895e4daa2c8c1cb0185163e25984af023604642f4453385d6030a232c9b5097a26ca22ac46508aa2752260c0eb09a612cc2cb88c1100e4bbc23293971b3d119623289db0b02253225fc4c113d612fc4c444c1897a13044c3451982d6302c5938c1889f722bc1c888ba80bf11fc02f883689d334541d58c5688ff13a402e847e89d31f3c030884689c71f7411187de893f0f544d9895512da24cc11191c8890f22fc45188a7113e18c4920447f80be1f92157c2af08fd018e0b58c8518e606545d9405f80be018c3eb448582d6086c01981b6890312cc326447f91d2138c47643fd8c9e1cf405483af23ed0f4679784271e6506f60de848722950e2e47a80d310d50dee241863109c644042f9437586ea21ac04887d086eb025c04787d8864705ac6ad8d4d032a2f8217fcb67100d0bd6010816b099a2d92164c19719ad0b1645180d310c90ace10881f083fb0dc445541079aa6041c75684271d65041e214842b1d4d024e12f82691a8901e608380ed00f2024c83b92bd092e186430e81f5056621c44a388f5012e21a40fe907311a610ac68c42b38566034c43f91c904ba098499e84271d590ace6a98d571ae107f624b81fc845f366412f8d7883fb251c438861d03ea23d404b8b29197505c60b5935a829f163c6c28802820f024c083829501d2186413c410b90d6033c40641079012024a03cc09300f203b40748311052a1f9a053c16b014e06840d18cca814f05ac66a819519cd027e04f816280f3024c30c8078813f4ecc6784079813e024c2de8279129a01e44ea80a70ba6041c085816304be35c2085c5bd013e01e44ea8093014e174c6b0810792ce275c1658279129a221c25980cd10422dcc2a9810707a226f42bc847f017617c442887b9020a4522083c27901e30a0c4a640a784f225344b38887000e273c09880a70216053a03cc279129a01e404f8967110e024c003810701e2174c4e78131014e042e086932681e3168413c894d12ce12cc4eb810b125a15d4111855701e1042e4eb888704f2253406688210b42259c2598007017e05c44de8573025221442aa8105264e37c2083c5a100f2027c4b388870126001c0a785d3020e042c0b8812927862142085c9d70b4212cc085892c820f09e44a68967110e001c111892d02e204a44288105020d05c6259816b05c628ac126414f84f225344b38887000e273c09880a7021a041e697825f1a8101e6443809f12ce0bd40ad8093096605ac193832f065609f401089d5020e208403c892d05220a644a68d850b3622e40b8814f05920b1c165885111c2275c0ed807b252200ec26a87ba82e307f41048909180e274a0a7c45b0c5e47e203cc107104200844ea862f065e0c9c443809f12ce0bd404982c5029e09e4149857d0c2e22e40f9890903fa01e425c84bd0a82274a0a7c22d020e208401089d5013e259c04984b3129a36142cd8223014e174c4eb810b8aea472a083c02113aa027c4b3809309660a5414d894d0b3624b411180a70ba6275c2ba85571afe03c674a82691e81029e4b38887000e273c098810d1be634cc1348dbe813f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56c17d83dd0406054435386a10c9e02a402e883909760b2447982cd04fe1bbc5b18b61046e2d6a13ec0b101721a140b885bd04fa0a9c2e983d884fb001c1ec8465013e040c09482c704fa0b240738283196509f648d886d04fa232a164c2e30bf907be0f78146858f21c4466893d04fb0b1c90241ef817202c408182a7056a0b2413e802108fe07bc2fe83d90b22174e67f925f013d164634284bb81ce21ac47a880d019a32ca23fc0b102d633341648021016202e4342817108ca232443588f50b22244c9df82cd0c5e0a7c80c880c88cb498c04f41ef8d0a05c4479892510da2464465893502b60bec0fd862f1cc21a9c35086d50dde0b5449b81ef0baa144449c42c9816202e4081868502e20c84637821b043e05941648cff07b208dc499892512321b9444f43d982d63332164c8c910d623d4479889b1222056c17d827f059a4d14350815082cb05ac667809f277e23ca058c0b90d0a05c403c8375047a02c404f886b12060bec2498397028e0b7c2c883d905920c8463783fd043e09fc0b2846485931a1404f886b05f6240c13e83cd08c902c6342823d06ea02e4003816b05920a9c111812907fa4f1c17185fd049a04fc14c92e301610b26342823d06ea02e40b882c910d623e417d82b5097616441ec846504fa09fc19083fc87b32324166847f07b20ff22c8c171119207e4100820518de226c4888a81036a150225dc8f9072e1a141ba85d90baa09dc4b2870288ff23241ba816b05a60b3441c83fd278e17f405b813f25c51196342886b02b601e42de86990926245a164c685047a02e40b884c105f20b24232886703f611fc363886488ff05c4342886706ea01e42de821b18de09f4010829f0532224440183fd0c5e057c16686ef207e174c249889688cb1304342823d06ea02e40b8809711b211fc4d9859118de008423280b7004226d401b8033036a25e4073881b097603346ce4465916613540c384651d6d1646260837502d6086c9e388b307fa061c0b78e2288ff1a14540821f0a8231bc01081b509b222cc01a818701ce206c0668d5a85930b2443940b98172051a164c09712c5051e03c84b3095e12248c040b988fe0b24342817100f2124c1cb82770c020b7c30382b9116e138419383210b22132c2db8363069e15f422184350d461074064814700b2058c12e8b29017221ac4818907122e23ec0ad8b508b2309dc00388b70c0212cc2cc8591028e021c54091f10d46058c12f90728b23001c044870306ea017c308447f859201e4249839704ee0b7c27b860685930b243428079083e0e5c1b186a319fa0dd40b58e3305be181c15c832706520c841fe847f22da02d223fc2371eae3d9c00b8ad087fb23cc492809710d90b2616482df072d0b2603c82a70d0a0ae4193832906160c841fe82c9072e1224303834b09ee10743a593070b6e094c351838709aa164401b8374859301e4003868502e212cc25782c90912051c05e85df010e039c30380b70a06150426583830b321a8c839847f0b2305ac66b925f1a4d0ff600381710192031c0a383fd0f0a021a1fec3690d0a01e420f84b302d601f41cb84890c0e0ee41ba83ff0d3d0b260038089016a0dd402f8c5882e31a1403c84b3000e12bc0b583fd0592085c03f807b02e2122424983970bd204ac94882e9257e0ae42ed8327202e02dc01a80c288ff08f4133c25f04c2356a11ec871128e025c47a417187fa0b2403d86970b2208f40b89013008108f61fe82c900f601fc1a78591047a01e425792970922124c1cb82672522148c13b847f1e0508f603c816b004216e421a8397047a1a6e0e580c88b230ff4164869700f605ac34d84d709a600cc2c883968d47472404f89028d374a441cb426784ce07d234bd1630591187e26085dd0c1f22cc04b88648bcf0d8c5df85e719ea0dc467945e7930e143c4bc44bf86ea2efa23fc4bf25dd099e25984af248e099c30f92910a3d0b2603c816b072e4a4417482c908fe179c106924703ba12448b545e7895e183a23fc079092211fa25bc16b1c6511fe34281f506ea0e5c9488671059f09dc67e42c9872e0ba4948868500f212cc0b582c9042a06e414981dd064e008414f85f70922039c92383750d5e12bc291841f02d60b3c2498276859f348c66b8ce91a4e32ec84d8d2885930e5c948807902d612dc2f38697064e11fc2fb85bb202e1244342807902d607d4338827705920b3a34bc39705d20ff434280790966001c25786710d2e0204244812b21691a5e1fe8671000e01e425984af010a12242f4813f274519c624980788c9b124403c45e7872e4a4425785e7248e183e29184970a41179e1cb929100f212bc30f84910a3d174e8aa860f1122160443844b7872e0ba494883fd00b21a140b588410faa22fc10585d3041a077427085f709fa12dc457850915921cf49238a1d26060c1c80b84868ba722fc1f4820b0d0a21942de889b011a02a4338903f0d42179c2ea85d3114e22ec0868e608bcf441c8aa88c4896f0e5c948868510ca0ff402c807909c212dc0fa889a896f22fc3ea808d2496143c24888b2814f07d42ee8697014e2efa25ac4b3095e177c25b85e0859f135424882ce87fb05ac0ef83fd09fa0e5e03c84b3095e12241cb43fd87fa4a4410c92b5095e12cc2f3848900f10ff60b581df0d0a01e420f84b50966001c25785bd09fe) (ReplayFast.packedGroup 6 0x1f6617083cb19e11f5e0b58e268fab05ac01e803b070a06e23e8c4af0a4a14ba3e7c05d1da91f261bb8fd322891f16766934b1bb51f0e20593388f77165c97e859e8f730ab411447b780ba3faa3b7c2690edd1ed61b2834b08da0fea3d5c43b003a10ec1b2834b09160fea305cd1d1a42182c68f42e18f563b1a0f0c2e103c11eae9478dd48f3b0854575479b860e0aea3c6c4172069044e08980c88f030dfc892475980ba471a3abcac51f720362235c54f08d610dc20046b98e461ae23a4c4a9079e443a056c49b01591d062a691848e770e0489247398806036a39aceff0bda3bea395c01518b91c5e77290311ba51c5687583448def068426346f59dc23b8c9e48eda8ddf4fd419846eb832a3f7225dcc5309763332373cecb183e451473a437b87c20dea372c215224d1b8e212878c8daf03e489d43db8e9e3e7c1bc81a307b647d236ac40b08523f1a368c05115051b2e02883cb1f811b1e24992bc8be70f2c55945a7882e4fc22b0c41f27fd10360f692ff1fea444a1d2c05d245d0c769f286d085a31b1c1d291e504aa103437182d10b4e0c7414585f30ac50b462b0855d05a217ca363c62d0c5e1572362c3ed07350d0e1d484a90d860d0a35cc70721951ad618391d88d5f227444d800a88b30a6422c46ab80fe2a12353c05523a516262d18fc50b111a9624d848d02611a8e92693028d4340cc017469b801e004c5d74167892a059a34bc46308ce3cd22d2d15f0ecd14ae20f920e803f1324263862f0b4a14ac00f464d84be1932342c14b147119c62318b9a8a2b1ddc28a46678aaa407c35a464f832e193691a8fd88b27097c2c9417184ba05c2323c00f1841183e1d19042896f118425b45fd8342442a269d37709a5177e9db8cf289d70ea483c834508060da427545db891a139a2ecc2370aa91756222916f09321e9a2e9c05103da4c2a2cac37703421d548bb4593801e43ca2c8c81323ed15b626580748ab74af42cf4555834614de00781768a67056c866453185962a1a232c46507b114be1ea86a28a23013c3f1450780a64f6a27dc05127210fde15086c485af136c1fb42c988060b220dec2d7037904461c0811089d3014c995447b88f64faa0a9c30302a5139e2a2932e85fb0bf457d44bd8496199a25ac4df0c8d019e0338b8c805700ac5c443dd80622e1a1edc00f24e90b962d585450ae60b949994397a2da0ee40eb924523e6133c810839683bf077c10a8a74806f00dc9b2439783021b4c1a78a7d0a0e141426d84ce82e3098475141479bd609746e340b9a0563772056c4950b3d02a60e28b2280f30c4c18680e680bb01740b880ad205a02e432680a90d0a01e4257814705f609f41ba821f0a7d02b605c864d015202b402e868500f212242498397028e1f2c29b8b5902ca2a0417d837482cb40ec1c2856b09b102e632680a9017202b402e81710d0a01e4257816b0b7a12242498397058e1f2c0fa889b119221ac481891106ea09dc48b878107b645543e2873d0a5e14c427384b9097a23fc48981250042405434d4151817602f42bb40a980f2124403c84b50152124c0fa82ce815312d405c805d0d0a01e42448493072e051c0b287cb21c214fc4358903122e0ca40fc821f06060ae43ec810307ba0544353864f015201642b684e8817301e425781e504fa079432680b900f212242498397028e059427d82cf00f2124c02e84890f9605c4003853f255228940f744fb80ba1f2c0f281710ada33f413b853f0652087c2fa82b889d305ac6668cfb258a314a05cc1e500f212bc05c827d8922124c29240b9815a058c13e84c103ca01740b8868500f212442448493028e1f2c3078187032a08f461580b910ce025c46c40b986ea02e464a816f07fa02bc52140ad80ba05c43428079083e13ec05681e50922122424987cb26ea09dc67e8375043602dc01b83631e163bb41e589b311b2139c7c944b79ffa0fd213ec4c1096d07be1ec827d03de12ec46a83af09d112ee0e28cfa84fb34949628c94815b1a1425d886b02e2232427d805d00f216f424884890926240c3e5891706064dd44888277040a0f6c30987c50c9e1cf429884b9015a45cc27388fe815b05ac0dd801902ca0e5c02e856d00b202b43ec821b00fa06e4193827c89f701e42488671095e149425dc4bb028d0b2616489f30aaa24d225dc30714e1017602e84b580f212bc2488493028e0b1c29282fb860e4982164c55b13e50b1e24884930a3d0a0e466816f123109f63428079000e0b220b2c39705be051a02ec07900ba09f424982c7064e0a5414182c7065e0c9c1958171000e059417d8147016a2b8c15c447f924a144447942fb8d0a01e400380b500fa0b262448a21028d0596163832b0c0e0cbc19381f300ba0a541498079092609f42c981710d0a00ec16484f709aa12440b5837504ee029c0b28cd71a4e08dc44f42c98d0a0b1c197832703e601741498295007601e42488375091213ec5df83d9032a058a163c07900ba124c1638329249a110c13a42c780ba0b1c1988305028d0b1e02e827d00f20c9413980e30a660174192807904e6038c13e8283896a030a13ec079096612bc0b593c705224f74521824d0b2a0b942f0405d80f2124402e41ef8982314a05cc1c51e1502c646487d900c223fa02ec1f502e21a140b580b9020602c40f7827d119221ac48188f50fb2)) (q (ReplayFast.packedGroup 6 0x38e4233896881a312cc8d0407980ba01e4068821d06ae054c239848f230621fc08280bd10950d5e10e807900ba0d5c239862d135d0d5e0b58dab013e460c18180bf12490c0e11b84191bbd0876068805d043a0b8404f830307963302181c05d055a0f2c681421da60e007424a84410859054e4d780d1021a18b41ab887e81e3027c259859f01da0acc078842708563bf2085c00711c22334069863881a3017415f89630966001c06885c302a61224087848d12ce25cc08583b3127a167c07680d30b0a1042085c15300ba123400382bf01a2042c2e14153889e124c03c805d057e25a44b1800701a2170c25984af12e6087418181f527ca28741d985090a3e24f426087c10f8e1aec3548153085a0ffc53780bf017a180c48d8843183611ea260c05d057e25a404f84b30c2618542df857d04be16044b88a8f12de39941ff41538196287402e82bf02a6023c3ef9293150212147cc444f80ba0afc25984010ce9034602e82bf091e25a41ab862c80f3017415f8007095e034434484c100f2149422789630b864b3c24789691e2e119c6ee4079895e07d403c9316889f034426084af089e149438044c18936124c074444f813e01740b184c1055a340c343844e8d13034404f84af029203a4073848909260ecc292821d0e021a2415684c199821304227468982c601746f18687021a2432227c3cd12050ece25781f527ca2874344851e843b017415f810b92c612bc47c8525259e0eca068c05d057e001c06883eb06ae042c40289630b861a3c4b48489091a259c4b980cf089e087447c8097196508760fa86a30a12087449e473f99660f2c6b2468f800e017415f83570b86258c34788f9012e340c2338cc08d1f001c02e82bf06ae170c351893d019a0c6e02e8d3108ce35ca085c0d106ae027c02e810b05660c6c351816304ba251c438810d19820f2c98382e0863712cc22e8401013e12bc18d82ad0b8a33042498525122e13046ee431b8566027c0b1825d08ba0d5c02e8d031bc608f4086827910fe3fc4174c3cb05c10ace04f805d1a620ab46b9410b81a20d5c0858cb305d212244d7888b011e1fcc159809712190ace25781f5063645a4159431b943a4f9404f805d057e05ac3448a5114de0932174ccb301a20fac02e84b3095e100400e82e1091a0ba40fa93e5143a142428f86890796001c4d589491376206c227821c85d312bc2928d6d079e1a3a085c0d106ae027c02e84af06361234244816305d24934981852502161c0434381ed055a3302380c09f00ba37741568f168217042c484431b81a20d5c25984af080226bc412888b019a254492684932606279c292831b12190d5e259848f092a1002068c05d08e6058c2168167092a126c0ac830f062618b44128951139e03441ab442d80ba11cc15f842d0ce91a5e02e82bf08e619d64b4862d80ba115c93b8de288af119c02e927c885b0174239809f085a0ab477f8d731a06118c0a5888a885b058c02e8473013e375c6f18d311982118412e89af1116254404b924d25190f1e22a8d7086af017415f84af0a4a35b4594890311f20b841e78cb285d3361412e814f152d0a5e99f894683e723fc483833b11f5056e02e84b302d6279c2cb859f0b82093c4f2917103962394497816f1515027e0ad848b03e61f3c02e82bf0966124420087e312d20b841e9809f03ea24320f9c15b096646840ad83c50f9e017415f84730fae1f8c4b48dd100a644dc764871b0e3e3e0c7de83f316760d6c201907b0e2d056e34b815b1ba23ad4764415b8d2e1f3c02e82bf02b61f5c0f9829712d2119c9838de6852f12cc1ff840300ba0b841b18369222d07ce259815b07fe100c200841f0d2e1f5c00b81f30dfa3b2a0f9c15b0d2e1f5c2598401083e0ffc20181f3052e26bc1e487cf00ba3744767850724e20e8c3e2841905ad0a5e25491470e220e441af41f38966056c1ff84030fae1a5c02e82bf12c625a41c8914682b70fac22e848d091e1224983918308061a5c3e7805d057e0a5c4ed89671356221c31582f70fae0b842e0815b0b0e0f2c1e389d71d9607cc273856b20e6275422a8279228e445c06583a708ae19d214bc7cf08061a5c174805d057e12cc003816b052e15f42cb80210fc240541c386f10fce18b43ec85c312ba056c1ab844b1bce38f42168053002e1cfc8f287008fcf017415f897113160d5c17047e189ce07cc02e82bf0f9e1bc434b8ec702d60f241ab8343222e390c07a8e448fb301743eb82e106ae445a378c963137617044db41f380ba17fc30180f5064a0cb40f9852e852f100c3e7805d057e41cc3788963137617042c2857f136e251c4da82971cc91bc634b816b0de2379c9438e3c8de312bc0b583c906ae10ac88b8d491c8a436429246979d8a0ba634b87cf00ba0afc3f084730fc61f5c4b489af05d200743ec450b820e09e4839809312a10ba63e787e3135e017415f89690a161fb449787e900ba180c17486f10fcd1fb602e82bf12d246243f4c9e50b82124c4f3450b80ba0afc4b487cf095e106c89286d30926279c2e089e522e223943f4892f0492181427b82c713ba142c76747e9896608b40b78577027222ea3f3c8e502de22ea3f1c46108ce37a23f0c4b323091a5e02e84b30d2e461423946978f9e12cc8c281110d2e37a46f38461135e0f2c661469780ba0afc34b8969135e) (q (ReplayFast.packedGroup 6 0x18140b581cb167a02c409a803f09ae1c0c136d12b00f1018603c800700c104d659e807905ea06cc89580e3895e05ac0ed9196816307cc2b5824100ba2cf411d81fd0c0a05ac0e5802100f212bc5e9912b016602c417a92eb232d02c602f807902aa0d8c02e860509ae4d8c94884f703ea14bc1ba8135083e124c0718cf502d602c48398ce91792335c5348d168163017c0fa86010c2202c42ef825b8792192a09ac05f06c633d49de91a707b204d40b783c911b109060f9856b02d617ba101c05f06c6081c14b8bda83fb07cc2b5816b03961a720f9c07900ba001c30182eb05be4ee202fc491055e07cc16e805f00f2001c0aa848b025507ce02f807900ba055415780ed060a0aea0a7c5df0bba053c5e483791155010e11d800711f61abc0f9804281a70b24069892882a7311c098414f8bba31147a981fd1ec104f6194832d0575042e02e82b081a70b244f98557138d0346496891b125223cc1f28939126e0b2417986e880bf0d5c24884b3072a017a030c30b0d49017e06980610922125c22a849901a2017c215842908d2053a02fc05f092e12bc24880d308aa008482a82af09320174245931d0a4216e4068813d00c2042c4aa895b11ea14341918d9724f610946c8410b855e126402e848b263a03442c2891713ce061c6af84611aa9034e09e80610922034c068848b09320abc6b8805d000e01e409582dd05760ca40a780bb04da054c4b2825b256a0a0a069c491093210b4157805d000e126403c848b02560b7415d8329263a080c03084b302d602ec4b280bd0aee4ad4069838b048223ca069c13d00c212440b58d71030e034c0858e2502de21b2101c06100be01e402e8007058a122c24c80d1055e080c4a8812b263a21c401a813311ea1f741d8808d07da347a162c44f0407124424c842c827b017c248813d1146080c24b84551ae2126415780f1043a00e4080413d893204f212dc4e5020d04f6030805f092201e402e80070916125c157812b05ba0aec194813d1ae211542c28203118904f60788163058901862488061092e276a030c05f0922253402e84b3095e18242cf848b00c222e409e84550042415424c82af13a64c744848521030e14346ad82611d2504f602f849100c222e424584b30c12167c4a6805d04b604f41578499043a4c74443921912121fbc0c3808d19d9096e4e7807900ba001c0b5812f24de18d449682db05be23844eb816f0b7e39ca030c48b0966017c24886090b3e01841018455027a00e4801420380424cd209ec9cf096618242cf894d00ba04f44b385c51e8a3b0c12e8da8827b12cc304859f00f20464216406180f2001c8e2405f89220c6c24b83c706ae0abc23d92ab04060d3c02f898113b62384245829f090a1fbc4cc80610c560f8c0b089cf24d211dc39389bd200602f400c813d10a1017e95584b30b3e0a7c242836500be256c4d3898f0ffa23bc1ef844b00c2096c200858e84b701e408181270242225c43180d316aa096a02fd2ab0966167c14f848506ca01e418085850786048402f8519190d0f0e259840107cd0c06315834f00f2040c49f87dd1286233422583df02c2018412d83b124d21c9a101c3c7055e11ec9558497096612441ab859f06360a7c242836500f20174003816b09161264068812b263a0b7405d80bd057608ec19483c3037248c4101830107ce1f744a8887111ea252c04683ed0c150f9e083858509ca35c2180c10712b6225c0498300840726043f7894d13b626f449689cf11c2221c1f3845104fe11d4101902e88f701e4245849912c9115e12e8d7087630ec44a543c786360f1c227c44f02010f1e03c805d000e00fc2458499055e04ac16e82bb027e0ca405a431b892e0abc1598491093203c402e848b263a12cc2cf831b06ca12bc1ea852105ea0f1a227c21d055d10b60788d70882303c41e34395892e167a18dc35700820c6c2488395093203c21cac0f700822f5a1abc2b3055d0c6e02e80b706520cb415d82af80f2001c24584990261098e14f848500ba12cc257850314fe15e492c84b903660cc417782af1926305c4a18921240e26843f2827f059a098a157c4af0a060abc1ca4207840e30441038be717a90ace40a821d80ba0c9c19582ba82c70a7c91b415b88fe24e20a9c16b1c6d0436317823704664d0a084cfd504f1041625991ee81e336140a78820813f3f6c0c64079813e01e48d18079092201e404f80f1091612cc81e862d104a273c0678499111503c603c848b00ba0afc159831b12d1027e03c849900ba0afc03c848b013e25a4068862c813f03c404f816300f2122c02e80d1020a0b841e98701198218b40f6890c820b017403c80d102120da4082871702d636ac9588b3a821301e41e2835b0e1a18b438e92b1074104160b1805d00f203446eb84970922122c1e2816b069e08ec2018f7d084a36ac6f1862d02b641ca078c09f00f20f1402e84b303ca07d49f28a1d092e146c08283d305c2058c24880d101e2093c35187bd0db62a7486c83690b2e135c01f92591f2e449438b410580f212cc8d08696813f027c0778079078a017415f816302a6019c245810508ae25a41568b9d1a064ac424884990212222c42a814b01760acc0868237017a1e9c4e08bdd032a003c92e86a10e46129c1cd415381a201e2086c91b10da04344974105813e017415f816b264a) (ReplayFast.packedGroup 6 0xdd42118cbb10ca228c06688068243008402f8da50b7103a605580e3004200d402f8079096600ec07485b90b7635f40b2838702420ca41858305016a053c2cf412180ba12cc00382bb02160cb416e82db0af202d41a5808881d3017c8f883850156132c071805f00f2017425780e905760ca41858309060a0c1c05a851f04ee2594078c52f14ca017c259848919fa167c078823d186e41ca074c035000e12bc19682dd05b602d4280929481c702ac010803500be01e400380e30262048409c8157093612540b28273003a16e40978041099603a2097c0ab01c604840108079000e04c40b285b902ae04bc26881b3007a0cc40a180b4827301e400380e303e5048603c800701c604c40558021024204e417a8a1f041e055402f84af0a46001c1b1852f00f204c402e84b3249a126c13b849502ca41cc200826712b6254449e894d052e07e42e284291ebd048603c800701c604c402f80ab004200d402e815502ae126c24a816504e600740749055150203dc103895b12a224f414b85c5188503a602f84af0a3e07d43e8827720e6099c4a3881112b2256c49e88a312aa23d40af828d03fe14c2071c48f01561224010805f095e03a4071827302b61234292851f042604820adc05f000e038c0fa80ab091201e4074802104e603c4094801d006a12cc246846d0b3e16dc2dc907302b615e417192ad03fa08ec81d84cb016609dc1ba8cba83fb017c3e8803500ba12bc1de92330a0a25840fc825f214235620fcc05f0e7e251a0adc07901d202ac01082730966167c02f81f5003a001c3e880f10252033c01a805d095e15bc31e86a70282106c1de8331246607e428289611aa2097c408895912b621c449e82890906170429940e3891a0ca424480e900be007425780e3061a07d428f812181560bd401084b30b3e03c482a9221008203dc10140e38652001c03c812900be038c1ba813f0169038e02f84af0a4a0ca467e805f095e1494055803500ba09dc17a85410996010491080f7179e2f141e486f0819f02ac010805f00f212cc00384af02d6154c07185bb0b6e35f408d841d03fa4ea40b280cf0262122424680e90b3e4934139830d0a4a1f4405a83750faa33f40db827702b6132c11b80f71775033e2a9805d019e02ac01080e30b6e059403c81fd018605049d4805f1afa100c153812105764c74194830b093a1f4405a841f06ea0fc41ec911b0e6d033e055802101c6154c2db816500f207f406181412752046c02f8d7d00ba001c0b580cf04da04c498e82bb06520c2c120426d8156038c2a980210b6e046c0fe80cf02ca01e49d4805f1afa12cc0b58489091a03a42cf924d04e60c34120c7d1016a08dc1ba8cd282cb01e4259816483fb0304190806082370e3c03c40cf8156154c01085b700f2030c0a0811b0966033c0b2c15502ae09cc05640cf9236203c01a893700f20174003813110da1224246892d01d224e406785c11b35046e02f807900ba12bc08c812105764c743a5830b07fa14940ad8d1c81c7154c055802102d64a82058c4950936165a055c079015602c408d8489091a038a058c0b100f2001c098849b00f202c40038131096607f40b284950b2d07f603c80b1000e07ce0aa813082cb02c40a8c27900f2001c0988495054902c603c80ab027e050402f805d096612bc08c812105764c74194830b060a14940f940ab80f201740618061021649bc18581570912038a030c079000e4ee201ac0ab006a126c24680b0806b00d424a8150806b12cc01a806102a200d403c84b3092a19e20a8c05d000e01e4055816502520bac30180b1006a12cc244815101c5059602e92e0816301e402e8007025604c417582ba815700d402f807900ba12cc0038325064e0ca430280ab016206940b280e3091204c435a830514f607ce53286b3016a0dd40e59073069a098465941cb80be180467e40e3896603a42cb827901c5069603c8007091a0c2c098416580f212cc0038165060a04c424480e90ca5059603c80e3029f12244b240e389661acc53284108163055c03c40ab80f2055c01a80b100f212cc00380bd025204ac18280aa816301741928603065201e425980070aee02ec094812b148602ae185848900c3166c152404380f2001c05d81290256290c141403580be01e402e816b0042072c0f9856b03fa1814021856d048216e401a912b018e02cc5e98155015645ac03081f5029d02ae03c815500ba001c15740358086008412085b902d6072c0f9856b03fa017430280b10ada059406380210b720e0c00c84b90162460c270805f00f2017401a80e3092a126c322815502ae292415d833103ea127c0fc852f04ee14b483987870f121cf431e86770d92138c0b083e90156121c14381a504be2edc04888f481c712e4010805f00ba12bc0b5826d077a038c8f583290a4614bc1ba82bb04ea18a424f8277105a138c3ed42af857609d40988283891203b2120c16b039607cc2b581fd00ba181402180b10ada008402f80791afa16ac340838d073213f4063803503ea088419881570c4e053e1ba82ce8163195409c404380ba07f430281f30ad605ac0e5802100f212bc11d8241016216ac03a804303720854281912b0779010e02f868104760d8c03c84af02d609b41de91eb0a061a4c01f8bd30086055430f81358bce053a058c24103e615ac11d805d03fa)))) (q (q (ReplayFast.packedGroup 6 0x31a084c385224904162a285ab13fa136414986b281ff0dfc91f40f7800e0ccc20d8a590da64dbc17284f50b9e110c27340e5800e297c81a833301ca002a078c381019d01ce039909281d34e1c8ab8fb9211d02a633180a881c7125451940df83621ccc84287032349034e07c91ce81a3424c0688f98819f424c7cc80cf01a3086c14981b8819f110451940bda2661db485440b5888a4742059c22d08064cca055c3b52211029e848872c80df001c3d380f9001628cc187803b27ba09d4061832f00de4b8a051c417207502467c18f7b06ba47f40c64079821e295a031c37f20ad018600792cc80bf01045b984d880bb10ec51987a7061e46cc13a4043800e402a01ad38d01ea16843cf4025879a2aea010c6170f75001e03c802500c61974021802100be12bc07f800703ea4f9401a849b062619fc28f4035800e4f940fa802100c6009401a805f096612bc051859f0a3e0bec03080bb017a15e45b980ce800f018c02f8025003a01e42598007095e024402e812b091a11b42cf8525014e041c4d589091d7e221a053c063096600940108007012201e402e812b091a167c02f84af0a4a02ac5b98553003a1f4403080a7020602d4059876b09c214fc13b907319fa097c11e40b380be20fc419825f04ba128a02ec0430042024403080ff00c6017c012801d00f2040c02e84b3024e126c0b284010c6a1f4416180ab16e6154c059810701a202d406985bf08f206f42f8883f0f5e40fc17e40d380be009400e84b30802142a05ac063006a02d44ac40d180c6256c05ac25f08ad02ce012803500f2040c4eb885113b6273c2df81bc8157018c01282a48123010c01080ff006a01e425980bb028202f42bc80910232126c0b2848f16e60542048c091014701e402e8007034a12341b34091806a12cc2bc802500c600842cf8b730549018e0218025004200d402f80790966001c257829500c60ecc292809104f20acc139924d064a0c3c09486a7017602f405a857906ea1eec81d80a28123008407c804280c7008414a8079000e0c4413980df091a04c409580a71561010e0128021096602440218bd30b2e166c18891ba8087024402f8025004200d403c84b3000e12bc24080630086059403080ed0d4e04c405d8141016612342bc859707661eec1ba8525014608ec26582ce814700d4257816b077a48cc28284bb03de2322021c0a700c60094048848100420594076804315620322031c0250122120402f801d004200d403c805d0966001c257816b080602fc05e81650236018409580ed054e029c22e848d060a4c0c3bf80b70a4a1f442cb82bb06ea0b6c1ec80ab07120e3412984cb0836028c282846500c502ae010816b0efe024402f8025003a02ac9df84650b5644942a081348157017c012801d277a43d468c4091804a008403c80910156055407682950ff602f403040ab817a040410e8060812300840558101096600d401080ab17a615cc13c8025043a0a6c04880cf81a6115478c40ab804a12cc010803500be01e400384af02d6055486c80ed052a1fec08486a700c21a9419283290166076c05580bb0a4a1dfc1ba857301a6034466c8465277d02ae010803509662dcc05d8578804b008401a805f00f201742598007095e05ac24a8489092604c4095821d014e4c7429280bb0156033c074857901c61dfc0808025088616dc26c854081c702ac074823b019e01e40108495000e1224098821d02560b7405d80a7156212cc0b5803f0372038c3598a7912ca4ad41de826281d30084244849500f2001c1be40e380be02ac1b18489092a01e40038131014e08740958ab109660ffc32d8446819f122424a8079000e04c40538965016902ae0108489092a017403c800702624c74053805f01561e141ba40ab8042122424a805d00f2001c098931d00be12bc24985250156110429780cf043a04ac05d80a7156200d425980bd039615e45b980d319d6097c69540ab819e008403c8495000e122409880a702c60da410e812b0176017c257849300ba4c74292841f006a12cc0b580bd020248641ff857906ea111c81a91a50a8202aa067c36900f2008424a8007091204c410e812b0176017c257849300ba4c7429280a71562107c01a84b302d610d422186b3017a040490c857906ea49641c284cb015709dc34f409180f2001c352402182d602ac010809101c6029c0db81b909a200f403c80cf091202d424a8964819f0244055802102d6038c05381b909a2033c02f801d0156024417a80e3060a03c2067c0e3014e05ac0558021012206dc01e80b500ba0aec0858144814f017409e4091819e010402f80e30156008405387fb0b72299426b82fb150203dc10389470fba23d40488bbe814f02ac0108165019e0104071805f014e0bec54080f7097d029e055802102ca033c071805f00ba135c3408139019e0104071805f06520c1405b80a705fd033e07180cf0156008402f805d01d2048426581050b56059434081f5025e0b7415d8329061602dc13b83751a4d04be055802101c60c840614105825e02ac07180210ff6299407483890b6e041422381210996017407881398576042c16e80c281e3038c02f84af06160c24183852504ee03c424e412f815603a409084cb01c6017c03c805d000e12bc00e8d7d088212542448493058e09e498e812b04ee0b7415d8329016e) (ReplayFast.packedGroup 6 0x471c6ed41098a964c12078c22d23f503663bb93588173107c22e872c80f336f403c8de0814f100c3b14079817201e46d580a707d611cc06c814d0ece1b8408481fd0ebe3dec3b386e1040e065c860846115223ef43c980f104ca0a94942823f1c0d0a966f88d3321e20da406840f181e24a1487e852b17f503c65f680f11a6507f63b386e1040e065c0848a911f7a1d7c7bd830327b237c4878836905d505363b386e10212095c0a68bfb250a2fb20a6c7670dc204242308a911f7a1d7c7bd8195218a05349f08de6821337d49428e1881b303640fe8109054a1184892836905ea065c3b3875d152219243a78fbd031a13242c190fc85eb44941b48bf51c0a042c7e68d38854b37d47048e1318ce1d7a0fec11102122fd40fe8bec82130424003833308361b4c1d19123082904260b28df481b31e0408484b7084a036412b8bf081b344941b4815b01b2097c6f341099c120a940848bfc854b37d40ca8a8d06d24492132c1bb17e22fec1528bf5084a065c132911481a3034497642f387020baa12bc2572075053621293111f720fba053cdab00f20bcc17a82fb06020c0c3af8f7b014e2b043b386e11bd63f6470840a784be05345f68437014d0c0e0ad825f0ebe37ac2ca8de686030bfc0a6815b02222fd45f68bfb1f4e2f4217fc7ab1f210bd603c8dab05e60bd470581fd1bd10bd6356807885e74f8417982f505f7383c1018de885eb0bd482b838517e2169c5dc42f5832a003c82b841706d21d9c32f86b7005e4a0c0bb42f38d5a37a40b2810917e508fe2128c670e5e43f20f9c1a11515034e0038333223102e66f080791b5607cc06980b91bb2065c6ef864d1ba102e600383eb15e61d7c7c1823f022202e211fc23f17d50b3e1b4905681a7034c03c423f8ebe3dec16741f39bc201e46d580d327c208fc0f9903b08060bcc54886dd250a050c6f342f39f46381a05cc4f3017237520f9c23f03e6080c6e8423f800e4f8457983eb0ebe13cc6ea8a0f1bb907ce5fd81651be104de9b190532719034e82f8dd6817b10cc8274091800e0ccc80740799ba6378409b807907d636ac00b80911b9e2a3c1628dc3197e01441a88dbe812336ac09b8079017a02440f984610eba1d9c1628f9f0c9238149d28197045a430469b823f0ec6034c5f8425788063d3a0f9ce131c12065c1b78a8d1be9024604884610ece2a443708fbd058a379c12f8763214a43f40ad8403045a10a45f880c701f234da048c0911c1104d68b38497246102462128b7116de12e43af80d91f061e4c1b4836d06d60d7c81583c51c2e00d470a92710816102457286510b421e8404882570b5102f66d58017026e01e40f98de30eba2a442548f891f7a02f41758369226a0ea43688cc8817b2a447de87670c921d743a78f891f3e08fc5f582eb06d244d41d18dd9032e4e9487b90c1098e08b40e18527017a04d42558502847f3e7c0ca823f218a0f6c6f542eb85ba0d9205ec017017a445c0698d3e84cb16042d98b2c83e7378c5488fbd05c61d9c324875d1f3e07cc2a98beb047f06540ad86eb16464314533825704ca0b3411f81fb16d62da47f042e3a4f60b7620f90fc859f06548628dd0859336c46ef42c5884a12da03cc0791bc10b0e1d590e485670ea487242a595822fd20f7c37118c9002e003800a80f304dc6de80790ece1b840f78daa829b097c1348d3280f301e40a684a90e4237546ed83a921ca33020a6c2a51bae001c3af8f7b066e152488c823c80f336ac03c8dd709521c843ae8f890ece1b842a4814d055e1f146f690b31a750abe00b92b121950a9612f8dd080f336ac03c8dd7000e0cd42a4814d22321d7c3c98de31ba234c46ee9131245a0c0c940407984be09a46998de9087601e213bc2771bad0a5e54a86bc85070de450d4277829a34c2136c0171f0d099e2058f8684c74ac43ad423da6ce37720b5c22d0dd504de6f081371b7a05ac6d58263047a37dc6f2842504be44c43af8a91151605cc7c18fbd1f024be41af423d84da151c11e84ad1baa10943af8a910f263ef41338dd084c7374c131826d9baa10946ef8dd1081608dc94d42639baa098c6e8426784be4b443bd42638a8e009c6fc8403054e4a62129cb531ba909067028e071bce08dc9d2416b9ba636ac0b58241047a37441018dde83b7076c5484241866e380c70683a909521c848728cc4847b001c8ba8dd51bb6377410ec3c925622aea101c23704be44c209bc1371bc236f41018daa840f37ac9428e10840737446ec81fd84be072a0fcc41f1465072e0cb8a8a826f37846e98137039636ac6de81f39bbe102c00b81ef0dbe49e454141ef9bbe4a146e841cb9bc204dc0e58dd283b71b747ec41cb839606de6d58ddb036e12a20e5c7591b8a36cc7078de9046e164c9f48bf2836f0ea456f81a5808e010a0b5c7591bad04de0038335026e04e46f08dd31b56376c6de83a924e2496c3ae84030dba1e5c7c491351ba20da412f90a5045a19b41b285a10b1505960ca816384be2a2a0adc1951515054620d8026829f0e5c26d918a828710943ab4139800e4d5a09ac7670eba445c35b874f08064d247ee412f8ece445c35b84031fba08b4999412788163e8a090c425168100e612591250072062208dcad30bda0e8c85d41198c4648c2087c5450496106c99986fe8217001c19980f90016106c3698ae927a2)) (q (ReplayFast.packedGroup 6 0x9ee21384b684d7106c89286d306d20e8c8764267a09612a2132c00f152500768cc84a9078a3efc16e801c84c70eac5614239808e002a0e4c3cb035a2b3c20f845d0f7d00960288024828f093c54c40b380a22cea01ac3c506d200d2053c3d327ad01e6577875e80c3098463840318746029c369402da58645742b1401f803e36f2011c3330549007e03083eb016601e42be801f005a11cc01180311b5504260098fac806300c40cb875f1ef604246e891cd15223ef436e875f1ef6378c87e841f028e3f641278a331a61051e69f93c103190426018875d1f3e1d7c7bd8197037609940c6818b0212099c23082bf03922c92084c2f916d62da46fa8df117da11842aa8b2f06ee09fc11c81fb1f9a09aa018cdb51c22384c6f5823708c21d748988a911f3e093c0a38fbd1a720fd420f8a33025e2fd2011c061005a007c059802300f20424131803084cf38642ec8bfc84c72a447de826305e6378a131c75d1f3e37446ef85d917d5042603c80230166018400f802d00620ccc6d68dbb0ebe2a447bd8fbd05e62fa4831825d1a5a45bc00583c5008e4662018cdb51c22384c6f582370eba44c454881c7049e051c7de8d3905e646ac91f8bf501de0da40ca800f005d00b603080b3004601e401680311b56065c084875f1baa05367bd8f830c2e137c0c6818b049e07947f1907d0a4904262a580910afa1d7c7bd8f83032e3754084818d1ba2093c12e814d14664bdc660403181663762016c02300f20ccc1d28079004602cc00f854b012237646d5875f1ef600b49078445055d00b63ae8f9f032e0b246e88ddf247e17641b48bf7159a2fe200fc06100f215f401180b30a8a098c13385531bb236ac0cb875f15223dec3aa8fbd005a034c6e88de308c23d3c87e8403089208ec99183690f8a0aa415584c9031a00c4142801e8393088c2aa8bea805b15142a9857d1baa00b408581c8805b065c5f5800f06ee00b2133c091069637646d581090ebe3e0c7bd8dd51ba24734085814d84ce34f2084c27b1bb6065c3af875d0cb23dec7cf8dd51582062c0a6810905f209445fc8b6d03fd098e03c80b30a8a37646d5875f0eaa3dec0cb8263055d0b263af8f7b055f37448e68d3084f71d543af41c9832e1d7c5488a8b0eaa3ef4127827b1e9e43f4201841f047607242cd427b9c12350c0828e1684cf40ac2138d30805b1d7c2548a930cb21d54368804d005e00b426384c923c219cc53041ff832e003c1bb8555005e1bdc264845b03fe0432132cde71c0e2fc4129c6630bb104266f78bed021237b20b5c1ed14cd04261bb8108829b065c6ea8a7302130f248d640ff87421c7431d40b380c201e4059802281ef0ccc1528a2508360b9427a936e816736ac05980f71baa12a4390875f1f0609ec66040f795221b7407f93e904a6003c9588a92816702cc3af8f8301ee4494698836925663752082c3c9211502ce9f4837f0209018603c80230e82375a011c079021201840598023029a36bc7008dfb1bca37f47d382370eba2a4469a91311f3e3ef412785d921fa07e45f7414d82d6005c13283610eba1d9c0a68f8924364d741c991c284cb005c13282668047018408480b300f215140118daf1c0237ec6f281970eba1d7c548874f1ef63ef48e690fd1a6a107c1318df71582093c2cd8a330b4242ac5f74263a47e0abc0e4c369258d008e03c8061021202cc6d58de308c209943ae8a911f3e3ef46ec8197274a098c87b90fd083e0b340cb84a90e420f043af8f7b0a8a154c88f8a8b03f6093c0e4859f0d9e18247528c490045099600b875f09523dec13282c90da232c48e68dd085931b446634265a2de0f140d2919882d70fac55f8db11b6d02ce0598dd2825f065429b40b380c2042403c80b31bc6118416440b39b56005c132816b1bc611842d580b3271a49441b48191025d02ce2d585451ba237746ea876301660d5a0b5cde30eba12a47a78f9f1f7e100c171933302d62faa157d16f088a4cea133c2671c3109de0288094847b3ef481c932280c3374c6eb8061047a01e2129cbd117f6450c5f6423d9b5615346ed87610e3a1d747c482ae83fb001435c406180f236ac03081fd1bae0d446ec8dd51bba0f243c141fd8e62375a030c0791b5601840fe83511bad07f66eb875d1f3e1d7c11e80171ba2377c0fe9272847b16ac2a6875f1f063dec6ea8ddd047a499c81541fd9ef637546ee823d0792061c06c406183fa375c6e88ddf0a9a10e411b827724f601845f541fd9bae10e42ed8ff0821304246e941b781b21d7a084cdab03fa04240db825284c7005c5a992710ebe1d746f384031ef63e7c7c491cd274a423469b822d21322fc2129c0171bb2098c00b825284c74c647c041b7836e042608482631b550d961b793c486c3099c70841fd80f204240fe8daa86af3e749339130800f001c8004351800e14f21a6c00714150d2e0038af28647001c8714321800e15a218dc00722310c2600391748607001c8074301800e42c217dc0070cf90bd60038b0685d7001c3d942a5800e2962136c00706c10476003811c83fb098c00b81fd002e09963b084a90eca1b0c2758dda83fb376c0fe8dde84c709b4201840b004e377a120c4431465081e2d0855c83fb102c8759078829b198c12041099bae04240038337247605346e983a91baa37741e482628213042403c414d800e) (q (ReplayFast.packedGroup 6 0x4011801f0b7a0ff418f83cb00aa3b6c6108ee3032e04fc0b58edf09be185c01081e50a4a11bc8e240218a9604fc1c989771ac6107c07c8ae922fa4ea42b78020863f0f2c21286e3063e1c3c38986dd0f2e19241ec43fd85c601b21f7c06d0046007c1f783fd05ea0f2c007801300022eb49a78a2287fb01b4011801f07fa004c00b83db87b6322a1fec06d001e005c6108023003e01b400b83ef06c2004c64583cb07fa422c6b143fd827e03e457493a9080608b47be841f1f3628ca1f7c3e700da003c0098023003e0fbc9f08c2287df0ccc9f4826d19190f9e03680170046007c76b836b85d60b8a068c239152501b60368361066608e40b4406d8b4a01b46798023003e03441f38cf719f242e41b590dc87cf3e1c201840b19f233fc5a983e681a3008c00f80d100aa010c67a428385421662068c36118a633e402683ab032e0a0c8778bbf196603441b490eb226901b62d28cf30046007c03683ef060233da1f7cc5319ee01341d5907f21b901b61b08023003e3e1c201840b00da44ac1168cff004e33ec254875d22621b0c7f6825f09d63402036c36100463e1c20584030b7a314c67f804d00da0f9e0138cfa87b70c0476c43a7a256421c51d438b8a960c0a1c1c38321264b947cc4385879601447c380050d962b44391833b0d8906f67cc9097146501b63198661000a1dd41d781c509e22c3c036823703790d86011801f06c2112c199826d002632221b3c4df0a96185c98780d285a30e9c16843618b4a33c2184cfe70dc50b961e48ace83fb0f249b440d7883e1e5204ec3cd07f1008e1fe8017013a008c2a7918519e5033e5e5864d17990276011854f230a02741c58023013a153c8c280cf0eb2013c172854f0f6e0d840fe8f0a819f153c8c2804f0eb230840fe8c28813b008c2a780cf07ce005c18480d708d6027482e83cb0a9e0d9c0a5825d057a45fc20f910d070a00847a98fa71ead0e167aa8fa71eb50d9e6c684350a9e1004886802108ba2e6c6c5409d879602741b340d78046033c1f3846b0a9e461400b84390086035c6b182bd1dbd0c2600b8309079611ac1b3814b04ba45fc20f907686cf153c8c28d628613153c8c293e908710af61e6840c81af153c8a040cf8046033c00b82bc819f008c06b804f0a9e0cdc8c2846b1ac2033c96a831b1d9d0be620f87a681af035c00b8023057b417c76240d781ae3b1c01180430a9e3b2c17c91411d9d042e21d87a681af4fa476340cf9d8a07f47664023804633dc01183fd001e2efc15e802307fa033c17d8355002e00042318b5f00ce035c67c819702162b3c5458fa7049e4bb439f42fb802e33ca15ec02319e100c60188a4082172904567875f0ec60f5c7c1847d094e0d7421082bc819f008c1fe801719e60fbc67a409d82964b5a039c5ab09ce2aa42cc402380460ff40078c2507fa008c08580171db2033c1e580130002323c0398ef909be0ccc17d83090a962a4436e836680e70ccc0f6840d1ace002c04e80731de9033e1fe80230216005c76c8ee727d20e0439d8ef5019e3bec7d38d6682173b24011c3fd0046118c1d683cb1fa219c41ed800f02060e147e7841f080e0c8c6178d7125da042c3d393dd1e32123c24c8ab8880f0ccc0078013192a30ac6b6800b021628cc0398f13049e193c781438587fa008c23183ad07963f4433883db0666003c08183850846101c1d28c2e870b0e146154423864635c2203c33300164bb402b824f00e603441b48fb30e2619245608eca870b118c1d68d6d07960ccc081800b00ae01cc06883691f661c3438e936880e7288c1c2807287b7003c00b83cb08c619c48c68fcf1fa2107c1ed43e384e23f8a1edcedf1842358c77187a71466185c24c9400875b0f2c8c640d794460f8c81d40d38c2e152c26f86070bc1008e21683fd001e035c011833501a60d2c1d283ad07b60d8c61743db86c62cac3268c2c875b0d8c60f413b866a0e92069c0170845008e26f801700023b5c1ed857d0a96008c0698ec708c6019c5c58ee91dde3bac7d38a9114823ef43b18acf07ae0eb43ca840702750f6e231800f1d8e3bc477481970c9a308c77781031de2042c3428d6481af10b41fe83db001e005c06b444b802e3b121edc4df001e005c76b82fb0696152c1ed84032076308a1edc46307e63edc1ed442d8ce210b206bc0d7163510e600b8ed6885b3dcc776436387020f4c1b144239ee63b5a03ac24f1ef2079490f852500ea122c1b94411a7de12a204ec197223e1f244bb86c1184a107c337809d0f4d081e103917c87ff118c5c940d9879e07b406c43fd80a62a4a1f7ca5f07c640d21f3c04f15250f9602b800a87c7100c30740918a9602421edcec71dde4a1477843d984be4d4c8628fa5214a16340c98b1c878f0cd409c43c3800a1c8c1e043b3802a2a4a140c00d05010ec68eb8632873316842ce4173a26205cc545439584be2a8a1c9c25d084e2a7a1c7cc6b001a3002089c40307da044a1c5c0170c8d0df61e787fe86f3004c6294375802e065495b837125810dae20f84030df90d9e7648efd250a3bea1b0cc211dbe0b946794357846e3ec21a8d0c51de10be6027864285e71ea43ae42e5801e06547ff910a85c7005c0098c8a85bb43bc6b242cd9e9e378a164c42520a2009a157c1ed15110aae2128f9c854b2fac142cfe7256d09fe02883cb04d5) (ReplayFast.packedGroup 6 0x2ef40068c50819f018c00d84870002337406783011f7634446828d13198609a42338abd15164d1c68640cf9f76315400a8d0480c7018c088801b199a006c17d848680c7006c2438063024a05cc20b8f9102ce3f241d1801f0d5a0f9c00792af019e2f021f3c50719b505ce0b98bbb002e2f0a0b9c00f00223342092c48700c6049418091df08661cb2092cfe51995018e031800f00262ea2031cbbb001a313a00dc01b1ac2006c0318487024a35441f3830100b200040b98da91b1a35042338a91157a1b7423b41739ae605cc6984125824a006c243878d0e56358a0b8c4671f4a3eac96c86df012e1c848bc41258036121c092817107cf0ce42538d7082e3358c0088bd6824b006c6a8411584be4d7a00dc063090e05c400d81251cea1e3476a8ed31d8a0c0400082690ece2a2c6e886950322119c08a9245157a1f12092c01b02e2121c3c68ec5002a322200dc171090e006c7a28c3d00223c9c20b8fc904761ab474c8f3b06d21dbc7a1401b82e2006c09293e11da61d9c32484a2824b05c460f848700223b1205ec011002a2eba00dc17100c6121c1f383ef029e4f8405e85ff0b663a3c74b8c111d223a5400d85ed1522168c3b48a190abe105c7c8812527250fbe2438c1100223a221f3c4871822003463e43819866003464e417182e23eec031436b8a92106437f42bd857a310400a8bb4857b00340088ca2852f2eb400a8c2082e30a5c3c68e8700c60a5c24382bd27c2053c0b88eb902ce3734356814b055a119c7fd8ec082e3000413081710583059c6e386ad1f22372c54c85890746171452042bd890e31ec0068c0e852f0a5c74340db8022036a14bce85090e00041308171052e0c046de42979cee005463d40db802a2eaa05cc00d1915018e24380630172352400b800f1aea04445ec40b98172036c6a34173855a3eba06dc00f07de036c06ec25f02e502e605c8d4681b704445f240b987de04440078bd480c7121c06e80630172036c7228e491c8e0f340f682972039036e05c844b0172132c0078ed304d2036c9f481cb0905036e61c83cd02ce144400f40b981720f9c06d8e6f209a4bfa06dc00104ba05c406d8daa82cf105c89582c12559036e20b8f910f6a107c06d8a90817302e40b38e6f1caa0af400a8dab05d631e20b3c36b0173005c25b406380c63874243806301ba02e40078001022230e41e6934f1f2102e62258e2680c703742438167070211ec7378e7300c602f47338e71173602e4936447b890e11ec25f8e6d06022e6c233801e897f000425f447b890e11ec63b800d0f1a303223dc4c1090d0e0624380dd02ce0e040888487001e30c21c0c4870026003c000847b097e13641c08301003e052c15684671626190226cc487001e30ba25fc26102e20c0400f447b88f612fa0b3c1671c720dae00082e30602007c0a582ad08ce05c43208261079a39b20b3c01706d6059c7ae436b802e00041b58301003e052c156846702e2190413083cd1eb10dae00b80131946059e130836a81bb121c06e81671c4e003c26583631f220bd41d1801f0a0e30f2265c1110d35059e06e81671c72121c71b84c1800211ea0b3c48701ba003c0b383631861059e2438013001e0374000847b097e0c0400f82bf02ce052c156846723be2bfa25fc78d176911ee130817108f6007a06ec48701ba12fc76284b79c5209741b5c0011dca0dac25b44bf81ba121c00b8e27002e38dc171833504da007c9928fae896f007c0b8c14b055a12da06ec487000203749848f271c76004c64e8301003e1c5c0a5846724261d8206ec487097e03740b8800105c60c0400f87170296280c96c40dd9dc6121c06e830105c50376130801f057e059c38b814b21662be436c86c720d640245818b010afe037225fd399090d12de23392d88967342c13481f2895f43bc84f8c748957060c5038184868f43ac1a340c982460322253c75f1ef6358c088806317ae4f646b441238306048c0c244a384d23b2c8318c1e893f01441e6931e890f069454944839e723cec2418f36890b49542544483879a07b43bc4481809a0144629447f80a233ca23dcf9108661ed223cca31095111de0b69373193208b41148301055a3782038c071030111d699b8a9288d3185ca0044658a8a494a055c0150155116e02a93ae8413082437c42e385c64b9a087c10f007300e49d8445989ba4e2222bc20f08b100860b68020869300541a4445580222c52228c0510ba1113e1d5914c887300443a6402d8bda00b217bcb3b1ced08d62338ace8463097c8988a990b122a2c11a823105ee066c34c4435804238a2216c3cd0ffd108e53b84031fad10360108e2c880f118c01843fd808e001a1f7c0171ac50f9e12e817287b706d494441b7879206da1c9c04d18b90de60268a9286c3001439183ab07824324506431f866e002a0dec005260101b620f83690379008e2138ad08043008c00f806d00420c7c17a82fa863f00841bc806c80430084011801f00da0c7c17a801325f6323a18fc36100da0e4c011801f07de008417a8333002600042de831f192232640cb816b07b30e9464a439386c200841f7806d0046007c17a800f00260e4c6468c91175a32641c0873b247e325c7d38c5c8727004c0078c8d19222eb439d81970c9a325a010c02100da004c00b802307b6007a010c36107ce0fbc036800f002e))))) (q (q (q (ReplayFast.packedGroup 6 0x9240a244e5803638aa271cc310272326a26cc463003d134e009800f1761132e1e487a48983005c5ab44bf9ad61e9462e4079884a3e8c898855900f112de1dc8a24880f014c203449f88c200c2241c139183d044e38f8691022503c60788ec888f73b3c9b68ed2886b14543af440da3ba140a1ccc05308ce0b92167c2cf0e9106de0f681b68157102c055423d8b7e08f21c0c40d1c410d5e822840327e10c0e024838083930e642af41059c6604140e4854f06ae38a419b8ccd00a24eec1818e30884700441b8875f1f060d7485f8346839338e40828e27199a014470d8161039238da0b0d35324920582082ce331c5a108c0828d468847108c70d8f9d083e28cc3d3824f029233347da8ff5093d108e2118e3288630e24269442386ae38a460083c9050910162138b1887e310f43df439d80a6007a1c0c00d014244fc31b435788223332157c463159d068e213842282c30f3c1574139801a2a4a021c1a102d500a600287370e460dfc80285e5083e0f141ab401d82c204e401480f107fa09940108043003a31320b0c02907fa098c09cc139005205840788cef07fa00720b0c161001e169209cc02907fa04e401493e1046e05843338e7c8273058401493e11d060cd409c834b1cfa39fc740912503460e021abc3f116220e720b0c043181d03ce2019278805310d401080f106aa0d5c23d84831e3a005c7c38405032a1d740ad84a91522299c0e38f9f04b209741288fbf0e161bac59190fd0466088c0fd85c908621d0c32b86fb01e605840144483802e010c25486d1179911ee12f815b00860cd459d8053009a2eb41368bea86af10d4241804308f60cd45498053009a0d5c00f4483886a010c12f815b184111ee000800f04c6310221ac04301e20cd47b984a9003e303c136844b203d0d5e1368ca2837701341d940f1803638b400d80f1008630941758c8f009a0992078c01b1c5a007c00d804300a639ec6128357004206540078efb08e63bfc15f80050c7e119c15687ad0dba172c5928fa50f7217ac0dd80f11df9040e0888043066a002c0238ec5020609b41d98c888207010c0818dd087b301440268c54870744c49cd834684c30984214863f0e723f1a17fc05108f5098e06e8a92808704440214125866a2c12021c2ff066a0494021826d04c6002c02384a907b21b4400a838319350f660238d0309b2314a131c33500360bfc13180438086040c21a801e8707118425b412585fe010c0818335024a0f6413684830706037c005804719f2324400a80050e6e1c8c38393df1e062bb48418f048907006c24180df1de9120e00d840c87b312fc6ec412585fe010c19a8383090609b419a800b008e04941d98c52824b1d9c25483350da2005409d8c99160a324c1d4812507b1098e005826d008e098c647448784be05fa241c10300860e0c21ac7671f7634c42ea813b1bc10e0e0218021020636ac19a826d004212a466682e30da10bfe1c182ff066a292c2418047003a3b9217fc2ff066a09b40d282e315250e0e17f8043086a0cd41368c8b08760e0c5828edd1f760ebc6b193310eb50e0e771817308690bfe0818dd280c30ebc20a40439cee0cd402184c104da121c2258c7b19ba0eac19a847b1d020e9417f8e86808739dc26084cb090e0cd41368043008e3a1463d8e7d0756037c1c18e1b00c23542265c4cb090d13661d5841489970cd41368043008e3a1463d80150756105474383350036410473f81391d061f3436a878f1aa2132c8ca44c1820636f225fc0df003d0bfe23083ab05fe42048ad4061802e10a41308061223a4e7455044af802a3e1a0bfc17f213e31c20fcc24f03f111ee1e6875a820704447b98103095d1146231805314824fdc965413b8dc2411a081cf730205049629485d2820711ec24184e30206121c00d813b024a09742ea801b1acd04969a68a9882070cd400d800b0206130458284d9045a11440928d2088a3006c08184e509522a4433787210dba12fc11481ed08a113967588a8f1735130600d84c119ed138e23d801b090e059c12f8efc89b347cc02b44cb845a1b5a260c01b1dee009477c44bf80363be2257c01b1d9111ee23d84ae896f4fdc20a44b3a67a08bc6aa44af9ee6120a253c31b1c61128e2018ae8890f006c73d448380363b6223dcf7300a62cec00d8e2c88ef42849a8444b809a31ea21dc04d191507160e28e1a85ff005417f44338342299a1b0c01506c10fbe12e8a3687cf180c280438186d22b32131c01504c50bfe1d58f8b07810bee0068fac85833ea477142bd89360564187859e852f00342574171947a3fa49d8841914de175c4154125855a08a436e8a908217363400b8d4e817b02f41c0401ba0ca006a02ec011052d006e398801b024a0174085412580360bfc092848719e600445df41258036042c17f805d0216121c09282bd15c20b0438b8ec50002374c7718ee504be05c2160c4870216049415e8ae10022307c0088beb17ba3ebc61742bd857a0b0405cc0b9052d0b0605e817384be059e545909f226104962438c0f002239da06dc0db1826003463f410b8036049421d8335021628cc88685b500dd049600d82ff090e033e9fe80639842003c714401b803632cc0678111019e018c00d812527c23eec68884b31781049624380cf024a4f8400d800119de33b466f8261146e0b02092c01b090e) (ReplayFast.packedGroup 6 0x3bd47648efb032e094c7d3864d151630946b383571df9046608d806e81ef095c76340d780de02a406b841b224a03dc25b8fc920760da408c812f1df2323c77383c9009a09aa097c333025e059411c82ab032a003c546902907923c520b2cc8d09a60de2097cec708f63b5206bc06f01ae04bc088c111191d04be03780d70237046c09741198666136c18d85350232106c25b903b02ca125c91893e50e8a49442b292170a01059629a84db22d6459c92387450701046629a83330636136c282855102324f9490b83e6825f326c088c013009a3e02087d31305ea100c89c801e81cb4f8477340d7815245b4989837f0806035c8b683690a0a4f142088cfc81af3bcc7a78ee6815302a40b6810f044502a6072833907ba02a4037875d0ece2a440e38f9f0e9e19247de80d71e023b347888ef71dd6065c8e6823f1582062c87e8d6b049e0964128841f03fe28cc61440d781ca12a4390875d1f3e02a4037833301ae3bfc7738ef5032e2c246478cf704da0ec46eb40d781ca2a447de87670c921d747cf80a900de0ccc0888a25074604bc0cb8b0902ca035c1998239082905961c69124825f0bfc774411195223ef43b386490eba3e7c199812f0222065c58480d70eba2a443858fbd0ece1b84324875308c20594560827b148a093c678823f21fa107c51981e71add05967638eef250a3f640e48ef081af3b5464d91cd158235cc127826d1466035c6f141119dd23c242308a4519f103c61d18a2481cb0394054817681cb0ccc07880e51e2103c6054806f01e21d7c7c18333025e449407b83690286423c0888f1c8287308c76381651de104be3ae8f9f025e095c0a18a910e161d743a984111a062efc67f8d0108c207240ad4257882233c2097ceef18463b1c11b812e82ef12a4078872102ee288c1d1825721ca340a0bbc2571de503c62198ee681534f84037810301e22cac3ae80a91f3e05dc1df8a2482ef0af40098b09257605da15ecbad1912094c64b40f1820601bc0788451144a0e8c1fe8415057911461fe84a902060bd415e845104ca30b495c8bea88a3407c60f42bd84ca30c2054cc271e0202a4648411d823a030a0a7c14f05790d5e1278240857b0af41ab8433882233da1abc2bd0902127c2088d0285ff3c241ab8cf8857b3bcc6468ee7009a127a14bc48f0579062677682ff19e9039600580470311010e02180e5029e0a5c08184810866120424f42fb8906322214bc14f0206326c76a8d7309020a5c61840e5808603940c4805119f503966d18fbb1e79010e9f0800701ca088c0a780a700860bea219cc250272323a021c047093e33dc6128ef500863be217dc0e5000e011c2714223800e011c7888189893e3bda087c10f0311079e6b881c9849e12a47df85ed253a0fd42e38223083e18240e4418999ee340c08dc3330223002c023849e821f079c03784690222043c7f493b1031208549ea410f80a201bc234810f0ebe1d9c7bd82fb06aa046c24f8efd27b2309208dc11b1d910d56783813b1d950bee78e8ed51e124f64618410f821e079a164d3b30dcd07ce61382fb1921079e2728450821f0144037810f0592125477d850d262a3be208dced108c20ce41ee805100de307c5c28ecb086607cc0f3875d082a4a743a990bd0af6046a164c3551dfe0b245498031001a118c64d8ae11bc5144661182fb19191436548816b0ed206440c18181045a070c08d446988d24f84272c41109c90d5e028835689cb3b9c24ac051093d11de7dd8d66808b288c91586ab008911a69f0845188223bca030c04d00c103c600d80f087430ce423b4049801a01221c7c4dd26d50a2e0d78874803b05b400e4189849606220d7c1af21110436145810c85933bcc0888c30857b12243d3406f999a139470d806f1c5616941c78dab057a0b221c7c10305d60e3a1cac0111f0d0b262288e28857b143402881110a5909fe38e920a80eb125415e406f80de01d471640959fce3eca03ace1b012a144403a83cb04fe0b2402883cb06120e52164c2c91c6d0e567298abb1cd101d67138511020a025403a845d241a0a9c133926b153101d630b84df00a20f2c1d08f8d0e36107c7bd917d1fc6139c03a40738a8e185c2d580730b320f142344381a6fa494219fc4a90e220d7419f8ac4812b01bc04a83811c36389c1e58395012a14bc02883cb020a2b3c2548a9304ce1d6c1f68711040e3ecc19e8e50840f2a44562876901c2107c103452f812a01bc1c08e1b1c4e02541e5852f072b38d41ca8e368a5f0ccc1d28104812b01bc04a4511879601448cc8e3889cb38b4037c4e50b4e006c715806f094f153427a406f9c360cdc7138e291c6e097c25385491516064425487110796099c1428511083e01bc60044a79c520cdc08283cb00a22aec253452d871e2a4a295c01700c5146e00d8ed68a3302bc2fa44a187c21282027c04f1ba50aae61582ab185d00d63898799006914367b9850c8a2b0f2c9ae435787960d5a04ac0511c72025471645119a8e2a9c71b450d85ea007a1b2ccfd06ca33e21f2c33307c9142e027801e8a0b0ee416b44f7a61a3b2227ac3cb00a2099c92b8ace89e744342b08a6e89e33e7492b82e488b70d2438c4035884a434401a908e8437116c10d85f481ff01441e5846101fd13ae1e4875a87630f2c8bc4049809202841d842499b16361c5578d88828b)) (q (ReplayFast.packedGroup 6 0x6443ce814d030a1b6463140d7830606040f0831d0432487a04fc03500e6038404f91b301ad03863b0871d1f7612a40c880e1025e03da070c1110a2a07ca04fc035000e1d747c48fbb00e6152c5338a8b049e035c07081a9013e03d619880e58c3646a2070c12f165231746ce92df1b41035e08887610e3a014415983b31925027e123812314c501ce003875f0ece3eec7bd86e100ae06440c1818100e6035c121809f0cf5035e0c88183045a177c0c38f77029d027e30d875f1ef6152c7bc824f235101ce0c881810306001c0f0831d0432487c2ef8073025e362c65b83cf049101ce08d8edb1dbe17f461040578ebe299c0a685de808706c40d79003200e4ea40914035806a4ec47f4824b0a8e001c02185f703ae15d426683bd071d010e00380350086015c01c4043a76206ac0d88547035e16ac021917d0c2e166425e84890bf1015e01a93b103620644003805700e600c404f81731e1e07bc617409f99e63b8c1e5825f084a027a039c4df0c2e01cc27381e504f9015e01a93b103620644003804302c60392021c5ab086100d602b81af000e00d409a80d722d60c3407084911fc500d601a8057008600e2070c5b724a24e340d8838881af47749fa81f08087137c0d78617029e010c0a1921f0a4a14e46378491201a3f8a01ac05701c200d406b8efd04be33dc02883cb15763bdc9af81d7024e323a06bccf70c2e01441e58abb1dee48c407a814301ad053e30b854b09be42b41b38184824f00540bf4035824e33fc1e5805115763c3429a814f1e3204ec01a414fa43e07940a1814f21b6483438d863708ba0d041cd4127805612e42059157024d053e30b81e527ca050c069920d0a6a03d422e83c507e6436c3974143835e0c1c14584570ea20602093c40b0b7a3e3c3b0875d040e108438e87531a020acc16890e481c3001c76c8ee102ce1d7c3ae8a91049e097c3a98ee30a96185c0a680e10b3206442d08183045a157a06bc48b2419015e1ea805709ba035c0fa8cf51dda07b41e68039120a0c8206bc00700ae00ac0a180d719fe33dc67981271a01035e3af876109521c7406b414389c216f42be84b90ebe1d843ae84a90e3a1d4c06b8cff19ee33cc67e840b1f1e108493c82d121a503966808f151dc63c3c02893ba80af001c02b80d999ea3bb477580251dad015e02b8f13036e33fa02bc75f0ec212a438e805701ae33cc67e8cfb081649e49dd40d79f06014406c8fb321ca2a0c19e8ede80af3b6467b82b31ded00c676c8ef703de3092003c00720be00c4003802100dd00c6018800701ae040c0a1805701ca040c0a740578286001c06b81030062059426f805682cb1d7c7bd82c919e1053e1ec82fa82874f8406bc03101ae3b1a02bc3d30c3a46fa018c03100ae050c0b98efd080e0bac6f041438062015c081848102e630bc09c8c98821f097c8d98eef1dd204ec9af879923ba2a9420f84291aca28cc18787a681cb0ee40eb9245236a408489781be80af00c406b803982e63bc2018c333000e0e942a580390062015c072843f0c321eea072c39701ae3bac7768cf5085a3ba202bc03127c2035c17a8ee7080e3752018c00701ae00c402b81251dcd015e1998007074a00c406b8ee70206015c77b8ef908ee3bd4612875d0a5248fc3a7814e80af035c072803181ae00c40038333074a049467a8eed0952015c0b581430a2100c62408333000e0e9406b81650ebe12a40188f7b02ee040c0888a9303e606240878c9483130f342fe87ff185105de7748cf51dd6062477683910ffd059624080d7008a05941df906082cb308c09c8c8c829f0da437b4119856e31bc8ee93f4821f003461540f79ada0f2425f40d781ee0bd406b82568073151c087803881af001c010806f0232035a0a1c191025f078c0c04119823204bc2088333000e008403783a5090233e46298cfd19ee0f240d18cb305022efc8d98241049e09c48ee935e825f0ccc00383a50822046e2408c5319fa33ec1d784ea8233001c010806f008a1044088c481177e04e46294039883600e437f40f781ee095a087c41b224a4ec412590c681ef001c010806f01ee035e20880d681ef001c19983a5082233dc074ccfd19824ac41e482ae81af33dc0748d00815347743774043864a091c145400780863e4400383a300360bd406b80431f22105c11d836907464ac405440d79baa141c77940a98ebe29047c1845d20cd01de27487a30f71001e0218007082e08ec1b4801b07ca11b41fd841f086e1d7c7c1835d00af03dc7dd8d64800f01dc03780a90086105c989801b000e015c11d8369230a153423683fb083e1d7c7c1835d028502a6021841700ee08ec1b4931300de1ab400d903b07ca11b41fd841f086e1d7c5488f830dba0d7408780a90902004c0cb82dd1d8d01de03b80430232046a03bc0431f22010c09782f5082e0ccc1d18077008604643af8f83022201bc06b801e80ef002c03b8ae881af010c00d86ad083e105c11d83690a0e0d7406b412f877e3e4208dc01b071a415a08cc043023210dc08880428233105c81d86d3000e458403b83be8223105c36983a30e5a1174236839d1481043e64f8ca5194e3e9c62f40d79e623d947b58fa71b2902a67b18f2b2286363a021c0a901ae1384021814e81af01bc05480d7096e046c08840d78152035c5488fbd021e046206bc0d700de) (q (ReplayFast.packedGroup 6 0x50c27b8762828712a47df87610e3a1d747c4876708c21d8c7dd8db121fa10245cb8f0d07522af49458001068a04ec0bd4135816a048c08d80351dfe3c6c20581351e2249140c891f3045a075c01a8ed526c235cc1ca8c31020648ac7798f0906de089c0fc8f7e826b1d1c52e845d1bc6049e09f805505e228ea091c24703a6061208dc0071db200d477284611dc202d45488115034e3b1208ac2a7000e00d476287171f761a9c0aa8d62821f3b7476c8c8b00c23b9205ac0b5006a045408781bb191d045678d8efb192e0eac0268461215d043e01a80732812326a06bc3cb0c1902d606b8481000e02d476b40d7806a001c76c8ee504ee33ca05cc04d06c1010e0038cf2806b010c3db8034808700d42a78337272a00d400d80430172001c25487210ebe3e0c2a7810f2172107c1af80d707923b7a021c0350036010c05ccec71f7611ac6b24043806a1d7c7c181af0086045485c8c6f083e06ac1ae818106d2086426b4043806a02e4003804320da045486e84710182178c24d812c822b00d42a7810f821e13d467d410f821e001c10e8114821f13d467e40438a9e060c84e810f217210dc021410f822a108c615810f17d504566e98edf021f014c27840b98a9e0cdc0b84035821e02e401a8cf10206307c088c4a900221b42087c0351d8e02e401a8cf101ef014407ac3cb15261d6c19e809481c333c41598ecc819316dc92840b9806a029e0038ec4806b00d408180a701724cb406440b9814e02e2064c479184902e60038ed8814f00d405380b90206032407081d7078e04546808c2f1e32004420580510379038607080c90206039623c8c29185e3ebc6ff8abd054e2cc45f540c98192038617592b08193040c23c812518522af423182eb17d502e601a80a7020606941d9808a80f3001c03c40a7814e001c7dd8d62816b040c07240a7806a029c57080071ee6374a053c0350206001c05380b5000e11fc03c40a7806a040c00380b9024a029c23f80e08173001c01a810308fe02e403cc079191502e62a5916f088a125c273841d0ab60324127822d017231c2072c0b9152503862ef8ee304be3de436080b91505036633d8180811711e45d6407981723b8c2438cf280db0eac0268015069218ca02bc36f16a62bd400080e080731d7c7bd84a90e22099c0368fb2806b015c77380350072022c03c8057000e3ba476b8ef11dde4f2c0878c2281570034002408b8a96015c01c84dd000e3b9c76b808b1fd24ec412585f7039e07542ba85ad0dca186c2f08c6f00063752045c00700ae3b5c77380391dde102c0458d6526c24e9c7c3408b800e015c01a8ee91dae3b9c777840b1f1e121420f8c230dae28cc1168f9a80e7102c2574057806a00e402b807909c216f4003802b00e6036203cc5472762092c2fb857523620fda039c75f0ece1d747dd8f831ef61d5437083551f121d4c7d0935d06de01cc1168079033e066c0d0808b1dfa3bec12f85a30b12428c11285310985022e20f84251eea35c49e08c2e80f30dbc86284c9098e3bf478c844d0452102c853919105960dea039c16d030606448628efd1e324dcc00a919e80af152c01c84dd006a00ac02b8073045a092c12187670eba3eec370875300f206440c091dd2402186c2f085eb01162bd40d0841f0156359c61280d384e228ca055cf75214e093c6b78a331859022e78290a71de901e63af87550afa16f45458a67029a093c03c935d06de2bd4263841f0a1e4bd45198f131df230ac205848480f31d743a987670dc23c1477a8f030816429c3e1822903d22b14165808a80e7015c0c181910afa16f43af8fbb029a02aa02bc0071db63eec02b8d6303220684922818103c6308202bc00700ad00e603c8073006a00e49d881911fd2070c12585471dd23bac3af87610eaa1d940698527081e487c0f28a6681a713b426285eb264101e603980352762064412580790b7a2a2c3af876709523eec127825f015605341aa8d7106de2bd422a841f146630ba055ca671516093c0558f0303da33e2055c75f0eaa12a49ae836f15ea1154263841f0a1e4bd45198c2a80f34ec40c880070ebe015c069407380f200d4039875f0eba3dec3a9809f000e3ba47778ee701563bc49ec8af1232a308c6b2822d01f24ea49f9409f800e3b5a03cc03500e6027c07285090ebe3e0c2de807881c30d0c1f68abc80f300ac03c8efd1dea08c477d407980f23c1c78c8f0f06de038203cc25f27f201e478240e99e0e145468040e5800e03663af80d39dc63b646338eda815732347778eeb1dce02ac76b40738a9600d403984df0c2e03949f280d3054e0c1c0f8832f028e46a2039c073000e0362072c6170a96149424887ba813f00d43b0871d01ae027a070c40b0685035e1b283cb05664d74780409f800e3b6c6798edd06fa3b7a039c54b006a027c0398617029e0a9c06b86d9029a06440c18181048619ec18291a881af08a4115822d049e060c14191a880e7027c2a5803500e606440c18181045a090c33d861b1f3646a2039c035013e01cc2a58a8b049e035c07081cd014903868d9854b01c2061412380f481c3152c072867a81af001c545824f0ece1b8401880d7027e03841538229045a060c25580c301f6400a070ca911f7a28ec22e876307ea100c20f93ad2559035e3af8f7b01d2442c75a8ddc813f027c0a782a701ae) (ReplayFast.packedGroup 6 0xcd4223806f0126253c06e80ad02d210ac2148f2882d30cdc19a8cb502d235e206ec335021603740b98177084a2a4c0288cb882ef0cdc6b3417381ba0cdc19a842b0852169468c410b866e0ccc08581731a3e02cc7a6417386660cd42138f4b0166346a085c337066a364c65e8da904ee3662049c337066a024c085825f04ba12cc6c98cbd231e36a2085c337066a042c134905b045e05a66bb85f31b05042e19b83351e663cbc7a282771a21024e19b8333066a024c056825d0966364c65e8da9021603fa056c337066a0f446c0405d80de05a4004805d04e604fc9fd405d804205a42588009015a01740a984b1091a12242cf405d896202b4010816902ee0c9402e830b0b3e1224093416980de046c0b9833708e6007c02982bf02d205fc4b5416986661c5c00b8168830f014c0bf417382e6007a0bfc33706662cec57b417783ca046c9f2879b02ee05ee0fa817b03e2491c28c417b8962002418686250626167c244813082ef007c0b983370666046c02981771db2359c0c780171c5905de15f833708e60ccc231896b1d6a1c5a0b9c33706660cd40298ec91d8a35847138ec708c6005c7e5416f926222f40b788e682e3118c2028a29002e3a6a0b3ce9d08be3a9a0b2c3371cf5058e73b91111c3505860ab812c829f0ccc07c909304da439a0a3ccf1028e119c15686b1253a33fa0a6c44101d9051e681811b19b903a60748e78828317ec0ea824702820bb208bc29b053e060a07dd1ed048603ec061811701cd050e64c80491a0104ee2a285ab0d6504d606582791d1a37146728afd1d65048e0668888804f100c20580271d05046e0108115802201ba087c2a9046608a2072c0e5152503ce0088e2881d3004471580211de50396212833e800736f40018e7681af12a439080d719d2338c0fe8cbe81af05b426c80d681c33a9c7578e9d09f6339206bc4a90e4229148ce8eaa81a705b400f939f05ed03260ef8086817b14d426d82c6816b1f2c18592108157186c273408b860e00c6198867b014900ae21e85490bb61002008c02b0022001c28d80308023001c0158ec5005600447dd8043000e00e46b1405780363b1a015c02b0062006c763802b0022015c3af8f83011649140d88cf127163eca045c02b00f312a439080e080af00ac018801b1d8e00ac67884a90e42476c872402b802200ac018833700361d9c7dd86491aca002c038809503220d4201ac6a727520524969402b811600c401a802b0246092c34691f30c0900ae01a8079002246cc018801b09523eec3908cb30e7e0acc27a935d1ad615346b48057005501e60088031066e002c03c8070811700c400d808b03763232045c08b09523eec3908cb30586317204ac3f1087a4242045c011006204bc03cc19103622a2c127825f146610f4074405783620322015ccb31ae635b40b08d70802300440038ec5002200c4003802b06d6006c6798edb1dae30841bb84a70de900ae01886b1000e00446108cf3000e3b8401a8ee50062006c01581af09721d9c3b086490dc21d9402b8ee304be4d4c8628f791dbe06440ce819903d6060c0c080c9045a070c76e82250bda2b4c15484a109d9015e00d84a71dad004600892b10062006c01a805708f2308a02bd2b100ae11e45df405787960a9404a8371046a30c2008c031066e09b424080110062006c02b4011890200445df80d71759004624080111f0101b61e583cd1e91019e00a8a8280bb189c18c4057952600540088bb08063015c0038ed900ce3fa402e81d71dee0ea476480351dfe092c7dd85071ace375c9d482eb01f200c47734057806a019c7f4805d03ae092c00384a900ae3b1476a8ecd08c237fc55e80b51ba1015e01a80671fd201740eb806d15223ef49d8821504963eec03c808b053e06fc08180f91ad635a402b8d6481174ea4063840322720b3203cc03500ce2a4438580071dca04542308faf0b9617347718545047901b60338fe900ba075c125909d000e01b47628ecd183e37fc0f78dd115c23b1a036c03500ce3fa402e81d70496119484e806d01ca01440b98d0080db00d47f481d7049611949d88191000e3b94771846104be063409d86bf0e6e1b741f9822b080644ac38b405d80ba019c7f481c30496001c647806d1db101760338fe90386092c00380f308c20174762808b19110176033805d01e611849d88fe9042a070c12580791e9e100c063829f037e03e4055808b809a022a055cfbb18b901e6033805d01e611847f48035000e3b6c087843b00f246cc08191dd1dae08fc7718cf308c2463c1d6841f01a6358a03cc0071916308403c80ab0a8a1cdc81c86fe81170f041d5845a80bb019c125909d000e03cc230805d1d8a322405e804d0785017603380f30902001c125909d08c2046c02e808b08c20f0a08dc24b213a001c6458c21087602ac03c873720724cca079cfe90386092c01a80071dca01b464d40b581e644aa033c0b5026a019c764811b23e608b40eb87610ece1c7437087b91bae44b457083a31dce439467b411b8236019c77d8ec9026a02d401a8ef70e6a0ea477b80071f761d7456985071ace1d4c0e18dd7030a04fc570822d1dce158c251803080cf04d408d80b500ce11840a18db11da1050e8f9822d248a075c23093611b6235bc254876722623efc370824f21fa1ee420f8ddf1466086a033c46100ce)))) (q (q (ReplayFast.packedGroup 6 0x59201fc4ad0c2e122c292402380324f9401882710cb50066256801900460204292851f042607c498183130cb6008c258808100820cdc03e84ad0032149428f82132606167c0f88313060e00fc6a8817b0912007c906814b151e2232040c0410c46006203ec03f19b90176188849301d9010602e80410926126c3d3405d808200fc19b8cdd00460cd42238107093626b44448097011e242c3f88315015e07c2020c03f066e33740118019066a12b4292851f04264c0c0f8830706261a9c32d801f1aa2111c083814b1111008e01180f92345008e02e8041003e008c00c803f095a354403e8cdd029601d413e808080eb12c403a833704e60c1424593e31119020619b84b11fc6167c2398a8f0c4a02b203ec041003e008c00c803f066a0cdc08384471aa212b466e814b2326222202ec041003e006401f8337066a0c9c19582b900fa354466e815902960204223805c8103122c19b93e3015901f607e91a28083008c00c84ad232600f6245803c80770be48cd402389320f1401d81f1015e008a01dc03f066e337403781e506660cd418683070cb61a9c6a8801f0cd6059c00b84051d35008e03780190a3a00fc2588009095a07c4923820f0bea020c01d815d091602ec2f48080803300fc00c80f90046354201ec0092251008e19a806f19ba0f540fa806d002e021c0b28905004600de0fb8eaa803300fc19a8019012600f40578cdd006e01040c881b9097201f4043c3cb079a3aaa03ec06f00da005c19a83d519ba05944bd881d00fa0e8c1ef833b1352021c9d48927003e0a241ff868a810f002402c80c10112405c95185530ae2138405a407d932a01f43d880c280db07d419a83d519ba0ccc2ef806d120900de19a803d07aa00fc19b8cdd00de02bc049833300b200641b48037070e12e40558087074601f406180c5045a100c1dd841d09c2154c0a2856f0ae20cc426a82ef0a4e02cc0589159040202d479680c9105e27d4430815f051a18bc16986f281930cdc16a877310ba200473d8771162e293a05ac84d0ee626e2058ccdd266e02c2059c33507aa3374037833311b6444403640ab838601ec06180c5045a100c0594087807e01bc896833301a5020619b8122807b0ccc19a803d070e024c01e803b099e020401f8337066600242568059003213440558085010e032409f81d909fe10742fb8473016902ae01d803d09a206cc04984cf01020da401f8337066601641d1841d0776051419880ab275217d411681c302c502ae19b8333066a006400f80b508e6122414b848f0f1602ac6a882a7020e04d4037817119b902d619b80b5151e277c4f188270e0a1fd2040c03b007a00fc19b833309620cd402c8019255a0314950838709a215cc070808123c611cc54789df13c6209c4e188e70fea08141f480d681c30cdc004805901920e3c2398a8f133e277c4f1882713861fd41f0820b01af0a3c22987288163177c750806d0ef9024e049833706660a74058913a812701bc01f833706660cd42568093008200f41ed829901d64ea406182e700fa140c06b80e08127024c0da91e6812700fc19b806f065e0ccc19a803b279a135429f810b0126030c06382e700fa1074816812388e62a3c0b74093864e00fc19b84b1066a0a4435993810126041c4118d5102b2048c4a7410ba7524ab406ec245083902ce3668e7681630ccc19a82a1054616c49e640ad99ba35440ac938e812703f4532405d820e222201fc03f066e046c037833500ba024c0568f2f1e6609dc7a240ad866e0ccc19a805116763c7c79385f31e41024e19b83351a0e342468982c51a21017603780ad016600fc680806f015a0cdc01f8a911f7a005c02e80f904be44c41c1822d06d2031c02084030126107c95340ad866633cc02e803f00de0ccc19a805104c600e47a54093946616d43d3403f80ba0ccc2588335007e0c94193832904e202b4126865b062e16642d58092815b00fc1938329015a06e402e8333066a4f3a056c05d007e09c409d805d066e0ccc36b403f807e017405680b1066102b602e84b1015902c607c833706660cac0a2841d254102b613780dd0d65024e0dc93ce807f0174057803f042a36e201fc0af012602c40d980ad007d02c6057805d06660cd41c39092815b0ccc19a80090442021c1c3853b0775024e08d8333066a002425681f1065a02bc106820f042600fc0438387244e0f9c1dd405d80ba024c06e84b10d66024c02e80dd01620a54149804106d2093c056811b00de0c9c1998009095a042c20f848902fa079413e81530bbe007c00b80531685042e02e8295052600ec04980dd0522046c03784b10b2e4ea4061848d003e0b9c0c3816e816312c405840ad80ba024c08d80ad052a0a4c01d829101ba01bc25881690b2e00ec19b83352752030c246810a82d30cd4037833709124ea4061810b894a0b9c0b740ad815a0376199833505420a8c2d793cc815b12c43594093866e0cd4223827901ba024c06e833704f2359c19b8335088e02b46bb8d4b04be008454c91311b2a2a4415382ad045a3ef41d3801e815b1094056894f00422ffa06ecd71066e09e419a844701ba05a47978e5904ba0084085894e82d30ccc213894f04ba391c2608f2481bb0cdc1998f4d1cbe2cec0288d1e815b10944a7825f058a360a049c337066a09a4209894e80bb0cdc02e811b04f2) (q (ReplayFast.packedGroup 6 0x12623784dd006e1874022804106660e94223849d078a09e40088107007631ec2848cdd2366112c1fc871b0e4619a402481c3030a02941238c6f06620c640f2809b00b60012024c01119ba11bc24e83c507f21c64330803b02a2008c63d91b30b76112c0248b3516662cdc2c08e84809311bc2de84e1039e477463782ef02c2178c09984f909fa01ac5a48591169500de0208011007633740248087082200dc02a4049804601041c6823b080611bc008833309ba0e9430e8447008a12741e2805e808b055c24c931723250106011801102a23a0c01d84dd0206049463d8045008205240aa80492326498425a404999ba00ec225804900ca003405087611fe6026473d83cd0722356c83a8ebc8083011401d801102a2008c0928c7b02063a0c26e8041056a01741988275225e103425a83a3029a019666e803b0896012400687610e3a02747588e931ab6098475e405d80820ccc1218117023901060088cdd08de0544092810300463a0c01d813100ba422407d819100821e4202ec46f025a01140088cdd02a2049408180231d0600ec25591dd04ea02ec060818101ce08ec0c8804186d20104024404588de040c011832706520adc3108161095606fc2f180c106a60602011d3e1002206bc08c81410152055c66e862106660e2c0a885b7008a00ec011916b246202f49c683c503ca0c341b480ed020e01541ac870d0e1e1c747de90e507461b4c2018e7b23aa354202acc8106063052011c01119ba011401d844b010e015411d93f106d232040118c1480ab06bc08c8141015218840ab846f07aa127420f801119ba021c0228161026600ec20180c1030a070c02a8f7d1cf501566408c15006e0192024cc1117aa30946178af1184d0106024814321e2324201dc05d0bea00ec02a804100121a9c09e80b680ab00ec02e85f500aa123c35382b1065201d202ac073007711bc1758055027e04ac02082f50075010602e85f5275200240aa80b7065e040201dc11b00aa04fc095805d0bea0c04020806f00da2c2c0048211043e09b425684990a4600ea036ca3b056e0ad402e912d0bea01040368331049a087c22c83ba80db0c0406e405d80ba0c940368a3b056e049a036c04100ba0c9419481dd027e070c180845d091e1a9c153806d07460ee4037807b045a0bac1798ed719e63b1476c827f21c901ee180804100da0e8c02e8325065207741dc846f2256100c175800900de14ac8a38cf31db23b9407f8ed680bb0bd409f805506024ee415382db0576046c03683a3266e017422e812b09360eec0e887cb083a2c2a036c13f00aa00248b2405d873e1c7473a920b1cf500ee66e8fe5007601b473d8385006d010602a813f0082021455581d700b9010602082f50776491400493648083010403ac009016d01ce51d82d9024d017e73d8e791fae354202ec2f50775010609f8055010a085c896403f9cfe3a0463d92dd0026198c0bc82371d0600fc73e80291cf212a439084ca807f2e4456380f11ced00f627a8cdc8067006c0188e7880530164225803d1c36037c0198c0f1d0600347f48029038639dc1d58a2719b900f601e93e11ced00f6009816d00b2112c00d8e7b075639d400e844f0806102c7419333048a41bc08189fc80670164225801b1cf6037c607800d005201cc73b4029803600a473d403188223372011c00d06063f0401b4009801209b200cc00b001300648d9801900220cdc19a8023006200f4223810719ba002424d831309320cd425689ad0a4a021a004c01900220cdc66e8335004600f408384470062354419980091112052c01f89ad012e023c48587f100820c344a780cd1046486401989830306060405f807b00fe26fc094899b0676370201fc33507aa0cdc011803d088e006400881071112337401883291aa212c400484ad0916125c4e8803f00820c144858521129e023406687f11046486401992452762017c2a1403d80620cdc00c8011095a12c419a800919ba00f4020831506260c340bd859f091217a401f849112d60ba44d8403d8062189c00c80110062017466e80231aa20cd401e808702ca422c01b403d8032004466e80231aa212b4258852504fa464c2cf803d00ea052c6de405d866e12c400484ad0076189429284990922122c2cf890f060a00fa01dccdd066a0f540438904806300c400c4023803200c4011830f01c5008e02e807d0076006400880230cb6337499b8325066a12b436d852500da021c0b28905006e0394742407d89221e9a01dc01900220cdc66e84b1001212b401d80ed061a0c44182807d091600fc487888d011a1fd203ec335095a149403e403b89220064008833719ba12c419a8009095a124c244803b007e010413e807d810e24143f5808d110100fe2f48131151d00ee4d8888d011e1fd2011c01900220cd466e802300760f540fa808702ca241401b82771d0d00ee00c803b006319ec6348030807712c413886250886167a011c4b1095a00ec30b803f0082008c2f4403f80760064256803f241a0dcc16f827d07c600c201dc0190022337425684b1066a0f540fa806d010e00ec482845d006e4d7473e81b101b209c430d86830cb5010600c93e50115008e22e8019004600ec01f93e5062600c201dc01119ba4cdc19a83d503ea021c482803705ca3a02011c45d0032004466e9337066a008c01f80870076) (ReplayFast.packedGroup 6 0x14413b90fd23322c7c00a40038012000c0078b7f01aa39fc0028e8700262a447de8f4f082a466487e847d07ae112412a8725076e2a4a009c0130007002c73d801d000639d46de82ad24be3a0c00f8c7b0096106c36983a300ee487482189e1045a044a00fc009096e39fa001c0031ce90076743816d003e101c23180091cfe39dc0138762802700ec225400f801639ea004c00b003a3a0400980151cf612a439084cb03fa31ec6de8009266e003c549401d8026007473b80231d0e002c00a8e7b19ba0c241918e848047002c00980151cf609dc66e40138016009473d802318f6004c27092dd003a39dc0308e8706963a0c2b382371ce900960118c7b005239f474084e125ba1f4a011c01d1cee002c73d84a90e42008c740805320463372011ccdd00a20d8c80f8c0e803b002c00e8c7b1cf63ad4029401d82da01c40e2801d076a12a43b0876705e61c5433287650d6e13bc0ba8287041201a466e401d80b21384284803f1ce9003e007805a802b01ac7158015191a004c01140159cf2001c73c811500d60054032401b8022001c1714015a50e3b5a005c015003600c43b084a90e3a002c15984111d89002e00a8025021200b400e802b004a0cdc003800b008e098c0278017009100b600a802b004a05b400380cf006600ec016850b04c900ce0158007002a006c01884fb191500b600a804117d50056012803102da00540a38cc1005a00ec25d402d804a00c4015801b0ece1adc678801d028e33045918bbf0012314c0dd80388037015c00d802b013e00740199025080610f400d80e9006200948868eef046e00b2019c02b023600d2018c01500363bac00a8cfb004a00ac028801509ea153476682631e1d00ae00d805d1cf100960378011005639dc00d8e7919ba0154012402b802200ca012c025005600f402180a7005600c40124043804a00ac01e801500f100c601e8e748057006c0748e790b7a00ac01a80568057015c00d8e79002238ac07480151dd60074812802b24b6100c777876900cd00ae0158025803600c40268024806b004400d8ef1006a38aa012c03100363bb4018801b19ea3b5c00a80251dd500c6021874100c600c4082804300be004466e405f8022005473f8e811d0a1d8454d875d0e9e0f3c3a481ad0a52144c1b4857f069e13141d18191212a2b1a021c031020a004402f8e768063017c031806d0062065c0b5804280db3b7c0038e8080c7017c76d8f03059e33e202fc06300be13ec67c406380be018c082801716a5018e008836f19ba1d24740405f80c60ce400a810500da39fc00a805f1d9901b600a8f0080c700540088e7e802b006c00a806300d7004473c4063802a01ac00d8e2b1dae005c25486d119e900d654886dd003a006c12f8fa503b6056c1708eef00da308a00ac03500d601bc0088cdd01ee005201ac0350eb2018c767806b1d8a3b541cc825b0792374464482850012307a031c03500d60174762834d0a9215347688ed300c63b2c0cb836f21e1018e01a805d069a15342a4806b1d8a12a438887670c92197c67883751f66307c1b48136806b01740358063006a0d342a4854d1dc2080c7714035806a2cea031c05d00d6018c02fc0d5032e072c53387670eba09642ef86b70e9e005c1b7858715ea4e940ba84c9089207ec02f4063807a007406583eb1e06035476d806319f10176035805d1ced01ae00d8037806e01360038e78807b01340088105007a005c01a8f8080c707b41e784a90ece1d840e08a67086a1c443708a9b04be096412881930c6228d41ad851706da10bc3a186ed0df61f1c08782fc809b00f4740804d020a005c23a404d809a303c99b8438809b007419b804c809f0cdc068403d8062010c01e806b0062018c0038f81009e00ec21d4063800e018a035c0a31cee007401e81050042001c2ef806b0e2e0254160406b807a001c08280090876098c00e8049812a3b8a01ec011006300c473b4035808e0c7a00ec035003639e40088e2b003a4dec1318ef10a9a01ac04f401d8036046c00e90f900760b8201ac035003a337401e854d1d0a10ac1334035803a1ac412e811503b6046c78d801107de001c54c8a91095244c400f8ee1054e3f7c024822d006a325a038c01700dd014e01d8dbc803b00746a88053000e358a029c06f16760e4c02980648073001c610803919e501b619b800b083229bc08f8ae880d7006c05c8c8c80cf08dc8dc40658076007a02fc25f0219017607b8cdc80b700ec5d540558796014427a8abb09e60f2c028854f0eb629149ae8e8707460eac233805505ae372401d83a080ab320c01d8dc6809b06c4038800a809301340334041a4ba1d9a00ec0111aa100560088e76800b046c01d8cdd0092112c00e8005002a39da002c041003a001439190e5075639da024c041003a31fc225804581ea3372020c03b1cf2007408180db08e9008e9bd8a92803b024401b80070046010400e8e788083001c73a4023804601ba01bc0070061008e82f8041002200ec22580230062320409c8c148047004401b8cdd02aa010401181511d0600ec09787a70322110c0a7836908223aa48788eac806f11bc01b91b3008a07d402a8185014a091c63780490661015623781cf23ba31bc024c62102ae0c6490a8278808b0104008846f066613741d2861d088e011424e83c500920e8c369840300bd))) (q (ReplayFast.packedGroup 3 0xdc40008346801b000400480110006002c00a8007000a003c0068371181d003e00480111d05003620583468007000c0378011001a011c00c844a801b2a4c000c00900220014005801500020112005c005001200440818c0f02223372004c00300dd001e0058006800b002c0028007800638b40088e7a800b00140018006800b00dc00180050012409c0238011001a040c607400d9526003401d8c7a801300442038dbc800f03cc73b4005800e386a001c0050902000c002801b152500160018007001600142548ed9002e1b4467b4005800600840028ee5002e12a43688d02800b00140b68eb500c900165488fbd19e6) (q (ReplayFast.packedGroup 1 0x2c00a800300120044000800d181e0dc49d8824b0322003c20180c701de045c01784ab038e4ccc38481211d09003e0048011001600540018c0f000a) (ReplayFast.packedGroup 0 0x5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36600 : (runProg 6 (evenMask 217) (s36600,get4 s36600 0) p36600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h71 h73 h74 h83 h85 h89 h101 h111 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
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
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s36600 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4052,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1212 32),Z4737,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2135 u73 73),(R (R Z6794 u21 21) u85 85),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z3206 u128 128),Z7452,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z293,Z4224,Z293,Z293⟩,⟨(R u32 Z1418 32),Z4976,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2361 48),(R Z6962 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3432,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4388,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1581 32),Z5265,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2782 u114 114),(R (R (R Z7116 u21 21) u71 71) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3635,(R (R Z7673 u21 21) u85 85),Z3635,Z3635⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4566,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1848,(R Z6425 u83 83),Z1848,Z1848⟩,⟨Z3006,(R Z7351 u89 89),Z3006,Z3006⟩,Z3828⟩⟩,⟨⟨⟨Z158,Z4098,Z158,Z158⟩,⟨Z1250,Z4910,Z1250,Z1250⟩,⟨Z2191,(R (R Z6819 u21 21) u85 85),Z2191,Z2191⟩,⟨(R u111 Z3253 111),(R Z7494 u83 83),(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨Z354,Z4264,Z354,Z354⟩,⟨(R u96 Z1457 96),Z5002,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2463 48),(R Z6990 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3460,(R Z7593 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z654,Z4434,Z654,Z654⟩,⟨(R u32 Z1639 32),Z5366,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2835 u115 115),(R Z7157 u71 71),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3668,(R Z7690 u89 89),Z3668,Z3668⟩⟩,⟨⟨Z999,Z4606,Z999,Z999⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z6535,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨Z3052,Z7388,Z3052,Z3052⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4144,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1333 u10 10),Z4932,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u111 Z2233 111),Z6846,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3324,(R Z7516 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R u74 Z504 74),Z4302,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5042,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2648,(R (R (R Z7070 u21 21) u71 71) u85 85),Z2648,Z2648⟩,⟨Z3505,(R Z7630 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R u74 Z703 74),Z4476,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1730,Z5627,Z1730,Z1730⟩,⟨(R (R Z2891 u104 104) u128 128),Z7305,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,⟨Z3722,(R Z7730 u89 89),Z3722,Z3722⟩⟩,⟨⟨Z1041,Z4654,Z1041,Z1041⟩,⟨(R (R Z1975 u101 101) u110 110),(R (R Z6737 u71 71) u89 89),(R (R Z1975 u101 101) u110 110),(R (R Z1975 u101 101) u110 110)⟩,⟨Z3109,(R Z7413 u83 83),Z3109,Z3109⟩,Z3882⟩⟩,⟨⟨⟨Z263,Z4184,Z263,Z263⟩,⟨Z1376,Z4948,Z1376,Z1376⟩,⟨(R u37 Z2312 37),Z6930,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3372,Z7551,Z3372,Z3372⟩⟩,⟨⟨Z545,Z4346,Z545,Z545⟩,⟨(R u96 Z1556 96),Z5194,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2734,(R (R Z7097 u71 71) u83 83),Z2734,Z2734⟩,⟨Z3561,(R (R Z7649 u21 21) u85 85),Z3561,Z3561⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4518,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,(R (R Z6127 u71 71) u89 89),Z1796,Z1796⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7332 u21 21) u85 85) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3769,Z7783,Z3769,Z3769⟩⟩,⟨⟨(R Z1145 u85 85),Z4698,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2044 48),Z6775,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3153,(R (R Z7432 u21 21) u85 85),Z3153,Z3153⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4060,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1219 32),Z4745,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2141,Z6800,Z2141,Z2141⟩,⟨Z3211,Z7460,Z3211,Z3211⟩⟩,⟨⟨(R Z298 u66 66),Z4232,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1425 32),Z4981,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3437,(R (R Z7578 u83 83) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z628,Z4398,Z628,Z628⟩,⟨(R u96 Z1601 96),Z5328,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2787,(R (R Z7121 u71 71) u89 89),Z2787,Z2787⟩,⟨Z3642,(R (R Z7677 u21 21) u85 85),Z3642,Z3642⟩⟩,⟨⟨(R Z957 u3 3),Z4578,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6457 u21 21) u85 85),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7357,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3832⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4106,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4919,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2205,(R (R Z6824 u21 21) u85 85),Z2205,Z2205⟩,⟨(R Z3259 u128 128),(R (R Z7502 u21 21) u85 85),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z377,Z4272,Z377,Z377⟩,⟨Z1473,Z5015,Z1473,Z1473⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z7022,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3465,(R Z7599 u83 83),Z3465,Z3465⟩⟩,⟨⟨(R Z665 u73 73),Z4442,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1645 96),Z5385,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2841,(R Z7168 u71 71),Z2841,Z2841⟩,⟨Z3677,(R Z7698 u89 89),Z3677,Z3677⟩⟩,⟨⟨Z1027,Z4624,Z1027,Z1027⟩,⟨(R u37 Z1930 37),(R Z6713 u71 71),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z3078,Z7397,Z3078,Z3078⟩,Z3870⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4156,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u74 Z1352 74),Z4936,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2243 48),Z6872,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3328,(R Z7521 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4314,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5055,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7077 u71 71),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3515,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3515,Z3515⟩⟩,⟨⟨Z724,Z4484,Z724,Z724⟩,⟨(R (R Z1737 u33 33) u50 50),Z5803,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2927 113),(R Z7309 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3737,Z7737,Z3737,Z3737⟩⟩,⟨⟨(R Z1119 u21 21),Z4666,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 Z1989 37),(R Z6744 u71 71),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7418 u83 83),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z3886⟩⟩,⟨⟨⟨Z270,Z4196,Z270,Z270⟩,⟨Z1380,Z4952,Z1380,Z1380⟩,⟨(R Z2318 u47 47),(R Z6935 u89 89),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3384,Z7559,Z3384,Z3384⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4354,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1560 96),Z5199,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2754,(R (R Z7103 u71 71) u83 83),Z2754,Z2754⟩,⟨Z3589,(R (R Z7654 u21 21) u85 85),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4534,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1818,(R Z6305 u89 89),Z1818,Z1818⟩,⟨Z2982,(R (R Z7337 u21 21) u85 85),Z2982,Z2982⟩,⟨Z3793,Z7792,Z3793,Z3793⟩⟩,⟨⟨Z1155,Z4708,Z1155,Z1155⟩,⟨(R u48 Z2050 48),Z6779,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3157,(R Z7437 u89 89),Z3157,Z3157⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1235 96),Z4758,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2161 u10 10),(R (R Z6807 u83 83) u89 89),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z3234 u47 47),Z7476,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z310,Z4242,Z310,Z310⟩,⟨(R u96 Z1440 96),Z4992,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R Z6976 u21 21) u85 85),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3446,(R (R Z7583 u83 83) u89 89),Z3446,Z3446⟩⟩,⟨⟨(R Z640 u9 9),Z4406,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1605 96),Z5344,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2807,(R (R Z7126 u71 71) u89 89),Z2807,Z2807⟩,⟨Z3649,(R (R Z7681 u21 21) u85 85),Z3649,Z3649⟩⟩,⟨⟨Z989,Z4588,Z989,Z989⟩,⟨(R u37 Z1873 37),(R (R Z6473 u21 21) u85 85),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z3032,Z7366,Z3032,Z3032⟩,Z3849⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4118,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1311,Z4924,Z1311,Z1311⟩,⟨(R Z2214 u47 47),(R (R Z6828 u21 21) u85 85),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7507 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z4280,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨Z1489,Z5020,Z1489,Z1489⟩,⟨(R u113 Z2518 113),(R Z7053 u71 71),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3491,(R Z7614 u83 83),Z3491,Z3491⟩⟩,⟨⟨(R Z670 u73 73),Z4452,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5416,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2865,(R (R Z7295 u21 21) u85 85),Z2865,Z2865⟩,⟨Z3701,(R Z7704 u89 89),Z3701,Z3701⟩⟩,⟨⟨Z1031,Z4632,Z1031,Z1031⟩,⟨Z1937,Z6722,Z1937,Z1937⟩,⟨Z3093,Z7402,Z3093,Z3093⟩,Z3874⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4166,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1362,Z4940,Z1362,Z1362⟩,⟨(R u48 Z2253 48),(R (R Z6888 u71 71) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3337,Z7528,Z3337,Z3337⟩⟩,⟨⟨Z522,Z4330,Z522,Z522⟩,⟨(R u32 Z1532 32),Z5070,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2674,(R Z7085 u71 71),Z2674,Z2674⟩,⟨Z3531,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3531,Z3531⟩⟩,⟨⟨(R Z748 u47 47),Z4494,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z5981 u21 21) u85 85),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R Z2942 u89 89),(R (R (R Z7320 u21 21) u83 83) u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3759,Z7754,Z3759,Z3759⟩⟩,⟨⟨Z1137,Z4676,Z1137,Z1137⟩,⟨(R Z2002 u47 47),Z6764,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3133,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3133,Z3133⟩,Z3982⟩⟩,⟨⟨⟨Z276,Z4206,Z276,Z276⟩,⟨Z1405,Z4967,Z1405,Z1405⟩,⟨Z2340,Z6952,Z2340,Z2340⟩,⟨Z3392,Z7565,Z3392,Z3392⟩⟩,⟨⟨(R Z586 u10 10),Z4368,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1573 32),Z5203,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R (R Z7107 u21 21) u71 71) u85 85) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3615,(R (R Z7658 u21 21) u85 85),Z3615,Z3615⟩⟩,⟨⟨Z895,Z4546,Z895,Z895⟩,⟨Z1822,Z6347,Z1822,Z1822⟩,⟨Z2991,(R (R Z7341 u21 21) u85 85),Z2991,Z2991⟩,⟨Z3810,Z7849,Z3810,Z3810⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z4718,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6784,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3181,(R Z7441 u89 89),Z3181,Z3181⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨Z141,Z4086,Z141,Z141⟩,⟨(R u96 Z1242 96),Z4901,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2172 74),(R Z6814 u83 83),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u111 Z3249 111),Z7487,(R u111 Z3249 111),(R u111 Z3249 111)⟩⟩,⟨⟨(R Z322 u3 3),Z4254,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1450 96),Z4997,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z6980 u21 21) u85 85),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3452,(R (R Z7587 u83 83) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z647,Z4422,Z647,Z647⟩,⟨Z1624,Z5356,Z1624,Z1624⟩,⟨Z2822,(R Z7138 u71 71),Z2822,Z2822⟩,⟨Z3661,(R (R Z7685 u21 21) u85 85),Z3661,Z3661⟩⟩,⟨⟨Z995,Z4598,Z995,Z995⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R Z6485 u21 21) u85 85),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R Z3047 u115 115),Z7381,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3857⟩⟩,⟨⟨⟨Z187,Z4134,Z187,Z187⟩,⟨Z1325,Z4928,Z1325,Z1325⟩,⟨Z2229,(R Z6835 u89 89),Z2229,Z2229⟩,⟨Z3320,(R (R Z7511 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4290,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5033,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2628,(R Z7059 u71 71),Z2628,Z2628⟩,⟨Z3498,(R Z7625 u83 83),Z3498,Z3498⟩⟩,⟨⟨(R Z694 u10 10),Z4466,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1712,Z5511,Z1712,Z1712⟩,⟨Z2873,Z7301,Z2873,Z2873⟩,⟨Z3708,(R Z7721 u89 89),Z3708,Z3708⟩⟩,⟨⟨(R Z1037 u83 83),Z4644,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1969,(R Z6733 u71 71),Z1969,Z1969⟩,⟨(R (R Z3103 u108 108) u128 128),Z7409,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z3878⟩⟩,⟨⟨⟨Z247,Z4176,Z247,Z247⟩,⟨Z1371,Z4944,Z1371,Z1371⟩,⟨(R u48 Z2260 48),(R Z6897 u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3352,Z7537,Z3352,Z3352⟩⟩,⟨⟨(R Z535 u9 9),Z4338,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1546 96),Z5158,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7092 u71 71),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3555,(R (R Z7645 u21 21) u85 85),Z3555,Z3555⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4506,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6053 u21 21) u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2962,(R Z7327 u83 83),Z2962,Z2962⟩,⟨Z3763,Z7764,Z3763,Z3763⟩⟩,⟨⟨Z1141,Z4688,Z1141,Z1141⟩,⟨(R u48 Z2035 48),(R Z6768 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3141,(R (R Z7428 u21 21) u85 85),Z3141,Z3141⟩,Z3994⟩⟩,⟨⟨⟨Z283,Z4216,Z283,Z283⟩,⟨(R (R Z1410 u83 83) u89 89),Z4972,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2351 48),Z6958,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3422,(R (R (R Z7569 u21 21) u83 83) u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u74 Z593 74),Z4378,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1577 32),Z5247,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2775,(R (R (R Z7112 u21 21) u71 71) u85 85),Z2775,Z2775⟩,⟨Z3619,(R (R Z7669 u21 21) u85 85),Z3619,Z3619⟩⟩,⟨⟨(R Z908 u50 50),Z4558,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1834,(R Z6357 u89 89),Z1834,Z1834⟩,⟨(R Z2997 u114 114),(R Z7346 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3821⟩,⟨⟨Z1201,Z4730,Z1201,Z1201⟩,⟨Z2112,Z6789,Z2112,Z2112⟩,⟨Z3191,Z7446,Z3191,Z3191⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4054,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z1215 32),Z4738,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2136,(R Z6795 u89 89),Z2136,Z2136⟩,⟨(R (R Z3207 u110 110) u128 128),Z7454,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R Z294 u66 66),Z4226,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1419 32),Z4977,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2362 48),(R Z6965 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3433,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z618,Z4390,Z618,Z618⟩,⟨(R u32 Z1582 32),Z5267,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2783 u114 114),(R (R (R Z7117 u21 21) u71 71) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3637,(R (R Z7674 u21 21) u85 85),Z3637,Z3637⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4568,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1854,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1854,Z1854⟩,⟨Z3009,(R Z7352 u89 89),Z3009,Z3009⟩,Z3829⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,⟨Z1255,Z4911,Z1255,Z1255⟩,⟨Z2193,(R (R Z6820 u21 21) u85 85),Z2193,Z2193⟩,⟨(R u111 Z3254 111),(R Z7497 u83 83),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z359,Z4266,Z359,Z359⟩,⟨(R u96 Z1458 96),Z5004,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2465 48),Z6999,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3462,(R Z7595 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z658,Z4436,Z658,Z658⟩,⟨(R u32 Z1642 32),Z5367,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2836 u115 115),(R Z7159 u71 71),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3670,(R Z7691 u89 89),Z3670,Z3670⟩⟩,⟨⟨Z1005,Z4614,Z1005,Z1005⟩,⟨Z1924,Z6549,Z1924,Z1924⟩,⟨Z3054,Z7391,Z3054,Z3054⟩,Z3866⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4146,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u74 Z1347 74),Z4933,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u111 Z2234 111),Z6855,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3325,(R Z7517 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4306,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1519,Z5044,Z1519,Z1519⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7071 u71 71) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3506,(R Z7632 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z705,Z4478,Z705,Z705⟩,⟨(R (R Z1733 u33 33) u50 50),Z5666,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2892 u104 104) u128 128),Z7306,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,⟨Z3724,(R Z7731 u89 89),Z3724,Z3724⟩⟩,⟨⟨Z1095,Z4656,Z1095,Z1095⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6738 u71 71),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3115,(R Z7414 u83 83),Z3115,Z3115⟩,Z3883⟩⟩,⟨⟨⟨Z267,Z4186,Z267,Z267⟩,⟨Z1377,Z4949,Z1377,Z1377⟩,⟨(R u37 Z2313 37),Z6932,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3375,Z7553,Z3375,Z3375⟩⟩,⟨⟨Z548,Z4348,Z548,Z548⟩,⟨(R u96 Z1557 96),Z5195,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2748,(R (R Z7098 u71 71) u83 83),Z2748,Z2748⟩,⟨Z3564,(R (R Z7650 u21 21) u85 85),Z3564,Z3564⟩⟩,⟨⟨Z830,Z4522,Z830,Z830⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6159 u71 71),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7333 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3771,Z7784,Z3771,Z3771⟩⟩,⟨⟨(R Z1146 u85 85),Z4700,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2045 48),Z6776,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3154,(R (R Z7433 u21 21) u85 85),Z3154,Z3154⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4062,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1221 32),Z4746,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2144,Z6802,Z2144,Z2144⟩,⟨Z3222,Z7468,Z3222,Z3222⟩⟩,⟨⟨(R Z299 u66 66),Z4234,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1426 32),Z4983,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z6972 u21 21) u85 85),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3439,(R (R Z7579 u83 83) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z632,Z4400,Z632,Z632⟩,⟨(R u96 Z1602 96),Z5332,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2795,(R (R Z7122 u71 71) u89 89),Z2795,Z2795⟩,⟨Z3644,(R (R Z7678 u21 21) u85 85),Z3644,Z3644⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4582,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1867 u104 104),(R (R Z6459 u21 21) u85 85),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7358,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3842⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4110,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4921,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2209,(R (R Z6825 u21 21) u85 85),Z2209,Z2209⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7503 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z378,Z4274,Z378,Z378⟩,⟨Z1479,Z5016,Z1479,Z1479⟩,⟨(R u113 Z2515 113),Z7025,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,(R Z7601 u83 83),Z3467,Z3467⟩⟩,⟨⟨(R Z666 u73 73),Z4444,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1648 96),Z5398,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2853,(R Z7170 u71 71),Z2853,Z2853⟩,⟨Z3680,(R Z7699 u89 89),Z3680,Z3680⟩⟩,⟨⟨Z1028,Z4626,Z1028,Z1028⟩,⟨(R u37 Z1931 37),(R Z6718 u83 83),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z3080,(R (R Z7399 u21 21) u85 85),Z3080,Z3080⟩,Z3871⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4158,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u74 Z1353 74),Z4937,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2247 48),Z6878,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3331,Z7522,Z3331,Z3331⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨(R u32 Z1523 32),Z5057,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2671,(R (R Z7082 u71 71) u83 83),Z2671,Z2671⟩,⟨Z3527,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3527,Z3527⟩⟩,⟨⟨Z735,Z4486,Z735,Z735⟩,⟨Z1749,Z5806,Z1749,Z1749⟩,⟨(R u113 Z2930 113),Z7311,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3741,Z7739,Z3741,Z3741⟩⟩,⟨⟨Z1121,Z4668,Z1121,Z1121⟩,⟨(R u37 Z1990 37),(R Z6745 u71 71),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7420 u83 83),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z3974⟩⟩,⟨⟨⟨Z271,Z4198,Z271,Z271⟩,⟨Z1383,Z4958,Z1383,Z1383⟩,⟨(R u111 Z2333 111),(R (R Z6947 u21 21) u85 85),(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3385,Z7561,Z3385,Z3385⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4358,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1561 96),Z5200,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7104 u71 71) u83 83),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3595,(R (R Z7655 u21 21) u85 85),Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,(R Z6307 u89 89),Z1819,Z1819⟩,⟨Z2984,(R (R Z7338 u21 21) u85 85),Z2984,Z2984⟩,⟨Z3794,Z7795,Z3794,Z3794⟩⟩,⟨⟨Z1165,Z4710,Z1165,Z1165⟩,⟨Z2083,(R (R Z6781 u21 21) u85 85),Z2083,Z2083⟩,⟨Z3158,(R Z7438 u89 89),Z3158,Z3158⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4078,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1236 96),Z4760,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2162 u10 10),(R Z6808 u83 83),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3235 u47 47),Z7478,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z314,Z4246,Z314,Z314⟩,⟨(R u96 Z1444 96),Z4994,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R Z6977 u21 21) u85 85),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3447,(R (R Z7584 u83 83) u89 89),Z3447,Z3447⟩⟩,⟨⟨(R Z643 u9 9),Z4410,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1606 96),Z5345,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7127 u71 71) u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3651,(R (R Z7682 u21 21) u85 85),Z3651,Z3651⟩⟩,⟨⟨Z990,Z4590,Z990,Z990⟩,⟨(R u37 Z1875 37),(R (R Z6477 u21 21) u85 85),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z3035,Z7368,Z3035,Z3035⟩,Z3852⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,⟨Z1312,Z4925,Z1312,Z1312⟩,⟨(R u111 Z2226 111),(R Z6829 u89 89),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3317,(R (R Z7508 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4282,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R Z1490 u21 21),Z5029,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u113 Z2519 113),(R (R (R Z7056 u21 21) u71 71) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R Z7616 u83 83),Z3493,Z3493⟩⟩,⟨⟨Z671,Z4454,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5448,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2866,(R Z7296 u89 89),Z2866,Z2866⟩,⟨Z3703,(R Z7716 u89 89),Z3703,Z3703⟩⟩,⟨⟨Z1034,Z4634,Z1034,Z1034⟩,⟨Z1941,Z6726,Z1941,Z1941⟩,⟨(R (R Z3099 u108 108) u128 128),Z7404,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z3875⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4168,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1363,Z4941,Z1363,Z1363⟩,⟨(R u48 Z2254 48),(R (R (R Z6889 u21 21) u71 71) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3339,Z7529,Z3339,Z3339⟩⟩,⟨⟨Z531,Z4332,Z531,Z531⟩,⟨(R u32 Z1533 32),Z5071,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7088 u71 71),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3533,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3533,Z3533⟩⟩,⟨⟨(R Z749 u47 47),Z4496,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6005,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2946,(R Z7323 u83 83),Z2946,Z2946⟩,⟨Z3760,Z7755,Z3760,Z3760⟩⟩,⟨⟨Z1138,Z4678,Z1138,Z1138⟩,⟨(R u111 Z2020 111),Z6765,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z3134,(R (R Z7424 u21 21) u85 85),Z3134,Z3134⟩,Z3984⟩⟩,⟨⟨⟨Z277,Z4210,Z277,Z277⟩,⟨(R (R Z1407 u83 83) u89 89),Z4968,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R (R Z2346 u101 101) u110 110),Z6954,(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3394,Z7566,Z3394,Z3394⟩⟩,⟨⟨(R Z588 u10 10),Z4370,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1574 32),Z5205,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2762,(R (R (R Z7108 u21 21) u71 71) u85 85),Z2762,Z2762⟩,⟨Z3616,(R (R Z7659 u21 21) u85 85),Z3616,Z3616⟩⟩,⟨⟨Z897,Z4550,Z897,Z897⟩,⟨Z1824,(R Z6349 u83 83),Z1824,Z1824⟩,⟨(R Z2993 u114 114),(R (R Z7342 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3813⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4722,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6786,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3182,(R Z7442 u89 89),Z3182,Z3182⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨Z152,Z4090,Z152,Z152⟩,⟨(R u96 Z1244 96),Z4904,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2182 74),(R Z6815 u83 83),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3250,(R (R (R Z7489 u21 21) u83 83) u85 85),Z3250,Z3250⟩⟩,⟨⟨(R Z323 u3 3),Z4258,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1451 96),Z4999,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z6981 u21 21) u85 85),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3454,(R Z7588 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z648,Z4426,Z648,Z648⟩,⟨(R u32 Z1630 32),Z5357,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2823,(R Z7143 u71 71),Z2823,Z2823⟩,⟨Z3663,(R (R Z7686 u21 21) u85 85),Z3663,Z3663⟩⟩,⟨⟨Z996,Z4600,Z996,Z996⟩,⟨(R u37 (R Z1893 u33 33) 37),(R (R Z6489 u21 21) u85 85),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R Z3049 u115 115),Z7382,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4136,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1328 u10 10),Z4929,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2230,(R Z6837 u89 89),Z2230,Z2230⟩,⟨Z3321,(R Z7512 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R u74 Z497 74),Z4294,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5034,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2645,(R Z7064 u71 71),Z2645,Z2645⟩,⟨Z3500,(R Z7627 u83 83),Z3500,Z3500⟩⟩,⟨⟨Z695,Z4468,Z695,Z695⟩,⟨Z1723,Z5592,Z1723,Z1723⟩,⟨Z2879,Z7302,Z2879,Z2879⟩,⟨Z3710,(R Z7722 u89 89),Z3710,Z3710⟩⟩,⟨⟨(R Z1038 u83 83),Z4646,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R (R (R Z1971 u101 101) u104 104) u110 110),(R Z6734 u71 71),(R (R (R Z1971 u101 101) u104 104) u110 110),(R (R (R Z1971 u101 101) u104 104) u110 110)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7410,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z3879⟩⟩,⟨⟨⟨Z259,Z4178,Z259,Z259⟩,⟨Z1372,Z4945,Z1372,Z1372⟩,⟨(R u48 Z2261 48),(R Z6899 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3355,Z7546,Z3355,Z3355⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4340,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5163,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2708 113),(R Z7094 u71 71),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3557,(R (R Z7646 u21 21) u85 85),Z3557,Z3557⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4510,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6115 u71 71),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2965,(R Z7328 u83 83),Z2965,Z2965⟩,⟨Z3764,Z7766,Z3764,Z3764⟩⟩,⟨⟨(R Z1142 u85 85),Z4690,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2038 48),Z6770,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3147,(R (R Z7429 u21 21) u85 85),Z3147,Z3147⟩,Z3998⟩⟩,⟨⟨⟨Z287,Z4218,Z287,Z287⟩,⟨(R (R Z1412 u83 83) u89 89),Z4973,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2352 48),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3424,(R (R (R Z7571 u21 21) u83 83) u85 85),Z3424,Z3424⟩⟩,⟨⟨(R u74 Z594 74),Z4382,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1578 32),Z5248,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2776,(R (R (R Z7113 u21 21) u71 71) u85 85),Z2776,Z2776⟩,⟨Z3620,(R (R Z7670 u21 21) u85 85),Z3620,Z3620⟩⟩,⟨⟨Z920,Z4560,Z920,Z920⟩,⟨Z1840,(R Z6359 u89 89),Z1840,Z1840⟩,⟨(R Z2998 u114 114),(R Z7347 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3823⟩,⟨⟨(R u32 Z1203 32),Z4732,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2131 u73 73),Z6790,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3193,Z7447,Z3193,Z3193⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z4056,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u32 Z1216 32),Z4743,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2138,Z6796,Z2138,Z2138⟩,⟨(R (R Z3208 u110 110) u128 128),Z7455,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R Z295 u66 66),Z4228,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1420 32),Z4978,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2363 48),(R Z6966 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3434,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z621,Z4392,Z621,Z621⟩,⟨(R u96 Z1599 96),Z5271,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2785 u114 114),(R (R Z7118 u71 71) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3639,(R (R Z7675 u21 21) u85 85),Z3639,Z3639⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4570,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1860,(R (R (R Z6451 u21 21) u85 85) u89 89),Z1860,Z1860⟩,⟨Z3018,Z7353,Z3018,Z3018⟩,Z3830⟩⟩,⟨⟨⟨Z160,Z4102,Z160,Z160⟩,⟨(R Z1275 u9 9),Z4913,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2203,(R (R Z6822 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3255,(R Z7499 u83 83),Z3255,Z3255⟩⟩,⟨⟨Z360,Z4268,Z360,Z360⟩,⟨Z1463,Z5006,Z1463,Z1463⟩,⟨(R u48 Z2469 48),Z7003,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3463,(R Z7596 u83 83),Z3463,Z3463⟩⟩,⟨⟨Z659,Z4438,Z659,Z659⟩,⟨(R u96 Z1643 96),Z5368,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2839 u115 115),(R Z7163 u71 71),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3672,(R Z7695 u89 89),Z3672,Z3672⟩⟩,⟨⟨Z1014,Z4616,Z1014,Z1014⟩,⟨(R u37 Z1925 37),Z6561,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z3075,Z7393,Z3075,Z3075⟩,Z3868⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4150,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u74 Z1349 74),Z4934,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2235,Z6870,Z2235,Z2235⟩,⟨Z3326,(R Z7518 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4310,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1520 32),Z5046,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7075 u71 71),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3510,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3510,Z3510⟩⟩,⟨⟨(R u74 Z714 74),Z4480,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5777,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2921 113),(R Z7307 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3733,(R Z7732 u89 89),Z3733,Z3733⟩⟩,⟨⟨Z1114,Z4658,Z1114,Z1114⟩,⟨Z1977,(R Z6739 u71 71),Z1977,Z1977⟩,⟨Z3121,(R Z7416 u83 83),Z3121,Z3121⟩,Z3884⟩⟩,⟨⟨⟨Z268,Z4190,Z268,Z268⟩,⟨Z1378,Z4950,Z1378,Z1378⟩,⟨Z2314,(R Z6933 u83 83),Z2314,Z2314⟩,⟨Z3378,Z7555,Z3378,Z3378⟩⟩,⟨⟨Z557,Z4350,Z557,Z557⟩,⟨(R u96 Z1558 96),Z5196,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2749,(R (R Z7100 u71 71) u83 83),Z2749,Z2749⟩,⟨Z3566,(R (R Z7651 u21 21) u85 85),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4526,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6245 u21 21) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2973,(R (R Z7334 u21 21) u85 85),Z2973,Z2973⟩,⟨Z3773,Z7786,Z3773,Z3773⟩⟩,⟨⟨Z1148,Z4702,Z1148,Z1148⟩,⟨(R u48 Z2047 48),Z6777,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3155,(R Z7434 u89 89),Z3155,Z3155⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4066,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1229 96),Z4748,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2158 u10 10),Z6804,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3232 u47 47),Z7469,(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨Z308,Z4236,Z308,Z308⟩,⟨(R u32 Z1430 32),Z4985,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z6973 u21 21) u85 85),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3443,(R (R Z7581 u83 83) u89 89),Z3443,Z3443⟩⟩,⟨⟨Z634,Z4402,Z634,Z634⟩,⟨(R u96 Z1603 96),Z5334,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2796,(R (R Z7123 u71 71) u89 89),Z2796,Z2796⟩,⟨Z3645,(R (R Z7679 u21 21) u85 85),Z3645,Z3645⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4584,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6465 u21 21) u85 85),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7360,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3847⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4114,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1307,Z4922,Z1307,Z1307⟩,⟨(R Z2210 u47 47),(R (R Z6826 u21 21) u85 85),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7505 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z379,Z4276,Z379,Z379⟩,⟨Z1485,Z5018,Z1485,Z1485⟩,⟨(R u113 Z2516 113),Z7027,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,(R Z7603 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R Z667 u73 73),Z4446,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1649 96),Z5409,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2862,Z7293,Z2862,Z2862⟩,⟨Z3697,(R Z7701 u89 89),Z3697,Z3697⟩⟩,⟨⟨Z1029,Z4628,Z1029,Z1029⟩,⟨(R u37 Z1932 37),(R (R Z6719 u21 21) u85 85),(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z3082,(R Z7400 u89 89),Z3082,Z3082⟩,Z3872⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4160,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1355 u89 89),Z4938,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2248 48),Z6883,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3333,Z7525,Z3333,Z3333⟩⟩,⟨⟨Z518,Z4322,Z518,Z518⟩,⟨(R u32 Z1530 32),Z5060,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2672,(R (R (R Z7083 u21 21) u71 71) u85 85),Z2672,Z2672⟩,⟨Z3528,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3528,Z3528⟩⟩,⟨⟨Z741,Z4490,Z741,Z741⟩,⟨(R Z1759 u114 114),Z5973,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u113 Z2933 113),Z7316,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3756,Z7752,Z3756,Z3756⟩⟩,⟨⟨Z1133,Z4670,Z1133,Z1133⟩,⟨(R u37 Z1993 37),(R Z6746 u71 71),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7421 u83 83),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z3976⟩⟩,⟨⟨⟨Z272,Z4202,Z272,Z272⟩,⟨Z1385,Z4960,Z1385,Z1385⟩,⟨(R u111 Z2334 111),Z6949,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3386,Z7562,Z3386,Z3386⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4362,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1570,Z5201,Z1570,Z1570⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7105 u71 71) u83 83),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3613,(R (R Z7656 u21 21) u85 85),Z3613,Z3613⟩⟩,⟨⟨Z883,Z4538,Z883,Z883⟩,⟨Z1820,Z6333,Z1820,Z1820⟩,⟨Z2985,(R (R Z7339 u21 21) u85 85),Z2985,Z2985⟩,⟨Z3799,Z7837,Z3799,Z3799⟩⟩,⟨⟨Z1167,Z4714,Z1167,Z1167⟩,⟨Z2084,(R Z6782 u89 89),Z2084,Z2084⟩,⟨Z3163,(R Z7439 u89 89),Z3163,Z3163⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4080,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1238 96),Z4768,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2170,(R Z6809 u83 83),Z2170,Z2170⟩,⟨(R Z3236 u47 47),Z7482,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨Z316,Z4248,Z316,Z316⟩,⟨(R u96 Z1445 96),Z4995,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R Z6978 u21 21) u85 85),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3449,(R (R Z7585 u83 83) u89 89),Z3449,Z3449⟩⟩,⟨⟨(R Z644 u9 9),Z4414,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1607 96),Z5346,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7132 u71 71),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3654,(R (R Z7683 u21 21) u85 85),Z3654,Z3654⟩⟩,⟨⟨Z992,Z4592,Z992,Z992⟩,⟨(R u37 Z1880 37),(R (R Z6481 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z3044,Z7369,Z3044,Z3044⟩,Z3854⟩⟩,⟨⟨⟨Z185,Z4124,Z185,Z185⟩,⟨Z1314,Z4926,Z1314,Z1314⟩,⟨(R u111 Z2227 111),(R Z6830 u89 89),(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨Z3318,(R (R Z7509 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z4286,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨Z1502,Z5030,Z1502,Z1502⟩,⟨(R u113 Z2520 113),(R (R Z7057 u71 71) u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3495,(R Z7617 u83 83),Z3495,Z3495⟩⟩,⟨⟨(R Z692 u10 10),Z4458,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5496,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2867,Z7297,Z2867,Z2867⟩,⟨Z3704,(R Z7717 u89 89),Z3704,Z3704⟩⟩,⟨⟨Z1035,Z4638,Z1035,Z1035⟩,⟨Z1943,Z6729,Z1943,Z1943⟩,⟨(R Z3100 u128 128),Z7405,(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4170,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1368,Z4942,Z1368,Z1368⟩,⟨(R u48 Z2255 48),(R (R Z6890 u71 71) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3341,Z7530,Z3341,Z3341⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4334,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5074,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7089 u71 71),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3540,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3540,Z3540⟩⟩,⟨⟨(R u111 Z763 111),Z4498,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1765,Z6039,Z1765,Z1765⟩,⟨Z2958,(R Z7325 u83 83),Z2958,Z2958⟩,⟨Z3761,Z7757,Z3761,Z3761⟩⟩,⟨⟨Z1139,Z4682,Z1139,Z1139⟩,⟨(R (R (R Z2026 u71 71) u101 101) u104 104),(R Z6766 u83 83),(R (R (R Z2026 u71 71) u101 101) u104 104),(R (R (R Z2026 u71 71) u101 101) u104 104)⟩,⟨Z3135,(R (R Z7425 u21 21) u85 85),Z3135,Z3135⟩,Z3986⟩⟩,⟨⟨⟨Z281,Z4212,Z281,Z281⟩,⟨(R (R Z1408 u83 83) u89 89),Z4969,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2349 48),Z6956,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3395,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z590,Z4374,Z590,Z590⟩,⟨(R u32 Z1575 32),Z5235,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2768,(R (R (R Z7109 u21 21) u71 71) u85 85),Z2768,Z2768⟩,⟨Z3617,(R (R Z7667 u21 21) u85 85),Z3617,Z3617⟩⟩,⟨⟨(R Z906 u50 50),Z4554,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1826,(R (R Z6353 u21 21) u85 85),Z1826,Z1826⟩,⟨(R Z2994 u114 114),(R Z7343 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3817⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z4724,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6787,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3184,(R Z7443 u89 89),Z3184,Z3184⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨Z153,Z4092,Z153,Z153⟩,⟨(R u96 Z1245 96),Z4905,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6816 u83 83),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u111 Z3251 111),(R (R Z7490 u83 83) u89 89),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨(R Z326 u3 3),Z4260,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1452 96),Z5000,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u111 Z2453 111),(R Z6982 u89 89),(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3455,(R Z7590 u83 83),Z3455,Z3455⟩⟩,⟨⟨Z652,Z4430,Z652,Z652⟩,⟨(R u32 Z1632 32),Z5358,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2833,(R Z7154 u71 71),Z2833,Z2833⟩,⟨Z3665,(R (R Z7687 u21 21) u85 85),Z3665,Z3665⟩⟩,⟨⟨Z997,Z4602,Z997,Z997⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R Z6491 u21 21) u85 85),(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨(R Z3050 u115 115),Z7384,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4138,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1329,Z4930,Z1329,Z1329⟩,⟨Z2231,(R Z6838 u89 89),Z2231,Z2231⟩,⟨Z3322,(R Z7513 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u74 Z498 74),Z4296,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1516 u85 85),Z5035,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2646,(R Z7066 u71 71),Z2646,Z2646⟩,⟨Z3501,(R Z7628 u83 83),Z3501,Z3501⟩⟩,⟨⟨(R Z697 u10 10),Z4470,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1725,Z5609,Z1725,Z1725⟩,⟨(R (R Z2887 u104 104) u128 128),Z7303,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,⟨Z3716,(R Z7726 u89 89),Z3716,Z3716⟩⟩,⟨⟨(R Z1039 u83 83),Z4650,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R Z6735 u71 71) u83 83),(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R (R Z1972 u101 101) u104 104) u110 110)⟩,⟨Z3105,(R (R (R Z7411 u21 21) u83 83) u85 85),Z3105,Z3105⟩,Z3880⟩⟩,⟨⟨⟨Z261,Z4180,Z261,Z261⟩,⟨Z1374,Z4946,Z1374,Z1374⟩,⟨Z2295,(R (R Z6920 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3357,Z7548,Z3357,Z3357⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4342,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5176,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2712 113),(R (R (R (R Z7095 u21 21) u71 71) u83 83) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3559,(R (R Z7647 u21 21) u85 85),Z3559,Z3559⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4514,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z6121 u21 21) u71 71) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7330 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3765,Z7768,Z3765,Z3765⟩⟩,⟨⟨(R Z1143 u85 85),Z4694,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2039 48),Z6772,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3151,(R (R Z7430 u21 21) u85 85),Z3151,Z3151⟩,Z4002⟩⟩,⟨⟨⟨Z288,Z4220,Z288,Z288⟩,⟨Z1413,Z4974,Z1413,Z1413⟩,⟨(R u48 Z2359 48),(R (R Z6960 u83 83) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3427,(R (R (R Z7572 u21 21) u83 83) u85 85),Z3427,Z3427⟩⟩,⟨⟨Z599,Z4384,Z599,Z599⟩,⟨(R u32 Z1579 32),Z5252,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2780,(R (R (R Z7114 u21 21) u71 71) u85 85),Z2780,Z2780⟩,⟨Z3632,(R (R Z7671 u21 21) u85 85),Z3632,Z3632⟩⟩,⟨⟨(R Z930 u66 66),Z4562,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1843,(R (R (R Z6401 u21 21) u83 83) u85 85),Z1843,Z1843⟩,⟨Z2999,(R Z7349 u89 89),Z2999,Z2999⟩,Z3824⟩,⟨⟨(R u32 Z1206 32),Z4733,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2133 u73 73),Z6792,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3202,Z7450,Z3202,Z3202⟩,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4058,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1218 32),Z4744,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2139,Z6797,Z2139,Z2139⟩,⟨(R (R Z3210 u110 110) u128 128),Z7458,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R Z296 u66 66),Z4230,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1424 32),Z4979,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2364 48),(R Z6969 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3436,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3436,Z3436⟩⟩,⟨⟨Z622,Z4394,Z622,Z622⟩,⟨(R u96 Z1600 96),Z5327,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2786 u114 114),(R (R Z7119 u71 71) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3641,(R (R Z7676 u21 21) u85 85),Z3641,Z3641⟩⟩,⟨⟨Z941,Z4574,Z941,Z941⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6453 u21 21) u85 85),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7356,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3831⟩⟩,⟨⟨⟨Z161,Z4104,Z161,Z161⟩,⟨(R (R Z1278 u9 9) u57 57),Z4916,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2204,(R (R Z6823 u21 21) u85 85),Z2204,Z2204⟩,⟨(R u111 Z3256 111),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z374,Z4270,Z374,Z374⟩,⟨Z1466,Z5013,Z1466,Z1466⟩,⟨(R u48 (R Z2471 u47 47) 48),Z7006,(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,⟨Z3464,(R Z7598 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z660,Z4440,Z660,Z660⟩,⟨(R u96 Z1644 96),Z5383,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2840,(R Z7167 u71 71),Z2840,Z2840⟩,⟨Z3675,(R Z7696 u89 89),Z3675,Z3675⟩⟩,⟨⟨Z1015,Z4618,Z1015,Z1015⟩,⟨(R u37 Z1929 37),Z6585,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z3077,Z7395,Z3077,Z3077⟩,Z3869⟩⟩,⟨⟨⟨Z194,Z4154,Z194,Z194⟩,⟨(R u74 Z1350 74),Z4935,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2239 u108 108),Z6871,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3327,(R Z7520 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4312,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1521 32),Z5048,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7076 u71 71),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3512,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3512,Z3512⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4482,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5800,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2924 113),(R (R Z7308 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3735,Z7736,Z3735,Z3735⟩⟩,⟨⟨(R Z1116 u21 21),Z4662,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1978 37),(R Z6742 u71 71),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7417 u83 83),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z3885⟩⟩,⟨⟨⟨Z269,Z4194,Z269,Z269⟩,⟨Z1379,Z4951,Z1379,Z1379⟩,⟨(R u37 Z2315 37),(R (R Z6934 u21 21) u85 85),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3382,Z7556,Z3382,Z3382⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4352,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1559 96),Z5197,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2750,(R (R Z7101 u71 71) u83 83),Z2750,Z2750⟩,⟨Z3572,(R (R Z7653 u21 21) u85 85),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4530,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6301 u21 21) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2976,(R (R Z7336 u21 21) u85 85),Z2976,Z2976⟩,⟨Z3774,Z7791,Z3774,Z3774⟩⟩,⟨⟨Z1154,Z4706,Z1154,Z1154⟩,⟨(R u48 Z2048 48),Z6778,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3156,(R Z7435 u89 89),Z3156,Z3156⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1232 96),Z4751,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2159 u10 10),(R (R (R Z6806 u21 21) u83 83) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3233,Z7471,Z3233,Z3233⟩⟩,⟨⟨Z309,Z4238,Z309,Z309⟩,⟨(R u32 Z1432 32),Z4991,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R (R Z6975 u21 21) u85 85),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3445,(R (R Z7582 u83 83) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R Z639 u9 9),Z4404,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1604 96),Z5337,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2797,(R (R Z7124 u71 71) u89 89),Z2797,Z2797⟩,⟨Z3647,(R (R Z7680 u21 21) u85 85),Z3647,Z3647⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4586,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6469 u21 21) u85 85),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z3031,Z7364,Z3031,Z3031⟩,Z3848⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4116,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1309,Z4923,Z1309,Z1309⟩,⟨(R Z2212 u47 47),(R (R Z6827 u21 21) u85 85),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7506 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z391,Z4278,Z391,Z391⟩,⟨(R Z1488 u21 21),Z5019,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u113 Z2517 113),Z7034,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,(R Z7613 u83 83),Z3489,Z3489⟩⟩,⟨⟨(R Z669 u73 73),Z4450,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1652 96),Z5410,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2864,(R Z7294 u83 83),Z2864,Z2864⟩,⟨Z3699,(R Z7703 u89 89),Z3699,Z3699⟩⟩,⟨⟨Z1030,Z4630,Z1030,Z1030⟩,⟨(R u37 Z1934 37),(R Z6720 u89 89),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z3087,Z7401,Z3087,Z3087⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4162,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1360,Z4939,Z1360,Z1360⟩,⟨(R u48 Z2249 48),(R Z6887 u71 71),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3335,Z7527,Z3335,Z3335⟩⟩,⟨⟨Z519,Z4326,Z519,Z519⟩,⟨(R u32 Z1531 32),Z5062,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2673,(R (R Z7084 u71 71) u89 89),Z2673,Z2673⟩,⟨Z3530,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3530,Z3530⟩⟩,⟨⟨(R Z747 u47 47),Z4492,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5977 u83 83),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u113 Z2936 113),Z7318,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3758,Z7753,Z3758,Z3758⟩⟩,⟨⟨Z1134,Z4674,Z1134,Z1134⟩,⟨Z1996,(R Z6747 u71 71),Z1996,Z1996⟩,⟨Z3132,(R Z7422 u83 83),Z3132,Z3132⟩,Z3978⟩⟩,⟨⟨⟨Z275,Z4204,Z275,Z275⟩,⟨Z1396,Z4966,Z1396,Z1396⟩,⟨(R u111 Z2337 111),Z6950,(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3388,Z7563,Z3388,Z3388⟩⟩,⟨⟨Z565,Z4366,Z565,Z565⟩,⟨Z1572,Z5202,Z1572,Z1572⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7106 u71 71) u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3614,(R (R Z7657 u21 21) u85 85),Z3614,Z3614⟩⟩,⟨⟨Z894,Z4542,Z894,Z894⟩,⟨Z1821,Z6345,Z1821,Z1821⟩,⟨Z2988,(R (R Z7340 u21 21) u85 85),Z2988,Z2988⟩,⟨Z3800,Z7838,Z3800,Z3800⟩⟩,⟨⟨(R Z1172 u21 21),Z4716,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6783,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3179,(R Z7440 u89 89),Z3179,Z3179⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4082,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1241 96),Z4772,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2171 74),(R Z6812 u83 83),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3248,Z7485,Z3248,Z3248⟩⟩,⟨⟨Z320,Z4250,Z320,Z320⟩,⟨(R u96 Z1446 96),Z4996,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R Z6979 u21 21) u85 85),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3451,(R (R Z7586 u83 83) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z646,Z4418,Z646,Z646⟩,⟨(R u96 Z1608 96),Z5347,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7133 u71 71),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3660,(R (R Z7684 u21 21) u85 85),Z3660,Z3660⟩⟩,⟨⟨Z993,Z4594,Z993,Z993⟩,⟨(R u37 Z1886 37),(R (R Z6483 u21 21) u85 85),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R Z3046 u115 115),Z7379,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3855⟩⟩,⟨⟨⟨Z186,Z4130,Z186,Z186⟩,⟨Z1316,Z4927,Z1316,Z1316⟩,⟨(R u111 Z2228 111),(R Z6833 u89 89),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3319,(R (R Z7510 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z4288,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨Z1508,Z5031,Z1508,Z1508⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7058 u71 71),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3496,(R Z7619 u83 83),Z3496,Z3496⟩⟩,⟨⟨(R Z693 u10 10),Z4462,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5498,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2870,Z7298,Z2870,Z2870⟩,⟨Z3706,(R Z7719 u89 89),Z3706,Z3706⟩⟩,⟨⟨(R Z1036 u83 83),Z4642,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1950,(R Z6732 u71 71),Z1950,Z1950⟩,⟨(R (R Z3101 u108 108) u128 128),Z7408,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z3877⟩⟩,⟨⟨⟨(R (R (R Z244 u71 71) u85 85) u101 101),Z4174,(R (R (R Z244 u71 71) u85 85) u101 101),(R (R (R Z244 u71 71) u85 85) u101 101)⟩,⟨Z1369,Z4943,Z1369,Z1369⟩,⟨(R u48 Z2259 48),(R Z6896 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3351,Z7533,Z3351,Z3351⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4336,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5080,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7091 u71 71),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3553,(R (R Z7643 u21 21) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R u111 Z766 111),Z4502,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1770,Z6043,Z1770,Z1770⟩,⟨Z2959,(R Z7326 u83 83),Z2959,Z2959⟩,⟨Z3762,Z7763,Z3762,Z3762⟩⟩,⟨⟨Z1140,Z4686,Z1140,Z1140⟩,⟨(R u48 Z2032 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3139,(R (R Z7427 u21 21) u85 85),Z3139,Z3139⟩,Z3990⟩⟩,⟨⟨⟨Z282,Z4214,Z282,Z282⟩,⟨(R Z1409 u89 89),Z4971,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2350 48),Z6957,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3397,(R (R (R Z7568 u21 21) u83 83) u85 85),Z3397,Z3397⟩⟩,⟨⟨(R Z591 u10 10),Z4376,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1576 32),Z5241,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2774,(R (R (R Z7111 u21 21) u71 71) u85 85),Z2774,Z2774⟩,⟨Z3618,(R (R Z7668 u21 21) u85 85),Z3618,Z3618⟩⟩,⟨⟨(R Z907 u50 50),Z4556,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1828,(R (R Z6355 u21 21) u85 85),Z1828,Z1828⟩,⟨(R Z2996 u114 114),(R Z7344 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3820⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z4726,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨Z2110,Z6788,Z2110,Z2110⟩,⟨Z3189,Z7444,Z3189,Z3189⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨Z154,Z4094,Z154,Z154⟩,⟨(R u96 Z1247 96),Z4907,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2189,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2189,Z2189⟩,⟨Z3252,(R Z7491 u83 83),Z3252,Z3252⟩⟩,⟨⟨Z353,Z4262,Z353,Z353⟩,⟨(R u96 Z1456 96),Z5001,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2461 48),(R Z6983 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3456,(R Z7591 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z653,Z4432,Z653,Z653⟩,⟨(R u32 Z1635 32),Z5362,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R Z2834 u115 115),(R Z7156 u71 71),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3666,(R Z7688 u89 89),Z3666,Z3666⟩⟩,⟨⟨Z998,Z4604,Z998,Z998⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z6533,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨(R Z3051 u115 115),Z7386,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4142,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1330 u10 10),Z4931,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u111 Z2232 111),Z6842,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3323,(R Z7515 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R u74 Z501 74),Z4298,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5036,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2647,(R (R Z7069 u71 71) u83 83),Z2647,Z2647⟩,⟨Z3503,(R Z7629 u83 83),Z3503,Z3503⟩⟩,⟨⟨(R u74 Z702 74),Z4474,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1727,Z5611,Z1727,Z1727⟩,⟨(R (R Z2890 u104 104) u128 128),Z7304,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩,⟨Z3719,(R Z7728 u89 89),Z3719,Z3719⟩⟩,⟨⟨(R Z1040 u83 83),Z4652,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R (R (R Z1974 u101 101) u104 104) u110 110),(R (R (R Z6736 u21 21) u71 71) u85 85),(R (R (R Z1974 u101 101) u104 104) u110 110),(R (R (R Z1974 u101 101) u104 104) u110 110)⟩,⟨Z3108,(R (R Z7412 u83 83) u89 89),Z3108,Z3108⟩,Z3881⟩⟩,⟨⟨⟨Z262,Z4182,Z262,Z262⟩,⟨Z1375,Z4947,Z1375,Z1375⟩,⟨(R u37 Z2304 37),Z6923,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3359,Z7550,Z3359,Z3359⟩⟩,⟨⟨Z544,Z4344,Z544,Z544⟩,⟨(R u96 Z1549 96),Z5193,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2718 113),(R (R (R Z7096 u71 71) u83 83) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3560,(R (R Z7648 u21 21) u85 85),Z3560,Z3560⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4516,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z6123 u21 21) u71 71) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7331 u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3767,Z7781,Z3767,Z3767⟩⟩,⟨⟨(R Z1144 u85 85),Z4696,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u48 Z2041 48),Z6773,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3152,(R (R Z7431 u21 21) u85 85),Z3152,Z3152⟩,Z4006⟩⟩,⟨⟨⟨Z289,Z4222,Z289,Z289⟩,⟨(R u32 Z1414 32),Z4975,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2360 48),(R Z6961 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3430,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3430,Z3430⟩⟩,⟨⟨(R u74 Z605 74),Z4386,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1580 32),Z5263,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2781 u114 114),(R (R (R Z7115 u21 21) u71 71) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3633,(R (R Z7672 u21 21) u85 85),Z3633,Z3633⟩⟩,⟨⟨(R Z931 u114 114),Z4564,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1847,(R (R (R Z6403 u21 21) u83 83) u85 85),Z1847,Z1847⟩,⟨Z3005,(R Z7350 u89 89),Z3005,Z3005⟩,Z3826⟩,⟨⟨(R u32 Z1210 32),Z4734,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2134 u73 73),(R Z6793 u83 83),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7451,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩,Z4050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36600 ok36600)
