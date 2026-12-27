import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30261 : Store4 := (node (node (node (node (node (node (lf 17314627594) (lf 927820693310562320) (lf 137449960325156) (lf 17314627594)) (node (lf 34637770711055) (lf 9150666003643397701648) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948559) (lf 1117005965742243918) (lf 16174948559) (lf 16174948559)) (node (lf 69827377979451) (lf 1098953083654619144) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 927837190414786698) (lf 89620667678748) (lf 9076707920249398837318) (lf 927837190414786698)) (node (lf 135252682408119) (lf 6862999529118679597084) (lf 135252682408119) (lf 135252682408119)) (node (lf 104576584825608357357895706) (lf 88520215674894) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 84671925010446) (lf 3178761) (lf 3178761))) (node (node (lf 102815008792731) (lf 837765192699297838) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 927828393113272350) (lf 8523341883) (lf 8523341883)) (node (lf 1908841) (lf 17248337958) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 1044926379994693652) (lf 3326259) (lf 3326259))) (node (node (lf 29140078370853) (lf 1080976068271767619) (lf 29140078370853) (lf 29140078370853)) (node (lf 43435877294091) (lf 9297996778346138517550) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846332147) (lf 141304022384750) (lf 16846332147) (lf 16846332147)) (node (lf 3285391) (lf 1126008766681628694) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 756688304778575896) (lf 11140972582) (lf 1138699)) (node (lf 3288703017) (lf 8043492068447412797464) (lf 3288703017) (lf 3288703017)) (node (lf 16309248147) (lf 1117024657439916144) (lf 16309248147) (lf 16309248147)) (node (lf 2072701) (lf 7305604284502109274124) (lf 2072701) (lf 2072701))) (node (node (lf 97316510998665) (lf 963859941058854942) (lf 9003074068540780544074) (lf 97316510998665)) (node (lf 12416639129) (lf 8855355975473992138780) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 91270269943828) (lf 6241869853) (lf 6241869853)) (node (lf 3293461) (lf 108861181181966) (lf 3293461) (lf 3293461))) (node (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 499769) (lf 9297996775047603634216) (lf 499769) (lf 499769)) (node (lf 8255266891) (lf 15570313320) (lf 8255266891) (lf 8255266891)) (node (lf 3260743) (lf 1107994367903711252) (lf 3260743) (lf 3260743))) (node (node (lf 819750800968704162) (lf 981902372551442499) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1053962173398212746) (lf 8043618184630142189620) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104933028053) (lf 1098953083653881864) (lf 139104933028053) (lf 139104933028053)) (node (lf 3342711) (lf 738675008666370074) (lf 3342711) (lf 3342711)))) (node (node (node (lf 24740957921293) (lf 981874339165716504) (lf 9224480013630762303526) (lf 24740957921293)) (node (lf 8855234388183685070992) (lf 9150666008041444212760) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65426780905495) (lf 17248092168) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243663423) (lf 8560181039900245147660) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 47832447000599) (lf 918826693899681832) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222637210) (lf 7527046288075924013086) (lf 104466222637210) (lf 104466222637210)) (node (lf 6375989279) (lf 270358) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 9002920913168100835342) (lf 3440925) (lf 3440925))) (node (node (lf 34636696870935) (lf 837769590745808950) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105529) (lf 8043591158634331406380) (lf 2105529) (lf 2105529)) (node (lf 139104127639757) (lf 16778272890) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424597) (lf 1044919782924828694) (lf 3424597) (lf 3424597))) (node (node (lf 101716168335525) (lf 1135043456478969976) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906480269) (lf 1116992771602710582) (lf 15906480269) (lf 15906480269)) (node (lf 1684415537855774774) (lf 6125057697579801018376) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3473789) (lf 7453376403172240179226) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1171471) (lf 783712101566103580) (lf 134155988795496) (lf 1171471)) (node (lf 1098981675520925860) (lf 9150296715071022415900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384981) (lf 738678858970333196) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 891790796242714638) (lf 3195139) (lf 3195139))) (node (node (lf 972878685320454280) (lf 918828887084392492) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107741) (lf 7822257243650597011486) (lf 8389107741) (lf 8389107741)) (node (lf 106390194915959185433296928) (lf 1107974029354909722) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211559) (lf 134148203397140) (lf 3211559) (lf 3211559))) (node (node (lf 999887088878043278) (lf 927843788759089210) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1712327) (lf 9298140892434703007788) (lf 1712327) (lf 1712327)) (node (lf 62129856700463) (lf 141300801060938) (lf 62129856700463) (lf 62129856700463)) (node (lf 3195235) (lf 91266847391766) (lf 3195235) (lf 3195235))) (node (node (lf 59926403915789) (lf 6346391609265000529936) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439662223) (lf 1116994970625966138) (lf 122609439662223) (lf 122609439662223)) (node (lf 113643749955257345633878072) (lf 129751499767816) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 702640711203520528) (lf 9224434971037418749978) (lf 702640711203520528) (lf 702640711203520528))))) (node (node (node (node (lf 10872832138) (lf 1080953530431176720) (lf 9002920925262728740900) (lf 10872832138)) (node (lf 105015105872015) (lf 5829873772398985314328) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 1117009264277127252) (lf 14027432081) (lf 14027432081)) (node (lf 13946297033705294348346) (lf 6124958620587021942796) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 9346855575561) (lf 774706001822973982) (lf 9224416980828165046342) (lf 9346855575561)) (node (lf 1515577) (lf 7896026204447548293148) (lf 1515577) (lf 1515577)) (node (lf 14967070875) (lf 9530515470) (lf 14967070875) (lf 14967070875)) (node (lf 3244301) (lf 693632415322816526) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558603) (lf 927837185984978990) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228243487) (lf 9150566932148176764958) (lf 4228243487) (lf 4228243487)) (node (lf 197920146923560) (lf 1157552658723962918) (lf 197920146923560) (lf 197920146923560)) (node (lf 3391803) (lf 13288128532) (lf 3391803) (lf 3391803))) (node (node (lf 160532187676709) (lf 981897979403911246) (lf 160532187676709) (lf 160532187676709)) (node (lf 99740291233317385788735498) (lf 9150539919346505515054) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056435) (lf 1157562559697469558) (lf 2056435) (lf 2056435)) (node (lf 3441009) (lf 1098989367538040854) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1812062219) (lf 810737553325326360) (lf 8707755006783841157158) (lf 1812062219)) (node (lf 7583703081) (lf 7527046284777389129752) (lf 7583703081) (lf 7583703081)) (node (lf 133055538430098) (lf 10805583892) (lf 133055538430098) (lf 133055538430098)) (node (lf 114852675792889672658419772) (lf 91268860657676) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269907) (lf 1080950779504255006) (lf 1107996566927294538) (lf 1269907)) (node (lf 16711622837) (lf 8855419025868775440412) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 141300532297748) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 9530359822) (lf 3277079) (lf 3277079))) (node (node (lf 33537051025421) (lf 927840490224205876) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 981877086199955496) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16846250187) (lf 17248911468) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 111058056986644) (lf 3244363) (lf 3244363))) (node (node (lf 1384489) (lf 1135024762163740739) (lf 1384489) (lf 1384489)) (node (lf 59928551710733) (lf 8043618185729653817398) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135043461982863572) (lf 747672307484508168) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3473785) (lf 91269800181786) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9887797112474236461066) (lf 1116982327987077144) (lf 13288456262) (lf 9887797112474236461066)) (node (lf 20535787574) (lf 1134990677437808664) (lf 20535787574) (lf 20535787574)) (node (lf 16577716439) (lf 88519813742600) (lf 16577716439) (lf 16577716439)) (node (lf 115457138711704186634616894) (lf 9224263826554996965388) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1252047979033067543) (lf 981877088682983464) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 137451571470490) (lf 7600842271570151194654) (lf 137451571470490) (lf 137451571470490)) (node (lf 14967070879) (lf 141303753916438) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 9076842997451894620174) (lf 3359007) (lf 3359007))) (node (node (lf 52231030431771) (lf 954863187500105782) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 810742499382820908) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 139104396091565) (lf 909835985037639750) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391835) (lf 1125984577425457174) (lf 3391835) (lf 3391835))) (node (node (lf 128105521160359) (lf 138549404876924) (lf 128105521160359) (lf 128105521160359)) (node (lf 43435743043599) (lf 9298077849736501100602) (lf 43435743043599) (lf 43435743043599)) (node (lf 136356019716310) (lf 9076536749378697986056) (lf 136356019716310) (lf 136356019716310)) (node (lf 3383707) (lf 9002902905366661087258) (lf 3383707) (lf 3383707)))) (node (node (node (lf 43433863553039) (lf 837755297094647836) (lf 134156257230956) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 8043537106642709839900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1777877) (lf 9395511308) (lf 1777877) (lf 1777877)) (node (lf 3260675) (lf 1098956382188765198) (lf 3260675) (lf 3260675))) (node (node (lf 50029859676187) (lf 981879282807103532) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 9150422816960100646942) (lf 16980091067) (lf 16980091067)) (node (lf 1826977) (lf 11007172644) (lf 1826977) (lf 1826977)) (node (lf 3326247) (lf 747682203089190932) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 963872580610580538) (lf 1318945) (lf 1318945)) (node (lf 15638077639) (lf 1135001672554086444) (lf 15638077639) (lf 15638077639)) (node (lf 13503521126143666798638) (lf 1157554862176436328) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3342691) (lf 13556596758) (lf 3342691) (lf 3342691))) (node (node (lf 130304007577765) (lf 8043492064049366286352) (lf 130304007577765) (lf 130304007577765)) (node (lf 999913480378728590) (lf 9298086866831360507980) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 136905775456441) (lf 137448081276936) (lf 136905775456441) (lf 136905775456441)) (node (lf 756683906732064784) (lf 9224480007033692536858) (lf 756683906732064784) (lf 756683906732064784))))) (node (node (node (node (lf 145137145610249) (lf 1134986279256612880) (lf 1062939679395774500) (lf 145137145610249)) (node (lf 104465417232526) (lf 7526974227183351070744) (lf 104465417232526) (lf 104465417232526)) (node (lf 14698602709) (lf 9298276023513268551766) (lf 14698602709) (lf 14698602709)) (node (lf 139105067163835) (lf 693631310173995020) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 44531361882121) (lf 819744752982736926) (lf 1107994367904038982) (lf 44531361882121)) (node (lf 3825639465) (lf 7822257242551085383708) (lf 3825639465) (lf 3825639465)) (node (lf 16846119115) (lf 1157552657113350158) (lf 16846119115) (lf 16846119115)) (node (lf 3408145) (lf 738668411596603406) (lf 3408145) (lf 3408145))) (node (node (lf 120407194820755) (lf 981880382318731310) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325103) (lf 1080950780444147742) (lf 12819325103) (lf 12819325103)) (node (lf 16712016041) (lf 13288874054) (lf 16712016041) (lf 16712016041)) (node (lf 3408193) (lf 901140) (lf 3408193) (lf 3408193))) (node (node (lf 98967590576290) (lf 1117005968225271886) (lf 98967590576290) (lf 98967590576290)) (node (lf 129207314784459) (lf 9150666020136072118318) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528305913909) (lf 6124958618387998687240) (lf 66528305913909) (lf 66528305913909)) (node (lf 3539313) (lf 1126027458379579414) (lf 3539313) (lf 3539313)))) (node (node (node (lf 10403029131) (lf 837753098071392280) (lf 9002920926362240368678) (lf 10403029131)) (node (lf 11879702673) (lf 6715425574329711493144) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262711230484) (lf 141303753916449) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139105067245805) (lf 111060070252556) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46732801187861) (lf 89620801896478) (lf 1099005860212752488) (lf 46732801187861)) (node (lf 1531963) (lf 1080949680932519964) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 17247879188) (lf 6376087639) (lf 6376087639)) (node (lf 3473689) (lf 7453376396575170412558) (lf 3473689) (lf 3473689))) (node (node (lf 85837127663781805736280076) (lf 1080962877555081268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 6641611587432091074604) (lf 1564833) (lf 1564833)) (node (lf 68727060930637) (lf 16375513121) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375437) (lf 1126027458379579412) (lf 3375437) (lf 3375437))) (node (node (lf 57727112241189) (lf 1135026961187029059) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432139) (lf 7896134305132256542774) (lf 14027432139) (lf 14027432139)) (node (lf 1135043461982617780) (lf 1107960283042856968) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3219847) (lf 108861986488346) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112710479126669) (lf 89620399243288) (lf 127556905664586) (lf 112710479126669)) (node (lf 7852171301) (lf 6715326497336932417564) (lf 7852171301) (lf 7852171301)) (node (lf 1777753) (lf 1125988426656464904) (lf 1777753) (lf 1777753)) (node (lf 1056895) (lf 9224416948942327840780) (lf 1056895) (lf 1056895))) (node (node (lf 48929945329673) (lf 92369916510248) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124077) (lf 7896017198347805163550) (lf 4094124077) (lf 4094124077)) (node (lf 778333) (lf 10335035418) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 1107963581578461198) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550798358) (lf 1080963973643788342) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1736908) (lf 819749698637578284) (lf 1736908) (lf 1736908)) (node (lf 1135039063399415980) (lf 108859033698337) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3375457) (lf 1062939679260966934) (lf 3375457) (lf 3375457))) (node (node (lf 128105521160329) (lf 7526956208386795044880) (lf 128105521160329) (lf 128105521160329)) (node (lf 100948774286038799349235726) (lf 8043744288718243676218) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 135805928128694) (lf 8560036922513145774088) (lf 135805928128694) (lf 135805928128694)) (node (lf 3506559) (lf 9002920919765170602010) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9961593105864873598986) (lf 927827290380328988) (lf 16509747310) (lf 9961593105864873598986)) (node (lf 3691307031) (lf 7600833263271384809500) (lf 3691307031) (lf 3691307031)) (node (lf 1777817) (lf 1157552656979132428) (lf 1777817) (lf 1777817)) (node (lf 3326211) (lf 9529638926) (lf 3326211) (lf 3326211))) (node (node (lf 32437673615371) (lf 1135001672419401772) (lf 32437673615371) (lf 32437673615371)) (node (lf 12684992669) (lf 8043699237328807100446) (lf 12684992669) (lf 12684992669)) (node (lf 2105553) (lf 1062939682818326564) (lf 2105553) (lf 2105553)) (node (lf 3522857) (lf 1062934181702746132) (lf 3522857) (lf 3522857))) (node (node (lf 270353) (lf 1080966172667043898) (lf 270353) (lf 270353)) (node (lf 1712265) (lf 810743598894448686) (lf 1712265) (lf 1712265)) (node (lf 111225898279995991998988336) (lf 1157562558757945448) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3309929) (lf 16375513110) (lf 3309929) (lf 3309929))) (node (node (lf 130304812884109) (lf 774698309201002512) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465229) (lf 1080976069211586636) (lf 5436465229) (lf 5436465229)) (node (lf 9445854497302812360920) (lf 9076689871766028861448) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 810737552788455440) (lf 9076545771971115532324) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 10268844169) (lf 702645109250031640) (lf 108862791794726) (lf 10268844169)) (node (lf 3288719405) (lf 6420178589958019465240) (lf 3288719405) (lf 3288719405)) (node (lf 14698586259) (lf 9298276025712291807322) (lf 14698586259) (lf 14698586259)) (node (lf 1135045111048782010) (lf 9395421196) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 82209907429036952849055752) (lf 918821190502998046) (lf 9003056054142271029322) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 9297996768450533867548) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967331803290) (lf 1107974028549603342) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522833) (lf 7453232281387094294542) (lf 3522833) (lf 3522833))) (node (node (lf 8043618172539944263826) (lf 1116988373153112110) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819226783) (lf 783718702595293224) (lf 12819226783) (lf 12819226783)) (node (lf 8255283307) (lf 13557047370) (lf 8255283307) (lf 8255283307)) (node (lf 3522881) (lf 909835981346619412) (lf 3522881) (lf 3522881))) (node (node (lf 161631296618535) (lf 963886879429279828) (lf 161631296618535) (lf 161631296618535)) (node (lf 1053962173398221003) (lf 1116988373556199470) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1675407238955171892) (lf 9002650693891923230728) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3342709) (lf 1108019656671526934) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13624369291) (lf 927825091357073432) (lf 9076861025044543668262) (lf 13624369291)) (node (lf 16174686381) (lf 8043618169236979400728) (lf 16174686381) (lf 16174686381)) (node (lf 2007253) (lf 725157614459142152) (lf 2007253) (lf 2007253)) (node (lf 1153060609606975676) (lf 134149814779916) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1243039680132513813) (lf 783718705078321192) (lf 1126034055449444462) (lf 1243039680132513813)) (node (lf 8254873627) (lf 7895963155152276619294) (lf 8254873627) (lf 8254873627)) (node (lf 6376054863) (lf 141303753916436) (lf 6376054863) (lf 6376054863)) (node (lf 3277083) (lf 9076689875064563744782) (lf 3277083) (lf 3277083))) (node (node (lf 846764701413228684) (lf 1135006073083625524) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548449) (lf 7527082324569524437036) (lf 1548449) (lf 1548449)) (node (lf 13429788193594314408012) (lf 16510099574) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359055) (lf 747682203089190934) (lf 3359055) (lf 3359055))) (node (node (lf 57727112224777) (lf 1117024657037197379) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871693) (lf 954863185017077814) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528440148023) (lf 84671522357256) (lf 66528440148023) (lf 66528440148023)) (node (lf 3375485) (lf 10335666202) (lf 3375485) (lf 3375485)))) (node (node (node (lf 918820095555379338) (lf 756694358065217564) (lf 135253487173706) (lf 918820095555379338)) (node (lf 93091568025198314593222676) (lf 7822131141761518780444) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901717) (lf 88520081440780) (lf 8120901717) (lf 8120901717)) (node (lf 2105597) (lf 9224479999337111142412) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107194376) (lf 810742495423397932) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 7896026205547059920926) (lf 4094074909) (lf 4094074909)) (node (lf 761937) (lf 909815645750247450) (lf 761937) (lf 761937)) (node (lf 3260709) (lf 91262015422484) (lf 3260709) (lf 3260709))) (node (node (lf 122606218076303) (lf 100066497904694) (lf 122606218076303) (lf 122606218076303)) (node (lf 179226167271490) (lf 9150503889449974857772) (lf 179226167271490) (lf 179226167271490)) (node (lf 69826572574827) (lf 1157554860163170378) (lf 69826572574827) (lf 69826572574827)) (node (lf 3490145) (lf 11140382742) (lf 3490145) (lf 3490145))) (node (node (lf 8560118005452542083208) (lf 6862891436130552741904) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858267791) (lf 981886981804605498) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306077753) (lf 9224119709167897591816) (lf 66528306077753) (lf 66528306077753)) (node (lf 102265520676922) (lf 9076843004048964386842) (lf 102265520676922) (lf 102265520676922)))) (node (node (node (lf 113811198713999) (lf 981870486714081308) (lf 8560199086184591867974) (lf 113811198713999)) (node (lf 135802102669479) (lf 6862972507520915324956) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072629275) (lf 1157560353560641548) (lf 67626072629275) (lf 67626072629275)) (node (lf 3482023) (lf 1098956382188781582) (lf 3482023) (lf 3482023))) (node (node (lf 10404224882845128286218) (lf 810743594935025710) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564735) (lf 918821193858514974) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1157559255659610148) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 11006148628) (lf 3162419) (lf 3162419))) (node (node (lf 1319057) (lf 102265521160250) (lf 1319057) (lf 1319057)) (node (lf 15638077577) (lf 9150404811357684154414) (lf 15638077577) (lf 15638077577)) (node (lf 1153054011597390000) (lf 1157560360003092588) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3244397) (lf 1044943972181000214) (lf 3244397) (lf 3244397))) (node (node (lf 1062952877965025420) (lf 819734305474789392) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436448785) (lf 9150548944137946316878) (lf 5436448785) (lf 5436448785)) (node (lf 9445854496202495295672) (lf 9076707886164538376200) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 837748700024881168) (lf 129753378816036) (lf 837748700024881168) (lf 837748700024881168)))))) (node (node (node (node (node (lf 1204363) (lf 954852740864573456) (lf 7453376408669798318116) (lf 1204363)) (node (lf 61026049777679) (lf 1080943083862753296) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448465) (lf 1135020364251758670) (lf 14027448465) (lf 14027448465)) (node (lf 68727731871803) (lf 9224479997138087886856) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 927837191354318991) (lf 85770363232284) (lf 9224281872839343685702) (lf 927837191354318991)) (node (lf 135252279746726) (lf 8043591149838238384156) (lf 135252279746726) (lf 135252279746726)) (node (lf 12765696388745191309338) (lf 725164211931660302) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3211529) (lf 7305604285601620901902) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 918829992434565166) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309039) (lf 8043735266125826129950) (lf 4228309039) (lf 4228309039)) (node (lf 66528037642281) (lf 891803996489564198) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391797) (lf 1062940778772611092) (lf 3391797) (lf 3391797))) (node (node (lf 1315079681447624741) (lf 1117004865827602499) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 58829979623499) (lf 837765196658720814) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007283) (lf 1108019659557224564) (lf 2007283) (lf 2007283)) (node (lf 3309935) (lf 1044946171204288534) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1006739467) (lf 774708756306296856) (lf 134151559610406) (lf 1006739467)) (node (lf 3288702993) (lf 6715371531134182948888) (lf 3288702993) (lf 3288702993)) (node (lf 133055538446548) (lf 1135039055949430896) (lf 133055538446548) (lf 133055538446548)) (node (lf 68727732084845) (lf 90169349013516) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7674638256168252850316) (lf 981874339568369694) (lf 9076861044835752968266) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9298077833243826683932) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 270356) (lf 6241820749) (lf 6241820749)) (node (lf 3326229) (lf 111060204470286) (lf 3326229) (lf 3326229))) (node (node (lf 15944730714125) (lf 837768497676632116) (lf 15944730714125) (lf 15944730714125)) (node (lf 499761) (lf 837761898123837480) (lf 499761) (lf 499761)) (node (lf 13355992209000642732106) (lf 17248878696) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3293511) (lf 1126008766681628692) (lf 3293511) (lf 3293511))) (node (node (lf 95668787273890) (lf 1080981569252753494) (lf 95668787273890) (lf 95668787273890)) (node (lf 1679437) (lf 918833288486420532) (lf 1679437) (lf 1679437)) (node (lf 139104933028021) (lf 1107960283042840584) (lf 139104933028021) (lf 139104933028021)) (node (lf 3408249) (lf 9002749782979330211866) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42333143965709) (lf 981868287690825752) (lf 111063962566726) (lf 42333143965709)) (node (lf 3959873589) (lf 9298239960631389061144) (lf 3959873589) (lf 3959873589)) (node (lf 14564384967) (lf 909815644542287880) (lf 14564384967) (lf 14564384967)) (node (lf 69826975227999) (lf 8707754992490189996044) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 47832447049751) (lf 927833893154439208) (lf 47832447049751) (lf 47832447049751)) (node (lf 137451705696443) (lf 8043555122140730982430) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523603999) (lf 1318934) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 9076707889463073259534) (lf 3473693) (lf 3473693))) (node (node (lf 52228882915351) (lf 918834390481076278) (lf 52228882915351) (lf 52228882915351)) (node (lf 1450145) (lf 8855247897879028072492) (lf 1450145) (lf 1450145)) (node (lf 139104127639725) (lf 17249026170) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539285) (lf 1062934181702746134) (lf 3539285) (lf 3539285))) (node (node (lf 92919941079177) (lf 1135043453861691459) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062963875027697804) (lf 1135007170112225334) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905775538391) (lf 90169080578056) (lf 136905775538391) (lf 136905775538391)) (node (lf 3506557) (lf 8560181047596826542106) (lf 3506557) (lf 3506557)))) (node (node (node (lf 17043571204107) (lf 810737553593761820) (lf 135255500439656) (lf 17043571204107)) (node (lf 134153036562613) (lf 9297870667660967264284) (lf 134153036562613) (lf 134153036562613)) (node (lf 1777879) (lf 1157515273583230988) (lf 1777879) (lf 1777879)) (node (lf 3219847) (lf 909805195020632078) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 927836092177694764) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 7896044219945569435678) (lf 12685107381) (lf 12685107381)) (node (lf 1827033) (lf 1157562553523453978) (lf 1827033) (lf 1827033)) (node (lf 3227943) (lf 135247849242644) (lf 3227943) (lf 3227943))) (node (node (lf 999903581619609754) (lf 927843783054745658) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1777863) (lf 9150666019036560490540) (lf 1777863) (lf 1777863)) (node (lf 69826438324271) (lf 1107996569813041226) (lf 69826438324271) (lf 69826438324271)) (node (lf 3228003) (lf 1107976775717404694) (lf 3228003) (lf 3228003))) (node (node (lf 11068532865974057410572) (lf 6715326490739862650896) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 999913480378728646) (lf 1135009369135480890) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136905775554793) (lf 9127706632) (lf 136905775554793) (lf 136905775554793)) (node (lf 734173610343907344) (lf 1098962979259269146) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1122313) (lf 1080943082922860560) (lf 8707908128071660404772) (lf 1122313)) (node (lf 855780697969049742) (lf 6346382606463792283672) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1974481) (lf 1135023662786642004) (lf 1974481) (lf 1974481)) (node (lf 13946306040904549089338) (lf 78074720927756) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 26939175854093) (lf 783715955963707422) (lf 1062958371093446726) (lf 26939175854093)) (node (lf 3825655861) (lf 8043600157037493141532) (lf 3825655861) (lf 3825655861)) (node (lf 138003676356811) (lf 17248141326) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211535) (lf 6125057700878335901710) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603019) (lf 963865988708352046) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341871) (lf 9298140884738121613342) (lf 8523341871) (lf 8523341871)) (node (lf 16712081641) (lf 1157554857747251238) (lf 16712081641) (lf 16712081641)) (node (lf 3506491) (lf 13556596756) (lf 3506491) (lf 3506491))) (node (node (lf 99517413531813) (lf 981897974504865859) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 9298113871936450363438) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007157) (lf 76974940848136) (lf 2007157) (lf 2007157)) (node (lf 3457393) (lf 1107996566926999574) (lf 3457393) (lf 3457393)))) (node (node (node (lf 5033287691) (lf 810731500307120152) (lf 891803993067012134) (lf 5033287691)) (node (lf 7583703057) (lf 7822194189957278826520) (lf 7583703057) (lf 7583703057)) (node (lf 133055538446482) (lf 141302814277665) (lf 133055538446482) (lf 133055538446482)) (node (lf 114852675792889672658288700) (lf 7453232280287582666764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29139004497941) (lf 1116982328389730334) (lf 9076897073632771997770) (lf 29139004497941)) (node (lf 12416524441) (lf 9150566931048665137180) (lf 12416524441) (lf 12416524441)) (node (lf 6241755165) (lf 111061479538708) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 134149948997646) (lf 3326231) (lf 3326231))) (node (node (lf 51129237069837) (lf 954862087988478004) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 1080956278002286632) (lf 1564861) (lf 1564861)) (node (lf 137454793089226) (lf 901153) (lf 137454793089226) (lf 137454793089226)) (node (lf 3260747) (lf 1098989367538040852) (lf 3260747) (lf 3260747))) (node (node (lf 26940786663461) (lf 117658683949142) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285802504266) (lf 9297996782744185028662) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1135043461982863540) (lf 9126985736) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3506553) (lf 7305658335394219212826) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9887797121270329483274) (lf 1116976278525206552) (lf 134153707094086) (lf 9887797121270329483274)) (node (lf 1482805) (lf 6346391615862070296604) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 141296371875848) (lf 16577650887) (lf 16577650887)) (node (lf 115457138711704186097745982) (lf 8560199054298754662412) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1252047979033116695) (lf 1080956280485314600) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 137451705688218) (lf 8043564129339985739806) (lf 137451705688218) (lf 137451705688218)) (node (lf 14967038159) (lf 137449758998550) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 9224416950041839468558) (lf 3408159) (lf 3408159))) (node (node (lf 34636696838159) (lf 963870386754863158) (lf 34636696838159) (lf 34636696838159)) (node (lf 581699) (lf 6863008545114027376684) (lf 581699) (lf 581699)) (node (lf 132507057627309) (lf 1157536168196784198) (lf 132507057627309) (lf 132507057627309)) (node (lf 3490139) (lf 747687700647411734) (lf 3490139) (lf 3490139))) (node (node (lf 128104984289445) (lf 138546921832515) (lf 128104984289445) (lf 128104984289445)) (node (lf 61028197556239) (lf 918836587021303866) (lf 61028197556239) (lf 61028197556239)) (node (lf 136356019716278) (lf 9224110701968642834440) (lf 136356019716278) (lf 136356019716278)) (node (lf 3408255) (lf 9076689881661633511450) (lf 3408255) (lf 3408255)))) (node (node (node (lf 43433863667727) (lf 918823944650850332) (lf 135255768875116) (lf 43433863667727)) (node (lf 1499191) (lf 6641602571436743295004) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 10805673996) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 693632409685639182) (lf 3285391) (lf 3285391))) (node (node (lf 32437539397643) (lf 1080958479508570156) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685058221) (lf 9297996769550045495326) (lf 12685058221) (lf 12685058221)) (node (lf 1777873) (lf 17248321572) (lf 1777873) (lf 1777873)) (node (lf 3424553) (lf 10334978068) (lf 3424553) (lf 3424553))) (node (node (lf 270367) (lf 981886984287633466) (lf 270367) (lf 270367)) (node (lf 14027382921) (lf 7822230230848925761582) (lf 14027382921) (lf 14027382921)) (node (lf 13503584176538449985582) (lf 1157559260223012968) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3178857) (lf 15570108438) (lf 3178857) (lf 3178857))) (node (node (lf 130304007577741) (lf 6420241635954756255760) (lf 130304007577741) (lf 130304007577741)) (node (lf 999913480378695822) (lf 9150548943038434689100) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905775325369) (lf 7453376393276635529224) (lf 136905775325369) (lf 136905775325369)) (node (lf 774708755769425936) (lf 91270471270436) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 145138219352073) (lf 89619862372368) (lf 9224434976534976888868) (lf 145138219352073)) (node (lf 855780697969049742) (lf 7895909108658213191704) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16309215445) (lf 1135024762298269782) (lf 16309215445) (lf 16309215445)) (node (lf 139105067032763) (lf 738667307118788620) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 44533509398537) (lf 819741998096760862) (lf 1126008766681956422) (lf 44533509398537)) (node (lf 3825639449) (lf 8043618171436002656284) (lf 3825639449) (lf 3825639449)) (node (lf 14698504347) (lf 1062938032275816462) (lf 14698504347) (lf 14698504347)) (node (lf 3440913) (lf 9224110705267177717774) (lf 3440913) (lf 3440913))) (node (node (lf 120409073901723) (lf 1080959579020197934) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 1134993975972691998) (lf 12819325087) (lf 12819325087)) (node (lf 136355549880488) (lf 17248600134) (lf 136355549880488) (lf 136355549880488)) (node (lf 3440961) (lf 16375513108) (lf 3440961) (lf 3440961))) (node (node (lf 1368103) (lf 1135020364117164099) (lf 1368103) (lf 1368103)) (node (lf 120410282221707) (lf 9298239972726016966702) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727329169461) (lf 78074452492296) (lf 68727329169461) (lf 68727329169461)) (node (lf 3178869) (lf 129749754937366) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13624254603) (lf 918823944382414872) (lf 1044926380397887526) (lf 13624254603)) (node (lf 16174686383) (lf 7896017195049270280216) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230484) (lf 141304022384673) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139105067245757) (lf 127552744914956) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1243022086335823893) (lf 86869874860062) (lf 1108013059601711208) (lf 1243022086335823893)) (node (lf 4094124059) (lf 1134992876461064220) (lf 4094124059) (lf 4094124059)) (node (lf 6376087631) (lf 134151224066068) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 8560181040999756775438) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736230924) (lf 1080962874132160564) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 7527055302971760164908) (lf 2105535) (lf 2105535)) (node (lf 68727060930605) (lf 16375881844) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391821) (lf 1108019656671526932) (lf 3391821) (lf 3391821))) (node (node (lf 26940786663433) (lf 119857707204698) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 9150512902146787754038) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 1125974681820774408) (lf 2023543) (lf 2023543)) (node (lf 3244411) (lf 111061009776666) (lf 3244411) (lf 3244411)))) (node (node (node (lf 112711552868493) (lf 83571339976728) (lf 129755928952906) (lf 112711552868493)) (node (lf 7852171285) (lf 6862900449926877265948) (lf 7852171285) (lf 7852171285)) (node (lf 5973401685) (lf 1157562552315494408) (lf 5973401685) (lf 5973401685)) (node (lf 1056893) (lf 9076861010750892507148) (lf 1056893) (lf 1056893))) (node (node (lf 84626873552489231146975240) (lf 783720904101576748) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094124061) (lf 8043591150937750011934) (lf 4094124061) (lf 4094124061)) (node (lf 778329) (lf 10805788698) (lf 778329) (lf 778329)) (node (lf 3522847) (lf 1125977980356378638) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550798350) (lf 1116992774085738550) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 7527109346167288709164) (lf 1630279) (lf 1630279)) (node (lf 1080994218401956012) (lf 108862456578118) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3408225) (lf 90167335747606) (lf 3408225) (lf 3408225))) (node (node (lf 6789194545579406164104) (lf 8043465042451602014224) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100949364644900102929465358) (lf 8855419042361449857082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2039929) (lf 747672312316477448) (lf 2039929) (lf 2039929)) (node (lf 3539327) (lf 9076707896060143026202) (lf 3539327) (lf 3539327)))) (node (node (node (lf 113809185431691) (lf 954852741669879836) (lf 16778215534) (lf 113809185431691)) (node (lf 7986405415) (lf 8043555121041219354652) (lf 7986405415) (lf 7986405415)) (node (lf 16711884953) (lf 1157554856002420748) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 909805195020648462) (lf 3350935) (lf 3350935))) (node (node (lf 50029859659787) (lf 94568939765804) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091053) (lf 8855355976573503766558) (lf 16980091053) (lf 16980091053)) (node (lf 1712289) (lf 1157554857613033508) (lf 1712289) (lf 1712289)) (node (lf 3391789) (lf 84669777526804) (lf 3391789) (lf 3391789))) (node (node (lf 1319071) (lf 1116994970222878778) (lf 1319071) (lf 1319071)) (node (lf 1908953) (lf 7600878309163263246382) (lf 1908953) (lf 1908953)) (node (lf 111225898279995991730552880) (lf 141303082762348) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342697) (lf 16509747222) (lf 3342697) (lf 3342697))) (node (node (lf 846773498580074636) (lf 6715398548333900709904) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965263) (lf 9298276018015710412876) (lf 7583965263) (lf 7583965263)) (node (lf 9445854497302812360888) (lf 8560199052099731406856) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 810727102260609040) (lf 108862657576996) (lf 810727102260609040) (lf 810727102260609040))))) (node (node (node (node (lf 11342585993) (lf 734173610880778264) (lf 111061815083046) (lf 11342585993)) (node (lf 3288719401) (lf 6641539518842936737816) (lf 3288719401) (lf 3288719401)) (node (lf 16309198995) (lf 1117012562812010586) (lf 16309198995) (lf 16309198995)) (node (lf 1135045110511911098) (lf 891789696731103244) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 79724190736521) (lf 927831144039825438) (lf 9076843030437243453514) (lf 79724190736521)) (node (lf 8120639513) (lf 837755301054070812) (lf 8120639513) (lf 8120639513)) (node (lf 6241869909) (lf 141297579147284) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 8560036925811680657422) (lf 3178773) (lf 3178773))) (node (node (lf 8043618172539944263818) (lf 1135002771931029550) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 860289795624386718) (lf 7896026211044618059816) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7315742795) (lf 17248632906) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 1044943972181000212) (lf 3547567) (lf 3547567))) (node (node (lf 161631833489447) (lf 1117009266760155220) (lf 161631833489447) (lf 161631833489447)) (node (lf 981897982156300426) (lf 1135002772065714222) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139104933028083) (lf 738665108095533064) (lf 139104933028083) (lf 139104933028083)) (node (lf 3211639) (lf 90170288537626) (lf 3211639) (lf 3211639)))) (node (node (node (lf 909811796654784651) (lf 954852741401444376) (lf 1098969576329035814) (lf 909811796654784651)) (node (lf 11879653521) (lf 8855274908481676066840) (lf 11879653521) (lf 11879653521)) (node (lf 16443449557) (lf 141296371138568) (lf 16443449557) (lf 16443449557)) (node (lf 1153060609606910140) (lf 135249326424076) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10182981059645553180693) (lf 810740302842593320) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 11585104751533025091610) (lf 8043537107742221467678) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8523604055) (lf 137449758998548) (lf 8523604055) (lf 8523604055)) (node (lf 3293467) (lf 9224263827654508593166) (lf 3293467) (lf 3293467))) (node (node (lf 103364831715468) (lf 98966986276916) (lf 103364831715468) (lf 103364831715468)) (node (lf 2105533) (lf 7600869300864496861228) (lf 2105533) (lf 2105533)) (node (lf 13429734148749316948012) (lf 17248993398) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3457359) (lf 10334978070) (lf 3457359) (lf 3457359))) (node (node (lf 89464347826477860678582280) (lf 1135039055815114819) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15906513101) (lf 9150666024534118629430) (lf 15906513101) (lf 15906513101)) (node (lf 69826975031351) (lf 8559982879317617229832) (lf 69826975031351) (lf 69826975031351)) (node (lf 3391869) (lf 134150754304026) (lf 3391869) (lf 3391869)))) (node (node (node (lf 918828891648401546) (lf 774708756574732316) (lf 137452510462026) (lf 918828891648401546)) (node (lf 134702591025317) (lf 7895918118056491204636) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385241) (lf 76974471151628) (lf 5973385241) (lf 5973385241)) (node (lf 2105593) (lf 78066802130958) (lf 2105593) (lf 2105593))) (node (node (lf 118757994471560) (lf 819749701120606252) (lf 118757994471560) (lf 118757994471560)) (node (lf 8389107765) (lf 8043600158137004769310) (lf 8389107765) (lf 8389107765)) (node (lf 1056857) (lf 1157552657918656538) (lf 1056857) (lf 1056857)) (node (lf 3309861) (lf 180244) (lf 3309861) (lf 3309861))) (node (node (lf 122608365592731) (lf 100064014393398) (lf 122608365592731) (lf 122608365592731)) (node (lf 1468220762757849154) (lf 918828890439909420) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129856929839) (lf 111058056986657) (lf 62129856929839) (lf 62129856929839)) (node (lf 3514795) (lf 909818389160312854) (lf 3514795) (lf 3514795))) (node (node (lf 8560118009301034123400) (lf 7600761199080276983824) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 122609439695047) (lf 9298239979323086733370) (lf 122609439695047) (lf 122609439695047)) (node (lf 113643749955258445950943288) (lf 108860778528776) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 734170311808974864) (lf 9224416956638909235226) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 113811198828687) (lf 1080949679992627228) (lf 8707773038774536716358) (lf 113811198828687)) (node (lf 135802505322663) (lf 7527055294175667142684) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844770185290) (lf 1125988426924900364) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3514795) (lf 1107963581577740302) (lf 3514795) (lf 3514795))) (node (node (lf 10404368998033204142090) (lf 819750800632234030) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341815) (lf 7896134291938117009438) (lf 4228341815) (lf 4228341815)) (node (lf 1925283) (lf 1107975679092113444) (lf 1925283) (lf 1925283)) (node (lf 3195187) (lf 891802890870751252) (lf 3195187) (lf 3195187))) (node (node (lf 1351843) (lf 102263037648954) (lf 1351843) (lf 1351843)) (node (lf 1044953874766020744) (lf 9297978763947629002798) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1153054011328954544) (lf 1126029660020228204) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3309933) (lf 108859033698326) (lf 3309933) (lf 3309933))) (node (node (lf 1062952877763625100) (lf 8043618164838932889616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583965201) (lf 963883578411368526) (lf 7583965201) (lf 7583965201)) (node (lf 2056315) (lf 9224281838754483224584) (lf 2056315) (lf 2056315)) (node (lf 918823943845543952) (lf 11006754852) (lf 918823943845543952) (lf 918823943845543952)))))) (node (node (node (node (node (lf 1335435) (lf 963859940119330832) (lf 9002902910864219226148) (lf 1335435)) (node (lf 11142328850567662002190) (lf 9298275985030361579536) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1712333) (lf 9298239993616737894484) (lf 1712333) (lf 1712333)) (node (lf 69827243630651) (lf 639588114242846732) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 927837191354310794) (lf 756694358199435294) (lf 1044943972583931974) (lf 927837191354310794)) (node (lf 1107989974287311014) (lf 8855247889082935050268) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967070923) (lf 9529729038) (lf 14967070923) (lf 14967070923)) (node (lf 3260681) (lf 8559982882616152113166) (lf 3260681) (lf 3260681))) (node (node (lf 102814874558611) (lf 918829986596020270) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309023) (lf 8043744273325080887326) (lf 4228309023) (lf 4228309023)) (node (lf 1621361844068098088) (lf 1157536166049300518) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424565) (lf 1098969576328445972) (lf 3424565) (lf 3424565))) (node (node (lf 160531650773029) (lf 1135019264605519939) (lf 160531650773029) (lf 160531650773029)) (node (lf 99740291179273090748661770) (lf 9150512897748741242926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846348531) (lf 1157562559563251828) (lf 16846348531) (lf 16846348531)) (node (lf 3375473) (lf 1062960569982205974) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1812045835) (lf 783715955561054232) (lf 135251071254566) (lf 1812045835)) (node (lf 7583703085) (lf 7895963151853741735960) (lf 7583703085) (lf 7583703085)) (node (lf 119861130461330) (lf 1135043453995942008) (lf 119861130461330) (lf 119861130461330)) (node (lf 68727329366077) (lf 7453223273088327909388) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7674638256168252850312) (lf 981871586225709086) (lf 9224434997425697816650) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 918820094346887196) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 1318932) (lf 8389369941) (lf 8389369941)) (node (lf 3162391) (lf 127552879132686) (lf 3162391) (lf 3162391))) (node (node (lf 33537051025429) (lf 837768491234181172) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 918826691416653864) (lf 466993) (lf 466993)) (node (lf 16846266603) (lf 15838576673) (lf 16846266603) (lf 16846266603)) (node (lf 3342663) (lf 1044946171204288532) (lf 3342663) (lf 3342663))) (node (node (lf 100066833784994) (lf 1117010366271782998) (lf 100066833784994) (lf 100066833784994)) (node (lf 59928820162635) (lf 1080962875072053300) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905641074869) (lf 1125974681820758024) (lf 136905641074869) (lf 136905641074869)) (node (lf 3424633) (lf 9076536759274302636058) (lf 3424633) (lf 3424633)))) (node (node (node (lf 42334217707533) (lf 1080953530968047640) (lf 127556637229126) (lf 42334217707533)) (node (lf 20535754804) (lf 1080947481909264408) (lf 20535754804) (lf 20535754804)) (node (lf 16577667287) (lf 1157552656710696968) (lf 16577667287) (lf 16577667287)) (node (lf 115457138711704186634747998) (lf 891789699415851020) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1252030385236410391) (lf 954855490918711336) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1126004373065261210) (lf 6715398556030482104350) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967070935) (lf 2105366) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 1044913186258354190) (lf 3490077) (lf 3490077))) (node (node (lf 34636696870927) (lf 927841589735833654) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105521) (lf 9150395803058917769260) (lf 2105521) (lf 2105521)) (node (lf 130307900154029) (lf 909835981346619425) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211609) (lf 1098962979258581014) (lf 3211609) (lf 3211609))) (node (node (lf 128104447402149) (lf 136350381621368) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 8043699252721969889338) (lf 1695823) (lf 1695823)) (node (lf 136905775538359) (lf 738665113061720072) (lf 136905775538359) (lf 136905775538359)) (node (lf 3539325) (lf 8707755000186771390490) (lf 3539325) (lf 3539325)))) (node (node (node (lf 25840603766799) (lf 819744752848519196) (lf 137454523727976) (lf 25840603766799)) (node (lf 134152768102564) (lf 711654511487467548) (lf 134152768102564) (lf 134152768102564)) (node (lf 16711885015) (lf 747686058225090572) (lf 16711885015) (lf 16711885015)) (node (lf 3227907) (lf 1044913185855012878) (lf 3227907) (lf 3227907))) (node (node (lf 17044376608779) (lf 927836086473351212) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685107373) (lf 8043618172535514284062) (lf 12685107373) (lf 12685107373)) (node (lf 1827025) (lf 747687708901818404) (lf 1827025) (lf 1827025)) (node (lf 3260711) (lf 137447140933652) (lf 3260711) (lf 3260711))) (node (node (lf 8191210140627843104910) (lf 954865381221621818) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1908935) (lf 1080958477025542188) (lf 1908935) (lf 1908935)) (node (lf 61030076637231) (lf 1157560357721391178) (lf 61030076637231) (lf 61030076637231)) (node (lf 3260771) (lf 1125991174495322134) (lf 3260771) (lf 3260771))) (node (node (lf 90673421238059478307602444) (lf 6862900443329807499280) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8191291231262545068174) (lf 8855365009061525962828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775554777) (lf 134149546344456) (lf 136905775554777) (lf 136905775554777)) (node (lf 711647910458277904) (lf 1125984577426145306) (lf 711647910458277904) (lf 711647910458277904))))) (node (node (node (node (lf 22541666230281) (lf 1116982327450206224) (lf 1044925280886259748) (lf 22541666230281)) (node (lf 104465417232550) (lf 6715317487938654404632) (lf 104465417232550) (lf 104465417232550)) (node (lf 1712273) (lf 9150666042126304673878) (lf 1712273) (lf 1712273)) (node (lf 139105067229403) (lf 7305550241306580729868) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 44531361898509) (lf 783713201077731358) (lf 9224434995226674561094) (lf 44531361898509)) (node (lf 3825655849) (lf 819740902544556060) (lf 3825655849) (lf 3825655849)) (node (lf 122610245001371) (lf 891801246435426318) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 90169483231246) (lf 3244303) (lf 3244303))) (node (node (lf 120409073885339) (lf 963865983540813870) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341855) (lf 981871588641816606) (lf 8523341855) (lf 8523341855)) (node (lf 136905372803241) (lf 1157560355305472038) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 15570108436) (lf 3350935) (lf 3350935))) (node (node (lf 94569275629730) (lf 1080977171206242382) (lf 94569275629730) (lf 94569275629730)) (node (lf 129206509478091) (lf 9150548926545760272430) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727597867093) (lf 639585915353808904) (lf 68727597867093) (lf 68727597867093)) (node (lf 3482023) (lf 1126010965704917014) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033385995) (lf 819744752580083736) (lf 8560199068592405823526) (lf 5033385995)) (node (lf 11879702701) (lf 8043555118842196099096) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 141303082745889) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672121417788) (lf 8707610877302113878028) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46731190542357) (lf 1116979577060089886) (lf 9224471026222716846154) (lf 46731190542357)) (node (lf 16711622825) (lf 9298140883638609985564) (lf 16711622825) (lf 16711622825)) (node (lf 8389369885) (lf 141302814277652) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 135249460641806) (lf 3408153) (lf 3408153))) (node (node (lf 51131384569877) (lf 963869287243235380) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564857) (lf 1116985075021316136) (lf 1564857) (lf 1564857)) (node (lf 1941613) (lf 1319022) (lf 1941613) (lf 1941613)) (node (lf 3293515) (lf 1107996566926999572) (lf 3293515) (lf 3293515))) (node (node (lf 31338833174565) (lf 1080983764853276739) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 837769594705231926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117027414004367540) (lf 909801896485765128) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3539321) (lf 747682207921127450) (lf 3539321) (lf 3539321)))) (node (node (node (lf 95118293049483) (lf 1134996726496591896) (lf 135253218738246) (lf 95118293049483)) (node (lf 4094074917) (lf 6420178592157042720796) (lf 4094074917) (lf 4094074917)) (node (lf 135804653068487) (lf 1157559253780561928) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711701987074490430) (lf 9002920912068589207564) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 13745439023113) (lf 1116985077504344104) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 6715425577628246376478) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 738678859909857306) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 1062927584767868942) (lf 3440927) (lf 3440927))) (node (node (lf 52228882882575) (lf 981884785264377910) (lf 52228882882575) (lf 52228882882575)) (node (lf 614467) (lf 8043600165833586163756) (lf 614467) (lf 614467)) (node (lf 139104127393965) (lf 1157552660871446598) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539291) (lf 11006148630) (lf 3539291) (lf 3539291))) (node (node (lf 128105521160357) (lf 5756068777307456864272) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197523471) (lf 8043708259921224646714) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117028513516011702) (lf 91268592222216) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 3441023) (lf 9224263834251578359834) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9961448981879765196810) (lf 918820090991370268) (lf 137454792163436) (lf 9961448981879765196810)) (node (lf 3825655847) (lf 6862963500321660567580) (lf 3825655847) (lf 3825655847)) (node (lf 14564368537) (lf 17248124940) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 738668406630432782) (lf 3293443) (lf 3293443))) (node (node (lf 50029725442059) (lf 1080958476085649452) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685058205) (lf 837756400565698590) (lf 12685058205) (lf 12685058205)) (node (lf 2105561) (lf 1044925284308811812) (lf 2105561) (lf 2105561)) (node (lf 3457321) (lf 891797393312530452) (lf 3457321) (lf 3457321))) (node (node (lf 270365) (lf 981886979388497978) (lf 270365) (lf 270365)) (node (lf 15637995657) (lf 9150395804158429397038) (lf 15637995657) (lf 15637995657)) (node (lf 62129856946281) (lf 1157560359734657128) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211625) (lf 15838576662) (lf 3211625) (lf 3211625))) (node (node (lf 103915460010125) (lf 6641602564839673528336) (lf 103915460010125) (lf 103915460010125)) (node (lf 999912930287337614) (lf 981896877409255500) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641238713) (lf 891787500392595464) (lf 136905641238713) (lf 136905641238713)) (node (lf 774698305241579536) (lf 8707610890496253411364) (lf 774698305241579536) (lf 774698305241579536))))) (node (node (node (node (lf 145138219417609) (lf 79173293465616) (lf 1107975676206366756) (lf 145138219417609)) (node (lf 104465350049934) (lf 8043483061248158040088) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430150803) (lf 9298239996915272777818) (lf 14430150803) (lf 14430150803)) (node (lf 1135045111048913114) (lf 9395404812) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 82209907429036952849072140) (lf 837759151492251678) (lf 9224480031222948347974) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 8855274910680699322396) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 88520216395790) (lf 16846119067) (lf 16846119067)) (node (lf 3457297) (lf 91268994875406) (lf 3457297) (lf 3457297))) (node (node (lf 6862900449933387776138) (lf 1080959575597277230) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 6641602578033813061672) (lf 12819292335) (lf 12819292335)) (node (lf 1925227) (lf 13556596769) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 16509747220) (lf 3473729) (lf 3473729))) (node (node (lf 30239724216359) (lf 113260637438030) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 1080959576537169966) (lf 129207314800843) (lf 129207314800843)) (node (lf 1675407239156768820) (lf 7453124191697502322696) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3277173) (lf 135247849963542) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10403045515) (lf 918817891968114712) (lf 1062940778907402278) (lf 10403045515)) (node (lf 11879686313) (lf 7896026202248525037592) (lf 11879686313) (lf 11879686313)) (node (lf 1777877) (lf 137449759055994) (lf 1777877) (lf 1777877)) (node (lf 1153060609606975724) (lf 129751768203276) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1243039678521868309) (lf 774711505823563816) (lf 1126029657402884204) (lf 1243039678521868309)) (node (lf 4228341787) (lf 6715371534432717832222) (lf 4228341787) (lf 4228341787)) (node (lf 8523604059) (lf 141303619682324) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 891790798927478798) (lf 3522841) (lf 3522841))) (node (node (lf 87971467575436) (lf 1116991674574110772) (lf 87971467575436) (lf 87971467575436)) (node (lf 1548473) (lf 6715425585324827770924) (lf 1548473) (lf 1548473)) (node (lf 62129722466349) (lf 17248977012) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457357) (lf 1126034055449444372) (lf 3457357) (lf 3457357))) (node (node (lf 57727112241161) (lf 119855223881795) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480331) (lf 927841587252805686) (lf 15906480331) (lf 15906480331)) (node (lf 69827109511255) (lf 6051225685288554807304) (lf 69827109511255) (lf 69827109511255)) (node (lf 3277179) (lf 127553684439066) (lf 3277179) (lf 3277179)))) (node (node (node (lf 112711552966797) (lf 734173611149213724) (lf 13556891722) (lf 112711552966797)) (node (lf 33538661720085) (lf 7526983236581629083676) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901719) (lf 725157614727577612) (lf 8120901719) (lf 8120901719)) (node (lf 1056889) (lf 1107962482066833420) (lf 1056889) (lf 1056889))) (node (node (lf 84628054252200188107210772) (lf 783720897659125804) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 6863008537417445982238) (lf 8389107771) (lf 8389107771)) (node (lf 778321) (lf 17248239642) (lf 778321) (lf 778321)) (node (lf 3178789) (lf 9224470993237368012814) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614550765582) (lf 1116992771199623222) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468220762757849154) (lf 8043618180232095678508) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1135037413930401964) (lf 1107994370789785670) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3440993) (lf 1107975676205760534) (lf 3440993) (lf 3440993))) (node (node (lf 8560118009301034123428) (lf 5829873768000938803216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858300615) (lf 9150566947541339553850) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528440393833) (lf 9002758780282980319240) (lf 66528440393833) (lf 66528440393833)) (node (lf 94568939282476) (lf 9224281848650087874586) (lf 94568939282476) (lf 94568939282476)))) (node (node (node (lf 96217938927759) (lf 963856087936163868) (lf 137455329034356) (lf 96217938927759)) (node (lf 7986405399) (lf 9297933718055750565916) (lf 7986405399) (lf 7986405399)) (node (lf 1794139) (lf 1157559254048997388) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 1044913185855029262) (lf 3416479) (lf 3416479))) (node (node (lf 50031738740763) (lf 94566456254508) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 9150503881753393463326) (lf 16980091037) (lf 16980091037)) (node (lf 1153043564894748832) (lf 90170758905892) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3506477) (lf 1107970178647539732) (lf 3506477) (lf 3506477))) (node (node (lf 1319069) (lf 1135009371618508858) (lf 1319069) (lf 1319069)) (node (lf 1777801) (lf 7822239238048180518958) (lf 1777801) (lf 1777801)) (node (lf 111225898279994892218925104) (lf 1157559260491448428) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3457387) (lf 16778215446) (lf 3457387) (lf 3457387))) (node (node (lf 1062952877965025444) (lf 7527055287578597376016) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465169) (lf 1117004866230616140) (lf 5436465169) (lf 5436465169)) (node (lf 9445854497302812229816) (lf 909801898902110216) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 819744752043212816) (lf 111061680865316) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 11342651529) (lf 711652308504789016) (lf 127554489745446) (lf 11342651529)) (node (lf 3288719377) (lf 6862900447727854010392) (lf 3288719377) (lf 3288719377)) (node (lf 14698602643) (lf 1135026961321525338) (lf 14698602643) (lf 14698602643)) (node (lf 9298289549712696230074) (lf 6125012663782550487052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 97316511015053) (lf 927828389891956766) (lf 9224416983027188301898) (lf 97316511015053)) (node (lf 12416639157) (lf 7600977378459460927516) (lf 12416639157) (lf 12416639157)) (node (lf 6241869901) (lf 90170758299668) (lf 6241869901) (lf 6241869901)) (node (lf 3195157) (lf 747675610851360782) (lf 3195157) (lf 3195157))) (node (node (lf 8043618171440365453450) (lf 95668451393582) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516153) (lf 819747499614322728) (lf 516153) (lf 516153)) (node (lf 8255299691) (lf 15570108449) (lf 8255299691) (lf 8255299691)) (node (lf 3211591) (lf 108859033698324) (lf 3211591) (lf 3211591))) (node (node (lf 161631833538599) (lf 1135023665269669972) (lf 161631833538599) (lf 161631833538599)) (node (lf 1053955576194228362) (lf 7896026217641687826484) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104664576181) (lf 747672307484491784) (lf 139104664576181) (lf 139104664576181)) (node (lf 3252619) (lf 7305649328194964455450) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 954846689523949592) (lf 1107976775717994534) (lf 1155085)) (node (lf 16174686377) (lf 9150503878454858579992) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 9127075848) (lf 1761367) (lf 1761367)) (node (lf 1153060609204256956) (lf 137448349712396) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 30238650343447) (lf 819747502097350696) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001394393243) (lf 6641602572536254922782) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376054815) (lf 141304022384660) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 8560199055398266290190) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 98964502765620) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 7822230229749414133804) (lf 1515697) (lf 1515697)) (node (lf 139104396091627) (lf 16778215457) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539279) (lf 891797393312530454) (lf 3539279) (lf 3539279))) (node (node (lf 89464347826477860678565896) (lf 131952335110256) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027432077) (lf 1080963974583681078) (lf 14027432077) (lf 14027432077)) (node (lf 1684415537923153974) (lf 9002704737087451774984) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3416479) (lf 135250265948186) (lf 3416479) (lf 3416479)))) (node (node (node (lf 918828892453707914) (lf 774704902311346204) (lf 129757942218856) (lf 918828892453707914)) (node (lf 134702859460773) (lf 8043492070646436053020) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901657) (lf 141296639574028) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 747675606019375118) (lf 2105585) (lf 2105585))) (node (node (lf 118759605141657) (lf 837764093187670060) (lf 118759605141657) (lf 118759605141657)) (node (lf 4094009373) (lf 819742002056183838) (lf 4094009373) (lf 4094009373)) (node (lf 729121) (lf 1062938033081122842) (lf 729121) (lf 729121)) (node (lf 3326245) (lf 108856348950548) (lf 3326245) (lf 3326245))) (node (node (lf 122608365592719) (lf 918836589504331834) (lf 122608365592719) (lf 122608365592719)) (node (lf 14430101703) (lf 9150539918246993887276) (lf 14430101703) (lf 14430101703)) (node (lf 69826572574799) (lf 111061479833674) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539297) (lf 1044926379994693654) (lf 3539297) (lf 3539297))) (node (node (lf 8560118009301034107016) (lf 8043483056850111528976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 113813078204559) (lf 1080966173606936634) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445950812216) (lf 111059801817096) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 684626312694005776) (lf 9003074042152501477402) (lf 684626312694005776) (lf 684626312694005776)))) (node (node (node (lf 783713206245908618) (lf 1116978477548462108) (lf 909835983762571334) (lf 783713206245908618)) (node (lf 104465954168998) (lf 7600842270470639566876) (lf 104465954168998) (lf 104465954168998)) (node (lf 12765570287955624935450) (lf 88520215658510) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3547567) (lf 1125977980355657742) (lf 3547567) (lf 3547567))) (node (node (lf 10404369013426366930954) (lf 819750794189783086) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341807) (lf 8043708244528061857822) (lf 4228341807) (lf 4228341807)) (node (lf 1990819) (lf 11140382753) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 1125990074983677972) (lf 3277107) (lf 3277107))) (node (node (lf 1368227) (lf 927853684363739212) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 819750798149206062) (lf 1663051) (lf 1663051)) (node (lf 9445818463007429755056) (lf 141303619682414) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3211631) (lf 1098987168514752534) (lf 3211631) (lf 3211631))) (node (node (lf 8707709976289488437388) (lf 7600977371862391160848) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448525) (lf 9150666037728258162766) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979499) (lf 1044909887723470856) (lf 69827377979499) (lf 69827377979499)) (node (lf 918813493921603600) (lf 134151425392676) (lf 918813493921603600) (lf 918813493921603600)))))) (node (node (node (node (node (lf 1335443) (lf 981863889644314640) (lf 8560199067492894195748) (lf 1335443)) (node (lf 97318524477583) (lf 1134986279391297552) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948557) (lf 1080980467258097748) (lf 16174948557) (lf 16174948557)) (node (lf 69827243499579) (lf 5682236762817187397644) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1187857) (lf 774708756708950046) (lf 9003056051943247773766) (lf 1187857)) (node (lf 135252682399910) (lf 6863008536317934354460) (lf 135252682399910) (lf 135252682399910)) (node (lf 16846151899) (lf 10805690382) (lf 16846151899) (lf 16846151899)) (node (lf 3293449) (lf 8707556835206096961550) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 927837191689322542) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341879) (lf 8855419026968287068190) (lf 8523341879) (lf 8523341879)) (node (lf 197919610052648) (lf 1044926383820439590) (lf 197919610052648) (lf 197919610052648)) (node (lf 3359035) (lf 1107976775717404692) (lf 3359035) (lf 3359035))) (node (node (lf 160532187643941) (lf 112161125810252) (lf 160532187643941) (lf 160532187643941)) (node (lf 99740291233316286277107722) (lf 9298086850338686091310) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2023667) (lf 1126035157578367094) (lf 2023667) (lf 2023667)) (node (lf 3408241) (lf 111058056986646) (lf 3408241) (lf 3408241)))) (node (node (node (lf 5033271307) (lf 783709902542848024) (lf 137450094542886) (lf 5033271307)) (node (lf 3288670225) (lf 6641602569237720039448) (lf 3288670225) (lf 3288670225)) (node (lf 133055269994642) (lf 88520082333708) (lf 133055269994642) (lf 133055269994642)) (node (lf 114852675792889672658419804) (lf 8707601870102859120652) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7674638256168252833928) (lf 1080953531370700830) (lf 1098989367538335818) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 8043735265026314502172) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 2105364) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 129751902421006) (lf 3211543) (lf 3211543))) (node (node (lf 51129237069845) (lf 918833290969448500) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056825) (lf 9298140890235679752232) (lf 1056825) (lf 1056825)) (node (lf 15906726091) (lf 15839010924) (lf 15906726091) (lf 15906726091)) (node (lf 3195211) (lf 1062960569982205972) (lf 3195211) (lf 3195211))) (node (node (lf 100067236438178) (lf 1117010363385823299) (lf 100067236438178) (lf 100067236438178)) (node (lf 59929625469003) (lf 1135006070600597556) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104664330421) (lf 738665108095549448) (lf 139104664330421) (lf 139104664330421)) (node (lf 3449251) (lf 9224110711864247484442) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217805837) (lf 1080947480969371672) (lf 129755660517446) (lf 42334217805837)) (node (lf 20535787572) (lf 9298275989428408090648) (lf 20535787572) (lf 20535787572)) (node (lf 14967038151) (lf 1157554855733985288) (lf 14967038151) (lf 14967038151)) (node (lf 115457138711704186634747966) (lf 9076689873965052117004) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1252047977422454807) (lf 963862690173468712) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1126004373065261210) (lf 6862972508620426952734) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967070927) (lf 141303082745878) (lf 14967070927) (lf 14967070927)) (node (lf 3522845) (lf 9003056021156922195982) (lf 3522845) (lf 3522845))) (node (node (lf 52228882915343) (lf 927841584031490102) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 9297969755648862617644) (lf 2105505) (lf 2105505)) (node (lf 139104396091597) (lf 909835987185123398) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359067) (lf 1107970178647539734) (lf 3359067) (lf 3359067))) (node (node (lf 128104984289447) (lf 136347898544195) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028197556295) (lf 8855355991966666555450) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905775308983) (lf 9002749773083725561864) (lf 136905775308983) (lf 136905775308983)) (node (lf 3359103) (lf 891797395997245466) (lf 3359103) (lf 3359103)))) (node (node (node (lf 43432789811215) (lf 837759151358033948) (lf 15838593132) (lf 43432789811215)) (node (lf 134153036538020) (lf 6862945485923151052828) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384921) (lf 1157516373094875148) (lf 14564384921) (lf 14564384921)) (node (lf 3252619) (lf 78072707710990) (lf 3252619) (lf 3252619))) (node (node (lf 32437673631771) (lf 963864889196724268) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 8855274911780210950174) (lf 12685107357) (lf 12685107357)) (node (lf 2105567) (lf 11006148641) (lf 2105567) (lf 2105567)) (node (lf 3309863) (lf 738675003700232212) (lf 3309863) (lf 3309863))) (node (node (lf 999903581619609742) (lf 963872585778118714) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630345) (lf 9298276000423524368428) (lf 1630345) (lf 1630345)) (node (lf 69826438094895) (lf 1157562556744679498) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309923) (lf 13288128534) (lf 3309923) (lf 3309923))) (node (node (lf 97318390243469) (lf 7526983229984559317008) (lf 97318390243469) (lf 97318390243469)) (node (lf 936862535504150670) (lf 9150512914241415659596) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905775554745) (lf 135249057988616) (lf 136905775554745) (lf 136905775554745)) (node (lf 756694357259911184) (lf 9224470999834437779482) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 1188972293469110281) (lf 1134996725959720976) (lf 9076843009546522525732) (lf 1188972293469110281)) (node (lf 96768768655502) (lf 6862891440528599253016) (lf 96768768655502) (lf 96768768655502)) (node (lf 16174948497) (lf 1080981566769725526) (lf 16174948497) (lf 16174948497)) (node (lf 139105067163867) (lf 639588120282644492) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 26939175837705) (lf 810737553727979550) (lf 1098987168515080262) (lf 26939175837705)) (node (lf 3825655833) (lf 7527109337371195686940) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356763) (lf 909815644944941070) (lf 138003676356763) (lf 138003676356763)) (node (lf 3375377) (lf 8560027918612425900046) (lf 3375377) (lf 3375377))) (node (node (lf 102815008776339) (lf 981880387217866798) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325111) (lf 9150666011339979096094) (lf 12819325111) (lf 12819325111)) (node (lf 16175145129) (lf 13288128545) (lf 16175145129) (lf 16175145129)) (node (lf 3375425) (lf 15838576660) (lf 3375425) (lf 3375425))) (node (node (lf 98967322140834) (lf 1080977167783411779) (lf 98967322140834) (lf 98967322140834)) (node (lf 113813212455051) (lf 963865986225324078) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727597867061) (lf 6051171642093026263048) (lf 68727597867061) (lf 68727597867061)) (node (lf 3506545) (lf 1108013059601661974) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9597722763) (lf 837759151089598488) (lf 909818391576526886) (lf 9597722763)) (node (lf 11879702697) (lf 7600842268271616311320) (lf 11879702697) (lf 11879702697)) (node (lf 1531274456747122708) (lf 134151224172660) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 114852675792886373586534460) (lf 108861046964236) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46732801155093) (lf 1134993975838007326) (lf 9224480033421971603530) (lf 46732801155093)) (node (lf 16711622809) (lf 981870489130188828) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 141303082745876) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 137448483930126) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280084) (lf 981883685752750132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 1134999473530830888) (lf 1564849) (lf 1564849)) (node (lf 68727060930667) (lf 2105454) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342667) (lf 1126010965704917012) (lf 3342667) (lf 3342667))) (node (node (lf 22542605918217) (lf 1117012562409111619) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285802504204) (lf 918834387998048310) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1135041812513849524) (lf 1044909887320145928) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3187075) (lf 9076545766473557393434) (lf 3187075) (lf 3187075)))) (node (node (node (lf 95118293082253) (lf 1134990677303123992) (lf 137452242026566) (lf 95118293082253)) (node (lf 3557072917) (lf 6641539521041959993372) (lf 3557072917) (lf 3557072917)) (node (lf 1108007568621101254) (lf 1107974028146950152) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2105473) (lf 9076707888363561631756) (lf 2105473) (lf 2105473))) (node (node (lf 48929945346057) (lf 1134999476013858856) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124085) (lf 6862999530218191224862) (lf 4094124085) (lf 4094124085)) (node (lf 14966972575) (lf 747686059164614682) (lf 14966972575) (lf 14966972575)) (node (lf 3473695) (lf 1098956382189502478) (lf 3473695) (lf 3473695))) (node (node (lf 52231030431767) (lf 1080963977066709046) (lf 52231030431767) (lf 52231030431767)) (node (lf 1745101) (lf 9150404810258172526636) (lf 1745101) (lf 1745101)) (node (lf 1135039063399416012) (lf 1062958374515998790) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3318163) (lf 909817289648668694) (lf 3318163) (lf 3318163))) (node (node (lf 128104447385737) (lf 6346364587667236257808) (lf 128104447385737) (lf 128104447385737)) (node (lf 61029271330831) (lf 8043735281518988918842) (lf 61029271330831) (lf 61029271330831)) (node (lf 136356019486902) (lf 7305658325498614562824) (lf 136356019486902) (lf 136356019486902)) (node (lf 3473791) (lf 8560199061995336056858) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9961593105863934074890) (lf 927831143905607708) (lf 16375513198) (lf 9961593105863934074890)) (node (lf 4228309031) (lf 7527046286976412385308) (lf 4228309031) (lf 4228309031)) (node (lf 2040025) (lf 909815644810723340) (lf 2040025) (lf 2040025)) (node (lf 3318163) (lf 747675606019391502) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 1116987273641484332) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 7600977379558972555294) (lf 16980091061) (lf 16980091061)) (node (lf 1777825) (lf 1157552658589745188) (lf 1777825) (lf 1777825)) (node (lf 3506473) (lf 1044919782924828692) (lf 3506473) (lf 3506473))) (node (node (lf 270361) (lf 1080966176089964602) (lf 270361) (lf 270361)) (node (lf 1908945) (lf 9297969756748374245422) (lf 1908945) (lf 1908945)) (node (lf 111225898279995991999184976) (lf 1126027460996972648) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3228009) (lf 901142) (lf 3228009) (lf 3228009))) (node (node (lf 130303739076749) (lf 7600833256674315042832) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9150666036628746534988) (lf 1712209) (lf 1712209)) (node (lf 136905641107641) (lf 9002902895471056437256) (lf 136905641107641) (lf 136905641107641)) (node (lf 783715955024183312) (lf 747687705479266340) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 1188972293469110281) (lf 734172511369134104) (lf 1125990074984284196) (lf 1188972293469110281)) (node (lf 1450033) (lf 6198817661073102192664) (lf 1450033) (lf 1450033)) (node (lf 16309248213) (lf 1080983765792981082) (lf 16309248213) (lf 16309248213)) (node (lf 1135045111048913082) (lf 909804095509004300) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 82209907429036952849072136) (lf 837756396606275614) (lf 1044946171607187530) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 9150422815860589019164) (lf 3825541145) (lf 3825541145)) (node (lf 138003407790235) (lf 141296774529038) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490065) (lf 7305658328797149446158) (lf 3490065) (lf 3490065))) (node (node (lf 8043492070650799079562) (lf 1116988376039227438) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 7600842277067709333544) (lf 12819292319) (lf 12819292319)) (node (lf 7449976939) (lf 13557309514) (lf 7449976939) (lf 7449976939)) (node (lf 3506497) (lf 16778215444) (lf 3506497) (lf 3506497))) (node (node (lf 1324087980348211239) (lf 113258154016835) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 129207314768011) (lf 9298276001523035996206) (lf 129207314768011) (lf 129207314768011)) (node (lf 1675405039931916340) (lf 639585921259388936) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3309941) (lf 137447141654550) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13624270987) (lf 927831143637172248) (lf 9003074048749571244070) (lf 13624270987)) (node (lf 11879686289) (lf 819738703521300504) (lf 11879686289) (lf 11879686289)) (node (lf 16443449557) (lf 1157502079175065608) (lf 16443449557) (lf 16443449557)) (node (lf 9445872513900345131196) (lf 9396142092) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1243039680132481045) (lf 774711499381112872) (lf 9224480052113669275756) (lf 1243039680132481045)) (node (lf 8254906427) (lf 6862945487022662680606) (lf 8254906427) (lf 8254906427)) (node (lf 6376087583) (lf 135250735710228) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 9002902898769591320590) (lf 3244315) (lf 3244315))) (node (node (lf 103364831715482) (lf 1116991671687995444) (lf 103364831715482) (lf 103364831715482)) (node (lf 1548465) (lf 6862999537914772619308) (lf 1548465) (lf 1548465)) (node (lf 68726792233005) (lf 16509747233) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490125) (lf 738675003700232214) (lf 3490125) (lf 3490125))) (node (node (lf 57727649128485) (lf 1117024659922944112) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980237) (lf 8855392018564662329398) (lf 13758980237) (lf 13758980237)) (node (lf 69827109511223) (lf 6125012661583527231496) (lf 69827109511223) (lf 69827109511223)) (node (lf 3342715) (lf 129752707727386) (lf 3342715) (lf 3342715)))) (node (node (node (lf 774704907479523466) (lf 711654507528044572) (lf 134153975529546) (lf 774704907479523466)) (node (lf 64324987297813) (lf 7600770212876601507868) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401625) (lf 1157503178955145228) (lf 5973401625) (lf 5973401625)) (node (lf 1056881) (lf 1125976880844750860) (lf 1056881) (lf 1056881))) (node (node (lf 84628054252200188107210760) (lf 810742501865848876) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 7600878300367170224158) (lf 4094074925) (lf 4094074925)) (node (lf 761945) (lf 891801247240732698) (lf 761945) (lf 761945)) (node (lf 3195173) (lf 84664140349460) (lf 3195173) (lf 3195173))) (node (node (lf 105014032031887) (lf 1135007172595253302) (lf 105014032031887) (lf 105014032031887)) (node (lf 179225630400578) (lf 7600977387255553949740) (lf 179225630400578) (lf 179225630400578)) (node (lf 1135039063399170220) (lf 1157552661139882058) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3473761) (lf 1125990074983677974) (lf 3473761) (lf 3473761))) (node (node (lf 8560081976655523119240) (lf 6420169578360718196752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912858300559) (lf 9298140900131284402234) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528440393817) (lf 9076545756577952743432) (lf 66528440393817) (lf 66528440393817)) (node (lf 100066497421366) (lf 9003056027753991962650) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 113810124972175) (lf 981874339434151964) (lf 137455463252086) (lf 113810124972175)) (node (lf 65424633159703) (lf 774704906270769180) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626206978075) (lf 1107974028415385612) (lf 67626206978075) (lf 67626206978075)) (node (lf 3449251) (lf 78072707727374) (lf 3449251) (lf 3449251))) (node (node (lf 50031738707979) (lf 810743601377476654) (lf 50031738707979) (lf 50031738707979)) (node (lf 9298010295745849426076) (lf 9298077834343338311710) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 23757406274) (lf 1098968479837356068) (lf 23757406274) (lf 23757406274)) (node (lf 3506479) (lf 1125984577425457172) (lf 3506479) (lf 3506479))) (node (node (lf 1319065) (lf 1135009369000796218) (lf 1319065) (lf 1319065)) (node (lf 1908873) (lf 7896026214343152943150) (lf 1908873) (lf 1908873)) (node (lf 1153054011597586640) (lf 1108015261510713452) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3178861) (lf 909835981346619414) (lf 3178861) (lf 3178861))) (node (node (lf 1062946280693858444) (lf 7600842263873569800208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583965261) (lf 1135019264740130892) (lf 7583965261) (lf 7583965261)) (node (lf 9445854497302006923448) (lf 9002920909869565952008) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 837759150552727568) (lf 127554355527716) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 92369178460297) (lf 756694357796782104) (lf 129753513033766) (lf 92369178460297)) (node (lf 7583703087) (lf 7600770210677578252312) (lf 7583703087) (lf 7583703087)) (node (lf 16309215379) (lf 9298276037806919712880) (lf 16309215379) (lf 16309215379)) (node (lf 1130536563082215610) (lf 84671790792716) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 114908697059469) (lf 954852741804097566) (lf 1062960570116702282) (lf 114908697059469)) (node (lf 12416639145) (lf 8043699236229295472668) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 141298250317844) (lf 8389369947) (lf 8389369947)) (node (lf 3277077) (lf 9076545759876487626766) (lf 3277077) (lf 3277077))) (node (node (lf 8043618172539877081226) (lf 95665967882286) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516145) (lf 8043618178033072422952) (lf 516145) (lf 516145)) (node (lf 7449960523) (lf 15570575464) (lf 7449960523) (lf 7449960523)) (node (lf 3227975) (lf 1098987168514752532) (lf 3227975) (lf 3227975))) (node (node (lf 100617059377319) (lf 116556688949315) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173263995018) (lf 819754096684089396) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 134706483601589) (lf 1044909887320129544) (lf 134706483601589) (lf 134706483601589)) (node (lf 3277175) (lf 8560027925209495666714) (lf 3277175) (lf 3277175)))) (node (node (node (lf 15944059559947) (lf 963859940656201752) (lf 1125991174495911974) (lf 15944059559947)) (node (lf 16174686353) (lf 918817895323631640) (lf 16174686353) (lf 16174686353)) (node (lf 65426915254295) (lf 10805641224) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827243729007) (lf 7453376395475658784780) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 47830836387863) (lf 837761900606865448) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528610971) (lf 6862963501421172195358) (lf 138001528610971) (lf 138001528610971)) (node (lf 8523604047) (lf 141298384551958) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 909805197436993550) (lf 3391773) (lf 3391773))) (node (node (lf 17044242358287) (lf 837769597188259894) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515681) (lf 7896017206044386557996) (lf 1515681) (lf 1515681)) (node (lf 132507057873101) (lf 16778535034) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391829) (lf 909811792090447894) (lf 3391829) (lf 3391829))) (node (node (lf 97318121824421) (lf 131949851967555) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323533) (lf 9298276005921082507318) (lf 130306155323533) (lf 130306155323533)) (node (lf 1684412239320891446) (lf 9076491713382424199176) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3441021) (lf 137449289236506) (lf 3441021) (lf 3441021)))) (node (node (node (lf 918828892453732493) (lf 783715955829489692) (lf 15570157672) (lf 918828892453732493)) (node (lf 103366442524836) (lf 8855148809891132719132) (lf 103366442524836) (lf 103366442524836)) (node (lf 12691900403601495457816) (lf 725164211797442572) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3162371) (lf 9529622542) (lf 3162371) (lf 3162371))) (node (node (lf 972878685320454280) (lf 918828892922937388) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 7527109338470707314718) (lf 8389107757) (lf 8389107757)) (node (lf 1056849) (lf 88521021702170) (lf 1056849) (lf 1056849)) (node (lf 3162407) (lf 111055640641556) (lf 3162407) (lf 3162407))) (node (node (lf 855771900802187406) (lf 918836583665786938) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14362984647) (lf 9298113870836938735660) (lf 14362984647) (lf 14362984647)) (node (lf 69826572574767) (lf 111059332350026) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162467) (lf 1062940778772611094) (lf 3162467) (lf 3162467))) (node (node (lf 1417261) (lf 702640715162943504) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 9298276008120105762874) (lf 122609439694991) (lf 122609439694991)) (node (lf 113643749955258445145505848) (lf 127552476479496) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 734172510832263184) (lf 9076861018447473901594) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 927828394321764490) (lf 1134996726765027356) (lf 9002920943954426413126) (lf 927828394321764490)) (node (lf 1107989974287311014) (lf 8043564128240474112028) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12765696389844770185242) (lf 141296773791758) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3383707) (lf 6125012664882062114830) (lf 3383707) (lf 3383707))) (node (node (lf 87421711769747) (lf 837765199141748782) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 8855364983772758523934) (lf 4228341791) (lf 4228341791)) (node (lf 16242262178) (lf 11141390374) (lf 16242262178) (lf 16242262178)) (node (lf 3309875) (lf 11140382740) (lf 3309875) (lf 3309875))) (node (node (lf 1351717) (lf 927853678659469379) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 8043618181331607306286) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577896691) (lf 137449758998638) (lf 16577896691) (lf 16577896691)) (node (lf 3244399) (lf 1107994367903711254) (lf 3244399) (lf 3244399))) (node (node (lf 1433647) (lf 918813497277120528) (lf 1433647) (lf 1433647)) (node (lf 1712335) (lf 1080977168723214414) (lf 1712335) (lf 1712335)) (node (lf 69827377979483) (lf 9076842994153359736840) (lf 69827377979483) (lf 69827377979483)) (node (lf 927831143100301328) (lf 135250937036836) (lf 927831143100301328) (lf 927831143100301328)))))))
set_option maxRecDepth 524288 in
private def p30261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d440c581fc829f19745de83fb0cb62f0422e816f0cb22f0c01e80990d221a4c34a86750cee19e435f86f30d5e1c543ab80d7029e2a3402a8b510a660b7c0f1414f8cb22f0c32784e7068e0ccc25682e109c204c4194814f01c6058c56e46eda32e46b437651978cb62f0427683470682465a376c65b17822ee422c86591786163432e8bbd235614c45d7853316a233e43278345067617843d286770d261bb4622919d189a27e411585b1235207f40c585128ddb196c5e08bb908b219645e1858d0c9e17843d486790dda1e9433b86930cba2ef48d58531175e14cc5a88cf9068a0cec8d791a903fa0ddc0bf8d6b037a16c40c58b1ca35300f402989f902e246a28d5ccf9235546c614c829b163a007451b51af845208ac58e801b13f146b667c865d177a19645e1834f175e14c48d5cc4706ee35a28d4c3fb0131469e11583fb0ae9469616d862ea3472a3402a813aa32f0a6414d8b1d146e0074070518d85c212b42f0862f0f46460e3de87ba99f3197432c8cf90a9e15448c6852d0cb62f045de8bc30c9e0d1c19d9197163a0a6411491a5234617843d187a50cea19dc3dd87890aea13641fd862f13f20b840299182a347197432c8cf90a9e196c5e084592345469667c865d0cb2153c32d8bc1178616348d1c34f177146868ce89f9001a467e0708a36a33b13c41a3834500a6029a8cdd18f173d465e32e865919f2154432d8bc1178625641a091972333160c27f5197a25a46445cf519380c208428c6c65d19f219648c6854f069e461e32c8bc30cb6461c5e0518f831609a235ac67d0d69463632e865919f2153c2a88bbd0cb62f042818b1d06820cec1a785b10316097a67cd18f09f2463467c518f86820cec8c9918f232b162c1314cb999721754656518fa32a197432c918ea32b464c27c852d0cb62f0432e8bbd0cb22f0c3278347067604ec54684ad05c218bc3dd86750f0e34d42d4834f0aae2ebc0c583f7163a08a42818574a32713e432d8bc10cb22f0c5cf85ab2323163c69a4bb5976a130456e518f83de0f042ab4cf98cb62f0432c8bc306820cec1348b9f0b1e33e41278cb4a31b196432d83410676097c2d5518b8f8219e439a83aea3131ebc3af51879772163469a5185868e0cec09d518382762a32886c34d00560e12340c7af0d011ba6374910d06b146060548035001145fe12b8188a2fb14342fc4a75a2fa0b541688a74a2fb29b416f8a988963195422a84b109c145368a68132a2f70ccc2738164a2f304240828008a2ef00c402d517585da45ce0ba8136a2df13848b78648a2e3138488e916f8f8e1d428b6c2ed22d705d40838136a1770cf419690ba943301a40338a18a2d3160427f411b845a07e208cc11b000604628acc3ff098e456427a838b08d20d422bec65d081615f28b3c5850501459632e857c993b327c64e8348a2c7287c0328a2ea2c31c44194515f8ada15a28acc3ff22b213d28aec425084e162424c5143a2860ca28adc17b02fa074a8acc36307c93c1e1388f06a2af00c402b51558b0a17228a9c4552299454633e875ca203067c13e4b2d8ca2195459646a7a2021a9a8a7c6770f49453627086bf0f7a1d4a8a5c7bd0de545260ba80550271451e3de873e8eb319ec3ac84e0a28b0b7c37ac4a90a6e07941d786f50e6f1d6c39b51438e1e1f1e3e487c6a2831ec4353513f88de17da35bc79d0d6d44f6197832b0a4a07e289dc5250aa944e628885f8a26f14942a94c63846a0bac0c58c6198c631841a45135846a0bac0c581f2a26705dc89084ed069144c609982590d821c163d38704a25f161427f512d831644ae1758260a2530bac11a834882bf05cc0af51278a4a13fa680ccff1a020d22892c30f0581448e28d8f0e994f3294653834881bf05dc23880dea24305dc06f511f82e60c4c0af46e38dc61a363ce868c8e0f1f24383464d8ca212fc326511d8ca2193288dc653095a0ca4099871122331ef435f511786521e2c3c687148f671e743d9511589c21d1c3e487508e731f2439c47778f5e1dda889c6e103311d863b084f68d531e0435450fd8b0e43f2888c6fd06ad1c8e3a78722a21f43ac36f46738ce61ba2886c6730e491a2e3d8868a8cc7198c0ce46fd8e461d3c373466b8dfa19ac334c6690001197e32f8000a217145c27b46dd8ce61b72882c65d0cb24412884c3b706a1441e1a0833b04c5433e00090cf03111a6e3d7869a81fb009409180fc8dc313dc37087b10ec144161da854ea207080c0ce50d3a1a619642c490d90c2d44063d886faa1ff09cc871c4f721c6092287ec65b06820ccc13e85ca8cc71b8433186fb049143ee09180b8a1f342f437d50f7848a43d637d90f38cc61b840cd50f184e23322877c27304911d963b284f6a1db1be4875c7af0da943a685f90e7a1c613da85fc251048d1ca685f8728a1cb094c27b824721c71d94870c7810df9437e28f8d1aa1bb16ec5cc50db8b723002860d0c10711436619d833305811cb63a7872c8ccf0e1c39486670ccb199400050c1a1821ca286bd0c30e4d435632d844b0b91431e86386e0a1a714a468d8cd5005a0d34868c5150cdf13dc3b3866d8cde19b400050cf8daa1ebc32f50cd805e0022865c35b21931c74863c6630cc3198400050c58ec2430e3d8871ca183199c3b184f6a17f1e743b150bd8f621b826a5c34b069a352a85dc17d0415) (ReplayFast.packedGroup 6 0x2c445dc8a450536117401e89bd0c9e0d0419980bd029e0a042d985dd0f4619d435f8d69156233ce6798d7580621e1a6b4c16f095a02ac5ad4cf3868e0cec09b4cb9997232d24ffc16f13fd331e1a0833b04c62b7632d865908722b72657c03100111abe3d386ae989b13c41a3834500f20292623c5870b951bce379865d137a2fd40044c45956212b40558b5b176a0352389c713065130b662680cd19691bce1a3802f0de52fd605484e7068e0ccc0b14bf182de036404c8bed8d5e1e9c3494bcb876e0f925e0c2c717b92ef62c5858f04c62e925dcc34706822e8e27680dc8d671d6c3594b9f806e00225adc2e102652c962c791a483cb140c0f24af989c22a9635787a70ea919e633c8694947f1f2436449ff81b22ed409949f98b821e6e37d87b10f35261e0e1818e8f4b09d40a746f3806245ea1aac65d0cb20d543798c228e2313e42d4418f82f6063a381c65b0cb230942dc8c128de714d45b443558cba0d52348d0f11a190d56298853716c903fe07f8bb90cba2fc432c8bf706aa14cc51b8b5a86ab2ee407f8cf3177a2e8c1278cae85bf19f434c42b7868a03fc5dc865917ee19745f8833b03fa2d6c2998d2883cb003462241cf86aa431427b40ff8cb62fd432e8bf101fe2c942818d230cb6197428980ff839e00f40bf865917ee19745f882b70016006c4ff817104560fec04c86910cea1bcc07f8ba303162d6c29982df03c903fe15b801d147e006c4ff865b17ea19645fb858f01fd0ade32d8bf50cb22fdc1a0833b056e162c2c7826317450ade0e7803d02fe196c5fa865917ee13c42768347068a0d0415b89ff014a00bc3818aa500ba12b4170818b17460a5438880ab173d1c460b691308e070d1c0e78bb90cb22fdc32e8bf109da0d040278b5b0a66311c0708caf198e28fa15bc1cf068e0cec04382b70316017c02d8031026d0ade276834706822e8c5cf80ff8cb62fd414a865917ee0b6c32e8bf1045605c40e789870c9e0d1c1a0833b0666117438180ab154a04dc01880ff0cea1eec15b83290e2619dc3d285dd0b6645e45e582430502053a15bc65917ee193c3888af90202040c5e58bed056e127c3154711930e0bfc8bc8bca81ff196c5fa82950cb22fdc16d865d17e208ac0b889870c9e1c44194917900122f2c07f82ff15f11c0e32d8bf508ba0a5432c8bf705b619745f883fb045605c40e7803d02fe193c27383470666096438186750d221ab4388809501aa0ca4030814b02ce2be20e7cbb9068a0cec0fc865b17ea19745f881cf0a062c945e089ff177219645fb834706762d6c2998c73008227e25e0c4f1068e0d1400d80a693f304ec55241cf985a196c32e8347067604ec552851317822e8c6168bb90cb22fdc32e8bf109e20d1c1a2818b039e2d6c05389f913fd342e32e865b038a144a5e0cc2d1772196c5fa865917ee19741a083330496163c5e08d750b5615fc2898d79038a33e46854bc18cb22fdc5dc865d17e20d1419d8bc099f309fc139814e985b0cec5dc83450cba2fc432c8bf71ad22f0629981f916b51d7e3af84f68e53009c27b872907092ee632d8bf50cba2fc432c855717722f0489a8513164a140c6914bc18cb2196c5fa8bf7174630b48c84bb98cb219742ab81ef17722f0469a8c2d8cba196c32c85ab09f2153a5e0c6590cba155c0f78bbd86820cec12f4bb98cb62fd432c8bf706820cec2c5858f04d22e8a5dac6bf0f7a1ab25d7c6790f152e7e0708a3e963b0d0419d8a8d8b1609a251bc345067607d24fcc12103be14cc020805f18e51e1e05480088ddb19f437845b1831607d20a7c4f1029e002c27686ed06f6140432e8bbd0b622ebc1fb8659178614c4254865b1782193c1a0833b146e00f41d787330e6a19d433c87870f8215d41918225045218bc5a88b1d0b16163c8cd46ed99f219745de8659178616c45d78531185a0fdc254814f0016196c5e089590c9e0d141a0833306ca35a42818b1d03b6069c51b803d075e1bb439986750d221d4c2708a8d13f208ac8c98094951b13c41a38345014a01e403a8bb4946f16c45d7814f001613c41a38345014e2a344fc45b1869e19745de85b1163a053c0058659178613b41a38341146e14cc8d08b50946f19645e1865b17822ee42c68cf9173e35d22d8c14f001633e42768347068216c465780e1146e331e0668cc6973f196c32c8add8b0616a2376c14f0016196c5e084ed068e0d0422e919e8b6319745de8659178614cc5a89197029e002c32d8bc10c9e13b41a3834106760d3c5dc858d08b212942d885010bc21e8c33a873f0866038451b80ad234516c632c8bc3069e2ee432d8bc10b1a19745de814f001614cc5a88345068207740c585b11ad615b46be414f99f2196c5e0865d177a19645e1834506821bb42808503163a053c62381dd0a6614c45a88baf03160d3c5cf85b10b1e31320a7c65d177a196c5e086ed0a062c7432c8bc3235e007400d8a3713f205bc1fd814f175e12a42988a8d007a026434886750e660eba546c65d177a19645e1853119f231cc0218a8c829f19745de865b17821bb42818b1d003627e400e8a37236246bc0a7834f15ba461c5a88041151b4614546519d807200228c3c65d177a196c5e08503163a33e432c8345067607f48c3818b0b612b7632c8bc30cb62f045dc858d19f219745de8345067631cc63a85330b62)) (q (ReplayFast.packedGroup 6 0x196432d8c250c9e13b4273829b08ba177c06b85b30882280a558c1070cb208a41158b2f0036281a557c65909e2139c1e683eb18052a3627884e7068a0ccc5464a9b974e16446054a8d87d6084c32c8c03020e2e6c2b0865918062e6c0348c9694ef1e3c532c75b0d2d291611583fb0129280e2278c1293e3196c2e446f58cb20d0419986f48f0f04ec09b80310cb227243c341e583ca2cba4efc34f18151bd614086f48f7735d409b46f58dea2f0a3d2c4ad16b61e94317470389fa00222eec65d0cb2177407f46f58cb21c0c37a8c128f4b1f0c362c75b0d891cfe2bf84fe8deb0304664467b8cf62abc54d80f514c919ee33d8aed01d22f62379cc7119b6048c65646d3869e16a2364ccd50572350a1d7c659075d1afe32c84e7093214942c486168cfb19f43694675806e13c41a3834507860d541b380a686ab197432c80ff0aae0d5433a46ada22e15d233fc1070cb62f842818b228cf703bc0738b0c8cef149c8824675868a0cec63981f90cea277c02389f08ceb010c0228a76852b34241398d6c820f19741a3833b020e0a5409d8ab0875f149430d42b7820601fa14ac1070cba13c41a3834506820cec1998295056e029c8998a03148a0ebc07f8043186e033462e45dd8aae0d5463943af8cb61974610865918460ebc2c686ac875f2b7432e834506660cec1a08295056e44cc6168a44856f1974083800b0cee301c15b816d0cb2197461184ad05c2002c33b8c070cfe0ebc0988107068a0cec0238b6503f2197432c8c23095a0b845dc8a450cb6308422e829b0cf6162c14a864f06820ccc296862f0f7619d43d185dd0b660a043d2467b8cb2197461184ad05c2002c33b8c070cfe2ee4522865b1842117414d84830156441c5d243af8cba002c33b8c071772291432c8c23095a0b8433f865b1842117414d848301562e941a0833b232a1b1433d87c30cba002c33b8c070cb2308c25682e1020e193c31783af087231d21d7c107075e13c429683c30d7e03fa241c16d090519fe32e84ed09ce0d1c1a0833301c6058c58880e90dea305a33bc3af0cb2197461182e1095a196c610864f09da139c1a383410666163422c867f01c6058c58880e9182e12642fd862b0f7e19dc3a08431015a1bca33fc65b0cba308432c8c2305c212b4276834706821bcc26ac45902da0a6c056848381b22ed409743af875e19742418493182d120e32e86c909ce12cc5ff8333068e12dc58881670cb2308c25683af01c60df426a806100ee280c03d8b95043a1cfc33f8747090617ec23a80a90072048408e833b05851cfe14a86590cba308c17084ad02da0d141a0833b06661a3c35e8097025e002c066913314891b2632c865d18461b245ee86030e7d1b263648a8c963b07cc2a84a8d86760ccc161473f875e038c1be86590cba308c17084ad0cb630843278341067612043a3867f0f722ef431546c988ea196429485890c290ebe14a865d0cb2139c1a383410666058c58883af182e03a45dc8a45017a053c3648ce30a52459c30a46c98cb21974611833b066617ec3018bc0875f1974276834706821bcc32e83af0d92301c0568c9a875f197419984e7068e058c588833b01ce2f7439f8c071772291405683af0bf60b1a39fc65d068e13b41a086f58d921bce06e8a448d93197419984e7052a0d1c0b18b11017e104460743af8cb2197461182e1095a196c610864f0b1a116431587bf0cee1d0421942958cb2197461182e1095a196c610864f06820cec14a86750f760ebc364852d164a18bc5468ba48d93041c63686c90cba041c19d8345075e07f45b281e119d51b2632e83af052a19d43dd865918460b84256865b1842193c592862f163a2e921d7c2950cea1eec32c865d18460b84256865b1842193c1a0833b075e14b4592862f232a2e921d7c3af052a19d439f86590cba308c2568107137a196c610834506761b241a78c070b1a116421980ad148a00740fc818c8d9303fc083834506761afc3648c728d7f041c32e83450676011c35f46c983f20d5235fc1f916c90ebe32e865918460a5433a86bf0cb630842c783af17491ab61a78c06875f19743568c0709e20d141a38107014e280c3998659184612b4276834101c229141a780ff00860fe437983ae8d7f197414a86750d5a301c2788345068e041c0538a030f761afc32c8c2305c212b432784ed068218bc36480e1148a02ac5d2834f01fe010c379c355186e062c0068b2a8d9319742788345068e041c0538a030cb2308c256816d16b6010c15b46ad8cba1cfc32c8c23095a196c610858d08b210cc32e84ed068e0d0405680e114890a5632c865d18460b840b681070cb630842788347068a1ab43d18295174a2ee4522845d0536035c06a800b015a029c6038a03001a2cac364817f03162d940208223069e03fc1fc86f48d93193c1a28341067609a40ee858b0a02178215bc34f056d0a561a383410cba196c61086ad052a2e8c5224295852a05b422e80ab01a9041e32c865d1846196c610803d177229140b7845d0536331c5d28d79188a35e432e86f316222ee4522816f137a0d1c19d813701c600c48bc8d7d00122f743dc810705fe19fc60b86c9096e05426bec6590cba308c32d8c21198e2e942c782db137a193c018917900122f740838c17093e180c3154d798cb21974611865b1842331c5d2858f0de6) (ReplayFast.packedGroup 6 0x5f40d045f78cb617da2fac65b0be917ce32d85f28be3196c2f8418d82f606320c8c17b032105860b9816082cb05cc0b2463b8cb218ea31cc6590c7118de32c86368c6b196431a46f382f21bca20ac17708292e5617891488dd71e9c3754719865213848a887188e1f1c3c1944b8f86521c6c38c4b8d805e026c02d4b85813601fa5bbc5210a32414a1f6c51720d90f9e1019018842b0fb427283e6841f083c197821496c3147c28b8d5883cb0d2c0f24aaf96c2196c5574b698a3a14846b04357a1920d5a5b2c44106b52d8632d8b6121b6053a5b0c5b50b762eca597c5d50b7d2cae24983a0965319642488614964716fc390879f8f021e7a3dac7810f692abe5578bfa9627188c070471d8f621c74588c34b06ad1b5627b91890da92c0632d81071836140c5944aff8cba19640838c150c022f4a38fc5170ec91bde37b871e8f6711ec324874b0eb61f423b1c51d0c46442c30487b30ec51dfe1a5911103391bde3ce877e8cc718043314205840a1b443ad86f6956730045c2855f17f92abe5d885b717f11a465578cbf04ea1a4254dc63f15352ac61a590ca955f09cc3484aa58dc2066a54dcd3b068a0ccc1a0833b19f2340237ac65b0dea2a6c2db85b516ed2a6e32d86f5029e16e45c7477d8f621df214ac341066609fc14a814e8ed31da427b4a8d8c0e180c0704a4981d22d52503cb550c022d824fac5670ac2041a4f3c9f513fa01ac4f34a038cba2c0457f855f159127c627b90c506ad277e07f865d0cb22f942ae8b570a662fa24e4c3c10a9d1ea62ea8d348f1705b4056829701b11e1e11b80a28deb2de486e8b8c8de7103c11f80a48dd3101427a45738cae15ca34cc17702cd1a5e20680a28d2b169c31c46758cb20aa42d185f4827705d409d45dd846e07e2258c2e10c5911662c29126882b0a8409643af89ca0f0a1aac46309960ffc27a434788ae02fc06a429982e2010c255813282970a6c22e84e1154a035209bc033073504b623380dc81c304b40308659020e193c1a384f109da0d141a0833b026e14040a5802f006a00dc09c8ab302da0ddc0538a0706aa14b48d3878f0eb61a5c522804317ee0a640708a49015a277a1aac4f1068a0cec0fc83c306a90a66096814b005e317456e8cb50cb200d419d834702722acc32d8c2509e213b41a28341014e038461d8a07149200340218041165e2fdc5b4834f226a2a6a0a5c6591392052c00441e58dd2066a0a5c1e5026e2b7432c865b184a0d1c2768341067632d41bb80e11492052c60585910531079609b8659068e13b41a0833b06ee0384524814b181602b43c38ab28297106c20a89f10de904de096806115ba196432d8c25020e13c42768341067604dc0f28c0b08b2052c2818b2f06f6006c00e800b1562281c524817107f6025c14d86950f1a1ac406c80af0533098c5d341e58296079409b812d00c2196432d8c251392041c27884ed0a062cbc1bd834f0036002c5588bf70012281c1fb8171012e1a6438d875d082a10646098c1d093a12c20f2c137025a018432c865b184a041c1a384f109da0cec017803502722acc0b681e50a062cbc1bd801b00162ac400e8a0714920fec14d845d012e1a543c686b101b202b405587a918162e9c1a7818b06a9079632c812d005e0cec1a3803502721bcc5594137825a19644e48347068a0cec1998367026e43340048035006e04e41608be30d9207940fc867483cb1afc1d7413781522b7432c834709da0d0419d80e103ca04dc131878b1491052e56e8d6b0cb20d0419d8cad04c6094c5d3412d825a0d940a5812d0cb2196c6128107068a0d0414c8503165e0d9c0ee429995ba35ac677865906820cec501414b825a19641a384f1068a052c50383670149052e0968367025a0a640a5836503cb2b7432c865b184a32e40a6c58721a9052e32c8347068213b40708a49010e04b432d8c25020e05341b2814b03c90a6632c8347068213b40708a4902fe0cec09d8aaf156602b40558c0b174e0a64021834f17ed0a6632c8341066630dc0068b2f069e318c2ee412d8cb20d1c27884ed068a0d0409680a5140e0a640708a49155e1ea41bd8d0b15192abe62e8c3b011231fa3ddc3b70066016214cc659029a13c41a28347025a029450384ed0682038452487bb001a2cbc0a582988f7704b432c84f1068a0d1c052814d09da196c1a080e114920dec32e8c3b0296144a14ccc7f19522abc658414d8cb22724679412d8cb2196c61289c9020e0d1c19d800b0532140c5978ab1003a006c5248a0702de0a6c22e83fb162202645f886970d321a543ad871b0f1a1c5c3ae86b101ae04b43dd814b95ba19641a0833b156602b40558c0b174e0d3c134818b00bd04b632c84e706660d1c0b38b130c9e0cec62b813b029605345598329025a1382588c659020e196c61282990a062cbc00d8a071622070c5464b11807a041c32c865b184a0a642818b2f003a29243d48add0cb20d0419d8cb504d2327c1288ba68f532b7432c834706820cec09d82690f172acc0558ba685330ddc14c46f1815a129c4ff42999562041c32c864f068e13c427383451922353455782990ae60fec1f983f7140e300c5fb8bcb01450a6656e8d6b1562002c32c865b184a0d0419d878b0f221e3438d86f10f52292400e8b2f053206f40bf8a03995a09a412b8ba68f531ac43d48c2b1a9a))) (q (q (ReplayFast.packedGroup 6 0x26ea394c2451266439a14ac26b052a091449e90e6852b038432d858f0b260d3c604414f8cb2197427c854f076a34bc0a78585052a147c5b48d66852b196432e84f90a9e0ed414a8d1a829f196432e84f90a9e0f0458e8365076a1bd4697866313ea0e8c32d8341066609fc0a7855f0ac61ca456e8d051aae09cc2ea8bba95bb34bc58e86590cba13e42a783a30cc61bd41da83650782053c2b18295869a196432e84f90a9e0f04697866313ea0e8c27b872d070a009c636414f86820ccc13f89f5020e0a540a7855b15ba1ca66b28c79069a1ca256ec65b0baa271c27b87610e5a1d5c284819518ce341401383848deb2b7469a46638cba196427c85510cb6198c0d18b1901c22e6456e86f51a692c6658c84f91a5e13f469a91690afe432258cc6630346197432c84f90aa2153c32d858b17360d3c58c8b9716de16445c54b1996322dac5c44b198b1a164c5b646f58b16163c5cd8b708cc72c740a6865b0cc62e640838b1d068a0d041b282950a06317458c46638b120d04199827d1a5e2c740a6865d0cb619643488b7916f6198c31f86f508262b746b58b748cc71a446c486631a192dd65db855f16e9432e13890e28097008c0254b6b8b1e2daa864cd430c7e34ea2acc55909ed43161a0833305011b5e87986d69b0b1d5c2844d7da18e066a6bcc71d0e4d35ae2c68d84955f2abc69d4d4b8cee346a58ec6771a96346a4e4c65d0cb213ec4e48b1c9a9734bc6a583c71a252c7632e8659068a0cec0bd84fb163935860e181a29a9719dc28f8d4b13e2344a5c8c9f50cba196c5c8855d17311ef629287bc9ab3149c01983b907391ea63d48d3a8c83149c1ce45d984560fec17084ad02da1f0c3c7862d0c5e15c42ba85d90c820ca26a6c2a30bed3426173813899f30bc40fc4af7846615e2551caf701ce2a8a679c20f042208bc0d24cef803a0aac89047778ada1ddc29d4ce38b121254054842899b70a8413f4cc9810a01fc663c231014d32fe0e28c25034a063c14e8315050132e6315918322c132d613581a4995b09cc0cd4ca986260b0264fc495015230025e5c1df1795326e160861e992f0cdc19e8262992308d40fc4c7f84ea092263ac2eb045a0d22639c5d50a1131c613982448b2b17542ca4c63880e459262ec36703b5315e23680dc988b08e42bc4c3b8496063a5ffc273033606a45ff4c378f3e1b925ffcbff031d30b688a847e985704f40654c25838a068a611d1430c95308615281da983b10f41af41cd839a096c0c7478788121e1a60dc42d0851305e30f861505d218f260ac2a30be9304e6098058850f108c21e835885070a1c196828298270bc40fa4c0f836a066a605c475087a3002603c48709e91dde3bb875e980710e41a84c018b1210aa5ffc24b04892ff6203857897f71c8c1ac4bf98ada141a0e3c1c703452fde08b817509e92fa613a8bd897cb0b3c38c461b85361c6230cc61b09f218625f1c1af03092f861e3835a97bb1b44194470b8da21c2a384c70922c12f661288244979706a40c645978baa165a5e1c3c9070a435c1ad4bc1819a03243548668857f19b437f8244857b0af415f4bbd84b607040c74bb984a6091215fc2bf06912ed617a813a97670f245584bb1849616b25d3c2f30c79012e04486650d12012a5add0ed03112cae0d481ff03452c9617281f894331d643e847c9a1ae0e123dec17b22d11a9e12286a701911ec61d483848f5f1c0439747a78ae21e965d787508f3b0064052479582da45320a5c16f02951e4e0b687a48f1b194c8c6478b82da446a378c45b0de1135625384d48f0328648b1477980722caa3bac45b0f150d1e0b783468963194c258476d8caa2c923b5c16d16b51d6e32d917c8e9f0a94894474b853e440238dc65b2271178632a85e08bbf19542ef45db8caa176a098c16d026104be0b6812e826705b409946498ca21922325c6510c95191632886448c8f194432346298ca618a21acc34b06b102660b88098812b05c404a456f8cae15ba2bac6570ae903660b780d881ab05bc06a40d382de034a06bc16f01ad18ae329862a8c5f194c31746278ca6189a316c6530c590e161a68384870f0d341c34389869a0e222b8c6570ae11b1e38d86c68e1b1d6c3a546d18eb61b42000c70d00011c0638687008d571c3435546a38e1a1a8a35dc74f0d751a863a786a08d0f1d3c34345238f1a148a39dc78d0e751cd63c687348e831e9c3a047498f7a1d22399c7bd0e651c263de87088e8f1f243a347678f021e5235cc7810d711a7e3c0869e8ebb1e743bc46898f3a1a2222fc7b108bd1d5e3d8876c8d071ec434147558f5e1e4a3a9c7af0ed5148e3ba852289ef1d9c27b44e18eba13823a8c75709c11d163aa84e08e2f1d4c27047158ea2138222fc74508bd0ca638b83288ce31c5419440018ce200023d9c653096a17fc24f87b282a305ac0a8415382d6054a04bc171012d0d6e1a5835a82ab05ac0aa43ed8a3a0fb234cc4cd0d311a5632c8694974b196c89f478782f21e1a34bc1790d2d04b60bb812c948b05c45224ba38cae469a5cdc2a52259029e0bc80a6814b05e405240a382f2028a09ac175026904e60ba813882cf05cc0b3416382e6058a2bdc65d0af515e632e85788aef19742bb40db82ee036a06ec17701b9068e0be81a28c7b196431e45f98cb617e20d2c17d0349069e0be81a68343) (ReplayFast.packedGroup 6 0x139c3ac87510fa219e4324831f061a0c2c1f48061012a1a442988b9700f22812348c65d0cb62c3c03b8a008b9f30cc618865b22a90a166978677050a15b44fa428589e2053c2e7828502f60f0c51b8729219a043c082865d0cb62c3c3488a03020a27c432e865b09da0d046068367017e44845204a03883a280a394c10509e2139c1a2833307d208443944691850a05ec0a784f10b9e35d41e1410f89ce0ccc0b38163021e43322e7c1050cee197432d80ff17de173c5f3855d13e2196c08284ed06820d9c8908a3d1896033465845cf8cb60414276834113e20d9c8908a3d050a19dc32e8bef16b20d1419d814f146e07e40bd84e70666173c1ae8beb017e2bd408781628cff033465e42858b2a350c33f82848b9f13c427385ce8cff00140038110850b0d044f8814f06ca0d141b381dd0676041452181f5050a0d743488d75000627c4273833302c62afc042867f16e12afe2788345014a335463680568d2332bc869428593e213c4273835f050a173e86683e8850b27c41af86590676000c14281a50346313402b8b870c3245e48924285820a19dc1a083330b9e0a14348865d0cb619645dd8bbf0a662d3a521c677029e197432d84f1068a0cec1e181fd18091ea6261830d0e31041652189f10cb619640828109146e04440a689df0b12280c20c85a90f51044632d865906820ccc088800902fa13f413e89570b961a4252dc7610eae2fe2509ca5b017a284a551ca51017e28323d4c3650f52348a550c7c70c952a7e54f8af101ce2f12537c41906a1280e32c833b06660b0430c49df8152125408b4109820a290c0848a03006a13c427383e9191619dc68d8b8913bd280e1a2833b029e07e427883c30cee346c86c8cd516f2197432c8a0314de2e2c5e34a6f8cba1964551853315e6039c5504a0396a629bc0738ac08217292c56180ef157d0426697802f068a0ccc10884f109ce0fa40188a430212280c645813f19a9042668d83cb1915041619d8a37020a042408591728213196419d8619021245ca082ca370cb22e1c30c8c79020a002263cc65909f613f430a4105867604148b94b8786762e1c32c833b066613ec27e8617021a0b02636c33b01c645ca521c4e70666058c0b380351486043c004865917eb13ec27e86150226185a521c9f10b2a32f45fa84ed0682037452180cd06ce314a521c9f106ca16546b886770cba1964521856d1b012fd6273833302c6059c01a8bf5022128de2ca8d42822319dc32e865b06820ccc0048a3702fa13f413e85cb0d22236c299894e821f1964088810f0c31319e28d8c5d869a19ba51bc14f001205ec51b4b618262291433c86c293eb27d44f8459593e20d942ca40ff820e03fa2cac14f1a521bd44f8814d1a46346c290834d0c4634ec2ea87610eca1d5c3b385090b2a06a4125818f029e196c32c8345067607d4675818116cd27c668d8b61069a344c69783c713e130ee13882448b9f196c1a0833304fa173a60ccbd701ce2ab25b6c02916d93026345806e980b2d645f74bf3a2e6017a5acc65b0cb22fcc2998b5896c3053c28d8b611ae52f7e8a7874497b71d945e4d0e104892e1e8b580088cc7038432e86590cc62e1a083c1070a6203825dbc6e122052e6601c8493073d2e4e5718ad501822872576c5ff15d92c4e6a18b6f162634d25c8c033076e0e725c5c5350a662f224efc14f09e20d1419d81f9078631b41d489df1a5d2e261e58d2e96f70f246bc910c96f30ea463641cf8b6a073a33fc341066605341404677829e34a22dec1c30319053e0a7865d0cb20d1419d83330b7a19dc2a8854f078207cc685820c8cef19dc33f8d1a955f095c0c3467f8b7a0d9433f8d13078e34ba33fc65b09f219742de8513029e0d141b28333041a067c2e5867709e2139c1f18aaf0cb6172c27684e7089d16f669185bd0cfe161c87e86bf82fa13fa33fc5bd0cee053c32d834506760ccc27c84fb0a4a172c108820d033e0b0c6a1867f23021afa2decd4b0b7a34ec5bc851f1a5d2de6292834d0cba19642a783a3078231b401387690cce1c0423a8619056231fc6624199a21e06625bac199164f19cc3b945bd8b7a350a333c34d0ccd2c860d48c3a8cff2c8433f4b0182fa083233fc67f151a2c02590c65d0cb619645938a8d0bfe2f6c5ef850316412c9e32c8aff16ea140c5938601163d2dd632d8659183218045ea45bd9a761bd433b8d1b0a4216f431f8d2e8b7b175433b8d1b069a053c3b287610f3e1d5c2de850904d606a45b8c345066606941064b6fa19234ba594c58916512db609f807096d71c8c588414f8cee053a5b4c7b50c152c761018198963300a43364add919623442af88b8956724742ae8912953705ec27f49c9a3061c5a282cba314ee29120a7c14f04d634bc28286f4829f069c6978ab3029e16cc54d414f829e272427f85251a85141655985b30a092ace69d814d163927d61b28d228e532e4432e865b1565141658e814f139213fc292851506ca196c69187291aca359c2ea863f138e1412394c14f139213fc29285151a860d342828d3a8cc715745c945058baa18fc14ac5bd0f3e1d920a7cd2f0cb2197427c854f076a15440a78b1d03461bd42c58b9b0352069c33190df06ca09ac32e82950abe1ca44fa875f0ea62b742828d2295bb197432c858f0b220d3c60249f58cba196c32c89b90b1e)) (q (ReplayFast.packedGroup 6 0x5e40b9817509e619ec6898d0d13f603fc0e782230456281c6228bd2839f05d454983390bf618ec5eb84ad05c205cc57284c3061a19440b484f3068628641948b8f0fa61eb488e85b31a462f4c8b28501039e142c5ea41cf82ea2a4c19c85fb0c762f5c25685fd02e62b942618177147205e44fd896d0ca205a42da845d17a21d642f083f50c46073c5e6835d1a9d348e0b48b8f0f2205dc51c817913f613bc19f83fb171a1c64280845d0bee2f5250cc17315ca130c1868177147205e44fd865109de0cfc0b48297051e0a6c1498b1f17522f545d08d1b17a60fec28885f719aa16cc2e38bcf223a2f442298a189a3713cc1a1850d22c903fe19c85fb0c7605cc0ba867b1a2634345498bd705c22b94261830d02f227ec32884f3068615e45e9855f04560fec07f8177147205e44fd817315ca05a41a18331041a08440308bdd1752067c58f800d052e025c33c867097bb02f41478bdd02a9344e0b981750c0e18040874d0d82e605d42ff810982122baa685c3b717220e7c5c182c88f930f1c1a883a30f922f8235bc46904cd03ee35b80fa9a0b11b48904cef899a058a675c0550275335615485a50bf1333e11b80a6998b00a4000443b8876099a65ec3b5073d31b628f802b18d932e61ff835e99630bac12f4ca185e608b40f94c8b8b0a149430f4c79873e0ff41d0461d8a4a1604318861c8d331a64233832d01b931d6200857a98db0d341e590c098bf07dc46f4c5581521de42498c5389f210aa626c4f90b520aa42d74c4b876e0e6a60bc529182d1b261fe858918021b242144c4188960d7a619c5170ebd30c627884c7073d1c2e17f82bb0e16054a57dcafb004600a462f4afb98aa009464147778a2e1dda50fc17302ee287c0608afa9823020c6434c0d82f205cc03f4c0782f205cc1ee807e97df2fbc0bc81750926334c602c0250f7631aa5fbcd170056321a5f7c17302ea0ce4198802117da1d8e05489df0ec52fb668b802d19a52fae1388d0297cf1abc3894bcb89860c340a94bc785c218aa5dfc2fd06512eee335824880f3100c03c4b79854a2de20fdc1ef032107de0fb833703f52e5e00f8463081a099a5c6c22b07f615ca5c5c29b08ba035c5f6809697130a7c117819f03b5079e0f381ed04c92e1e1ec83e114091a561778694970700dc1ee839c970314a48974b7f8d02004a5bcc29d03492dc60d4801296df10340524b63a2e6015a5accc2506f52d4e0d28315053a033a5a7c2a1034901e6118807901452ca630c861f0b0218f2593c351073e11a426383ff04cd2c4e1af8a3d898a28f2587c9c90c552bfe0c882a503192bd60e18ad895e711bc2fc4ad9831a0bac0c74ac385de0642560c337157f102c2bd4a99819a0052546c47119dd291e28881dc9487131c265842a948312446004a3d88c60cca51bcd4d0b8a13fa502c36304cd280e18b84cd02cd280626789f587fe0fa24d8c17902ee26c24f8cccf024632824d8c1c3003d1d8e16181148e9f0bbc31c42158e5210042bd83e3042a08fc267807c8e531004119857a8e37102c2bb46f5899a0582374c6ab0e491b2623086918996099a33fc491073d19de18984c90226058a331c52108f20e2232ec34d2181196e1388d7c8cb300bc04d8b8d00b2193e17891728c8330542e291268b9f171c60a459588ca17da26ec4d709b613743008301197114ee156871a83c7452c0f144f5844a15c2278c3b50c8113b6179854d0c7511ce23982af2241139e0da8509164e066a1d3c47301b90e961bb912086ab11cc2fc4349892216241cf800308510d1602e8059046e02920e4c1c904f20692067c0cf18e90d060678bf68677033c60342bd819e0af2199c0cf0dd10b2e06783548593033c8ac4285819e1d3a133c0cf09e909960678348829f0b2419582ca829b099c19a8264822300e416040e1827e09d456c40cf819e03842948b2881c303842c3814f1a5203842c18b12821f3064585410981d22a62070c14f01c234a207fcb81170617fc5bf40e19a5e350c08480e10c4617fc07f865b0cb21b4c69a40e181c22dbc6a18109151a146432d865906760ccc2e5826b058625dc87141099a86196c19d833305861bd431180e116de17242e581090d92043c6a18519019e1da427b86730e4604442498afe822309ac21e80e10cba196c1a2834106760ccc2b6855f0aba348c28981a9032e0d6c6808d13033e0d74331410f819e196424989b08213188c32c89770ec5041e2838bcb0a7504160d4818e819f331433b814f0cba196c32c834506760414142814d09e2033c6088c1f138214d45b381f9021204446ba8a02819f27c41b38105050a19dc27683412242139c620816f0cb6041432e82850cee14c468d83a7074a041c2ca864f019e043c58780bd0b9e2eec2d990c4821f13c432d81050cba0a1433b8531068a0cec0a7853716c607e44db810e8b9f130c186916e89e30a1408286770b2a27c4276834106ce4484629867f09cf197432d8659148214c4523431f861a192a0a6c677050a041c0a685bb0b66041432d865906820ccc18f853105022efa18fc677050a041c0a685bb0b66041432e865b06820ccc1408bba829b041433b89f10cba196c2768341063e115c0a6836506ce34bc6b691210ada290218fc595087a173c4f8835f0cee0a1408384bb1a360e9c1d483a5020a196c32c864f09e2) (ReplayFast.packedGroup 6 0x7f60a4817302ea096452984a102f2279450780ff09de0cfc19c822b0b62162c31e85f90212140425885310a662b7c08581fd069e2b820fec17302f227940ba8a5306720d0c05685930ed62b3c01e81fd02fe062c55b800d052e06f22d8c17302ea294c19c8bc715d618f42d0843388662b8212cc149141e05e40b9816902ea0ce407484b713b219ec3288d2f152a0fec12c863d0b1616c451085a10b462a44540849b08b602bc38b9147086116c60ba814901d234bc54a84b702e619ec328833904b218f42c58a0f05361174694817902ea276454a83fb02d214042f087ab0eb20c7e24e849b151e0d3c548425982f205d40a480e913b234bc54a83fb045605cc33d865104b212dc50780ff02d2042430c849f1af635fc2b68d6f063e288414d845d0e321d6431287ab0bc10c7e0bc817513b20ddc628800d0a22299a12cc17502e630a20a4c25909e60d0c0a4857917a50a66261831e829305dc12c8a3905322f5422e829b161205d4549817913f605cc572816906720d0c11583fb1a6a049c16c82dd024a04a45d08b5517e200342d88b1e824f05241fd822b0e320ca4093812b14ca1acc522813f01a905261158148829708ac22e829b05c2052c0a4c149028e050c1948a650d6628620a5c2e1095a0fec115845d05361c64270814502820b7c522812302950a66584825902ee28e40ba817913f605cc57280ff09de2b2c14c829705262c7c5d08d1b17a619ec1fd84c30a7605dc51c8175152605cc57281690b1616942d18bcf1832129c22d8b0e961305cc0ba84db8ca219ea14cc2591a6a2b2c14c8177147205d4549817913f605cc57280ff09de0cfc0b4833906860ca48b0871314ca1acc8c186eb16122c7c0068775179e136c31e85f91832140428584ad096206f45e9817f07f614cc04c8b55007a07f2584c2591a6a2b2c14c817913f603fc68d8b0907f62f4a69ac17315ca05d4614c30d0cf52b2e0ba8259152605cc572833905b20b845d08acb18312c260bb8a3902ea2a4c0b98ae509de05a419491610d66460c29d84db179e129c22d80ad0e32050c06a44db8b16168460c84ad0c550a660bc89fb044e08ac58f8d1b17a5096607f817902e605a40ba85df04b2039c16989e90532134c26d84d708b611745818b090a5e19ec5558be7171e089c1158abb18522c1a5f3c4ef02e60a5c1498abb15a6169429d4aab89de0cfc0b987d30f8a19242d985f50b16168469d452f82e605d4180867a853305cc12c80e702ea0a6455d852f0cf5291e14b8227001a0ca45f38a65155514be2ef829702f205cc07389e9044e0034169816909e60d0c328830117ce0ca40918a6501320fec297429982e60964073817913d2177c07f816902ea0ce45238299063a0a3c14d829315b62c245698d1b160e0fec33d86430b66171c58284bb0c921f443ac85fd1597168c31e464382e605d4073867b02f227a41fd82d309de0cfc0b486750bee30542fe8b0b0c3214042c58d870c561f043e18baf0eb2190c5c6429984b2039c0b9829905fa0bec5658adb033e0d0c198820c85330964073817902e627a42798343053208ac297429984b2039c523817305a603fc2778169171e1f1414c8ad31a6a2c2429d858b0b4617f469dc62b161534d612c80e702e60a6456985df02d2291c1698c29160e2e3c3a187c5067234d431e858b0b4e2c0c2538433815a10ca69ac25905a6039c07f817302ea0ce41a185fd161612c4315858f0a662b4c2d8810a985313cc1a1850f22c92ab606c8aab82460262523c1730cae19545838d1b16110a660b9825901ce13cc1a182990cae14be2bc8b06853309640b980e70bbe05e44f480ab05a605a40ba8b8f06521d0c3628299153e14bc382c34f160514be253842e84b3177c19f817902e605a40ba8339068629744ee82ff0a5e2ab431e858b1556168c2d08a83154e0b3c14980af08b630a45f38a691a362aa411587130d5e1c1406c8259001605fc5234be7801a089c5f380d897a300f404c4aab82ea0d0c279852f155a177c555829b08ba2f448b28aa91a5334b468f856d1a4d2f460ba8aab0caa0ce431e858b02e6297417f817913ba05a427983430a0217842bc87ad155208ac5c782d1059e29cc54185b10a2514be0b9817514ba0bfc0bc89dd0bbe13cc16a8bd1155614bc2808d2908ba0a6c3298175067e05a419c8b8f0f5a17842c5858f04c62a0a297c29b0ca605d40bc89dd02d213cc1a19165155208ac5c7832914ca1acc3e2817501fe05cc29786290c5a16342548aa71a470d3c54f452f82ea0d0c279916515521f140bc89dd07f6117414d865310f205cc52e80ff02d214c42978a9f1a4618ac270858d0b1e051c0a18769148a035435190fa9a4705d42528d229a5f13cc1a185789a53088c1158a73188a2aa2691c34f154d2f4616a86530c4205cc0ba8a5d05fe05e44ee85df01fe13bc19f816909e60d0c30c867b1af62f448b285f70bf235bc55485b30b1615b411586470f961f4c8c18b8f0c560a4c2528a8317bf16945534bd181fe05d40bc89dd06ee3144006851114d12a5e0bc817313ca08ac5734a2182e605d457480e9152d04260b981750211283e0b9817502ee283c0748a1c9433291409180d4940f2aac0738b088bfb039c2568b0a8bbf05cc0ba81771442039c50a41cf8caa0a6c22e8bdf0bbd03fe19c85fb0c76)))) (q (q (q (ReplayFast.packedGroup 6 0x2d520c1c14b024a03940bc89fb029203fc29684ef067e05a469a8183185e17e428086ad0a162f4a0c1c1491a6a052c09280e502f227ec0bb8a3902e62b9407f852d02d205d433d865115c62f4c1158127171e135c22d87c5179e18bc2d08bd682970494072817913f605dc51c817315ca052407f852d02d205d4193829b0526281c5d0867b0986052c2d185a5021e2f3c256845b015a18bc3c987c30082010c3ac8b55153e0fec2a58bd2829705dc51c829b140e0a3c5268297163e0c944b580ff09de0cfc19c875b0c822f4c31c814b021d049607f83390b1604945eb86390a4a25ac094c58909fd04960928a070b1a2f3c1a78128824b162c0bc89fb024a2d54111814b17a613bc19f81828253162c0bc89fb024a2d54111814b17a613bc19f8bc50252281c0c1c50b0bf104a60bc89fb07f204945aa80410446162c19f83390b1e2e84134817f228904962c5817913f613bc19f83390252043c092822704562c7c5e9875b140e163c8c78ba0824b04a408784ad02f227ec0b98ae501fe14b427484f302962f4c2a58bc507f2010c0c186790e6a02541d6806100ce04920c1c17913f603fc094810f02962f4c2a58bc5008605dc51c833f06721b0c6b48ba104d207bc635414b8ca605e44fd8177147205cc572814901fe14b4277833f02d2052c1fd8a070bf234d42808ba30f1e1e445328b090a762c7a094c0e502f227ec0bb8a3901fe15242a68bd3178a010c25581290d8604cc0c180ab1741060e19f833904c504a60bc89fb07f608ac07f852d09d213cc33c8735175e29141d6857100c20f2c092c37d07d22f32072c14902e62b94072817913f605dc51c80ff06420c8c16e812905b204941708b5517422f5c2a48bd30b3a00340c18b1f0b162e6a2cec17913f60fec0bb8a3901fe14b4277809917e2299422d845d0f1e2f3c50385750a0233520c1cb5501fe150c5d0817913f605dc51c896b12da003458f866d03161b6c0c184ff0b3a33da4e4c62f07f22722356c22b07f61ab23d2c5471a191d0e1fd87a5174518a61fc80430e2e1ccc1d6443182e605d40a480ff0c3a18a437780e90cf612d4328817913ca1284507858b02d216842d18ae1159e116c056829308611bbe0a48629141e03fc30e858b0a5a05e40b9816902ea276452984b70cf6194458785a10b462a44540849b08b60a4c0578431997611e465584310a4e1bbc3a1914718b21ad438b809101b12c3e0b9817514a60c3425b817913b213bc19f81091a1a127c31387b90f821f1c5d786490b6617dc2808ba314b3142c54a462981fe18742c581490a5a13bc19f817902e605d407780f513aa19ec30384b50602296453182d50c521ee43e087c7175e19242d985f70a022e8c586c50b14bd29660b9817702ea28242d085a314b2293c583c0af19752aa60b981751552039c5834ae395c62bb2584c00d052e02640948b8e95db13bc19f850b0bed2bae6288c4f0c7e3122571c4f30686178c2bd4a078292281c5ea410f829205cc0ba810e95970c043244aada1f61a6c32f4a5181ce2a0a503c17302ea281a526c14902e605d45d48ad501d22a1a50cc7550b311f4e019839e8f4f161c225842a8f1708ac2b8476b84560fec3d3461b88ba186a2e0c63f0b811d1629386ef80660ee41cf46938e8e1af2312c49f0c0612022ecc5e30a25137631f8623139507f60fe86030c022c320fecaed15c905260b981750232334a07fc17302ea046466985d902ea05240fe80f502f205cc07789d51a5e297c1fd822b0cae05dc50480ff0672137431e8a63093e0b5433d8619060235ec2988a550c4a116c315c34f14b118960b9817702ea282427781690e2a1c643e3828f053619245288a610b66305226ec5d902ea05240fe80f502f205cc07789d51a5e297c1fd822b0cae05dc50480ff02d2162c3128a63093e0b5431587c30eb2116c22e8a5914c21694527867b05261372312c58b0bb205d40a481fd01ea05e40b980ef13aa34bc52f83fb0cae05dc50481690c4a168c2d38a6114b20a6c22e849b0e8a453c2f085011a51189619c863b0bb205d40a481fd01ea05e40b980ef13aa34bc52f822b0cae05dc50480ff02d213cc1a18331149e0b3c149867b16520c042948329171e29943e9864b0abe29341088061148a00f41e181f914aa011408545d9829209660ba81730d2507f60bc817309e60d0c12c89e503fa0fec2bc8ae683fb13cc1a185790292283c0fe8a2108ba05a40b9817504b2294c2508b090cf612d43ac878f01da05e44f2889715ce19b42ec8559171917660b9817904b227940a48a0f02ea294c0fe8a2108ba2c2425081690cf612d4573875901da225c07f83390bb218ec8688b288bb305cc0ba867b021218642ec856d1afd16c635a82df155907f6584817304b205240ba86250b6207f4349c4b50cf516c60b9825902ea294c0a48a0f09de0cfc22d845715c22b8c33d85b1152e1bbc34985f70bf233542e385a1159e2b5408482db01560a4c183878a8d2716c454b817315ce18940bc89e506860cc42808511156e003414b80990d262994375878f037615cc0c9855f041a2b1a377c17302f227940ba8a5300860d3c56f45b189e60d0c2d8462582e605e44f284f306860fec31241fd829205cc0ba825914a612840b484f306861d6438b87c30dde44648a381fd0c4b2b9c2d8c50b22c9) (ReplayFast.packedGroup 6 0x49c1fc83fb15be2b9c2a585470216186402083c118f5050e0a480e502e605d433d8127096a294c25080d3141e117432a80ff0a5a05a419c87590f8612c408486390a4a162430f4127867217ec31c8d0c821f16c427040d381ca0524277817301a603a40778ae9021e14ec08780e50292034c074817301de2ba42798343024e2a5c286857a824f162c069814901ca03bc074817315d210c408482e1094203fc296862f0f822ebc3dc87c702ea19ec68684b5021e05e44f284ef067e050c18e86490b6617dc280850d024e15d457341438b16034c0a480e501de03a40b98ae90862042417084a101fe14b431787c502ea19ec328810f02d22e3c0a183071499050e328817302d20d0c1988b8f0616078c563410f81ca052406980e902e603bc5748177143a05e44f284a101fe14b40ba8ab7001a043c2c5861d086219ec0848d0d05c218bc3df86af0eea2b842d28acf015632ea087c14901ca034c077817702e603a450e817913ca00341138ae9112a03fc29684ef067e05d42fa85f9024e043c04c80410086042c56f854d0a8a13fc08485c50b8616140fe8b931995043e0b9817913ca0cfc27785f9024e14041138a650f1e15d4087412787f6043e2858ae681a703940a480ff0a5a13bc19f817902ea049c37785f9028e043c50789d901a6050c1fd8a58828705e40ba89d914ce00341138143012d034e0bc817513b2299c0068227052e05cc529833f09de17e4280852d02d20ce409f81450a162a5432b8ba30d5a1e3c3c886b30dda034c0de817f04aa09a4540414382f205d44ec8a67044e0cfc27785f90a0229943c7857514b1043e19f84ef01ca1bbc2fc8501021e16cc0a4817302ea03d40a18b0d02e605d40a480e501ea05e44ea80ff0a5a2e8c3c287c70cf6181c56541478292039409384ef0dde14ea0a1c0e504b20522093c17302ea288407a8a60821f0394277833f0dde17d2072c0e5021e05240ba8a9302f227741158127155104ae09f814715f2035a093c17502f227741138a69024b13cc1a1814a821f05cc0ba80e5021e018452e817913ba019453f834306620842087c17501ca2a4c0a4817314ba03c443c810f0cf61814337410f82ea0394549814902e629740788177142a05e44ee8879024a0034534866d0db6043c16882cf14e60614541818b19d1043e0bb817501ca2854087817913ba04940068a69024e281c14d8655152605240b98a5d01e221e433682ff02d21c3c38987c7229e04ac07f817501ca2a4c0b98a5d05fe05dc50a8149067e05a4198867b1916130c5ee8142825705dc0ba80e5142a29a40938a07053611743b88a9302e6297417f887902920ce431c858b0bc219ec261864b0ab2141a093c17702ea039450a80ff09de14ec30e85a30b422a0c5838aa6824b043c095817501ca2a4c0b98a5d05fe05e44ee80ff09de0cfc0b4809714ca04940c18a070bea049c33a861d150630d41678328830705d40bc80e513ba04ac0b98a5d02ee285419f8331171602f40a1c281151504960ba817901ca277409580970d1e1f1c5328a9302e6297417f8177142a05242d98125140e2e2c0a186490cf50496087817501ca2a4c0b98a5d05fe05a4093818306520b3c092418382ea05240b984da824f05dc0ba80e5142a0a4c092c1271505043e0ba80e5021e04942528aa702e605242548d22824b043c0c1817302ea052408780e5024a2a4a0c1c17501ca2a4c16a8653025605cc52e82ff02ee28540a480ff0a5a13bc19f81690c5a1ee43e187c50f8e2e3c14d8293140e2a0c33d84c30c921d642d9845b17be17d2095c17501ca2a4c0b98a5d05fe05dc50a817913ba21dc0a480ff0a5a13bc0b484df09b20fe41fd8a9f1552152c29f8547021e29d4095862d0f8a2e3c14b828f053629a45458a070a1a28da095c14902e605d4092c6010cf503960a480e50256060c297812483c7067c106418382f205cc0a480e501ce27a407f81750cae194c5548b0b0a8e1524578805f0086309a095c17902e6052407280e713d208ac55480ff02ea088c0858549021e18640fe8d3e824b05cc0a480e501ce0b4c2ef816902ea0ce409284d309ae116c22e8b03140e2f9c33d8b8f155617ec68985a10c7104960b9814901ca039c2ef80ff0a5a05d4092828f05360a4c56d8a0715a619ec093810f0bfa344c25887c30f721f1c09584bb160a171c5768643155104ae0bc81730292039407389e902d21d641fd8649155216cc576412781fe13bc19c86750b46322c31c412582f205cc0a480e501ce27a416985df02d205d43389161175e049c523812502561c6425584a70e0a2a7a095c14901ca039c0b98abb01fe14b42798343025615c4554814b8a1e15ea095c06102e6052407280e709d205d427983cf15fa0fac1ae8b05097619ea092c16901ca0b4c8b08127171e1f14338867902f205cc0a480e713d203fc2968175024a025426880410086042c54f854d021e07f4316412782f205cc0a480e501ce27a416980ff0a5a05d41fc83fb153e2aa42a5810b0082078a092c6710e3219e4095809481cb05dc51c8183140e117432a814b01ca05e44fd817315ca05240b48175024a2f4c6148126824b05cc572814902ea30a40bb8a390306281c22e814b024a03940bc89fb01fe05a42798343064214042bd43218caa14b43c685e117ae1eb42a48b8f0446)) (q (ReplayFast.packedGroup 6 0x3efc28c8fb681c3110407045098ba614223c6c34b16311e2e12784d68ed706c43b54785834e0a7c0d147758136007a3b6c1a919591dae138819a8eb7068c0d3829f03b91d463a885170a3a404a3a8d0110a32405a3a5c1b1155d1d0e13a89f88e6b094c05b47198e021eda389c1b9096319b425847058dba2aba377c46701b51b26195832f0d6707d45b146ad8cc6007a348d0470cff145c82443cf8006095c1e7467b8632058a33ac23703e9198e23880dc8c9f131c24c4643805a3a02320c239047e016a316c2a90bf1015e0ba817900ad18ae17182608c533a8c313c51b1d4d0e0e0b583828c3b45b402e461b8f362cba30cc72506b1181618782648bfb09d473845e18c9e016a2cfc30f0b3d177e2ef85e1149e03bc56945e181ea29422efca81174203a456745cf85ce45ca2e3c44308d2109a2e2cea30a3e3aa22e1c3a118f21a422d8d1250582167e18881a68b3b2e7456680bf1461152e26481608a8b3a8c75083c71d5114fe29f8ad1017a28ca2a1c2a101b914fe06180c1143514ee02c82f100b514be1288ece83e32f2436c41eb83e207ac13244df8dba1c0426944db84a2134a26bc6db0dfe134e0c381a9196a091225bc2ad0bf112c636d8186894b06c425244ad805a0002252c277033630dc597447b87422c4c1ce4477892207f436483a088cb1cbc1c3443384a230ea218ca3d07410fe6119820a879f02e48bf812103be01721d3c1710c510e960b7861a870719443d4435582de2f721a4c51f0f910d060158bb2864f11b41d243258a2e296a191c0310681073e0b781ce864300cc685431f86c2281218ecb2707390c2e0158bc281ff08ac07f40d3843e034a16ec34b00010b561da8c3085a705ec62f429386962d9212cc3fb0f1507662938cbc83af076419e81d684ab00cc62541fd8a5219fa0f1c02d0cc506162948348830712b42584169862a1d2a0a5c31719dd05261788cea828700dc603414188de14ea095c2af06a9049e23285ce824b0abc1d3410f84a2093c7344109865e0cf413e40ff87f6025453b878a81ef11041ac40ed845a082a072c1ef0319034e2b08572812705cc0ba81490cf6034c0a480e5012603bc0b9817702ea03d4504829b08ba05e44ea865501fe14b40b48607096a0c040768a63093e0b5431687c30f8a1d645c783f907f6088c52a8a5f0a96042a076c09301ca0524077817302ea03d4076849d093618ac52a40ed81fe0524072809301de03d40768301096a181c069817302ee05d4504845d10ae03dc32a81690e2a1f1c3a3864b08f603ce28f866e81db05d40bc817313aa0fe41fd8a550a8e297a049c0e502e605d40a480ff024a187404980e9112a19ec25a817913ca12842c580d3141e117432a852d02d203b41d183f9008618a43ac84790f8631ec313805f0b0604242a184fe81db03940a4809301d205cc0ba80ff024a225433d84b502f2279407684a10b16034c507829b08ba19542968adf01e6043c2a5853f02160b7402089ff01562b3c37884ff0b3e2b82087c17302f227940b48ae7152e0fec08740f382e62b7c44b817913ca1174006866d02561e8c1a791470865024e0728175063e03940a4817302ea294c0bc89d9141e049c07988690cda003407f81250cf60c3425b858b01a60a6c22e86550a5a05a4049812b0f561eb43ac8b8f07f20fec5478a950a96151c53a412b8ee20a6c22e865502d2178428385590ed5024e0ba817913b205240728a0f024e05cc52980ff096e034c22e86550a5a05a4115822301262a5453687590a921f0c084876d0295049e0b98175029203fc092867b01ca294c25b817913b2162c0698a0f0536117432a852d02d2049c0a08a9502560c8c1118a6d0a96152454789c9021104ae0ba8169141e05e44ec817314a612dc0a08a95061a04ac1fc81430f4a2a3a0a0c22b07f604aa093c14901fe049430e80e508ee34fa092c0d302920394507829b08ba195407f817902d205d409384b701d227640928a9504560fec0c18a6d028204ac24f849d02121534547414182ea03940a4812701d2060c536817913b2049454a83fb10d212dc07980d3141e117432a80ff0a5a05a40a081090a9a2a3c24e87510e6a0eac1c1866e828303940a4812701d205d4507817913b20034533800b030629b40928a9507f608ac25b80d30536117432a80ff0a5a0cfc0b48343093e1d0c27081410a022e3c0ee82db03162a020c1c14901ca060c09380e902ea0c7a0c1c17902ea03940a4812701d227640928a9507f608ac25b80d3141e0a6c22e865502d21d640a0832905ae052e0ba80e5029203a443480f3028f19b40a2c6ff048d0506069814901ca283c22e817902ea049c07489d9024a2a541fd8655096e05a427082df01fe14b43a185010536051c533822b028a0c24182809714f229340058b88824b03940a4812701d205d40a0812514cd050607f814901ca03a40a5817902ea276425b80d3141e0a6c22e865502e605a40a383f9151e151c08481410bfe19ea0a0c0e902ea05e44ec8169141e12dc0a5814707f22a3c2a381090a9629d400682270a5a050c31681410f7e1abc06b414b82ea127c24e81090a8e2a3a0a3c00d044e04ae09584e105be025a0a1c17902ea2764296816909b20fe4547854b0a8e29d40848b8f0f8a18b2093c14901ca03fc0bc817302ea2794529867b0286) (ReplayFast.packedGroup 6 0x2b5a6b5c17902ea0ce41a181f503e635ac02c80051add2c5e1018d0095af05e40bb8a2f13ee003458b4a1f827e05cc50f8ad69ae705e40ba800300b135be0188d6d0a4a35bc27f4d71878e0f2c6464d6f8b1235b627484991acd35ae19c834303ea0f040f94d6986960d346a34ce5837206d46724d6781260ce419882c29acb11d415880929ac3344419f817306720d0c19881771a5a34046438cc30a3e0f2c101830b145e02fc5644d578582024a316c46f02820d94316818e9a9b0d9c1b281da9a970aac0964d4388da036a69dc46f0c5934d669180dc8dd31ba41ac4d2f801a377a694c1a5045e069a691c46708da109a68dce991d3a0f1c74b4d13831616ba686c46104cd1d261bf849d0e2e1d242404d0b80ea32f267cc033001133be0be827c905f20bc0044ceb846e07ca66ac8950011332e2048051078532f60d1827c98a3103c6284b9385da097a582c23519f1261e1358cbd160a3304651824f19ce261c0c78cfd03522e4c35486e503350136178804d02712c161358b04997b09ac1258b05994605bc0b68b05016532ee176813a996b1a6c5d046058612054a2cec29d0c0914fe29f859c833306bc0cc818699170e2c24c49fb80fa27ec0404c7b859e0a4262fc40f0af50a46148870e98b30cdc8b94c51847e028a627c5830851312e12286fb218603da624c46f0be131162c085af0b5211bc15485f69877154c2a782f30c7130d62c18439084d06de0db8186924f249c61a4c3788c2131413342b7856e016261ac17d000e13f467f8c271863001c27e8426985f118c21349278872249a614c2e304bd2b8e51e82cb0741249e0be8ae302f63fac811825119fe13f4003800509f6309c1a78411073e0b2c0a6901b125224bc1bf8926984f0d4451e842895c713f40038ae3084d309615c902695c70d3c0be902309fa309c37c8c2504d617445714c27885a05f40bd8feb2046094427d90eb0eaa06242cc81df0c42155480f8537029a249a612c17d02f62f647f54c1987620e7260ac11509920472603c17d001101b609f806c86ab0c141aa4a75869a29d252ac34d14a92fc61a5866c895b0d342564be786960d5a5efc17d225d1cfe0be873e95eb0df457a44778a5211da5eeca3d06a12f5e294905494b3146c52c46438056190a069c3f301a50b5629382d4892f00e424b47b780721eda246c48d07412f560148ea4964f0644593818c97a70b941604bcf8c6218525e6c5171d4d2ca61388b2881e3102c62240cb81e21aac0654bc982fa2f1e2949168978b132c2e84bc382fa2e7a5ddc3dd06bd10c601b8430976718c489d46f7a2be1bdc588461d800618725d8cf110a2e3c3a24bc529092d1ede29487b68f3716bc2d4824b0ba609143cd85be97471c1c15d4ba182da2e82082c24b048604125d0c16f01692e760c781910382079a13dc27b0412069a5cdd0470a4e410a5c9c16b02de03125c5c23d0af12a4e28b8e568f6b15fc2f185a88c1343843da8247152618225c1c519208d2dd6827852120852d96827851d20912d56318854e95eb2bd42908fe496a7148485c4b2f804e387a30ec745077207bc30e81fa8e33147c7b7460b8e32182a594c1fb01ca2c9e12581a921ed2c8e14f827e963f18c42d74b1987b60d7a589c27322052c3e8639102961b008c70c4b0b819a0322584d0270a3a4082583c51d1bd12c164ee82449607416c28e905495fb2bf4290851f21692bf6852851d213d2be615c906c95eb147c28e8fd495e30f54576c3db04cd1166003845895d314747ba4ae795ce148428e8f8695cf3e3428f8f9695cb3dbc28f8f6895c73d6413a9024952f09d454b41f183e21eaa570c4df0ed12b4e014813f15a619a256fc5a905de097a083c517020d2b6e2e98bb095a71aa40654ab793622ada083c56d020d2b362bf8acc95a314445d24acf8a3241ca566c5e30b592b2e2f185c8958f11e41c34abb838a2ab40d2818f031a2b6419884f3067e098c62285d905012ade57a8d61038616f40d2818f045a0c545bc8264955b30940e2818f16a60632082c1050335033e5bc80ce95571b841388bdb1642066a554c5af0b5216561548594954f16542d64a9f8a36416a54bcf4704e23eba549c62115252a5615c9000825314a40944a93849616ba548c253200929860d88a60951f06c43d54a8b84e20afa541c2e304c52a061388bba94ff094c5ed4a798a2e457a1dfc3bf04cd29d628f8768816f033405b4a6981523f02533ca5920a528de28d8a3694cb06e43d54a638cda1e2a530d0c716390f661f083d904cd297e22683e106bd29765578eea94b70cbc0fa4a598a3e419a52ac51f09ed125e24b839e874f12ac1d34a53862a082a218c143086129461389102949f0ae48274a4d862633ba08cc1670231170613a85c088632e0c1ee843106bd291e15185f8947302a479b4a378a2e4152519c0a91f9d28c60548eee944302a47a04a1d82da05bc0594a1b81d6091a507c0a91dd5281e1278f0a940b2c8c07b49fb899e058a4fcc76b03621b7c87587aa93d302a47d449e5804a095c55649dd8d361be23e1c70d0f85276612884d6939309441278f1290f3407c0f08e2890ef10cc87c876a8f9306bc36bc6d70f551efe2b681b516ea141a3dcc5170cdd1ede24b83a08f5b0f347dc47ab849e061a3d4c24f04e21e960d786d7030d1e8e014866e8f27))) (q (q (ReplayFast.packedGroup 6 0xb021a1c58908450cfe04184ef09d2050c227915d000e162427989d714dd050e19c83311aae13a43b18143093216241b284ff02860cc4041833f05020d9c661834302f600140be868922b61c9c02b89d113e209c445e414389220cc4041814302ea05e43dd833f05020d9c66183430422069c6438cff13ce09c44f98b7d18d6022457547638662020c19f828119861d8c0a18395072233cc1a881a70822321c4d88cfe8ec70cc4041833f0502330c2748173067213cc0bb84990a4a1c9c4f183c306a2300c208836504c6064429f8763049e276a4f1c7270662020c19f8281198613a42798057005e2b141f481a716ae321c13889f693a3292c61f4855946e299a3c0c3b50a4e153a3b1c34309e6459419f817506720cc46788ccd19da33d467b8c9d18c215b4129812315091a26661817302ea05dc4328817017a21520cfc7f5032a1fba041c19f067e0cc4041827d06861a243b1820d15391d8e3c087628d13161c3444781869605d40bc87bb15f6321c6358cd313a203e23b1c33f066209f46618beb13d5067e19f8331010609f42c3819f0d13112c2e8419f97da28ba041c17d0b0e13fc0bc817506720d0c19882c10126020c3dd852707220e540fc8aef0ec5020e19c83310582024c5f7847502fa161c27f8515198613a419f817309e605dc3938083033e278402b8ac5005e0e8c0d38cbd07d206a46208d69000219843978683070e323c6218c390f02003a0cfc17d06720cc416080930b0e13fc6b6852509e60f0c39384ef067e0d44601842d0822098c8aa81910bf20d946b48cd3067e0ce41a1833118d633a469989e5194d020e0be858709fe35b4292872706720cc4160809309e6020c001841900ae0f0c1a8408389d205f46b684f302ee05e41b383e3003e161c27f852506720cc4160809302e6301c34483c300760d446018083082205040cf89e28d1313a4279836707c60ce419882c101262fbc4f08ac50d120d3c0d3915d04d610f45698c8d191e0d2464a4ad39ad2330c5698cd296af0cfc19c834306623402599ca5907092c5e0128c6a94530e1c2908d3e9423145c27b4a0b8a3213da4e7c047139d1ae60bc817502ee03ec5058045139903e666186690d7203e24f0c17902ea27824e8c123194903ee0ba8177142205e40bb8a290082274207cc13f01f2359407d4aef806e303254ec03702f205cc03e49fd82f205d44fe8b5700822a7207dc13f01f619923b1c2110ec52aee0548aba958b1c9c1a18331042200bc02b468982f205cc017807e809301243448664957705cc0ba84930072045a50fc72722ad278e2c285cc936309c44f189b10406337a4f1c17902e609c450f813f136201a44f146f78a2e1bda3d8c0270a361ec254dc0250cd929ee340865e93e327c463246fd833a1bf41ac4a7986ee075252bc1f90319292e5258ce51a0d292e0d781b519d927de4d889e7962e34b24d8c17902e62b123b1cc8718d605e40b981751362279c3b18b33008229ea3b1c06500d22bba088c3390662124404982c102221d8a4f7c0350ec527ae6468d0309d205e40b984f306860cc46a9821307d6080c56249e18e4e017a4edc2511965044619c8331022107c612781f08c330d2c30c49d7a24e0f0a4eac1af096119ae33590be8c33000430c49b182f205cc4d889db13aa011c4f0806b13d527560bc817302ea275c03589d493b705cc0ba804500ce010c52549b18efa010c52b477d82f205d44f7804713b51c9e1a1833109d213cc39383e30efa08444fb8d6b136213bc5ac477d98fa35ac0bc817306720d0c03f8035005e35b40fc85851a991c9e4fb8c7d1ad605ec0ef833906860cc42c38d17069a1c9c16082c31a9a07e46578d7307462aec689472798fa161c6b580930e4e145454d472786ca13a42798c7d08960d7c1f483c508ea345c5f783890e4e1df42c38d6b02f205cc6558d6d1a9a3204001807d03fe34b46938a791a3d344e6968d270eee347a655cd6b02f613a4279918107d131f66b5817b18fa32ac8c08d6c9957162463e8d6b06720d0c655858913ee31f46b5833f02e60ce419881770ec60b0464080931ade0a0420e84190c1e0694689818b198614fc6998253194932ae0178d78990305ec19c8343219a35e261ccc43019a32aa608cc81182230e26aec441156131f619f8331050227dc1a183310422069a608cbc118f92b5e2ea84e693ef27dc56b8021145f28bc6084ac99592351c6b88d5295930f241e68d5c945f0d0c198820d09d213cc1f1817302ee345c6968d1119860f2458b8a2f159202fc5584c1182f205cc27484f307c60d0c198820d182129f608b82c094af05cc0ba8a7d00ca295a4fbcad71ad613a419f817902ea0ce4279834306620f8c1068c0d1ac207bc68b8d2d1a0234446438c6b0a3e35c41018a7d13ee010c5bd4d6186720d0c0fc817902ea01641d184e909e62b5c1f18c0d066208346b08d1696e716246a64ad795ae34b2562cb7313e6019c5624ad79afa2b5c6bd8035190d1d8e0b9817506720cc43b14d7d95ae0d0c198820d1ad613a40bc817306720b0404984990b1235340fc8c87005e01f26bdc343066208340bc817300fa321a6bcc1f91a9b149454d4ad7867e0d0c6a6836715ad35be54d8d6a962f0cfc19c834306622c5a56bc4e909e601841f483430662083419f83391a2e30fc68083cb0406) (ReplayFast.packedGroup 6 0xbec5f24afb8ffe1fd40bd8335067a0cb420281e906f60f041af857d03ea2b1426688090fd642ec3f1865704520b5c3f7835580d60d52578c7f109fa05ec0f987eb0302090c3fb82c105861edc57887fb080a0d3c58f83c295e31fac0be817b07462ecc2be88090a6a402c0da8fec95df2a745754aed86fe1892575ca2f0bce17b415682a905460a2419a8afb0b422bc40bd8aed15d62bbc4a480af1b3e06c46cd4aed82fa24843f8892915da24ac1fa82271bae367422d8275015a035c43186b1027619e45e84afb89fa10e42d74af1917a22ec575c17b15de09cc5758dc895df05f40bd8dc1049e3672576c17b124222ec4e7827303623722575c24f04e6368a4e7c17d139d2b8e0d88d9c95bf0ae46f44ad384e209cc7714ac981563b6a562c1e902fa00145444abb86be0dea556c8bd0182231a54fca9f129602f44504a9f817e03044484873815e02ac4394a9d945e17b42f7817d000a0cf4196840d03d202941bd835f15131334542c20d010928be21c8a2e94e3462c317481782f600f40f9813b1046011c40b4a2f8bde0abc1568a2e94cf207c0ca8824949706544934a3d91b6013c4324a2f803e1034516c9f303d1287e19a8a1f080a11bc0f482ad05460abc19e832d189218f42e8844d099613341bd820d078228a600f80850d2d287e2cd8c490b0a18e24d8c17d16451df625e84c31355171e0038005029e0c443be42b782fa01fc0428231062208320a3c0050b8e41344fe8147087a0a1430c8027005638ec75682b703d213345c289b0856f1394227414789fa001c002842b028e0ffc202840d143e009c015802d1c763ab415b8fbc943f171c8268be7078e41c20a3c9fd02f63ffc78a824f069a07a4165848920ee3ef415c802d028d27f627e800713f9171e27e800713e2287c2e381e8943f0dac4d8cde702f63ffc78a824f124e05f41418f7304e2033449089b1105928561278f149427053449449fd88d230ba4fbc3c106a127ce27e8007084e131421449f189fa001c223835f098e10aa4e0c17d02f6002c00688bb0a22075a4cec0b1015e205a1d9c00509f60ecc1ce840300b124e64e0899d0b2224e24f7c4fd02f605341538ade93d7001c002896b01d23352247c007000a056408b8085022a123c18889e785d20b0a33ac9790ace23fa172c00502f607dc172867485a714b40f083a905a519d633a805893cb05ec17281f28a930bcc0bd8549047207d24f1c17d045a08324f0c9d71f35276e0bd8b9293af387c0f08fb6803b00748ad49d38082010c46f474989660fc43a4487f90fe14dc43549d182fa3b841388f04939f37441398dfe843f087c5df40978456025a4d8c2a701bd1eee00384fe8efb045c17382c28ec714745db472785ea45ca35cc6b91b8e094c6cd46b984a2093c6d0464f8c9e10aa35bc5830d1310e402b45c38b12449a2cecb77153e2bf2279c5290861015e2138057184d033e02b80ce89df015c68644e980ae170a23dc057186d11de02b859c8877015c57143e980ae1ada1f2c05717390efe02b83be87b3015c556438980ae2bc21c2c05708f50cfe02b83d88677015c23b41eb80ae07aa19cc05708750c8602b83208667015c5c341e780ae079a198c057172d0c8e02b8a3c863f015c5ee431d80ae0c7a185c05706390b2e02b833a857b015c15e42c980ae0cca142c0570595099e02b82c884cb015c14241e980ae099a0bcc05704c905de015800082eb015c576417387ba13c2088c053199d024e0f4823d0319020e01b82d480af015c0ba81790616015c04980391a2e020c28f8d2c8107015c0498035190e0cc41a680010e5e020c1d18385079634b2049c05702e605d44ef80830222024c198834b00021cbc1d18d6708ea28a468b40fb8a4a2f7a049c05702e605d404984750645020e0418c8718d603ec0418057157613a4279872707ca2b2419c40fb98d60d9c61f8353012611d419f87270712330c04480fb019a329207dc17902ee03ec4e786b88713020c643433f80ae125c6b3433982ea27f43be8045008629c2198cbef00ae05cc0ba8021064702a408b430b8f76287a049c0931a2213a4279808302220fa460e40938126044655d80568127024c02b817302ea044401a89de828719b437f8c7e82231c9c049805702860d346b48367015212540884143812634445fb805719860d9c0a18c1104ea32642258c9e8287345c6368d2c8223330c61c81108127020c68880931a2d044602b84ef09d205e40b9817509e605dc1918a1513a628b40208c6e81270ce419881110586024a088cbf7069a00043978d3f0a420e241c383c507460d7c2088350810727bc02bc057010635b207cca131511020e0418d39028634446618cd3088218640ba81791809015e08881431ad20cfc4f083a30782015c18580f9191e324c016851b0cdd03e618581431ad2020c662872f01f2358c6aa8d770792146c88640f99986050c6b4830b005219b437f80f9198a1cbc39286891a8e353c28d838701de31fa344c0f719850c2e0a180831986338466b8cd919ba320c220851b0615015e017872700ad0cfe0a1808319861a2419f8ce119ae33642208ab1078e337a19fc1431ad21a2466187630cd21a7c33090c301060cfc21c842d0e4e03dc63b8d83196e279487d8cfb049606423b1c1431a211a2658b8cd2867f0cfc04983390662)) (q (ReplayFast.packedGroup 6 0x14041448335105a25140de807505b50b66114822111d506f60bd8921129e23ec11480d30f1e1e4436286ed037a060446d81f300a600f451e894305b202ac255813283771404254835502fa0a8c144833d065a126c4a2850b129e08a40dd86eb0f12034c10688fa893717a4254837709351ae6483898d0abe265224dc17d0935067e2f484a9044605f40bd82ad05520a8c157801f033e0dfc490849b893636a20cfc833033d18be0be849a833f0d5415190bb033e0a8c1aa90bb0f820abc156801f0952088c0bd82a90c5e248447d80691b3209446c7462f82f61ae431747c1928a065448344a98a5e0d5411182ad05460abc005846f03d2205c3e0882d106e1f6c254850b108a20cc85d8a67100520ce0be8005067a0cb4411c20d0101200e0be90bb0bd615840348e9c8f8314bc23781e9102e1f040058355044605f415182af001a1fd43ff84a90bd2142c4048823099a200c40987e32176157405e85eb032a3d82411c00d0fea05ec40280c1044e16ec40944a9895217c2226c44d06bd0b6e0be8005067a0cb454242cf859e0b6c4ba4817867a14bc00580a502fa00141968a8509fa001c266880f899210aa3e0c00b0a5e0d5411182a905460abc19e882913821fc4052846f03d21f04407850b1261203e4948829124205f419e832d100624b40608b0111ee06542b08f60900705f4002833d065a2a223e0c46f0be2297c1bd452f8a5e0abc15482ad0bda1f14151892106aa05f419e832d081a0834317c7f1125205f400288f7010206540348d908bdf0cb410645ed881a007a2f5c825001a1fba2f3d03303723fba297c2af055a0d5419e832d02fa083415185e70a5e249a2f3c82d001a10343fa452f94ce0654006840d0fdd0dfe6ea82511b810d56111817d02f60ab415482a3055e0cf419688bb0a5e0dfc1aa88c30bce13942f68331041a22e446885670f8237122f3c2ad06aa0dfc111846f0be20abc40f82a911760a8c45e817b03d2142c2f788cb1186207c45e817d02f6133446888850aba02f47b08273044d0d5623782a9055a22ec11182a3055e0ffc1aa437f8a5e0aa415688bb055e088c0bd82a30bd60dfc1aa84030bcd0dfe2f5862f055e0ab420681e9118617a415488bb103e0a8c45e822309fa05f400284fb02f623442e884cd098a22141d088c9017a200c1bf88c1143e0d3c4678615118a17fc0578ee490073e241288f4e8f8b088c0bd86b88f830944700462f855a14bc15488bb044605ec15785e7803e1ae2297c2ad055222ec111833d065a179c1ff840d0816232c3f388c302fa00140bd88d10aba083445c808100d214bc74845ed903e22f40bd85ee8bcf0aa415688bb055e207c15188bd044605ec2f385ed0bdf231c55682270b7623422f6c46f0446179c2f882ad055e0a8c15488bb06aa230c0f4881f117a05f4266888511a202f428588cb0aba3e541398f608bcf0abc15182ad04460aa445d846f06aa07a400585e909532aec226837a86ab07a427e8bc5103e22f40bd81e9099e132c4688a9f118e16ec113cf5504a23e62111c2ad05460abc2f785e70446089c1aa88bd103e0ffc0f484cf09962a7c46385bb1ee5128e1ff81e886ab088c51785e70bda17bc15182af067a0ffc1aa449b84ea09c46eb435583d2133c265849b105a206c41f80c306a9126e0f484cb099e2a7c1aa849b001a1fd41bd83e10149126e0be817b093636ba1aac17d02f60d544e7849b9b4e06c46d4435582fa05ec1aa8f4b03723d721aac1af06a9089e1118a2f0bda17bc15682a3055e234411381e910a225641bd84cf116205f419e832d07c20834052891d10260654032800d1b21089e1ff8223855a088c11388c3097e2342113c2230bde12bc0f482af044e126c2068aea893700341c184bf081a204a1c1c40d0ffd0d560da8273201d089e41b84bf10a1088e1578223153a20dc3ed83f5044e20cc15484fd06aa0d3c2d74355855e088c54e88370fb60fd411388330bde16842028a2c844f0abc156881f055220a4151882d0b1600140bd8335067a0cb41d182270b4220ec40b83551046016c0c0813b133a384a1aac007000a05ec0fa86310586090c41742278fb6089c0b8817b05120cd419e884d0ca60b6c2548355104607d40f9852d007a18bc3e087c50cf22e3c04a830300c242ec41243558746001427d817b03be0604022853700b615547134223953a28bc2f385ed0bde162c0be817b055a0aa41518289066a0cf440188bd1176230c3f383f506aa07cc45a82d704460e0c460804509361684467880f0a6e38b41398e52893722ec462813b08b602bc251885918b61e521c1c40503d20dec1a7835f118a0c8c266845b11922214468849b07050d56156880311862a743f383f5055222ec15188bd145e17b42f7817b066a0cf41968a71118210140f4837b07820d7c2be81f5158a133446588b52176221432b822505ae0d5445c4a71807a0ab43f382a911760a8c45e816f0b1600140bd8289066a0cf419683a300b607d440785a10c62152446282c31196116c25188bf0cae08ac57e480f8a5a29c4467480395de2a7451785ed0bde162c002817b05520a8c1448335067a0cb400687f50fe21ffc578803d15f61fec02d83f103ea14b440185a1101e29c616d84a914e1200e3f8816f09fa16bc40186310a92116c25182c310121fdc32b822915fb) (ReplayFast.packedGroup 6 0x1684285812a81230b3417782f305d22cdc17a8a6b02da01cc4f6807703d208540478131007e010c59c808d095e2d04303847f05e60bbc19b874d05be025c3ce408d83d212bc46c808d01222af426484cd16822d2459f83010c0e11fc38687d10f220afa048c1e9095e0bfc0338b3b050a131c59f8b4916821944303847f0e9a1d1c386867d0e2a1f440a8843f0c91023e59b8a6b03d2085425786bd0f8e1d1c0488133157a019c59d84c7011d04ce25784c9099e2d045a48b3b06021202048c6bd0e8e28fc59b8a6b042a12bc3318abd0992023e5a08b490c0e11fa03bc2ef05e601cc4f682f514d60ba459b82cd066e0cac271845108de118c238864d168a2cfc513829b011e018403b89ff01b2010c3588b390cf2025c5a1854706e64592047c08f025e1b04357834702ce2af2047c0e3102d01de17782f308e2289c2378b45053619542318b3f05ea29ac326845109c605b41748b37059a0cdc195806100ee023c048813302be04ba099c6c10d8a446435783290e2e0d1c17e84b9157a2cc403d8b3a80ef11c4513800d162a193409986c30cf229145a180758a1e2afa039c2f505e60bbc535816d05d22cdc16683370656200c513807309c6114423784630c9a2d1459f865505360a5c00580a7014a00f409986c10d8a1b1c3578347157a01d403b8b3116760bf410f84b906522d0c270821b07e22c5459c850f0a8e318a14bc29b0906057e07180e702c62af2039c2ef05e6200c51382f514d60ba4166833703d2057c34b80a700c2002c00d8b15052e10bc03980b0885f2cdc5358215090604bc22b86bd167e28fc2ef421581ce03bc55e84c9168101ce17982ef066e057c053801b00161a5c0f48803144e0ba417a8335065610e41a7837706ce2ce42fc8b450caa117421780830d6a0fc41fb8b3b168601cc10a46b5962a0a5c03084af14d605b438a84e1147e1ad42ef80d7167e030405f8b351a162af2217c4af05ea0bcc1778a6b02da0ba459b83370c6a45942fd848716862d041fb80ef1859057e0f482ef05e6200c51382f514d60b3401e842f0016006c04d8b15052e1bc459e815f00620d3c02e415f85e60bbc16682f514d61bc459e82e9166e0cac40b81310d7a1f1c51f87470e82057c55e4741895e0bcc17482ef166e0bfc0a88153017e2cfc26587cb167510be4018337014a00bc01e82ef05e6289c17a8a6b059a01741a78b3d0162116c09986c10e8210ba2efc4af166e13342628abd0bbe198e17f81528c9b11a423880b08c1b0bcc177808b039e2cec17a8a6b094e128459e8b410a87131c1f444d58c1e183427f408b85e60bbc17a8a6b09ca13ac04584ab05922ce2045c3ef05e60ba417782f514d619540b68335011628fc38a845508ba0e963e28b3e81170fbc59b82ff01ce19540b681530116446438b8455167e0a142068b3b00ce27b2045cb3705fe039c0a983ef0caa0b340988663144e0e94045884c839f0bcc17482ef166e0bfc17a8a6b01ce0b3419b864d167e073c2a186bd0f8e28fc3a3815300c2019c4f680a500161f2c59e84d50032289a3e5c2f305d20bbc59b82ff05ea29ac073847b16822d24240c6070c960f2c240454385de0bcc3268b3f05d22cdc17a8a6b01ce0cd4166812f0a8604b4058454385de0bcc3268b3f0caa0cd423d8b411692150c22e87c5825a289a2a1c2f305d20bbc59b860705fe0bd453580e702da0b3419b85430e92192c59c855d0f3b2d0c365c5470af1193617982e905de2cdc17f82f514d6039c32a816d059a0cdc22a864d0d9628fc88c81cf02621c5401e83f507e60fc44f68b4316721f6c05341cf85de0bcc17a8a6b094e2cf423482f305de0bd453584a11682073c0f4464d82a605440308067017e27b43ce8a268a8705b43e587d122321b443ac813102a60fd401e80610f89073e17982e905de2cdc17f82f514d6039c2628b3f169216d40e7864d0fa21b440a880c3017e2cd42a18a26839f0bcc17782f514d60cdc2ae8b430af215ec2a38501167212ac1f881cf0cc6289a42cc5a10be9213620689ec902f039c0778abd168213240b24803866a11c400c91208fb7151c1bb8c628cc70cd433147c5814627b2058c0b1144e02b459e40b1816202ac51547c18626059a088c40902211e462dd86488f131e243c88a250186288a3c8c0bd017e2c6a3c4cab9142e030455a474387ee15c204bc3fb012d1bb67f9904703c238ba375d045208e15b4824462f8b0e112421545e984063aba297c1a3034a063c0c680cf862a033a254c4f104ce076224dd10908f609521aac3b706150b6e3a18c7e855f2da43b2419f800e13f40cf8a43033e088e23784a2837709d4783419f8376067c297835504460aa415182af067a11bc0f4857b02fa0cf4196820d05b620a4494893111ee15840ca8f61017a030444784cd12590b6e0be820d02f60b6c493819515661f0216dc2ad1fde09c47a942ad837a06c412890b0837b094481d41bb833e14bc111817d02f60aa4151833d065a24844a281bb05b6253c10688fb0ac240ec1288fee83770abc151882d128a0aa40cf84a90a5e0d540be817b055a0a2419a833d065a06ec00f82db129e083447d81bd036215847fd42db867a15ea0ddc2a30552248425487c4833f142c0dd85e909520ddc0cf862f04e636c20cfc33d0a5e067c15782a305520d542548377014a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x233e36388c5891207a2305c60b18fd2136294849107310f6e1ed8222902f161c2154803854e315a30ec03302f6187400447db805e026c4fd47cb8556037a3e2c63107851e861a5866e8cf701fc33d80808f3f000c35b479d835e06e47804795834e07522d1c2ef0b4514f629e846f033e01dc3ca4799815602b4495423d847a07523cac5770a8e0d4207bc0f70e461b2a3c8cd9f15c6366a3acc65118451d360d781b11bbd17ce1018e708bcf166c2f38dd28b3706bc0d88dfc8a7b17cc3a685850af60cdc2cd853d0c791d362f987590afe18e419a8af28a7b14f427f45f38e9a17cc2cdc59b0eb313fc29e85768e9b0cf48b2853d09fe166c62443018ca20c045508c7a8e83150431d45a38552168c1304721861a192238ac463080a1c4622481e88e0b183c3884597880e07a212bc2570b2e06c438287988e1b0ec40f444a18a522e4488483ff09411bde2c08b1e8de316042928bce8db310e462746cb869613da34fcb071bc5167e171859f1a521a7a363c42b0d8b111c0f4431d87b60c72210c42109fd1b0e2f080588d3f2de40bc468586a2142620283c2892f160c21c83510b5211bc164416d99c602a422d8496829313e42d640bb87fe103403f404987ae0e7200bc011002e343a008c0bb069600446348149190a008c1a883a302da05c40244149802231a405d834b02da05c41a883a30a12001c0a480488a130d441d1805709fa16248c08149173e34f4668842f1a29004605d80110a1244241b883751a2a07a4015802d13e632148c08cd08a1302ec5f3850922123452284c3c71a5502ee05d8ce702f6328c216834b0a1200440108149001231a40548cd1069e00a432c8c848a1332d432f41498042009400480a919a102ee21c8d31194610b4008816f02da095c05d869f0db22abc0a483771a3905260d489870362069467e4011987a05bc0b68171002210b4651814901691196244862e802333041a5816f02d60044634910906a234541d183c11a4a146c23286e9018d119621e84411a6e161c2138423015211d466884ad005a1192008c16f02e205ac00886850d061aa433080c7004a009c21e8cd11a2a02a4249842482930044341869c822314242e6401786ce328c0b7816d02e230f400b86850d3e28745d0824b049e10b4673818f06a2064454681490221005e0b7817106ca005c68e81a9036a06e467e852f19cd1b0634086a4822304444e646ab8d561e8235ecddd0a36378235ac4c509311a662c185ac8c9b09d4625460d8baa110413a8a048bbf0f3437b45c18de6029420485528adf0a0419582628a87145427b450f80562fc224dc35f06c2126a270c44b09b310ac21384d586be32e42a144d18a3a13da06ac28f0182035223bc2e308ed12fe26383fd03d112e612784d2894f0cfc1af44a18a520ce41a7848b073d120e13a8481848a1bec3418a9888ff09144ee80b684170cac19b820a88b7124c1db83b1007210d40f48455099a133c62a4455823e045c173813a88a746744f8831c87731d146ac84c707720ffc1f4835088a308bc105832d03b510fe2ea8d850ec110be29084790ccd0e96202837a868f3f040198e20865309cc56b43278a4241d217fc337067a098217ec3c716d6295216fcf8b059b112c7bb429385261104390879f0b810a6e25d8790852f07e46a681f2843f0c142608154842b0cac19b8210839f046c116832b042106ee11880a282bf2b4c0dd8ed882a3153c6508552826700b40128e30825f00b423c85210cb903760d780b184e61b5a047ceed1e7a3e747e189f91f550236174817881172e3453b809680eb08f403a40778b4217e2039c2f305de01cc426807700e60bbc17982f5066a0b34058808b07fe2cec25f8b48811729ac0468b3d094e023c32b808a811f0fbc0478794816329ac0588335012313ac06e408f8086101459c408d967a116c22983a480ef0bcc177807300ee022e2058b4280ef01cc20282f305de01dc5a08073011612cc048408b85e60bbc59c82e9166e0bd45358077168203bc250865700e60fbc0b682cd011a2d140458abd025e27b4021808f0262454c59f412f881a01ca047c65702da010c0988b612232018438b869908ba289a046c07309d60cd42d0836f0bf101de039840505ea0bcc1778a6b167212ac03b8b450cae01cc1f7816d05d22cdc19b832b16920c042088b3f08aa16d425d808b22e22af42ae855f16762cc403d821080ef195c03984eb07de0bbc17988d705ea29ac1748b37066a168442c85f90b6601dc31a808d169210441808b3f0976023c88e855d01230ffc59d408f967212ac0b687d10eb2115c1938a26811b150420b84fe80ef0bcc17788d709a901ce17782f311ae0bd453582e9166e0cd419b807309a2136425384ab09422cf459c8b4116920c0403b8b4508d616840f488590bf2131c2d9850116761b2c5a1855d223a1f3c5d7856f0a5a18d4307912e80ef0bcc17782f514d601cc2508b41094e2cf4268860d157a13241f4407385ea0bcc1778a6b05d22cdc19a82cd00e627b403b81e9042a023c097813100862ce4046800b22420d3c058408d85de0bcc5a482cd05de0bcc1748b3705ea29ac0b6807313da01dc0f48215011e04c401f8043167202342578651012213242638323157a2cec59f8bcb039e0fd43678a3f168a1c5433c845308ae025c59e8a271686) (ReplayFast.packedGroup 6 0x5c427e85cb099a118c0f48361089d1f0604884cd050a13f400284fb063202040b087c1092a187a18cc17d063208320b8c091099a05f40028a03062e0424142846303d2103441140c391862cb40b84091800e290464f80c3012207a4003843522b91f7e4a288fb0ace25623ccc005046e08b4040422788d2089a3cac203124d17de25d87991051030e06184fd000e203a2f3c1472151089e27e85cd0bce089c4248829107620b42c884bb13a1089e1138953124225242c880af1e65089e0be817b01823d8c56982270f32218a2f3c9a5129626644968591133a274225dc99d10e620ea189c5c905050246205840d012104e60bd8ffa8227179c4358fef036a4032048c0c30122067c27584fd027214042fb85d1062e0c4c1ff8112862710142758091033e04e4280807706a1044e27e817d000a13ec30b861502260c4c6548081066e083209cc4050271115e6f68e4501123ad2178c17b0656296a09cc0c30122067c27584fd02f612ec2e885f50fc60bc40fb81390e7638dc0bd8cb903ee1cec3ca86ed130e05f400284fb041e115c030839d1c620f1c3ff898d12fa14d4282479589fa174447988e711d6236c2dd8e550f2a157422b88e28e771f7c39d88de827313f427d8101027218cc173861685e31394002817b00b60164178810103ea0cbc11687fb02c91f8e27d8b54820313f427d81030202187a25dc091033e030c18b8cee88af05f43f14091818613f42e484bb08ae0c1c0be907107fe1ae418c820d067a0242402c9910a0626323f1c07b041d1e5647988eb0abe234a22bc17d062e336a183c457060e269225dc40d09fa172427280c302f612ec3f1880506f2191440f8167065a0cbc3ca480589ca05f40bd8645103e059c196832f03a5115e22b89ab0b6e252a3f1c317136119160be83190fc512ee27e85c919720fbc00284fb0bf617b41ff8405073a203440288d10fce232c46388c3118212ec11585b50aba191484890a90f9e0f2412c48058bda0ffc406851309fa17240be817b100a26f44d18809108a16d40068d2f1b9206c46eb48058bda0ffc406851309fa172428188051a5e214445088c9106d20164098805070616d4464c55d2165203628989c5136e203442488cd132200342ae886a914320fc42885b5109121ae0be817b1b8a166c6e9481f800a1fea0b8c8cd0fce207c46088c908ba05c239dc7df0e76216a3fdc3ff01011f7e3ef80410ff51f7e3ef804510d51d263fa82430fed05c60b88748913f253c4b7824312611fee3fd873b93a6011c3f5421d813208ac10e891287a705f4119820c8753011429a80fe84b319e439d8baf012a0f4c1d48258811706bc04547e3845e0832286c50d111601a43f1450d80d6019c3f7423d833e05f40bd850d047922060d88e9090cb05f410745f3924e17cc7b74859800a01f42018084904b13ec1fe84010a9d1f361b981e88efb05f4002820d041e08c403f413d827a2a7c40d474d911602fc41246af88e207a2331c74d1b8606d47fb46498816144a2dcc17d02f616e40da81b91d1516e60be817b1d1e06bc74d40d5924e09cc7b940d39e7209cc7a340c381aa030c069817d124e09cc141894a81ab034c0be828301a916965d1870e81ab030c493827301aa034c27e800709f6115c183819f186211ac2fa88590b4a185c4908c9f1a6a173c09e882d159221922d3c5a7049e094478f45a795223bea22bc5b50b722562183c9c50b76254a061c0c318610a6e0a38f8a851f09c449340c381860354069817d02f60a0c4a58f73027a200c4908a151ffd035e1658c00818703540698f7302fa05ec05e80c304e220fc7f888030cc624b206ac0d302fa05ec2fd88a111620a0c44883070b760a6c3e686af0b4e192440d8a9f08ae0a3c06a80d71ec63d540d7824f110a223c1528c288c93034c4588649113e22840be8283112216ec401888f1ee622840be8283112216ec0bd82711fe2198e127815e8b4f034c324889f09fa13ec30b8007000a33540be8283112205ec121888f0b4e0532324c4fd000e10b4213461382fa0a0a29ec17d07ae083a069c0d322aa13ec27e85d102fa067c13e830f1382187a180c50b0a79034e8aa819f09fa174427d80d31286187a114c1af1d39034e1af817b22aa27342d184fd0ba216cc00380050bf6184c4f682f9065e0c54042822919aa2284458889b111e222c25d86490ace1f3c5d780d3110a086c18080111aa1034e0cf817d02f60754280850d01a6229a114c19f02fa05ec114851103a908a63be816b02f6168c1148979132a24ec468891d043601ac6448c7b147e198c07180e70e4e2202114c16b0ca21c843e389ef13f623dc45c89eb04520884489854911a527ee03585671d5127be4b089291186241c10d8c7a93db45540cf84fd19de17424f5c8ff18f622e24eec06b1d51273e0348ea8939b45540cf84fd0ba213ec30b8943861e33ba086c10d128527062638222930f0ffc35cc6b912eb2acc2b38561137918ae0bd862a92870b9c160479d93d603bc07388a28f3727bc2d6431389920c4c08981648aeb08a42ba479184ea1e6a09ec13d087a2a7c061882c8def08e42bd4581898a07a207cc0f91546030c0608a088a4b1e443ce8ef885c7009470c42a98b02149431885a90dee0aa417147bd88de07a2171c61705c61ef412f48d996b642fa46bcbfb0d95)) (q (ReplayFast.packedGroup 6 0x30c6c9821905e706bc493410d85ae0cd402a84fb021a18f420282f2821b040416b832d066a13f400284fb021a185c4ef82c085af01740be810905ad0bce205855285af0b5c27d84fd00ba05e4187861f01220bc6208831e85af01741958cee857b1014048800509f60a141ce42ad89fa13ec0bd82ff053a11dc13082ef0c2d0176048828500b90a2e3ca8e0a83a705f40bd822f0bde074a13fc1e120cd05be44380650fd50176080809102fa001402e820f0efa01fc18882ac80bb05bc02e87b7020201542fd828b0562001404282191d56043c2e2827e8517001404280e305160a3c73842ad81fe08e2145c89111b6251449f84c105a21c2a13fc27f0fae2f6a13fc005010a39c42e2817d04e23a641a690e8843305ec746416f820203b40bd816f048609fa0b7c10101da204c02e8005010a01540b7888b120e23fc18282d7057a0ab410c8289051618ac10e42bd80aa234c10b8221044a0af445c89130de6074462f42d7920e0f340808813000a02140bd86b90de608fc62f836d029a169c10e42ad91a605ec16b827e8433040444584c102d617ec3ac891c82df0404076805d00aa1e5418182ad05e2221c10c816f149622120b7c0550202221c40985fb04760af4144819f05560a94455881b043a19540b782d70e1e1f1c2a788b085e31e5408080ed10260174002808500aa01ac47182f105e60af40cf83bf00362dba1dfc17d1186144c0ca880520650bce3ca881302fa05ec11d82ff118608740ca81811fdd0bc60be840f0de608fc2bd82bd03a2230c00c8195106e02f47b042ad85e6225202ec1010122017407f82ad05e10bce035896085e301740028101010a3aa417882f3111623ec12188f71d02039c8ba885e85e705ec7558e8d04a20efc179856514250efe0038005069a0cec75142f3924e05ec7468bdb0ebe065487587ab1cbd0bc60bd87d911fe25842b28eab21d23a32172c6b91d510ab611c881284ff053410e423988c61f0207fc09109fa13ec262861e80bb040402a80ff04721ae400280850b9e017462888130e76382a11cc0ff0472207c35c82e90a8e18f211cc091046f1014406421d91ee24a4035888e825704b43cc40ff80aa0404095833705d20b9c11c80fe82570244080805505820cbc231917301fe10141a78a2c81ff0014042805d0d2e204c39d8e0e80ab0404048843d09fa001c00284fb0256015411b8053009e0a14231840d03d2131440f861f022e152417982e5058244943f18311010a1ae40528007000a021427d839d02fa05ec1bb862f0bce03fc07681f584e609d47b040ed9122251403588fa8117230c035888480ab02442318091050a015428083bf05e61524080817d000a05ec03f820f10261ae47488e9d01da0bc40fa8ba7067a08d42ec827f1da209cc3fa894f011622f2076c10102fa001403f820f10260efc2a486b902f63a4402a8501025600f429686311d9e09440a6850480ab0efc17985490202024427e817d000a05ec02a823503aa0a7c0fa832d033e18c4142807f01da204c2e5843d02fa05ec35c80ff9d8a3a4474e8ecf1cee12947684055877e1524048817b01fe015419682f10c6217e48958285020202440be800502f601fc10786b9101e0ab202ac3bf05e604ac080809109fa001c00284fb043a01541918117193508764f183bf0a9203fc2dc812b0202096400f86b9000a00f404884fd09f60e741b881e9095e131430f8bd301c610541b3825900160fec10e868f147e1434483889b00ca1812286c00500fa05f40bd850d1a36220476243fb800a01f40be87ef0e921ffa10ec21d07ea0fec4c647498fea06542868d1a8c8f1d243f845b9850a02422a7c2990c8e22ac2db889081ff0efc1798549025600f40bd87e70a9e08b407f81f48a9f232c1fd822b020222142fd88b900ca025434787c715ba0a6446840ff877e15240808885025600f4048817d000a14b407f88b9041e0a1403f40ff91961f9c03280ff0ac20a1446143bf903e07a420583be84b305f4002807f041e044c12c85b91b250efe11c812b103e0efc178800500b2043627e84fb0c2a043430b42ad8a260a1415643bf89f60efc2a7412b825605ec0fb854d0471207e04884fd09f6131430a4239812213f427d83230c2904ae09585490472279427d84fd0c2d0a5e20581e8825705ec0fb8101012213f4003800509f6153c1798297065e04ac262861f05822ed408b48138a1a226c3ff8065120d04ae048812b101b118c0f447fb912a1fdc03288fe84b314340a8c795120d04ae1f7817b03ee1f8c27e84fb0a9e0bcc14b82ff046a085c0808151000a1fec03e809102fa17ec14286b904b22034198837902560ab4407c50d1d8a220474e42ad82fa05ec4948805055a4032406c36f022508a61148d9684b31ae444287e7118622e446888c11196130c14c806b04b21f3a089c17d02f6044a404c46301210406048846302011fee0bd82f319d504060808091099a1f0620681e88f3312ec78845058fe2141449845f789fa05ec2d4814c8b2f1004203839c8aa3024427d863105522ecc2a884610b2d05c61bc81d4820305ec3e08337067a097c0028091099a118c0f484050f820a1419781670f32016c20584fb0aa602043228163067a0cdc0b887fb224204045fa873b0c7a168470a84bb897617dc43147fb812204b419841718122) (ReplayFast.packedGroup 6 0x11f42eb82df027e031a282c84b09d20d3c27ac34d069641fc41e858d0b22213c415835107821d3c71f8bb519c620640918fc089d3160c21c85a906a20d2c1a6846307820eec71f8bb50b02206436c812314d1130e29383b5073113062239080895710e415444a582560f345b542f7829a0bda250c48503d1126e44488af0a6e226224bc02300523842245c10b01ce2922243c1b50a0d0a8670582a11d1911de0df81c107ca097612e817888b7195c3298655183d08ee021823a88a713941e1863b091614a430f44458052382220ac5210ed10a661a68298880f10f408843fb80560f245f343f98a4238c21fac20314a21b8c5b64395892a1e9a046c3110119065645c8008830714c40ca86030f86060a1c4c0530f0d0a562ea829486430edc8848321026e11a41c4432186420e5424d43bf87be07a21d6c437088a108a186c363089a07a206fc30d01bd0e0e0d281a9064901ce0398636802b29ec00a437f86fe0e0c5ae859316cd0e0e2c8858f16bd0dfe5a38b450b1a2cf219dc7890a7e06e40d8837e866300b41a687b882c31bd40b084cf06bd0c361558b4e82ef05dc53a4305834e1e143ad832f05010ade01282b686070d9c1b180da86030d340158a6285a709cc16942d983620b643d542ff8daa1eaa16cc66d0db50b5e0168c5c81e70d3407942d3a1ea2f62160c2730f490af61a6851b0ed10ade0f090ce855b094c23f4299805619b214bc1b51639058e18b81628477387c15c8e3c84630fdc2558535008e1d0c3c78737075a0df401d422d88160c0210cc22d04622d8a10bc1b9030d034e54b80d283df00cc25041bb853a15ba0cac4b315d9030e21680c282e700b4563416f8152114a0a9c0a908b504ae1a58a10821b130c39041018afe2b2a07fc03702e500460088d0e81cb178c2bf85a905de2b32050c3c103de03940fd8075226e028205dc1f7046a304a051c40d0475019e472888900ce01ac3f681bb11a902860c683510d2a01d42ab4095890e183c24b4091800602ec664408b8812331a03ec24f1d2101de0f08be280bb131c0548c8a80ab202403b840b00ba01540458bb300ee16e403e8061020207a407f8091102608fc2bc409182fa028a045c0770b7201f4030805d020202440be84070b0207a407f86f10aee0ddc37980a3102501de2dc807d00c2022c086805d00aa0404048817d000a13ec0bd85fb012a07a4262881f09d21bc410788b911a6222c483891310261ae448e82d907e60a643e78baf0ae215cc29a85010a06240c48b8ccb033e01dc2d1812a812b16e4272809480fb02441428101000a01f404a80ff056e05f410782e4812b022c02e8055020207a42a88405000a02ec27d8005073a05f410788d3120e240c489853506c20ab203ec297011601740808091000a13ec27284af098a207c07f807d09d21bc457b857911160214483891d065e085c11f830d05821fbc07183f502a61b3c33c8095007a1f1405040a386220fe2045c005020207fc2dc8085011602440b781e9098a01f40ca82e50122017426286f100fa00142bc832f0c8204ec051419580ba1bc4002810103fe021427e817b069e3aa435c8bfd0aee0cf4285818184be16b20b7c005020207fc2dc80850116017402a84e50aa2101400284fb073a0284206805a814305ec7468ea31d4e0b4c705408b82721e54086805d00aa0404002808b03d21544050840307fa016c0b7827f1c6d02860ff840d1025022e49381390f2a07fc02e80550202024426584c501fe1bc40458195035e03b46f180a1110e01ac47140a1902609fc71b8181043a028423b410d80ba04040488005021a07fc10c84e50996131404286f117161ae47548813047708ec00d80a48433001c002833b043104e63ca81388433024414282188543078475342198542040408681ff03d2216402e80550aa202440028239080a204c02d8219057a0a2c2b088e3070601144be42bd9d9a3afc1698e368543040408681e901220a8403a81ff10b2229c142817d02f62634035854506d20dac0eb42a1857a07a2086c05d00aa024400284fb021a0a84274848b03d2154416b859712250b5e0f4800509f613a446982d7120e12fc20189030fde016c29a80451c690b5e0f4800509f60f1460c42a182020434445805511a6017404885fb0542139425784cb098a241c378891d061a2e2c48986b9044a0fcc32587cf0cf22ebc2b9850105ae13d429a890285af05f40bd81d7001601f440f84e500ba1f1401e80990fde08ec02881d5065a028a150c2a103d10ab62a282ad21160f2c83d42ad879a0f2484f42a182fa05ec1b8836f03ad0436080817d000a083c117820d062203fc05d81e88187030c49c858d1269030e2c98938814704040488007000a1314061407d903e0ba407f405d8122043402e881f1019017608682d7067a05f4196820d00ba0a8414f833501220154080800509f618f403e80a30aa615ec142808506ee1702093c9290ace23da051c17d041a01540808091000e001427d8285010a1704051833100a20c8c061ca7d01fd01f616b83350c7a0cf40be832d041a0174150829f01220ab40938101003e030c2a38513050a001403e817b10261ae412c8e911d9e094445d40c382020b5c19e817d065a0834002807d00ba0a7c150801f021a0cd404881270bf60a14231881303d2131407f82c101c6))) (q (q (ReplayFast.packedGroup 6 0x5961d8832308c61c34266811b00ce0d94286814f06963ec452788dd12da225c5ca80e910d1046e1db803901521152033c16506460a14231870d099a0edc2c6834f008e1434057834b089227cc1188c490c6a08ec27c841f0ef22e7c2bb811b03ee1bb428180671d65046e0a7834b15b2063408d85dd05de117c178ca4f1f610bbe1a58f7d1f92141475b423b8c6a10a40548135029e15dc11d82ef029a325c52b42ef8696063c0fb86ed06fe140c843423b95b207dc17b42318b061044112caa90e820cd41778aa682cb118c2c6837b0e220d2c1a6834f0646143484180af0aca42040b285830db22aa4054863b1eee3f04195833505d209d415c82811281059631a854882930d2c0fb86ed11d2222447888f508fa17fc7e6414189f210a2023c28508c6130428680af008e0edc1d885810e1a11240a084390b061b6420880a9029e155c229833505de2b440a441418982011c38684cd095e0ec42c082cd0a1a02bc1a6834b0c6a05046a58183044a05940308231132e22cc42983f30a8a0f440b4873d12b619f405e821e84630d2c2af855d0462242444e88391f0205a405e8946844b272c2ae899283070d2c8244165815e143426082cd008e0ec42c0870d089218d40a08165099a0edc1a581c50306265c2af82311212423475d81cf0a66019a0e2c2252125060e16680af0696151410781cf038a1bb42bd4165869612dc0b28183044a08c44cb89b50a8a180c1178211062225ea118c5ff0aba262a112d08b0c46423a0c1c34b1396264c4e1855d2122423c2ea908482cb4234849856d21110506057850d0982011c31a83b10b020b341a58b8b135a26ec4df81378bfe413a023c4c1059a143405782f1180604dc1cd8037007218d4051813500ea2a3402381e9089213340a0823503ee07e40c58547039e0cac19a828102ca24cc4b8824312a105961a5818306ee1baa0a0c165008205044054165869a0d2c7218e0d068e126c70d41418fda1ff440087e1102a08942ae8230808f300c0a0807509820e6c01b80a3026e0b3405783ef09ca0dc41b7859502fe05942c9823b044a0e9c3fe88110fc2011c8a243a78696010422b8e430ada390211dc45b069a263c4d689811376202c42389b910f612cc29b845d074d059626082cd026e0e6c01b80390a1a02bc1a5823503f2151c0e7832b02ca060c4c78915101626fc2b38456830708ec3f287f90ffa200440887e1100e03d40c1423b8696115c2a2896310e208ec4bf45458aba15122c9c34b0b251656057834b03ee1bb42c9c8e50fda23b42bd84568b2314c4476458d88861b122bdc55d11e9151e11a8b248a8b158448f4239806e08e433d44c188c615ec0d4834d069610f42a382571bd63ddc2c68351077a07a42248545098116362a380af0d09151e2bd850d015e10e412b834d0696151c7bb457b86ce10ea2b9c34d1d8237dc726856f01121f722b7cf891bee03347954565869a0d2c057907b0a1a420c310862320fe160c55445578b5e16a428885948a930d341a5907f21020ddc6248548894704fc251454786960d346f5907b210641fc3118d430c6a151c78c45498a9241e22a8c337046a2fca2a7c17b02fa075a2a4c5d51385151e066884e8a8b09d478c8b0b0d822a6224dc13f0935143616681ee8a0b04fc44e87e500d22232281c8ed11de140c45b44f58b12130e2488c1683df16240f780af069a0d2c2618c17208513a61a590428987124421d44b586e207a2251c12310ad04a602a8128893b1c34251884c88fb03d407488dd1a12217222fc96512ee16344b9443b86960d3482141ef88760d341a581ef18060ef423181e9088e410a21dc43b015e1424601443b8a5210463cf843b18050fc602a8bc6877701548b443ab836202c216fc0550b8502be05782cd88c6095e1b086c4808b385c7128e4b1c56393c12b8e4c80830114020804311c10116436804510b9032626284cb073102d64af87f9008621a2024c037009102be05783b506a2104414284c2815f02bc05a83bb06e2350c1a840b5815e0d2c1a68463087a02d421c81e9089213040648d42816b02bc1a5834d08c610f40f48449098204b409286ef054e1a6406440af86960d3478c83f1016a20341dd8c02815b267c05780ad127a32ec44140d18c7e048c44140b587e2118c05a81e907760d4205ac34d06960fc405a8463082207a41f783bb06e237ac06680d105be0b341b7834d069641fc6a28d4908c614b483c85d50be226bc4c1849d07561ccc38b84b5138d0fc605a834b069a10f422484c509823ddc1f884391e3203346f580c986960d3478c907f1eee09d4064837720f10fc61a5834d04ea3c640668deb06ee41e4064907f0b0612ac627879101520d441a5834d21063f0415c8f19078238fc5da814f024621a2064c61b177102d61a5834d016a3c62063c84f0bfe214a05ac34b069a118c21e80c70ba602d41dd81e9089213047bb827501921aac2df40b586a220d406385d3069a0d2c6a28d490a1a0fc4296834d069610f421684111086127425983ab0e621ccc39c87470e2e0f4423e806109d202d422f869c89d3038c07480ef103a447c41840c7869a0d2c6a28d490a5a212c274907f09ea10b420888430a0a20d41428839018e1a9434d87348a1b0a1441c40c7893a0d341a5843d09660fc41d587310e661ce43a3871707a2) (ReplayFast.packedGroup 6 0x1eca078c8a5134202fc42140ef80820d3448d8861122204c448040b580f2010422883a7123223e42c7891a80b3019c1b383650a9e0d8c051853b00b235d48b940ad80ce00bc8c086c28147011c25380a28157149c2aa407980ce06ec03c40658082019c05581cf00c901e605680ef01a2124c03380f1006e01e404f86c280f303bc0688493034e01e421c8635026a102c20680b481e303bc20b80f102f604dc1cb84fe826f03bc249807901a2019c206811b08320bda05ac06706960bc40a7895f12ee02d44b885311c85046e01986c281e303bc2498439034e0d2c178821481df069c03c84390c6a019c1a58137073609541cc8003007200dc09a84f90856046c07881f701dd03c602380410696063407881cf1236245448485450389046e2158047087218d488f8149031e063456c811b065e0b1a09bc23100ce069c03c84390c6a0d2c142823f029e25dc4b6813712f508fe0548c5317310856020834b029a169c49288f906220854161423180ce069c1a582f101522e6427c8285085501e60338351034e019c2938b9904620d2c178814f18060d3421a8183081603440f481d90e8a0e644b684cf026a01e444b80b510d203a41a3423180820d2c0a782f1120102ae03380ab046214cc29b89808463019c4c28535137502be15c824680cb241448d853112290106032834d0696410c0338c0300ca01040d380af0307149c61d417587ae0efa057c067180601940d386350082060c1a5904b208e413c31189bb0abe272a055c06711e21644470406585920d941a6905100ce01941b281ff05920d9c1b0858d0546300c1b181a301b60bac1418041030607fc1a6823105c20bbc20d856e81270d348168f25200e37cc7c181af071501960238cb906c60d7c0ba804706be0ccc0ff804706be01941b3804103060d346ca8a8d1cc608c40668e7280cb060c0308a010146024c2af881500ca22ca049c0411016019445440459d46080c80d404180ea0ab4033834d08160d442168469058a0d941b3871b157e1bdc0578337067a08fc04982c908720a8c1348d050606190409d82eb008a01043f487e10fba1fcc0558524860707a400180d70c72155427c835f098e1b1a164c06703750b161a6834b2086019c0c1835108160ab41a582c9058a0fa2164c03707ce3a82162c06706a2102c1a582d501e215e40c6832f066e190417b80a90832069c09d82c50c7603be37680ee855b07fc03a81a283df103c04041a780ce07bc0fe80031481060e0d38182819312840f4839f0192000c21541a786ce0d8403381bb03fe0d942c68c0305460d44216834d05d60b240d3826b214e37d479482ad1f0d0a8e6018363189217e42c382a30ba10bae2c385c885930fcc85441bb859a0d4421a8361163207a2056c35100cf02b41c9840506ca019c0548405069e0d8c4628424815b02b421d838f05d602b41af81bb0592131c4fa42c98b0e0d3c21141bb86ca0c0c056835f05d60d340dd8e7307b60d8c16443db869a02b41758ec31d7a138c26784c707a217c476085d507b506ee1b381ba85df0d347c5841d05dd06ee1af80ad05d60d341a78267068610940b083d1189204fc2b783af1f163e0c79f8dad1dbe3e3420e832904a60ae47ad893712e606ec2cf43af869a107c1d7841b8baa106a1d7c3af134d107e6f980cd1e4904fe1a6884b103a107409f8fd3146617547e8441d9f163e0c2ea8f88883737e40668f2c8823030405f889287e7425c6fa90a7065240ba175c2eb06660e4a1edc9a710960ebe05f88ac85970b2c1a142eb87260bac1af43a7869a42646fb90a120621efc8534393869a02b427442eb85d60e3e1b2836100cd0bae1a782ea8717033441042eb815a02bc175838b13e643341d7438b8646118c2148587089d0bae28680ad069a0d2c20e80a9080a118c033836506ee3f046f590831e323ddc06d82b9019a210c41885cf103203a4526881c82cb18fc30540d1886a1282056c165015a0d7c068412389da2b0c31d40d182ca02b409180d081df0d2c474885d11ba23c407786031f99048e1c88123000e10820fccc970235048e1c983b7076a0bda08dc2eb03f103461a784250846000c27c83a0815b05941c5838f074e0edc05683df099e0c741c5834b01a2391478e8eb5023604d47e384a31ef5034600383b7071e02b416a83df099e0c741c6838b02ca046c1e880d1083613fa068c13506960d0c21186350b0e048c75d8e0d1d7239840688e8282470d2c0918e471e423f2c2518f7e82470d2c09183db07e63f347e284dd1f910fce1a5813f1c3603447c043db9dba04fc7764123869622cc42b863f02463c8a1e8c4390b06108a1d3c70308550bde1a5800902f61bb40fb87d48463211c429855f104d02b618e816507160edc1da870d086a0dd4111847106e610941a184230152161c2c186350159048e72481231f9902b609a834b015a08c484a8e491e460bdc7e64231826a0d2c06383a707a218fc1188e451e3a048c7e343d19be2033479040ad869602b44e38f211e3e175478d43a786963dec7bf8edd0c7e02b21bfc58707b61722063c0c7108502b6056885285ef048c11842ef938e269c2dd895485c3271c48c855f137108ee0c88aff150508c643a88830b6a21f2098c2e1093e03bc31286930261059602380af06960edc1d8806706ca05940ef818d0dd9)) (q (ReplayFast.packedGroup 6 0x31e03284fd018e174402a814f018e24fc049c09301a9031e03280bf00ca13f406386130b92067c67740c780aa053c0328967000e001466a84bd0126010c030817d05f20cac196832f062a055447f8a3f0da21f4414189790ca2259c25e816b00aa13f40bd85b30b9244742af896f18ea08f408088bf04c218e410d8923059e0a42049c055029e019402184fd000e249c138893f012602fc32780bc817f05f414184fd062e17240cf827c817b001404283150ef9024e0be8055029e249c138893f0506019402184fd000e109c049817508d61722049c00709fa10ac2428043000a13ec1ce867b0812019e4fe81e880cb01540a7806711fe024c26584cd0efa0c54032409388c607a420682850086001433d406780ce010c0ff800502960a14042406b828e4162033c055029e019649f828f006201540bd8f6f1eea3d3428e90e91ee2018e27e80070d11010e035828500d6019c26780430126018c740404382fa01ac033820f099e010c02a814f00ca17cc47f406780d6001c27e806680cb001c0028065105d02b654f813d107d024e0be820f008602d406d879501ad01964b380bf19a9018e493806b078a015415c80db016a0fd47574043815a00c4021806b00aa02f443289271d023efc032840307aa3ee47d8851d0406222c3f784f700c62fc2032c0551f7e249c0a780931f72080c03240bd80aa053c03580bd10ca010c74087fb00f2100c35740bd8062010c0bd89271f663e6c0848643151602d2049c4c7018d010e0358055029e13f4003817b1a4601e40f48401017a11d424c853d07aa039c4b788ff0086024c09c8e8c8127093c0498f11006214742af82ae808701ac29e83fd080601540a787f712ba248c47f917510ce0ecc021828b1c6d039e018806b078a015415c82f11d5e00a41ab40bd80d613f40038d2300f207a41fe8055029e001427d817b18f210a4056879d01ce02f4077869522ea0a9c658882510ce216c43f804c81df248c44780f5125d039e02a814f02f62a548008ff508f225aa05ec055029e093c04982b912d611e4785409380aa3c5a03cc4fd000e290a035c05502f601e405e80f900d62a5415c80ef0126226c073886f22ea24a41278f1680d703e4078806b02f63e6c4f98109100624a2084c24f1dd503e603c805501f20bc405e81091d020f247d9410980aa0ae482d83c91d5d03e64f880f1817a01e402a80f102120ae482d80f91d5d042607880bd00f23a047d980f98796036a078c055017a1264077898900f23efc303899481df262403c80f5015a226a05ec4fb000a0e8403580bd090a031e27e80071a4607a205ec00509f63062022c17d008a3afa03cc055029e001c00280ad19aa05f4107807881270154264849880f301540a7896111fe19d44ee406b80f201540a78007000a02b4049882f12c2335405e896b01de259c05f886511fe01ac73840bd800e001402a814f015a33544b080bd11fe01ac7578e8108f23a8a05ec475000e001402a814f015a33540be820b018e24fc05e80f1000e05f479f80d31cd60f243d38f3c81e31e748b98866812702b403c8055012602d407880c7124e09c444880f51f7e181c4ac40c782fa031a078c0f10572181c740891d0f2a3ee2078c0b5124e09c423a80ad00aa001c0be905b1d5e3efc07680f50506226c3d383c905e102d602a8f3b05723dd2049c0ad00f2024c73880b501de2624451886500d6243a077c0550d6902d6738805502fa0d7c178820f1ede0f340a84093815a01e402a817d016a126426289270126042452980d701b617a410182b91d01036e02a8fb9057241ca06bc74d1215031e0848a52816b02b40be89891082228c05e894d0212294c4d989fb121d02b627e80070a961bd421540a3860e3dca049ca9f04e204f451a407989f600141d0839d090a27f43864067884e0ffc1f44065923a243c30388fe80bf08dc1a8405987821962026caf91f6d011e018866e80830c94018c079069a00c4274403b8b92291c2e840318062112c1b2806705460baa018c36304ae0d7c1ae806718060d8c19f8031197207a4267803b0346069418a8281067a084201dc36306ca17c403c803106ce036c020828305de00ec0c78ad9192e098c1968213121a209c05f888c80771e2403c834d029a024c292833b0a7e094c8044031807600c4023836506ce075c1af8363060a08bc0ee832d067e084201dc067008e0d941b18c03096e0baa018c04706c6129c0338363008e0d9460184b705d600c41b38a8d00f201041a68451121a2464413841d01820a0c47e403180ce2a340238c0306ce0d841b181e900f200c41b280a306be0ccc2b984b705d6133c2a7803b001202a403c834d1ed23a8c1d7813e8077019c546804718060d9c1a8836106c607a403c803106ca028c1af83330ae612dc26a82eb099e06fc55f834d000600ec06b88cf09f230ec31a8f6900ca0ebc06390a48063019c1b1804706ce0d946018361014612dc2a780ad00b2000c01880d70aa2028431a80b5038201340c5826305da017a026c067008e0d9c1b28c0306c612dc2a7835106c2028c0568059006215440f480a10006035c31a80b5095e2a340c881ed009a03ba05acc21016903be01e84b7008e01e426c84d507ca16c40b0858705f203bc5c482ef01f203c409889a90822213a098c34d026225ec4b489730b6a) (ReplayFast.packedGroup 6 0x10340ff801f02f605f40eb84eb09ca01e400984fb02ce0cb435c91210226006c3f391770aa622d400682a0807b1f9c03c800d120e22e42f58ded079237d2006c07900d220dc461800d1bc5006e0be820f00f2001c002817b0036075c08987e71186273c0ca401b800a006420283ef02fa05ec00585ed0086099411a80bb03aa14b419a801b053e07cc44f8647007a08ac0498570808700640be817b065a0cbc0b8915a803f102c00c401d86f2006600e84fd0086006409285cd060e007c03581e8809f09cc1388f8a8087007400c84fd02fa010a00fc4710031007600c80070026119c0f484cd000a131408f801b0259006600c846f03d2007400c846f033e018c2fa401d8026001c23240198032004c0be801f003a09ac18b827d066a0a7c14e805102b207a40278469010d013e27e85ab1e2611a425d813b0eea013c49387c91bc901460be828309fa280c2e4404f82f63ff200ec051003e007426481e90026040c33b801900aa11ec25d804e80ab13f42d58307044d014600f801d099200640bd814d067217da00ec01f09fa001c00e84cd085500760f484fd000e0074215401f8032004c02a84fd000e001400f8117023e171c00d82e713b60b0c2d5830f0b96014403581e9003a0192028c079000a02140be80a700fa17f4139821d02721e540de401f803e11ec18f404f89fa172c0bd85a9029a01544938ad312a6255c49f89591242163c3008f34803f13f40be831309fa02b42e680a2803b13f400384610851006600e801f0032133402f401d9862006600e8019003e014418384fd0b9601ac1f4401d803e007400c84fd02fa33bc027831300a31334277404f80aa13f419a829d0b5a18e200fc01d0032013c0f48055000a001c0098051022a0bd431c846309fa17243098307003e0192027c01d009e006427e84c50b92184c183806a80a301544f3404f802601540038005022e047c17a82c2803b00640278051012e07a4197832d0656004c27e800702fa001400e830f023e1314189401d80f2004c27e800702fa00140bd85cb003a131408f808d04be01ac03e815f04e609d47a58f61049e02fa03ec079000a02140bd89210fbe03b403e40a7923a245c2db88fa80d702f4035401d89fa172c05e80ad0039025e2348055065618e4196801909fa05ec0c0405180aa0cac31c832d0032004c27e817b02b607a42348180809f0cb400c8c5700aa0cac31c84fd0f35007e27e846d0f35006623781e900aa025c31d80b50b42004c0038005003213240ad82c3023a0d441e0813a803302d42d0809700aa18ec061822d033e01e40098007000a00641618179022a04ec3be81eb009e090200cc01f003211bc0f480bd045a01e40be817b065e029c028820f10261ae474e8e910bce399c13982290dad029e00f846f03d208b402a80970c7601e400980a5014e013c247401f833e00641bb8ba4803302d42d0809700aa18ec061846f03d208b40cf8079002605f422685e306f60d442a683c1003e0064028820f048205e40ad881305c9007e03c801300aa001c002801f0276123c34b832f05863052061c46f03d2067c0098055000e05f4002817b0a220754197835107820b0c09d8c1480fb01f473340bd80f2004c00284fb0919014603c8013000a056403f404f89f601440278552812f004c0038005012d02d60098055000e001431c809785ea0ba408a811d09921ef2049ca770131021e061892b018624e42c7899a80f705ec331892680f30ffc4fe807903d1019e018911280cb02b47b94043850604942e4401d860e0a6a00dc055065a0cd41614013924e019405a8271017a010c009807b078a07fc02a84fd02fa0a143bf82f107c20cfc11184710b92031a009c0d5124e004c0d881af01ae0ddc0494013817a019c0b48067017a08bc00e80d503fe249c032804300c202d41388197105a1b7c3a980db0512067c1528953124211741278013012603640e8801b0d62035c3fa8679012e141a009c0db124e019405e80b504e207fc0cb86e70d0e010c00980871065036e03380bd045e05f40bd8a7922b50076155801c80cf019c05e806501b60f4c07340679186019c05e892700ca010c030817b06560cb4197831502ba036c45e888501ce090c138827304da087c55f88bb0d9a14042858261229e23342c585da8127019402a809280cf02f4021800501de08cc18c807f081e019a077c0bd00860014078807f01de006c0e940ef80ca03bc06d40f180ca036c05e864501df039c493806500aa03540d881af01ae144c23781e906f2024a073c8cb11a2157446140d780ca01547da82b920c902f603280bd01ae1ae406d40d580ca01540bd80d481af00c41e280d700ca015427e800701ce0bc4077864f087a0d6c86180db01e2156c3b040f180620d6c39180d70ab22472077c0f10085035e02180d701de03c64fe817481df00c4032805501ae039c17883c5017a244c27e80070c9e10f41ad90c301b626f42b1876081cf010c02a84fd000e13ec218833f0886193a06bc0bd00ca26344ba80da81ab2a547cd40bf824e24ea05ec043017a02fc03340c7850602b205fc043000a02fc03c8084817f019426684cf01b602d405f828f0fbd02f6002840103dd024e56f8db880cb01540a78065018e02f449f80d5012502f605e804281ab031c032804309fa174405ec0bf0179)))) (q (q (q (ReplayFast.packedGroup 6 0x1454032425fa0a2088c82a4259828e4162003c589092214a400181fd0742001c142842284af2dfc06d424380021c943d68b1084830c743db40a5868a3164052423d849e08de139815c846b3a940cf8e5e8467148c3384231879a2f9a003c3b1076a1244003422f80a619ea0dec029037908b601280291c1508ae28b80d4822f43ac08b42298b0a02c2113c3b71722099c3e94223805204e210fc029008908760d781bd837a2c7210dc2d10b4907fe28f81fe838309d40e041ff878e07fa10ac3a31805081e29081ea830309d402a40c3818606020ebc9c900c502061b2803a80f301e40eb8fb31f36081c7cd858501620202109c275012d075e0eb80791f663e6c103caf504150206040820a83af075c7de8f9b1e763bac127864c83af3ec47d980791f360b7c05a808103ad071e10381c684230944107c08d09ad082e0f68eea83ff2ac4605865c83e7137c53a405d80ba2f820f7c0d50dba031c87084da83db093c03141eb8056011a0ebc0d50dba031c87084db1f7507561288275005605720e9c3c71ab9071628786ca82230da40f440c384d6015203ec24f024d01e60098fa8803300840234013838a01e47d9801901862bd4009811100fa3ed2088cfa303aa161c0e940139f662bd4009811100fb3ecc57a807c822336ec02f8eee8027161c7cf8db5036a004c05680690eae09ac08840c3803201e40e28fb31f36161c061407d836201f20eaca391dce09c4096407d817a01a4875827100f9006603c81d7038a07b40f580190b0e0496295806480bb430c05640198f3e002460184390b0e01941e08541003216bc2d48c4d0892097c09283d106560cdc02e84c903aa083451441eb83d6161c2718499075907b603c81c50872161c03281dd03d6300c20282cb089212d20f5c3a5180507762c383ad0bca1c120ebc1c500f200ee05a844b0b0e0d8c01d41d386e2015c21a81e9089200ea0a2c08d0289073e28a8046838b01e47cd81cf03a23ecc57a81c483a3161c032843901ca1ed43a08350839f3ecc2c280b101023e6c0df81c5818e3cec87084331f7507061278054837f16142f1843901ca2b3412f829d0b9506f604686e6834f078409340318062105200ac031002900160029198833f00c416c4197806212c20cac03105290606018838282fb00c415b417b80621b820bbc0310e2505c6018817682d700c42684169806228420a1c0310285059e018843e82c300c4157415f80621d8a0aec031057d056e0188a0a82b300c4335415780622a6a0aac005233905460188a8a829700c48654149800a2e7a0a3c005225d04fe0188a80827b00145c0413b80622aaa09cc03114c104de01887a2826300c43dc412d806229fa093c031219d047e0188cc4822f00c461941158062196a089c0310e3d040e018877681f300146ba40f1800a4602077c031178103b60028cae81cf00c433040db8062197a06cc0310cc9035e018866881ab00c43b440c780621d9205ec0310ebd02ee01884f6815b00c43b0400180620002025c0310095029e01890e4814700148664009800a002204bc03121c5023e01890fe810f112c08040799f5200c47d980bb00f23fa47d28521010e029c7ec40879f66021c7f48031035e1484051408786ee36fa03ccf9b0176021c03c8fb3012e00c43b08769217a1c04139819b03623bbc5dc8fd680fb3d047a2874b1dad01e600280bb1f36021c2c180b5017a13fc28a808f00f201f45188a21049e312a043c0ad1f66031c2908086818f00c47f382731dee2bd453f40ad800a00c42c184ff06ee02b205ecc350d6a1b6205dcfbd01763e6c7d980bd0b12030e058803101023eec7da876903621b7452e40bd800a02ec7cd8fb322d2145405a80bd0872300c1d1840505060dd462282cb011e01e45bd86110f8a10f40f484cd03ca1bf40d881ff1d0a0c6c3ed40bb81763ef205fc03113a902ee05d8f9a817b00140189169015b14543b08db9217a02b205dcfb3000a00c42e18a590ec242f41bb80ad1b7102d616680508163001489340ad835e32b2053c1b101471da436e87ab1de9025e2908fdb036202c477b4093804e2fc2046c0310cd9021e01887690e0209cc7dd8bb91dd5020628d8fb680fb06c4034407b835e01a203cc2771e7501ae0188273057e19b412586e70eda063a034c0311549019600284fe80c700c4570405f806206bc17f405580622f6a028c3d118060d8c25f835e808b00c458740438062150a01ec58709c1007e10185de803b001467c401986ea12d2009c1b5087a112c79b8f9d04e20792006c19b0dce1a1c54c40078b120f0c21c8c16800b00641b8801906de0064205817b02fa075c006801900f2004c0038005003a007c08981950fce232c107806100fe055c4f188b507521014460401f82f605f40eb807900f6039a00ec40d0031003600c8079000a07fc006840d010100360ff800d003a011400f8de300a2015409c82f30032139403c800509f610342028813073a059c021803c80ab007c754405186d2006200fc07903fe007c35c4045803213ac89084730556192200ec01d001b007c00c8405000a01e427d839d001a07fc00c86b906d63aa482483fb20a9006e17e8ea8801b00c40ff801900f205f400284fb02f6075c00f840d080a0e74006881304b2011473888c11196230c1c085610cb63a72006c019080a) (ReplayFast.packedGroup 6 0x41ca009c03d0026112c0284013808a00f47468031002606c40ca86dd0ce61eac3b58e5a802700c42c18261002639d473d827300f6021a009c0d50062064c1be8271008e12b402a80270026093c05480ed1c09011601e858304c207aa01ec04506ca01bc01880bf032a036c748851f0079065653a80d50a423b4a06dc1b10dba19cc0c3876b052102fe7658521007901be02f851503d5017e2c38064808b0d94018805f008a0df457381ea80bf01bc02f85211d963b5443b8e92810f0db46c6404584e200ac02281511ff609445a9804680df39ec73c8e6d1cfa09cc128852100a9017e138806e807b00c4023819306fa00b405f8012806b009c0158e0a8063020401a803106ca021c05a803d01b6017c29781a900823aa202fc03d01b6146c7648e751d8e09d402f40db8b123534753403d8b12353401e4087806a00c405a8589010e02c431380da810f1624058803d86fa021a018c03506ca00c422585870ba2172413c846f016a17e2018c03d016a3abc75680310e023aac73882751772397a0a3c63f0329036e75581ef1d1901be02a8eab04a23a3202fc12d1cc900f601a806f016a00f410382990ee214bc0d4907518e641da01ec29900be00f2037c03506ca051c0158c67156e4174832802b01b61a0414c86ff00de377c297808916e101be71981fb01f2092c0578fb480bf160c05d85150d7d00f614c86ff0db600ac023852120ea00f42699000807b09441298efc806b3a5405a8035007a112c31682ea806b00d401580010e5e01bc2558c6700bd01be01e803500560a6463386ff0b12353481b8f5f207209d411e405fa06a300c1d1829c807b020474a803d0b12017c01580470a3602c47f6405f816a017c0b8903c80bf0a640b886ff207607d45ec403d9d2a017c037844b06fa00f4054835f00f20f14015865d08f2409a02fc245047e01bc02f42459eca081c737405f817609d414c805500be3a2a11fd041040e3a7a11ecbb91e0508d621a849c819310d406441218242122a10ec3b50305086619b821883bb10dc0ee41d5805a2cba0d6c493047d02ae1da80aa82e714840b9401782fe005a0cfc0a9119d059630480d68223110c088414786ca419405a837d02ca01e409783c51882051a0b2c0a9007a051e7528ff71ed6418c0ea9060821b0d9480e40bf8b0e02a427040b984ea0a02037c5210a3e40fa02fc24f1cb9010e23c8164806b081c813401780be04a40219051006a010c02f8017017202a405f81ff20bd00d6021805f002e02e401a80a91e1a01bc05fc027017d02e6021805f025201e40168f0d049e0432037c0d70d52036c34d8ce3085a327c21e824f046e02e403780a91ef20e547c74043808606b476d4043828e010c0cf4147835a3b6c02f8129028e04a410e802d033d06b602f8129028e08d40d8811513f2005c01381ac846b017c094814713f206c408a802d141d003e066800e8453009c71940bf814638ca02fc0bf0252017c10ec0a900f1017e02f8129005a0b7c10dc855008d08064e4805480bf04a41bb805e8223111c088406f824209c461589de80bb147c02e405f9e163774127805f058201ba0dec0271c3102fe05f801701e700d400440bf825201e40798129002e02fc01681ff05ba0b7c15e9066817f3c2c12783771bba06f405f40f382520d9403c9043005a03cc82441bd804a06f20dfc25111b106f60518e30835b028c70a406f8a2a096200bc12900de01e405480168357008c71840178252005c2e28139808e010e0108008802f005c094806f00f2010c09c8147a0a23c2c4fc8f68808704a40378079002e010c1fd812920b2051c5eb83cd0e3a06fc37d82668087010c09cc341087a327a021c1ad1626415200bc21b027201bc01582990dce1bfc10080010bf6005c10e8229008608d41288bd9024e065c13681ab036234840de4235857a41a2021c043077508760b89070840317ec1398237195a43bc0ce824d035606c410082bb002e34843838c7a843704e401582990dce086c11a836d043a010c0a3421d9bce0874838423580560004826858501620af4823421b995a2c4c0d78264827304a403780790272008c09480ed1c6106b637290e1140e31c209cc21b035a093c128813917ae0eec795413982720d9c134421b811a1b9c00081ad04a2035428a814704360eec855421b995a06bc13141bd848a091c137821a835b023437f85fb024e065c1228247035a06ac13782d10576345468c8708821b05447b540d9a0960aa4823408790aa07aa038c17b220501be038812900de036414a406f8052097c04686e7010e17ec037905e81b300b411a4087833e1dac76d407180e20a3c1fd8ea9005a0f1c5f34071851e00b40388e71011a1bfc21980991d6a08f40438ece813300b40794071805a14042fd806f1ede0a2c788406f805a036434680010e5e0a643c186e704060f2c28f821d037a2c4c14e807100de15a42b581ab021a0fdc3e78679175e02643d88574851f04a41478ea3053f08c482a429d8796147c886428f851e0d94758428f8052098c0058365051d0a6e2e28046847b3b4411e8e66852b398c73989f91d790a461288e788273087409c8df2851f37ac10e907c8517093c0a842898e32011a140c24f02b909a683e813920f1099e7b4843320ad0996824836d1bc5098e821836d1bb908c6014823084c3)) (q (ReplayFast.packedGroup 6 0x205c244836f03d105062248140828713c416a821d08160faa08cc023023104be1e3812e81af110406b414186de13ba06dcffb01b60bf47fa41198112302407340ed804e388a06dcffb01da149c1da8b9901b6044c7cd8075006e08c47464113876a149c2c481850192139411a4075822a13c40ec821d081612841b980750e52068a088c3b7178629bc884825508d205d2076cff91df203b41db811118063ff2088c3b70066094c089876703fa40043118599085a4422076cef91ff2145c0768ffd1c4604c408c40ed8a2e029c129811301761d9c391812920022a543118f9b0b3202a4249842d028203b206dcfeb1ff604a408880da826302a424986d881b73be409490010262149c1da811517323ff406d8f9a82633be47fc81690e46050c7fe858308720a1c88484930261050e09682711e9904c67118119826e3e6a08ac3b518050446800851d1ff503b6249877917320f140a981fb06b5030e0138e14816b009c6c5408f849e05da03dc24f041d01a61278c70807700b403d401386ca00ec0094045804e38a2009c3650025010e19390568027010c07880128087023c02181cf20e23dbc7dc9055005a01a4839803d008901a600b80871ff5010e0e7808f0186057c0348043016901a60b08f3a8087057c034905120ca3ed415c804280d3057c1398055042601a412581a90362063c54a80788187023c00984f3002e03b40618f7320b204447ff40c3802613cc13980c31ed23dc428f81188187005c00984f3018641447fb81118a3e04ea061c017002613cc1b380c30a3e415c1948ddc81db004c2798367095621540888f731f7a03b4831411182223cec7b483311ed9044600b80c320a23ed47fb802d010d030e139805500d2092c0d481b5031e370a047c01301e2023c810808f1eb2023c009902504ea030c811811509e6044480d40c3a04a3ea4061901b005a050c09882b9203e12ac8134119825a3b6a08ac147204d044628f812d1dfd03b682c8de7005a06d408a40c380260f745dd8447047102d67de907704e203b204cc2d700f1023e1b2808f1ede023c05a81cf20aa41c482f906f0132296416f803c813309d40b38055035209442978ffa811f0d9400980f1011e02d40e7815f013201e429781a91f7a3ed40b38fba811f02642c4817b0222023c1b180b106c202d442a819f1e8a3d0476b80c31e85023e04c811102f616241b180b110aa0d840cf80b500f214bc0d4808f02323f640208fde823309d408c812d1fad046602081671fb904460bd8cbf00f2044464f4099839e046404c816182be3da47b98f75057218fc23c81608233073c04c858906ca02c405a88551ed63b6c7b68f710187094c06140998132057c08c907720b211e4016865d078a0b341af4119813202d40af82750426031c15c90e120ea2ee478b40998b1202c405a81190132078208cc85504ea0154023802d0231057e28f8b02828f147480e9025028e408a09bc025008d035e31f82da8103146409d404b9c3a012c6db4013839e004a033c5271f6d00c60118e1e8027080c01880131ed100c6009808120b209d406b8031016a004c033859d0142416c1fc811900460572033c27500cd035e06b825882333c2c129905681af00c42c48d4d10aa0354380827518fe0154158824b0062064442a85890026019409b8fb3193e125407c844700de44f408c40718046011a033c0d50e02415c5dc8f0a8063073c101816b00ce035c0b781bb04be04a41da875100e23d54018901480e304a40388f57047a3d4a038c1290ea209dc0388fa1046e405a06bc24500cf05ac033816f04be0d94111836703760ed40b780b501ae09cc0ca815f1edd065600b826281af035c0ca82370b360b4c7f140d784ee005c132821f01ad019e0b582670102004c033836d1bf2013c0f84067802e020400990af213606c403390a884cf0d940b58013002e02d41338f87047a3e32133c267032a425c43b90a684cf005c84e8877215905ae0e78245039e05aa12fc2cd06c20dfc186416b82d6096600981e1810241620b5c16b039f0b340e7410383c2040a0e7c31d06bd05ae0098259015201e4014816b1e5202e47c3416b84b202a403c80290026406c0e7808d02d5073e2c480790052073c35f425984b2097c009826720b6147400980b501aa1c0482b8be91ed1099e64f84430b1212541b086c684bf01e41338029002617ec12f42678026416c2c48079005202c410d42659fc23f9428b8070844741c483182231f79098e7c88f9704463d2210fc277043d097e58180468407004c75141f1835e07c4796406784061474033425980264152126c51d1d5d09160098ff4847f07b4785423d84e6057a11bc029057204fa06bc02901ae438421990b9000a145409b4207849e02ba0fdc43d084907d61278029057205120cac27702bd05ae0b5905a82f714a42c486be81db0ae404b40db8572029a047cef11dde010477940458572023a018c17b14a1004e0228e710062011400980ed01b60df414d40ed808a189c009813b0061036e5948034808b01140f5858900260df46a68854817f08dc5908cac810f04540d4818f0496054203dc03d008d01be0c78b050321004e0188013002e3a3401883650026005c015858900de02c46338f5080df005c13882990dce3fdc60783671b8501460668014808b07ac01ec51f0a42) (ReplayFast.packedGroup 6 0xc2a082c79f022a00240cf80a9020903be13880ee820b040c0234093804e024c0a88105027d057609d8e18820b1b9c082415982763da20aacb0d1ce105260f3818c8287418c6f38ead052e41c209bc033026d04e6823851b208504de2948354824f021c7b9411785fa3dba088c1730f5e02ba087c13b1ecd040e09981d51f6500d601a81ab1d45038e0c8818f00de151c08e40318062038a022c045203500c6014803080eb01d4008403b8076004206dc21d06ca007655f801d066e18e202bc0a900ad03260098ea08173045429383b506a2060c20580c8815705ac7dc40a59eea14647b6401d8f02102c0554011803a004406d408b811638d203dc24d1d51006e1b881168023004400e807b0035004603d801101723a8a008c07b00220ddc0528371022e3a8a052c01100f600741bb810318060e8c751810f017601c4052822d17e1040e03d8103021f2f34754407b803a0fec03d40b98152055203dc01d0022043c03d80a9180e00845f88797017602a460380210d6e0ddc1b881170a2a2c0c5ef849519c6162478590590c2a10b412780b90c4216647c4407b803a00441bb810f06e2045c03d8079023e035458184ab0221045e0898115015618e4560821c822301e4023878d0dfe1b6c2968111214e357c6ad909704a242fc5ec81b7015e061c15a82b3051a08ca088c23100f1043e00e810f0152055460380210435043e08780bb01aa047c3d68b6a821f06ec08b8bb0820707bc755402b80564182071c22d1d0102967428e071d12040c743407b804200a4254807880b700e425440118022016c05486b680e741dc28c906a808738f428e8e3680571cfc8314011802201cc7558ea303de148475782df0c51004600e807b00b6010c128802b01c60d4c0e28299024e065c0ae85210dfe0044110828d068242fc21e82d105f6327c0524043803a01ec02d8073005602a4087829900861b2a087c1ff20dd01ee039801d021e01ec0118e3101f2016a087c07320ad02966a085a480f72fc44ec407380b600e400e835302da028c0a1814d03ee01ec08782a100e62d1c755807d9d4e188c757407b80b600741a9803902da050c03e80a300f638d4011821080f70944051816d00f638f428c81ee80fb028c4e48e3920d201ee01181a680c702942f0834480b7018c7408063003a016c00d8ea280b7018c02d83f11d5e01ec28e8ea880f7035438082071cbd016e0318eab04a201ec75782b902b206fc010822d03be0edc02d840d014901ee29481131d4e05f41138e0a80c7007403e80790222047c397802900c6047c3978029053e0f2425582151665018e09b806300f63c5a09bd05b03ea3c2a088c01d00fa044403c412f833e011a08bc78d0f1501f608b812f00e20454775803113ae01f2097c117003a3eec7dc83cd04a22dac26b4117803a04440148071022a08c47888e37049e09fc09341118f1a1bfc36d89c909a503ce0dc804080c70f240f1401d82c2004c750801d0026018c5ba81eb208502c608b821680e310e4884406380e2004c00e8f090772413c1278b8300c5028e1db8493035a0a1412a4071802600747178b6500e102660b7804681171464549401d803a022c7f980a31d1a3fd40b88ffa811700740098ea10132000c254904706fa022c826867f0329028e00180a2803b058400e80131d42026678483012085007604c8ea1003a38bc0118bc90422412a04cc321048202c474080991cbd02c612083210a520eec058849704223c4a058c0a3004201ea051c529063a0e1204cc22d00f5022e09e904280eb01d409480db011602a403c8099005a2fc417e86db0dfe028a04cc03b00ea04a4045845910aa08fc06d408b80ea036c094808b00f202640168bf10db61bfc0ff80a389723c4204cc03b00ea04a406d808b00f2161c785824f014602c40998e31034e414a045c03b00ea036c2c380b102522154671843903ad01d601d858700ea1eec28a80db01160264054807903da3c440978f0a8133022c83982fd20b5022e01d858700ea1eec28a80db0222022c0f681371c29022e054820a80eb05240cf8138807700ec16f807501160df442a80a90131022e01d858900ea0df4079807904c20b5a01dc16100ea0df4009803b015201e40458b75209a065678481c11ecd022e016819501161bfc0e782071e290656839907703a63dd2045c02d17e100ee03a837d01e600ec03c407581160b7c009808b00ea06540ec4075825201d20f0cae91edd01d601b80748117004c04581e10b1613d40a48013028e02a4128816f01aa1c040f68f17015e3baa045c08b20ae13d400981f102de07b478941f181b64012045c013011604a40f0c1d903c2428c7938f85049e21540c041e18026076482c8a371e1607047b441d981b6400a0e7c207057231fc76d416f87da05ba045c08b0b060492045c08b0b0610e40328c03072208941e8408b806e10e41b9910906ee05d40e4839b01160f44266870c83930dbc250409d813a2d8a061c0c31e1502ae05586f70f01071e6f085171bc506ee7dc85171f6d06c61149050833f00f458140e584f6071c0e480e502f10656581823e830b00040bdc0251c7905de3748b0a82df2b3c833416b8a3a3efa045c037010a01fc045839a82d300dc27283df1991058606d80131fe5054e2b68a3a828f036c7f941418b0e02a402b84350282))) (q (q (ReplayFast.packedGroup 6 0x1c60782711dca29947ab40a5800e1adc054837705ba05ec77b8fa7151e3f6a04bc2b9012d01861ba83710e220b2a02fc58706a20184242805e813f408411586dd0a5a093c0c488790046409404f8f588147004c80c90251eb209d4220808b0072032c00f401b8226006a01bc03702c9027e01b8180813b00dc0f6409b806e059a04cc0370295025e01b8608812700dc0964055806e0152046c0370ccd020e01b80a6810300dc1c34049806e14e200fc037012d006e29383b517320ee400d81150026024c00e8e950172007c2c38351043a104c046840b078a0fac2678283009240f47b0902b01c23eb2024c0491b9e37646eb82931b51012608c8be70101007608a8527076a0124041821d003a07a2049c3b91c51022e01b80d481131dec3b883510746041a040c3e7205501ee01b88d680e700dc0f5406b806e03da031c0370159006601b801880b700dc05d404784ea1a9a021c0370f4100f60648ea905fa04a47514039808e00de01c803d002600dc040403f8572416a01cc2df00e500de094805b007201cc049861d007e018c05581e10086039c345808b006e01ec044806b1656095a049c07516c900e601c808180e60b7c0cf4039807201ca02dc08100b6044c039405b80b62c22040d01b00b7016c00b80930101016e02d8093800e0584049801703c1024e3d48062805f00bc80c408d882e0e6200ec3730039022e0a8807382de04a442a406d977a11dc0a4406b805201b2031c06b00c601ca040cf110a3a3c5a039c19f02de006c34f406b80d601cc0088081156e071a043c3890d5901ce040807300d6071c28a843100fa1a42040c073003604a434f407380d601cc28f8de300262adc28f8075209101ce039806a80fb2adc03a407380e62adc6ee4073802601be03a904280d74084584851f0a2e406c089901e80bb01740e2800d06fa001c023802d00f202a407886b71ce209c41004063800e005c0b0405d800e147c01e80171ff5016e0038ef8805f001c7f98017209d008e01183671b9a407c8108eff049e02c40864023a032008c8108dcd1eb2407c77f80f30a2e04ac115824f019a011c80e86a10e0202cc12380eb02823ea2011c17f00463a548109019005e21540e2901a805f028c80f812b0f1a3ea2011c09b005e03c401186c90fb5008e10c820d06561aca00fc01f1cfe008c70e401f804a1112006c161000f00340038071003d01362bf85e5086e16a200fc013000e028400f4035806a040200fc855003e056201ac4490f9900ce0e681e7029206440e5825c803f017400380a110aa01aa007c6b7180602a41de800e801b007c01a8321003e0d9c006401f803e00d4003861d176201ba00fc035000e04dc01a80070c3a00cc0518057076e4424031842d009a41a4825906f1d56007c830404d82de02f43aa80d50e02094c02d82470b32013403e8623094a41ca00dc3770035015e02b910880c70dbc1bb806280af10d405183b702ea0954068809f023500d601a80070142215201ac159000e028442a8007006a0d9c050813b06ca015c7b58f6d036a01047b74035800e028401a912300df04ec76d405d800e02840374035806a001c050805d00df04e4087405d90aa04ec7b7804700ba00b421e8c9f1e7501ae09d811680af1af409d8daa806b001c050859d018e035409d90e10ce63dc47ba8f6d17fe094c7b98035015e161c21680571e75017e224842280b7413c82380358c46146450c80bc804300bc0f3809d02f1001e0068367001a008401a837700b61454003801b0f26022c012805f00d601ca030c3750e19016e010805b0f420574012813b1e75016e01a8007004238bc7d882f1004a04fc7b3403f8156009402140358042040c0438ae50042040c04387a11ecd0086010803f01e200d40438ae4807f008401f40398072054201fc0d501e200d400040218072016a006c00d1b1600fc01080b5004a37746dc805b82a204c4054805a807f021c6d54007800e1adc0304031895605a2007c16b06f50036006803f020a01bc0408021006205440aa8241001d020604686e7017e020409e83650285020606d809880df13cc07f816f02760294023400d807e0d9403780c3024e09c400681b5036101862c48113098500fe01f8129020a00fc03781030186338c0498061024d01be04382891ed101861298271085a11fa02dc0390926038c0fc8cbb0476047201fc10500b600840308151014a003e082819304e22c9c0fc818f00de06a43e58c9103360cac19a86e70dca09f434390e1001e2ee478b80811e1d003e7898e39019a003c01f8a0c814b3dc476d825305c63cec0528f751eda04b405e862304e61d547b98599092602a42c38c1a80c3016c082803502660184049812704e2030c5dc80c50e02057c06a40c584e22ee406686fb228242f458580c5033a066c25e8309036608143024127837a3da2049cf71209638e4049905680b7041409780871eea021c0468f7102b6049c76d808d0dfe094c0a280af1eda016c740824305e1049e01b81511ed904160098105024e05a635b8c03000e1422093c10502da160c601800502620ec41c8817107a211bc1bd870d0bc613340b4803100d6049a0b8c1230da505b6082858308721adc60180a90246040c2d78087011a092c7ba8f3b0dfe02ba0b5c4e308c612641e84105895604120a8c527076a) (ReplayFast.packedGroup 6 0x7e001800b004602a47df8129003d008e0548fb8803b02a400e8eea803f0bf47d9401d803a3c5c7888003001604a417e8f0a803b3c44001800b003601d405480050bf60ae406b801d029e3c542c3806500ea2adc00280df07b2016c17e801f0e463c2c13583590a4e34a40608f0f0afa054a00ec3d91e19006e77f80030016006c01389e8803727a40008129003a408a005c0131e12002c009816101522dcc17880010106412a005c01320323fcc8238ab700020f64009801b1a7641146ed80230352002c0c64023802600048258253000a026c240904d04d6311a00dc01307b241140c781a900824122001c00302fe01d4009809d1e11000e0018efe80230ae404c400b8316069406781a28007008c054817f0052000c03a801b004e01e2001c52d0002093c054801302fe001480c80110076002c2c382f1000601e403282470dfe1be435086bb21d600ac71783c113ee016421683cf016e37ba015c0fd173611e482740298052004c80c817f049e0044015824f002641240f99042805700040a680a9002604a402b814f05e21bb40fb8b36805305fc03a809f203d009e80d802d0085008e127800504e20152002c013000a3da408b8f668043093c02a401d984a020a002c0a9000a04a47ba8f711db63cec15c8082800704a4001801d0951003e54c868300c5002e07d803a8003300c1d18005004200042c184390026002c1bb86b70152118c202800f00f2009c011806f2035008e21e801300461bec86190bd06b23ddc83c876b2005008e15c82490e22013a007c3a3000e008c80d80271f51002e60183a3000a008421e80010b0610e4009800b000e1adc05484630046406c38a802700663eaa005cc030746001401080010bf6160c21c8013001603e41de8323001e053c03c87cd06e600d415c84cd00520a0c013901b009e2ea456a8bad01d217fc54387271755009e23c80268017000460183a3000a008421e85830872002c01580450186049c138802f1fea1f246ee402f81da1ea405a402b8056023480d8f691e1603bc6ee402b88ea10a4054807908f20ae480d813f1ed1002e0028439002601d401d801101ca3c247f990452086376c0058e2e800b300c00085fb000a04c40388135022a008421e85830872004c1d18391071a10a4231870d08921334014802b000e048c554855706ee063404881df1d2a028c025402b850617ec0a781f70056013403d86ec805707dc4f080d3169a2d2c3038b508053008c01d402188720f441a880690041009e0b980970e55008661a80a9000210e42c1835107a20e8c23a802100f2009c4fb8103085e17ec01f8036804f17ec0924021986a02a400085fb0872160c1a8816b0026001c011901b0042092c2d784ed0321008621c8351074630d40548001000e04447d4400180021ada005c027011d0006000800b0026300c010802300ea413a011c40507b22adc1bd402181520084005816a804300040058583087204540028c03080a0e44211846303d2112401d812307b22aa2000c001204e002e00083f10016300c01080290046406a014c0110b7a070c5de8086804700040058021007a004c1fd9018804310e41b8837505961e7c0098061089e00c426684cb1709002e010800b00e600f2010c00b007a0fc421c8ce31f6600a401c400b825200c460183a30872002c017802307b2004c2c18ce3080a00841968ba506f6118c1a18475188a1e7c10484e307c602140b181a10352014c04a85ad04961884255858b0056193402e8f6b00923dba02ec4ab1f0a0bf47c9402ba0e200ac835804997f215b43b7875d0091014e255843919c6004c0298fc71f8601047e240538b0610e42d6824b0b16004c0298f77210237ac2418f1880a700b4040872d01b241140449048804700c4005802f0872300c202812919c61e7c009901b00460dcc3e682cb099a10f4265807f00a606441259019006600b41a48f610c9a40f2026c121021629b407a8a7280673ce40698ee902ee36da011c129087200c460184050026160c671800b005e00843cf8022804300cc1bd8021188900be21c8c03080a04a4671879f0b06004c006802f06f6008c026802188de18cc2d6825b004100be60184050069008e197832d080a0dec0ed84e3031a0f8c117400d84f601b2005c4390062300c20283a3025212ac009800b001a2f7c07281dd06f500360098023028d002e67180790b06004c01d901b005a12b4392872f010211d4211843d06b20af481440018026001c0008017028d00060c98013005e002c006800100be01748578dfb1e5e0ddc1d5909c80bf0174000800d0016017c6fd837700ed00062c1843900e200140008725050e0e446014077a13a27e4797405f8872002c6d9805f1f19002e0038161000e06bc00581d100ee029407c8c0300f20e8c053843d07a211d4055802d011902ae79780dd215d029e0f28619005a013a052c001011501de2c1843900e20004392837303920a1a034c3910009002e0d7800b0b0610e4034824f0dae09c47c880a70e4a1dcc5888487033215847cb40699e623b9413884e715b61e92000c0070dba1c0405280ab00d2400433986dd035e32b472c8077000242dc0138115215d01a60038da51c0601a46e540ab83a200040c286dd014a029c7288fdb004e04c484e40a7800e029c6d28dcb13f236ca053c6730dba)) (q (ReplayFast.packedGroup 3 0xf64016802520a2015c719400f80ea14bc0d48005019a0f645ea8014801b003c03a801f0b0e14bc0d48023156e016c0458de502ae362c08f800d1b25008e049806304d6430c3ab840706b1007e002806b00ea2adc6f3400f80ea003c125801e801f00140c781a9001d007e00280cd0086022c3518701143602ca000c01d0006002c00d801f000201d40c7824b01523ef43268004800301d41ec80050152070c0118dbb1fb20334220804704a600047eb402380ea070c0d480050152003c6df860d000236f200fc01b0006002c03a83d90b0e0194011801f0bf614bc0d480a91f6a01040338fb30a560f1c5f380a10205) (q (ReplayFast.packedGroup 1 0x9c40108001002e001400180111e2d000e000800504e202a408480548003000c005801b003a0004006807507b2001403e8ddf0a5e06a4028800f00ea) (ReplayFast.packedGroup 0 0x640048001000e004c0a38001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30261 : (runProg 6 (evenMask 217) (s30261,get4 s30261 0) p30261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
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
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h50 h51 h57 h66 h67 h74 h75 h85 h89 h98 h100 h105 h110 h114 h115 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30261 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4019,(R (R Z7511 u21 21) u85 85),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1165,Z4898,Z1165,Z1165⟩,⟨(R u112 Z2064 112),(R Z5836 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3109,(R Z6878 u119 119),Z3109,Z3109⟩⟩,⟨⟨(R Z349 u67 67),(R Z4186 u127 127),Z7774,(R Z349 u67 67)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5116,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2319,(R Z6106 u75 75),Z2319,Z2319⟩,⟨Z3351,(R (R Z7070 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z647,Z4379,Z647,Z647⟩,⟨(R u32 Z1576 32),(R Z5291 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2628,(R (R Z6404 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3561,(R Z7221 u74 74),Z3561,Z3561⟩⟩,⟨⟨Z894,Z4607,Z894,Z894⟩,⟨Z1875,Z5540,Z1875,Z1875⟩,⟨(R u113 Z2924 113),(R Z6700 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3823,(R Z7369 u75 75),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,Z4059,(R (R (R Z7574 u21 21) u85 85) u119 119),Z194⟩,⟨(R u32 Z1212 32),Z4932,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u105 Z2128 105),(R Z5870 u127 127),(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨Z3158,Z6937,Z3158,Z3158⟩⟩,⟨⟨Z391,Z4230,Z7809,Z391⟩,⟨(R u96 Z1445 96),Z5161,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2352 48),(R Z6182 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3418,(R (R Z7109 u21 21) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨(R u32 Z1632 32),Z5371,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u49 Z2698 49),(R (R Z6471 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3647,(R Z7263 u74 74),Z3647,Z3647⟩⟩,⟨⟨(R Z984 u115 115),Z4675,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R Z1923 u97 97),Z5603,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2984,(R Z6761 u74 74),Z2984,Z2984⟩,⟨Z3857,(R Z7407 u119 119),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z261,Z4102,Z7632,Z261⟩,⟨Z1250,Z5051,Z1250,Z1250⟩,⟨Z2209,(R (R Z5984 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3226,Z7003,Z3226,Z3226⟩⟩,⟨⟨Z522,Z4278,Z522,Z522⟩,⟨(R (R Z1513 u85 85) u89 89),Z5213,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2410 48),(R (R (R Z6245 u21 21) u75 75) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3454,Z7149,Z3454,Z3454⟩⟩,⟨⟨Z736,Z4471,Z736,Z736⟩,⟨(R u96 Z1654 96),Z5438,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2768,(R (R Z6491 u21 21) u85 85),Z2768,Z2768⟩,⟨Z3710,(R Z7301 u75 75),Z3710,Z3710⟩⟩,⟨⟨Z1017,Z4722,Z1017,Z1017⟩,⟨(R u98 Z1969 98),(R Z5706 u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6793,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3877,Z7453,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z300,Z4135,(R (R Z7675 u21 21) u85 85),Z300⟩,⟨(R Z1355 u89 89),Z5070,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2269 112),Z6046,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3319,(R Z7044 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R Z617 u74 74),Z4335,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1535 32),Z5261,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2471 48),Z6342,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3500,(R (R Z7185 u74 74) u75 75),Z3500,Z3500⟩⟩,⟨⟨(R Z772 u75 75),Z4522,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z5501,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨Z2797,(R Z6616 u119 119),Z2797,Z2797⟩,⟨Z3767,(R (R Z7328 u75 75) u119 119),Z3767,Z3767⟩⟩,⟨⟨Z1114,Z4769,Z1114,Z1114⟩,⟨Z2021,(R Z5751 u127 127),Z2021,Z2021⟩,⟨Z3078,(R (R Z6824 u21 21) u85 85),Z3078,Z3078⟩,⟨Z3979,Z7482,Z3979,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z4034,Z7543,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1191,Z4904,Z1191,Z1191⟩,⟨(R u112 Z2071 112),(R Z5851 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3130 u57 57),Z6888,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z354,Z4195,Z7786,Z354⟩,⟨Z1413,Z5132,Z1413,Z1413⟩,⟨(R u105 Z2334 105),(R (R Z6123 u21 21) u85 85),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3375,(R Z7078 u119 119),Z3375,Z3375⟩⟩,⟨⟨Z652,Z4391,Z652,Z652⟩,⟨(R u32 Z1580 32),Z5304,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),Z6428,(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3591,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4630,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1897,Z5569,Z1897,Z1897⟩,⟨(R u113 (R u105 Z2936 105) 113),Z6712,(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩,⟨Z3828,(R Z7374 u75 75),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4070,Z7600,(R u1 Z205 1)⟩,⟨(R u32 Z1219 32),Z4957,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u105 (R Z2134 u97 97) 105),(R Z5887 u74 74),(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨Z3180,(R (R Z6959 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4239,(R Z7813 u119 119),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u96 Z1452 96),Z5183,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2362 48),(R Z6200 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3427,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3427,Z3427⟩⟩,⟨⟨Z679,Z4438,Z679,Z679⟩,⟨(R u32 Z1642 32),(R Z5411 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2724 113),(R (R Z6476 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3665,(R (R Z7268 u74 74) u119 119),Z3665,Z3665⟩⟩,⟨⟨Z989,Z4687,Z989,Z989⟩,⟨Z1934,Z5658,Z1934,Z1934⟩,⟨(R Z2993 u114 114),(R Z6766 u75 75),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3862,(R (R Z7411 u21 21) u85 85),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4110,(R (R (R Z7656 u21 21) u85 85) u119 119),(R Z269 u2 2)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R Z5056 u127 127),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u105 Z2227 105),(R Z6014 u119 119),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3234,Z7008,Z3234,Z3234⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4294,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5227,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2431 112),(R Z6288 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,Z7161,Z3460,Z3460⟩⟩,⟨⟨Z740,Z4486,Z740,Z740⟩,⟨(R u96 Z1658 96),(R Z5442 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2775,Z6571,Z2775,Z2775⟩,⟨Z3735,(R Z7306 u75 75),Z3735,Z3735⟩⟩,⟨⟨Z1024,(R Z4730 u127 127),Z1024,Z1024⟩,⟨Z1990,Z5723,Z1990,Z1990⟩,⟨(R (R Z3046 u115 115) u127 127),Z6804,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩,⟨Z3881,Z7458,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z310,Z4147,(R (R Z7679 u21 21) u85 85),Z310⟩,⟨(R Z1359 u74 74),Z5083,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R (R Z6053 u21 21) u85 85),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3323,(R Z7050 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z622,Z4351,Z622,Z622⟩,⟨(R u96 Z1549 96),Z5265,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2476 112),(R (R Z6354 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3506,(R Z7189 u74 74),Z3506,Z3506⟩⟩,⟨⟨Z777,Z4531,Z777,Z777⟩,⟨(R u100 Z1850 100),(R Z5508 u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2810 u51 51),Z6656,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3774,(R (R (R Z7335 u21 21) u75 75) u85 85),Z3774,Z3774⟩⟩,⟨⟨Z1134,Z4779,Z1134,Z1134⟩,⟨(R Z2027 u119 119),Z5794,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3087,(R (R Z6828 u21 21) u85 85),Z3087,Z3087⟩,⟨Z3987,Z7488,Z3987,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z4043,(R Z7557 u119 119),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4912,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u105 Z2110 105),Z5860,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3140,(R Z6902 u74 74),Z3140,Z3140⟩⟩,⟨⟨Z366,Z4206,(R Z7792 u119 119),Z366⟩,⟨(R u32 Z1424 32),Z5141,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2338 105),Z6148,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3393,(R Z7091 u119 119),Z3393,Z3393⟩⟩,⟨⟨Z657,Z4403,Z657,Z657⟩,⟨(R u96 Z1600 96),(R Z5309 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u100 Z2674 100),(R (R Z6458 u21 21) u85 85),(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3615,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3615,Z3615⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4638,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1905,Z5581,Z1905,Z1905⟩,⟨Z2962,Z6735,Z2962,Z2962⟩,⟨Z3832,(R Z7387 u75 75),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4079,Z7609,(R u65 Z225 65)⟩,⟨(R u96 Z1235 96),Z4979,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2159 u41 41),Z5946,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3189,(R (R Z6974 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z478,(R Z4250 u127 127),(R Z7837 u119 119),Z478⟩,⟨Z1466,(R Z5189 u127 127),Z1466,Z1466⟩,⟨(R u48 Z2402 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3436,Z7137,Z3436,Z3436⟩⟩,⟨⟨Z695,Z4454,Z695,Z695⟩,⟨(R u96 Z1646 96),Z5418,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2748,(R (R Z6481 u21 21) u85 85),Z2748,Z2748⟩,⟨Z3671,(R Z7282 u74 74),Z3671,Z3671⟩⟩,⟨⟨Z993,Z4703,Z993,Z993⟩,⟨(R u98 Z1951 98),Z5681,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2998 u114 114),(R Z6777 u75 75),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3868,(R (R Z7425 u21 21) u85 85),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z288,(R Z4118 u127 127),(R (R Z7661 u21 21) u85 85),Z288⟩,⟨(R u25 Z1316 25),Z5061,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2242,Z6026,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7026,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z580,(R Z4310 u127 127),Z580,Z580⟩,⟨(R u32 Z1521 32),Z5241,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2456 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3465,(R Z7168 u119 119),Z3465,Z3465⟩⟩,⟨⟨Z747,Z4499,Z747,Z747⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z5453 u127 127),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R Z2782 u114 114),(R Z6585 u119 119),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3758,(R Z7315 u75 75),Z3758,Z3758⟩⟩,⟨⟨Z1035,Z4742,Z1035,Z1035⟩,⟨Z1999,Z5738,Z1999,Z1999⟩,⟨(R (R Z3051 u115 115) u127 127),Z6812,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩,⟨Z3885,Z7465,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4159,(R (R (R Z7683 u21 21) u85 85) u119 119),(R Z326 u3 3)⟩,⟨(R u25 Z1374 25),Z5094,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u112 (R u100 Z2286 100) 112),Z6080,(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3327,(R (R (R Z7056 u21 21) u75 75) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z632,Z4363,Z632,Z632⟩,⟨(R u96 Z1559 96),Z5280,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2484 112),Z6382,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3515,(R Z7197 u74 74),Z3515,Z3515⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4539,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u100 (R u98 Z1857 98) 100),(R Z5520 u127 127),(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨Z2864,Z6672,Z2864,Z2864⟩,⟨Z3799,(R (R (R Z7340 u21 21) u75 75) u85 85),Z3799,Z3799⟩⟩,⟨⟨Z1141,(R Z4812 u127 127),Z1141,Z1141⟩,⟨(R u48 Z2032 48),(R Z5813 u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3099,Z6854,Z3099,Z3099⟩,⟨Z3998,Z7499,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z4051,(R (R Z7569 u21 21) u85 85),(R u100 Z185 100)⟩,⟨(R u32 Z1203 32),Z4923,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u105 Z2116 105),Z5866,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R Z3154 u127 127),(R (R (R Z6920 u21 21) u75 75) u85 85),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z379,Z4219,Z7805,Z379⟩,⟨(R u32 Z1431 32),Z5146,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2345 u110 110),Z6162,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3399,Z7099,Z3399,Z3399⟩⟩,⟨⟨Z667,Z4411,Z667,Z667⟩,⟨(R u96 Z1606 96),(R Z5339 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2686 49),(R (R Z6463 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3619,(R Z7257 u74 74),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4650,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1918 u97 97),(R Z5585 u127 127),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6745,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3849,(R Z7395 u75 75),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4091,Z7625,(R u65 Z238 65)⟩,⟨(R u96 Z1242 96),Z5007,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u105 (R u98 Z2170 98) 105),Z5958,(R u105 (R u98 Z2170 98) 105),(R u105 (R u98 Z2170 98) 105)⟩,⟨(R Z3207 u110 110),(R (R Z6979 u21 21) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4258,(R Z7850 u119 119),(R (R Z484 u2 2) u9 9)⟩,⟨(R u25 Z1485 25),Z5202,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u48 Z2406 48),(R Z6228 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3446,Z7143,Z3446,Z3446⟩⟩,⟨⟨(R Z721 u110 110),Z4462,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1650 96),Z5434,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2755 u50 50),(R (R Z6486 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3680,(R Z7294 u75 75),Z3680,Z3680⟩⟩,⟨⟨Z1005,Z4711,Z1005,Z1005⟩,⟨Z1960,(R Z5692 u127 127),Z1960,Z1960⟩,⟨Z3009,(R (R Z6781 u21 21) u85 85),Z3009,Z3009⟩,⟨Z3873,(R (R (R Z7430 u21 21) u85 85) u119 119),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4126,(R (R Z7665 u21 21) u85 85),(R Z295 u66 66)⟩,⟨Z1333,Z5066,Z1333,Z1333⟩,⟨(R u48 Z2254 48),(R Z6034 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7036,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z591,Z4319,Z591,Z591⟩,⟨(R u32 Z1531 32),Z5252,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2462 48),Z6318,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3493,(R (R Z7175 u74 74) u75 75),Z3493,Z3493⟩⟩,⟨⟨Z765,(R Z4510 u127 127),Z765,Z765⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z5478,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z2789,Z6612,Z2789,Z2789⟩,⟨Z3762,(R (R (R Z7320 u21 21) u75 75) u85 85),Z3762,Z3762⟩⟩,⟨⟨Z1039,Z4757,Z1039,Z1039⟩,⟨Z2010,(R Z5746 u127 127),Z2010,Z2010⟩,⟨Z3067,Z6817,Z3067,Z3067⟩,⟨Z3931,Z7477,Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z336,Z4171,Z7770,Z336⟩,⟨Z1395,Z5104,Z1395,Z1395⟩,⟨Z2315,Z6096,Z2315,Z2315⟩,⟨Z3335,(R Z7065 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R Z639 u9 9),Z4371,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1572,(R Z5284 u127 127),Z1572,Z1572⟩,⟨(R u113 Z2515 113),Z6392,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3553,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4550 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1863 100),Z5529,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2890 u119 119),Z6684,(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3813,(R Z7364 u75 75),Z3813,Z3813⟩⟩,⟨⟨(R Z1145 u85 85),(R Z4848 u127 127),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2045 48),Z5825,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3104,Z6861,Z3104,Z3104⟩,⟨Z4007,(R (R Z7507 u21 21) u85 85),Z4007,Z4007⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4022,Z7531,(R u65 Z28 65)⟩,⟨Z1167,(R Z4900 u127 127),Z1167,Z1167⟩,⟨(R u112 Z2065 112),(R Z5837 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3115,Z6883,Z3115,Z3115⟩⟩,⟨⟨(R Z351 u67 67),(R Z4187 u127 127),Z7775,(R Z351 u67 67)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5122,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2320 u41 41),Z6110,(R Z2320 u41 41),(R Z2320 u41 41)⟩,⟨Z3352,Z7073,Z3352,Z3352⟩⟩,⟨⟨Z648,Z4386,Z648,Z648⟩,⟨(R u32 Z1577 32),Z5293,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2646,Z6414,Z2646,Z2646⟩,⟨Z3564,(R Z7222 u74 74),Z3564,Z3564⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4611,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1879,(R Z5541 u127 127),Z1879,Z1879⟩,⟨(R u113 (R u105 Z2927 105) 113),Z6702,(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩,⟨Z3824,(R Z7371 u75 75),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4062,(R (R Z7575 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R u32 Z1215 32),Z4940,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u105 (R Z2130 u97 97) 105),(R Z5871 u127 127),(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨Z3163,(R (R Z6947 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z403,Z4234,Z7810,Z403⟩,⟨(R u96 Z1446 96),Z5163,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3420,(R (R Z7110 u21 21) u85 85),Z3420,Z3420⟩⟩,⟨⟨Z676,Z4426,Z676,Z676⟩,⟨(R u32 Z1633 32),(R Z5372 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2705 u21 21),(R (R Z6472 u21 21) u85 85),(R Z2705 u21 21),(R Z2705 u21 21)⟩,⟨Z3649,(R Z7264 u74 74),Z3649,Z3649⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4678,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1924,(R Z5624 u127 127),Z1924,Z1924⟩,⟨Z2985,(R Z6762 u74 74),Z2985,Z2985⟩,⟨Z3859,Z7408,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z262,Z4103,(R (R Z7652 u21 21) u85 85),Z262⟩,⟨(R u25 Z1255 25),Z5052,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u105 Z2217 105),Z5998,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3228,Z7004,Z3228,Z3228⟩⟩,⟨⟨Z531,Z4282,Z531,Z531⟩,⟨(R (R Z1514 u85 85) u89 89),Z5217,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2411 48),(R (R (R Z6246 u21 21) u75 75) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3455,Z7150,Z3455,Z3455⟩⟩,⟨⟨Z737,Z4478,Z737,Z737⟩,⟨(R u96 Z1655 96),Z5439,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2769,(R (R Z6492 u21 21) u85 85),Z2769,Z2769⟩,⟨Z3715,(R Z7302 u75 75),Z3715,Z3715⟩⟩,⟨⟨Z1018,Z4723,Z1018,Z1018⟩,⟨(R Z1974 u110 110),(R Z5707 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3028,(R (R Z6794 u21 21) u85 85),Z3028,Z3028⟩,⟨Z3878,Z7455,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z302,Z4138,(R (R Z7676 u21 21) u85 85),Z302⟩,⟨(R (R Z1356 u74 74) u89 89),Z5071,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 (R u100 Z2273 100) 112),Z6048,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3320,(R Z7045 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z618,Z4338,Z618,Z618⟩,⟨(R u96 Z1546 96),Z5262,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2473 112),Z6348,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3501,(R (R Z7186 u74 74) u75 75),Z3501,Z3501⟩⟩,⟨⟨(R Z773 u75 75),Z4523,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u100 (R u98 Z1846 98) 100),Z5503,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨Z2802,Z6622,Z2802,Z2802⟩,⟨Z3769,(R Z7330 u75 75),Z3769,Z3769⟩⟩,⟨⟨(R Z1119 u21 21),Z4772,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z2024 u119 119),(R Z5752 u127 127),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3080,(R (R (R Z6825 u21 21) u85 85) u119 119),Z3080,Z3080⟩,⟨Z3982,(R Z7483 u119 119),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4035,Z7552,Z141⟩,⟨(R Z1195 u85 85),Z4906,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z5852 u127 127),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨(R Z3131 u57 57),(R (R Z6889 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z356,Z4198,(R Z7787 u119 119),Z356⟩,⟨(R u32 Z1414 32),Z5133,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2335,(R (R Z6124 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3384,Z7082,Z3384,Z3384⟩⟩,⟨⟨Z653,Z4398,Z653,Z653⟩,⟨(R u32 Z1581 32),Z5305,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u100 Z2671 100),Z6432,(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3595,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3595,Z3595⟩⟩,⟨⟨Z920,Z4631,Z920,Z920⟩,⟨Z1899,Z5570,Z1899,Z1899⟩,⟨Z2946,(R (R Z6719 u21 21) u85 85),Z2946,Z2946⟩,⟨Z3829,(R Z7375 u75 75),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4071,(R Z7601 u119 119),(R u1 Z207 1)⟩,⟨(R u32 Z1221 32),Z4959,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u105 (R Z2135 u97 97) 105),Z5930,(R u105 (R Z2135 u97 97) 105),(R u105 (R Z2135 u97 97) 105)⟩,⟨Z3181,Z6963,Z3181,Z3181⟩⟩,⟨⟨Z471,Z4242,Z7815,Z471⟩,⟨(R u96 Z1456 96),Z5184,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2363 48),(R Z6202 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3430,(R (R Z7115 u21 21) u85 85),Z3430,Z3430⟩⟩,⟨⟨Z680,Z4442,Z680,Z680⟩,⟨(R u96 Z1643 96),(R Z5414 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R (R Z6477 u21 21) u85 85) u119 119),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3666,(R Z7269 u74 74),Z3666,Z3666⟩⟩,⟨⟨Z990,(R Z4690 u127 127),Z990,Z990⟩,⟨(R Z1945 u34 34),Z5661,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2994 u114 114),(R (R (R Z6767 u21 21) u75 75) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3863,Z7414,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4111,(R (R Z7657 u21 21) u85 85),(R Z270 u2 2)⟩,⟨Z1307,Z5058,Z1307,Z1307⟩,⟨(R u105 Z2229 105),(R Z6016 u119 119),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3235,Z7010,Z3235,Z3235⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4298,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5230,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2432 112),(R Z6290 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,Z7162,Z3462,Z3462⟩⟩,⟨⟨Z741,Z4490,Z741,Z741⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5443,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2776,Z6572,Z2776,Z2776⟩,⟨Z3739,(R Z7307 u75 75),Z3739,Z3739⟩⟩,⟨⟨Z1028,(R Z4731 u127 127),Z1028,Z1028⟩,⟨Z1993,(R Z5724 u127 127),Z1993,Z1993⟩,⟨(R (R Z3047 u115 115) u127 127),Z6805,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩,⟨Z3882,Z7459,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z320,Z4154,(R (R Z7680 u21 21) u85 85),Z320⟩,⟨Z1360,Z5089,Z1360,Z1360⟩,⟨(R u112 Z2280 112),(R (R Z6054 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3324,(R Z7053 u75 75),Z3324,Z3324⟩⟩,⟨⟨Z626,Z4354,Z626,Z626⟩,⟨(R u96 Z1556 96),Z5266,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2481 112),(R (R Z6356 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3510,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4534,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u100 Z1851 100),Z5514,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2813 u51 51),Z6664,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3793,(R (R (R Z7337 u21 21) u75 75) u85 85),Z3793,Z3793⟩⟩,⟨⟨Z1137,Z4799,Z1137,Z1137⟩,⟨(R Z2028 u119 119),Z5804,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3088,Z6848,Z3088,Z3088⟩,⟨Z3990,(R (R Z7489 u21 21) u85 85),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),(R Z4046 u127 127),Z7560,(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨(R Z1199 u119 119),Z4915,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u105 Z2112 105),(R Z5862 u127 127),(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨Z3141,(R Z6903 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z372,Z4207,(R Z7793 u119 119),Z372⟩,⟨(R u32 Z1425 32),Z5143,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2339 105),Z6150,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3394,Z7094,Z3394,Z3394⟩⟩,⟨⟨Z660,Z4406,Z660,Z660⟩,⟨(R u96 Z1601 96),(R Z5312 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6460 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3616,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3616,Z3616⟩⟩,⟨⟨Z936,Z4643,Z936,Z936⟩,⟨Z1906,Z5582,Z1906,Z1906⟩,⟨Z2965,(R (R Z6736 u21 21) u85 85),Z2965,Z2965⟩,⟨Z3842,(R (R Z7388 u75 75) u119 119),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4086,(R Z7619 u119 119),(R u65 Z227 65)⟩,⟨(R u96 Z1236 96),Z4985,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2162 u34 34),Z5950,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3191,(R (R Z6976 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z4251 u127 127),(R Z7838 u119 119),(R (R Z480 u2 2) u9 9)⟩,⟨(R u25 Z1472 25),(R Z5192 u127 127),(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u48 Z2403 48),(R Z6222 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3437,Z7139,Z3437,Z3437⟩⟩,⟨⟨Z697,Z4455,Z697,Z697⟩,⟨(R u96 Z1647 96),Z5422,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2749,(R (R Z6482 u21 21) u85 85),Z2749,Z2749⟩,⟨Z3672,(R Z7290 u74 74),Z3672,Z3672⟩⟩,⟨⟨Z995,(R Z4706 u127 127),Z995,Z995⟩,⟨Z1954,Z5684,Z1954,Z1954⟩,⟨Z2999,(R Z6778 u75 75),Z2999,Z2999⟩,⟨Z3869,(R (R Z7426 u21 21) u85 85),Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z289,(R Z4119 u127 127),(R (R Z7662 u21 21) u85 85),Z289⟩,⟨(R u25 Z1317 25),Z5062,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R u48 Z2243 48),Z6028,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7029,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z586,Z4314,Z586,Z586⟩,⟨(R u32 Z1522 32),Z5242,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2457 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3467,(R Z7169 u119 119),Z3467,Z3467⟩⟩,⟨⟨Z748,Z4502,Z748,Z748⟩,⟨Z1765,Z5455,Z1765,Z1765⟩,⟨(R Z2783 u114 114),(R Z6586 u119 119),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3759,(R (R Z7316 u75 75) u119 119),Z3759,Z3759⟩⟩,⟨⟨Z1036,Z4746,Z1036,Z1036⟩,⟨Z2001,Z5743,Z2001,Z2001⟩,⟨Z3052,(R Z6814 u119 119),Z3052,Z3052⟩,⟨Z3886,Z7466,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z330,Z4162,(R (R (R Z7684 u21 21) u85 85) u119 119),Z330⟩,⟨(R u25 Z1375 25),Z5097,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u112 Z2287 112),Z6084,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3328,(R Z7060 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z633,(R Z4366 u127 127),Z633,Z633⟩,⟨(R u96 Z1560 96),Z5281,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2485 112),Z6384,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3528,(R (R Z7198 u74 74) u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4543,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u100 (R u98 Z1858 98) 100),Z5524,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨Z2865,(R Z6676 u119 119),Z2865,Z2865⟩,⟨Z3800,(R (R (R Z7341 u21 21) u75 75) u85 85),Z3800,Z3800⟩⟩,⟨⟨(R Z1142 u85 85),Z4814,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2038 48),Z5814,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3100,Z6857,Z3100,Z3100⟩,⟨Z3999,(R (R Z7503 u21 21) u85 85),Z3999,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z186 100),Z4054,(R (R Z7570 u21 21) u85 85),(R u100 Z186 100)⟩,⟨(R u32 Z1206 32),Z4924,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u105 Z2119 105),(R Z5867 u127 127),(R u105 Z2119 105),(R u105 Z2119 105)⟩,⟨(R Z3155 u127 127),(R Z6923 u75 75),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z380,Z4222,Z7806,Z380⟩,⟨(R u32 Z1432 32),(R Z5147 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2349 48),(R Z6176 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3412,Z7101,Z3412,Z3412⟩⟩,⟨⟨Z668,Z4415,Z668,Z668⟩,⟨(R Z1624 u127 127),Z5357,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u49 Z2687 49),(R (R Z6464 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3620,(R Z7259 u74 74),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4662,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1919 u97 97),(R Z5586 u127 127),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2973,(R Z6750 u74 74),Z2973,Z2973⟩,⟨Z3852,(R (R Z7399 u21 21) u85 85),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4094,(R Z7627 u119 119),(R Z244 u85 85)⟩,⟨(R u96 Z1244 96),Z5008,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2176 98),(R Z5964 u74 74),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3208 u110 110),(R (R Z6980 u21 21) u85 85),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z485 u2 2),Z4262,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R Z1490 u21 21),Z5203,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2407 48),(R Z6230 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3447,Z7144,Z3447,Z3447⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z4466 u127 127),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1651 96),Z5435,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2757 u50 50),(R (R Z6488 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3684,(R (R (R Z7295 u21 21) u75 75) u85 85),Z3684,Z3684⟩⟩,⟨⟨Z1014,Z4715,Z1014,Z1014⟩,⟨(R u98 Z1962 98),Z5702,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z3018,Z6787,Z3018,Z3018⟩,⟨Z3874,(R (R Z7431 u21 21) u85 85),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4130,(R (R Z7666 u21 21) u85 85),(R Z296 u66 66)⟩,⟨Z1348,Z5067,Z1348,Z1348⟩,⟨(R u48 Z2255 48),(R Z6035 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7037 u74 74) u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4322,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1532 32),Z5253,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2466 48),Z6328,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3495,(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85),Z3495,Z3495⟩⟩,⟨⟨Z766,(R Z4511 u127 127),Z766,Z766⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z5480 u127 127),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2791,(R Z6613 u119 119),Z2791,Z2791⟩,⟨Z3763,(R Z7324 u75 75),Z3763,Z3763⟩⟩,⟨⟨Z1040,Z4760,Z1040,Z1040⟩,⟨Z2014,Z5748,Z2014,Z2014⟩,⟨Z3074,(R (R Z6820 u21 21) u85 85),Z3074,Z3074⟩,⟨Z3974,Z7478,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z346,Z4175,Z7771,Z346⟩,⟨Z1404,Z5106,Z1404,Z1404⟩,⟨(R Z2316 u41 41),Z6098,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3337,(R Z7066 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R Z640 u9 9),Z4374,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1573 32),Z5286,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2517 113),Z6394,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3555,(R Z7206 u74 74),Z3555,Z3555⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4551 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1869 100),Z5530,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2891 u119 119),Z6686,(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3816,(R (R Z7366 u75 75) u119 119),Z3816,Z3816⟩⟩,⟨⟨(R Z1146 u85 85),Z4854,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2050 48),(R Z5827 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3105,Z6862,Z3105,Z3105⟩,⟨Z4014,(R (R (R Z7508 u21 21) u85 85) u119 119),Z4014,Z4014⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4026,Z7536,(R u65 Z29 65)⟩,⟨(R Z1172 u21 21),Z4901,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u112 (R u100 Z2067 100) 112),Z5848,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3120,(R Z6884 u74 74),Z3120,Z3120⟩⟩,⟨⟨(R Z352 u67 67),Z4190,(R Z7783 u119 119),(R Z352 u67 67)⟩,⟨(R Z1411 u75 75),Z5123,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u105 Z2332 105),(R (R Z6121 u21 21) u85 85),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3355,Z7076,Z3355,Z3355⟩⟩,⟨⟨Z650,Z4387,Z650,Z650⟩,⟨(R u32 Z1578 32),Z5298,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6420,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3566,(R Z7224 u74 74),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4615,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1894,Z5563,Z1894,Z1894⟩,⟨(R u113 Z2930 113),Z6708,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3826,(R Z7372 u75 75),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4066,(R (R Z7576 u21 21) u85 85),(R u1 Z199 1)⟩,⟨(R u32 Z1216 32),Z4946,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u105 (R Z2131 u97 97) 105),(R Z5872 u127 127),(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨Z3176,Z6951,Z3176,Z3176⟩⟩,⟨⟨Z404,Z4235,Z7811,Z404⟩,⟨(R u96 Z1450 96),(R Z5164 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3422,(R (R Z7112 u21 21) u85 85),Z3422,Z3422⟩⟩,⟨⟨Z677,Z4427,Z677,Z677⟩,⟨(R u32 Z1636 32),(R Z5389 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2712 113),(R (R Z6473 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3651,(R Z7266 u74 74),Z3651,Z3651⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4682,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1927,(R Z5649 u127 127),Z1927,Z1927⟩,⟨Z2988,(R Z6763 u74 74),Z2988,Z2988⟩,⟨Z3860,Z7409,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z263,Z4106,(R (R Z7654 u21 21) u85 85),Z263⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R Z5053 u127 127),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u105 Z2218 105),Z6008,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3232,(R Z7005 u119 119),Z3232,Z3232⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4286,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5223,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2428 112),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3456,(R Z7159 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z738,Z4482,Z738,Z738⟩,⟨(R u96 Z1656 96),Z5440,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2770,Z6569,Z2770,Z2770⟩,⟨Z3726,(R Z7304 u75 75),Z3726,Z3726⟩⟩,⟨⟨Z1019,(R Z4726 u127 127),Z1019,Z1019⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨Z3029,(R Z6802 u119 119),Z3029,Z3029⟩,⟨Z3879,Z7456,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z308,Z4142,(R (R Z7677 u21 21) u85 85),Z308⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z5072 u127 127),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2274 112),Z6050,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3321,(R Z7047 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z620,Z4339,Z620,Z620⟩,⟨(R u96 Z1547 96),Z5263,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2474 112),Z6350,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3503,(R (R Z7187 u74 74) u75 75),Z3503,Z3503⟩⟩,⟨⟨Z774,Z4527,Z774,Z774⟩,⟨(R u100 (R u98 Z1847 98) 100),(R Z5505 u127 127),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2803,Z6624,Z2803,Z2803⟩,⟨Z3771,(R Z7331 u75 75),Z3771,Z3771⟩⟩,⟨⟨Z1121,Z4773,Z1121,Z1121⟩,⟨Z2025,Z5792,Z2025,Z2025⟩,⟨Z3081,(R (R Z6826 u21 21) u85 85),Z3081,Z3081⟩,⟨Z3983,(R Z7485 u119 119),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4038,(R Z7553 u119 119),Z158⟩,⟨(R (R Z1196 u85 85) u119 119),Z4909,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z5857,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3137,Z6892,Z3137,Z3137⟩⟩,⟨⟨Z357,Z4199,Z7790,Z357⟩,⟨(R u32 Z1418 32),(R Z5137 u127 127),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2336,Z6134,Z2336,Z2336⟩,⟨Z3385,(R (R Z7083 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z654,Z4399,Z654,Z654⟩,⟨(R u32 Z1582 32),(R Z5306 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2672,Z6444,Z2672,Z2672⟩,⟨Z3613,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3613,Z3613⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4634,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1900,Z5574,Z1900,Z1900⟩,⟨Z2958,(R Z6732 u75 75),Z2958,Z2958⟩,⟨Z3830,(R Z7376 u75 75),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4074,Z7606,(R u1 Z212 1)⟩,⟨(R u96 Z1229 96),Z4961,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,Z5934,Z2136,Z2136⟩,⟨Z3182,Z6966,Z3182,Z3182⟩⟩,⟨⟨Z472,Z4243,Z7816,Z472⟩,⟨(R u96 Z1457 96),Z5185,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2364 48),(R Z6212 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,(R (R Z7116 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z690,Z4446,Z690,Z690⟩,⟨(R u96 Z1644 96),(R Z5416 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2734,(R (R (R Z6478 u21 21) u85 85) u119 119),Z2734,Z2734⟩,⟨Z3668,(R Z7270 u74 74),Z3668,Z3668⟩⟩,⟨⟨Z991,Z4695,Z991,Z991⟩,⟨Z1948,(R Z5662 u127 127),Z1948,Z1948⟩,⟨(R Z2996 u114 114),(R Z6771 u75 75),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3864,(R Z7419 u119 119),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z281,Z4114,(R (R Z7658 u21 21) u85 85),Z281⟩,⟨(R u25 Z1312 25),Z5059,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2232,Z6020,Z2232,Z2232⟩,⟨Z3236,Z7013,Z3236,Z3236⟩⟩,⟨⟨Z567,Z4302,Z567,Z567⟩,⟨Z1519,Z5235,Z1519,Z1519⟩,⟨(R u112 Z2434 112),Z6294,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3463,(R Z7163 u119 119),Z3463,Z3463⟩⟩,⟨⟨Z742,Z4494,Z742,Z742⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5449,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2780,Z6580,Z2780,Z2780⟩,⟨Z3741,(R (R (R Z7308 u21 21) u75 75) u85 85),Z3741,Z3741⟩⟩,⟨⟨Z1030,Z4733,Z1030,Z1030⟩,⟨Z1996,Z5727,Z1996,Z1996⟩,⟨(R Z3049 u115 115),(R (R Z6806 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3883,Z7460,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4155,(R (R Z7681 u21 21) u85 85),(R Z321 u3 3)⟩,⟨(R u25 Z1362 25),Z5091,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u112 Z2281 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3325,(R Z7054 u75 75),Z3325,Z3325⟩⟩,⟨⟨Z627,Z4355,Z627,Z627⟩,⟨(R u96 Z1557 96),(R Z5267 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2482 112),Z6378,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3512,(R Z7193 u74 74),Z3512,Z3512⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4535,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 Z1854 100),Z5518,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2841,Z6668,Z2841,Z2841⟩,⟨Z3794,(R (R (R Z7338 u21 21) u75 75) u85 85),Z3794,Z3794⟩⟩,⟨⟨Z1138,Z4800,Z1138,Z1138⟩,⟨(R Z2029 u119 119),(R Z5810 u127 127),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3093,(R Z6852 u119 119),Z3093,Z3093⟩,⟨Z3991,Z7496,Z3991,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),(R Z4047 u127 127),(R Z7562 u119 119),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4916,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u105 Z2113 105),Z5864,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R Z3152 u127 127),(R (R (R Z6905 u21 21) u74 74) u85 85),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z377,Z4210,Z7796,Z377⟩,⟨(R u32 Z1426 32),Z5144,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2340 105),(R Z6154 u119 119),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3395,(R (R Z7095 u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z665,Z4407,Z665,Z665⟩,⟨(R u96 Z1603 96),Z5314,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2681,(R (R Z6461 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3617,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3617,Z3617⟩⟩,⟨⟨Z941,(R Z4646 u127 127),Z941,Z941⟩,⟨Z1911,(R Z5583 u127 127),Z1911,Z1911⟩,⟨(R (R Z2968 u50 50) u57 57),Z6740,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3847,(R (R Z7393 u75 75) u119 119),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4087,(R Z7623 u119 119),(R u65 Z231 65)⟩,⟨(R u96 Z1238 96),Z4996,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u105 (R u98 Z2164 98) 105),Z5951,(R u105 (R u98 Z2164 98) 105),(R u105 (R u98 Z2164 98) 105)⟩,⟨(R Z3205 u110 110),(R (R Z6977 u21 21) u85 85),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4254,(R Z7845 u119 119),(R (R Z481 u2 2) u9 9)⟩,⟨(R u25 Z1478 25),Z5196,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨(R u48 Z2404 48),(R Z6224 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3439,(R Z7141 u119 119),Z3439,Z3439⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4458,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1648 96),Z5431,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2750,(R (R Z6484 u21 21) u85 85),Z2750,Z2750⟩,⟨Z3675,(R Z7291 u74 74),Z3675,Z3675⟩⟩,⟨⟨Z999,(R Z4707 u127 127),Z999,Z999⟩,⟨(R u98 Z1956 98),(R Z5686 u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z3005,Z6779,Z3005,Z3005⟩,⟨Z3870,(R (R Z7428 u21 21) u85 85),Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z293,Z4122,(R (R (R Z7663 u21 21) u85 85) u119 119),Z293⟩,⟨Z1324,Z5064,Z1324,Z1324⟩,⟨(R u48 Z2248 48),Z6030,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7032 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z588,Z4315,Z588,Z588⟩,⟨(R u32 Z1523 32),Z5247,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2458 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3488,Z7171,Z3488,Z3488⟩⟩,⟨⟨Z749,Z4503,Z749,Z749⟩,⟨(R (R Z1786 u36 36) u51 51),Z5459,(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,⟨(R Z2785 u114 114),Z6594,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3760,(R Z7318 u75 75),Z3760,Z3760⟩⟩,⟨⟨Z1037,Z4751,Z1037,Z1037⟩,⟨Z2004,Z5744,Z2004,Z2004⟩,⟨Z3054,Z6815,Z3054,Z3054⟩,⟨Z3915,Z7467,Z3915,Z3915⟩⟩⟩,⟨⟨⟨Z334,Z4167,(R (R Z7686 u21 21) u85 85),Z334⟩,⟨(R u25 Z1376 25),Z5100,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2295,Z6092,Z2295,Z2295⟩,⟨Z3331,(R Z7062 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z634,(R Z4367 u127 127),Z634,Z634⟩,⟨(R u96 Z1561 96),Z5282,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z6386 u119 119),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3533,(R Z7200 u74 74),Z3533,Z3533⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4546,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z5525,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨Z2866,Z6680,Z2866,Z2866⟩,⟨Z3806,(R (R (R Z7342 u21 21) u75 75) u85 85),Z3806,Z3806⟩⟩,⟨⟨(R Z1143 u85 85),Z4817,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2039 48),(R Z5815 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3101,(R Z6859 u119 119),Z3101,Z3101⟩,⟨Z4002,(R (R Z7504 u21 21) u85 85),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4055,(R (R Z7572 u21 21) u85 85),(R u100 Z187 100)⟩,⟨(R u32 Z1209 32),Z4926,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u105 Z2122 105),(R Z5868 u127 127),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z3156,Z6933,Z3156,Z3156⟩⟩,⟨⟨Z382,Z4223,Z7807,Z382⟩,⟨(R u96 Z1440 96),Z5157,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2350 48),(R Z6178 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3413,(R Z7103 u119 119),Z3413,Z3413⟩⟩,⟨⟨Z669,(R Z4418 u127 127),Z669,Z669⟩,⟨(R u32 Z1628 32),(R Z5362 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u49 Z2692 49),(R (R Z6469 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3644,(R (R Z7261 u74 74) u119 119),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4666,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1920 u97 97),Z5592,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2979,(R Z6751 u74 74),Z2979,Z2979⟩,⟨Z3854,Z7402,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,Z4095,(R Z7628 u119 119),Z247⟩,⟨(R u96 Z1245 96),Z5026,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2189,(R (R Z5981 u21 21) u85 85),Z2189,Z2189⟩,⟨(R Z3210 u110 110),(R (R Z6981 u21 21) u85 85),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z518,Z4266,Z518,Z518⟩,⟨Z1502,Z5209,Z1502,Z1502⟩,⟨(R u48 Z2408 48),(R Z6232 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3451,Z7146,Z3451,Z3451⟩⟩,⟨⟨Z724,(R Z4467 u127 127),Z724,Z724⟩,⟨(R u96 Z1652 96),Z5436,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2762,(R (R Z6489 u21 21) u85 85),Z2762,Z2762⟩,⟨Z3688,(R Z7298 u75 75),Z3688,Z3688⟩⟩,⟨⟨Z1015,(R Z4718 u127 127),Z1015,Z1015⟩,⟨(R u98 Z1963 98),(R Z5704 u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6790,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3875,(R (R Z7432 u21 21) u85 85),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4131,(R (R Z7673 u21 21) u85 85),(R Z298 u66 66)⟩,⟨Z1351,Z5068,Z1351,Z1351⟩,⟨(R u48 Z2261 48),(R Z6036 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7040 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4327,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1533 32),(R Z5257 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2467 48),Z6330,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3496,(R (R Z7179 u74 74) u75 75),Z3496,Z3496⟩⟩,⟨⟨Z770,Z4518,Z770,Z770⟩,⟨(R u100 Z1796 100),Z5491,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2795,(R Z6614 u119 119),Z2795,Z2795⟩,⟨Z3764,(R Z7326 u75 75),Z3764,Z3764⟩⟩,⟨⟨Z1041,Z4763,Z1041,Z1041⟩,⟨Z2016,(R Z5749 u127 127),Z2016,Z2016⟩,⟨Z3075,(R (R Z6821 u21 21) u85 85),Z3075,Z3075⟩,⟨Z3975,Z7480,Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4179,(R Z7772 u119 119),(R Z347 u67 67)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5107,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R Z2317 u41 41),(R Z6102 u74 74),(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3339,(R Z7067 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R Z643 u9 9),Z4375,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1574 32),Z5287,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2519 113),(R (R Z6401 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3559,(R Z7214 u74 74),Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4590,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1871,(R Z5531 u127 127),Z1871,Z1871⟩,⟨Z2892,(R Z6692 u119 119),Z2892,Z2892⟩,⟨Z3820,(R Z7367 u75 75),Z3820,Z3820⟩⟩,⟨⟨Z1147,Z4868,Z1147,Z1147⟩,⟨(R u112 Z2058 112),Z5832,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3107,(R Z6870 u119 119),Z3107,Z3107⟩,⟨Z4015,(R (R Z7509 u21 21) u85 85),Z4015,Z4015⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4031,Z7540,(R u65 Z31 65)⟩,⟨Z1180,(R Z4903 u127 127),Z1180,Z1180⟩,⟨(R u112 Z2070 112),(R Z5849 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3121,Z6886,Z3121,Z3121⟩⟩,⟨⟨Z353,Z4194,Z7784,Z353⟩,⟨(R (R Z1412 u75 75) u89 89),Z5127,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u105 Z2333 105),(R (R Z6122 u21 21) u85 85),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3357,Z7077,Z3357,Z3357⟩⟩,⟨⟨Z651,Z4390,Z651,Z651⟩,⟨(R u32 Z1579 32),Z5303,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),Z6426,(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3589,(R Z7225 u74 74),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z4618 u127 127),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1896,Z5564,Z1896,Z1896⟩,⟨(R u113 (R u105 Z2933 105) 113),Z6710,(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩,⟨Z3827,(R (R Z7373 u75 75) u119 119),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4067,(R (R Z7577 u21 21) u85 85),(R u1 Z201 1)⟩,⟨(R u32 Z1218 32),Z4953,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u105 (R Z2133 u97 97) 105),Z5879,(R u105 (R Z2133 u97 97) 105),(R u105 (R Z2133 u97 97) 105)⟩,⟨Z3179,Z6954,Z3179,Z3179⟩⟩,⟨⟨Z405,Z4238,(R Z7812 u119 119),Z405⟩,⟨(R u96 Z1451 96),Z5173,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3424,(R (R Z7113 u21 21) u85 85),Z3424,Z3424⟩⟩,⟨⟨Z678,Z4434,Z678,Z678⟩,⟨(R u32 Z1638 32),Z5410,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2713 113),(R (R Z6474 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3663,(R Z7267 u74 74),Z3663,Z3663⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4683,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1932,(R Z5652 u127 127),Z1932,Z1932⟩,⟨Z2991,(R Z6765 u75 75),Z2991,Z2991⟩,⟨Z3861,Z7410,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z267,Z4107,(R (R Z7655 u21 21) u85 85),Z267⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5054,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u105 Z2226 105),Z6012,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3233,Z7007,Z3233,Z3233⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4290,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1516 u85 85),Z5224,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2429 112),(R Z6276 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3458,Z7160,Z3458,Z3458⟩⟩,⟨⟨Z739,Z4483,Z739,Z739⟩,⟨(R u96 Z1657 96),Z5441,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2774,Z6570,Z2774,Z2774⟩,⟨Z3733,(R Z7305 u75 75),Z3733,Z3733⟩⟩,⟨⟨Z1022,(R Z4727 u127 127),Z1022,Z1022⟩,⟨Z1989,Z5721,Z1989,Z1989⟩,⟨Z3035,Z6803,Z3035,Z3035⟩,⟨Z3880,(R Z7457 u119 119),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z309,Z4146,(R (R (R Z7678 u21 21) u85 85) u119 119),Z309⟩,⟨(R (R Z1358 u74 74) u89 89),Z5077,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2275 112),Z6052,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3322,(R (R Z7049 u74 74) u119 119),Z3322,Z3322⟩⟩,⟨⟨Z621,Z4346,Z621,Z621⟩,⟨(R u96 Z1548 96),Z5264,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2475 112),(R (R Z6353 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3505,(R Z7188 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R Z775 u75 75),Z4530,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u100 (R u98 Z1848 98) 100),Z5506,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2807,Z6628,Z2807,Z2807⟩,⟨Z3773,(R (R (R Z7334 u21 21) u75 75) u85 85),Z3773,Z3773⟩⟩,⟨⟨Z1133,Z4775,Z1133,Z1133⟩,⟨(R Z2026 u119 119),Z5793,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3082,(R (R Z6827 u21 21) u85 85),Z3082,Z3082⟩,⟨Z3986,Z7487,Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4042,Z7555,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4910,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2076 112),(R Z5859 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3139,(R Z6897 u119 119),Z3139,Z3139⟩⟩,⟨⟨Z365,Z4202,(R Z7791 u119 119),Z365⟩,⟨(R u32 Z1419 32),Z5139,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2337,Z6138,Z2337,Z2337⟩,⟨Z3392,Z7089,Z3392,Z3392⟩⟩,⟨⟨Z656,Z4402,Z656,Z656⟩,⟨(R u96 Z1599 96),Z5307,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u100 Z2673 100),(R (R Z6457 u21 21) u85 85),(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3614,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3614,Z3614⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4635,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1901,(R Z5576 u127 127),Z1901,Z1901⟩,⟨Z2959,Z6734,Z2959,Z2959⟩,⟨Z3831,(R Z7386 u75 75),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4078,(R Z7608 u119 119),(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),Z4971,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2158 u34 34) u41 41),Z5943,(R (R Z2158 u34 34) u41 41),(R (R Z2158 u34 34) u41 41)⟩,⟨Z3184,(R (R Z6973 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z475,Z4247,Z7817,Z475⟩,⟨(R u96 Z1458 96),(R Z5186 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2401,(R Z6216 u74 74),Z2401,Z2401⟩,⟨Z3434,(R (R Z7117 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z694,Z4450,Z694,Z694⟩,⟨(R u96 Z1645 96),(R Z5417 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2736,(R (R (R Z6480 u21 21) u85 85) u119 119),Z2736,Z2736⟩,⟨Z3670,(R Z7271 u74 74),Z3670,Z3670⟩⟩,⟨⟨Z992,Z4699,Z992,Z992⟩,⟨(R Z1950 u34 34),(R Z5679 u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2997 u114 114),(R Z6773 u75 75),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3866,Z7421,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z287,Z4115,(R (R Z7659 u21 21) u85 85),Z287⟩,⟨(R u25 Z1315 25),Z5060,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R Z2240 u75 75),Z6022,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3264,Z7014,Z3264,Z3264⟩⟩,⟨⟨Z574,Z4306,Z574,Z574⟩,⟨(R u32 Z1520 32),Z5236,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2436 112),Z6298,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3464,(R Z7167 u119 119),Z3464,Z3464⟩⟩,⟨⟨Z743,Z4498,Z743,Z743⟩,⟨(R u100 (R u98 Z1749 98) 100),Z5451,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨(R Z2781 u114 114),Z6582,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3756,(R Z7312 u75 75),Z3756,Z3756⟩⟩,⟨⟨Z1031,Z4736,Z1031,Z1031⟩,⟨Z1997,Z5733,Z1997,Z1997⟩,⟨(R (R Z3050 u115 115) u127 127),Z6809,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩,⟨Z3884,Z7462,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4158,(R (R (R Z7682 u21 21) u85 85) u119 119),(R Z323 u3 3)⟩,⟨(R u25 Z1371 25),Z5093,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u112 (R u100 Z2285 100) 112),Z6070,(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3326,(R Z7055 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z628,Z4359,Z628,Z628⟩,⟨(R u96 Z1558 96),Z5277,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2483 112),Z6380,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3514,(R Z7196 u74 74),Z3514,Z3514⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4538,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 (R u98 Z1856 98) 100),Z5519,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨Z2861,Z6670,Z2861,Z2861⟩,⟨Z3795,(R (R (R (R Z7339 u21 21) u75 75) u85 85) u119 119),Z3795,Z3795⟩⟩,⟨⟨Z1140,Z4805,Z1140,Z1140⟩,⟨Z2030,Z5811,Z2030,Z2030⟩,⟨Z3094,Z6853,Z3094,Z3094⟩,⟨Z3994,(R Z7497 u119 119),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z166 u3 3) u36 36),Z4050,(R Z7563 u119 119),(R (R Z166 u3 3) u36 36)⟩,⟨Z1201,Z4921,Z1201,Z1201⟩,⟨(R u105 Z2115 105),(R Z5865 u127 127),(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨(R Z3153 u127 127),(R Z6909 u74 74),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z378,Z4211,(R Z7804 u119 119),Z378⟩,⟨(R u32 Z1430 32),Z5145,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2341,(R Z6156 u119 119),Z2341,Z2341⟩,⟨Z3397,Z7098,Z3397,Z3397⟩⟩,⟨⟨Z666,Z4410,Z666,Z666⟩,⟨(R u96 Z1604 96),Z5332,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2682 49),(R (R Z6462 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3618,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3618,Z3618⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z4647 u127 127),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1917,Z5584,Z1917,Z1917⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6744 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3848,(R (R Z7394 u75 75) u119 119),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4090,Z7624,(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),(R Z5001 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u105 Z2165 105),Z5956,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3206,(R (R (R Z6978 u21 21) u85 85) u119 119),Z3206,Z3206⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4255,Z7848,(R (R Z483 u2 2) u9 9)⟩,⟨(R u25 Z1479 25),Z5197,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u48 Z2405 48),(R Z6226 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3445,Z7142,Z3445,Z3445⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4459,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1649 96),Z5432,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2754,(R (R Z6485 u21 21) u85 85),Z2754,Z2754⟩,⟨Z3677,(R Z7293 u75 75),Z3677,Z3677⟩⟩,⟨⟨Z1002,Z4710,Z1002,Z1002⟩,⟨(R u98 Z1957 98),Z5689,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3006,Z6780,Z3006,Z3006⟩,⟨Z3872,(R (R Z7429 u21 21) u85 85),Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4123,(R (R Z7664 u21 21) u85 85),(R Z294 u66 66)⟩,⟨Z1327,Z5065,Z1327,Z1327⟩,⟨(R u48 Z2249 48),Z6032,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7033 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z590,Z4318,Z590,Z590⟩,⟨(R u32 Z1530 32),Z5250,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2461 48),Z6314,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3489,(R (R Z7173 u74 74) u75 75),Z3489,Z3489⟩⟩,⟨⟨Z764,Z4506,Z764,Z764⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z5473,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨(R Z2786 u114 114),Z6608,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3761,(R Z7319 u75 75),Z3761,Z3761⟩⟩,⟨⟨Z1038,Z4754,Z1038,Z1038⟩,⟨Z2007,Z5745,Z2007,Z2007⟩,⟨Z3055,Z6816,Z3055,Z3055⟩,⟨Z3927,Z7476,Z3927,Z3927⟩⟩⟩,⟨⟨⟨Z335,Z4170,(R (R Z7687 u21 21) u85 85),Z335⟩,⟨Z1380,(R Z5101 u127 127),Z1380,Z1380⟩,⟨Z2305,Z6094,Z2305,Z2305⟩,⟨Z3333,(R (R Z7064 u75 75) u119 119),Z3333,Z3333⟩⟩,⟨⟨Z638,Z4370,Z638,Z638⟩,⟨Z1570,Z5283,Z1570,Z1570⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6390,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3542,(R Z7201 u74 74),Z3542,Z3542⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4547,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 (R u98 Z1860 98) 100),Z5526,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨(R Z2887 u119 119),Z6682,(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3810,(R Z7362 u75 75),Z3810,Z3810⟩⟩,⟨⟨(R Z1144 u85 85),Z4818,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u48 Z2044 48),(R Z5816 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3103,Z6860,Z3103,Z3103⟩,⟨Z4006,(R (R Z7506 u21 21) u85 85),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4058,(R (R Z7573 u21 21) u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z4929,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u105 Z2125 105),Z5869,(R u105 Z2125 105),(R u105 Z2125 105)⟩,⟨(R Z3157 u127 127),(R (R Z6934 u21 21) u85 85),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z383,Z4226,(R Z7808 u119 119),Z383⟩,⟨(R u96 Z1444 96),Z5160,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2351 48),(R Z6180 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3417,Z7105,Z3417,Z3417⟩⟩,⟨⟨Z670,(R Z4419 u127 127),Z670,Z670⟩,⟨(R u32 Z1629 32),Z5368,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2693 49),(R (R Z6470 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3645,(R Z7262 u74 74),Z3645,Z3645⟩⟩,⟨⟨Z967,(R Z4671 u127 127),Z967,Z967⟩,⟨(R Z1922 u97 97),(R Z5597 u127 127),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2982,(R Z6758 u74 74),Z2982,Z2982⟩,⟨Z3855,Z7405,Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z249,Z4098,(R Z7629 u119 119),Z249⟩,⟨(R u96 Z1247 96),(R Z5028 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2199,(R (R Z5982 u21 21) u85 85),Z2199,Z2199⟩,⟨Z3222,Z7001,Z3222,Z3222⟩⟩,⟨⟨Z519,Z4270,Z519,Z519⟩,⟨Z1508,Z5211,Z1508,Z1508⟩,⟨(R u48 Z2409 48),(R Z6244 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,(R Z7148 u119 119),Z3452,Z3452⟩⟩,⟨⟨Z735,Z4470,Z735,Z735⟩,⟨(R u96 Z1653 96),Z5437,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2763,(R (R Z6490 u21 21) u85 85),Z2763,Z2763⟩,⟨Z3708,(R Z7299 u75 75),Z3708,Z3708⟩⟩,⟨⟨Z1016,(R Z4719 u127 127),Z1016,Z1016⟩,⟨Z1966,Z5705,Z1966,Z1966⟩,⟨(R (R Z3023 u51 51) u57 57),Z6791,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3876,(R (R Z7433 u21 21) u85 85),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4134,(R (R (R Z7674 u21 21) u85 85) u119 119),(R Z299 u66 66)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5069,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2266 u36 36),Z6042,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3317,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R Z616 u75 75),Z4334,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1534 32),Z5259,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2468 48),(R Z6334 u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3498,(R (R Z7180 u74 74) u75 75),Z3498,Z3498⟩⟩,⟨⟨(R Z771 u75 75),Z4519,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5492,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2796,(R Z6615 u119 119),Z2796,Z2796⟩,⟨Z3765,(R Z7327 u75 75),Z3765,Z3765⟩⟩,⟨⟨Z1095,(R Z4767 u127 127),Z1095,Z1095⟩,⟨Z2018,Z5750,Z2018,Z2018⟩,⟨Z3077,(R (R Z6823 u21 21) u85 85),Z3077,Z3077⟩,⟨Z3978,Z7481,Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4182,Z7773,(R Z348 u67 67)⟩,⟨(R Z1408 u89 89),Z5110,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2318 u41 41),(R Z6104 u74 74),(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3341,Z7069,Z3341,Z3341⟩⟩,⟨⟨Z645,Z4378,Z645,Z645⟩,⟨(R u32 Z1575 32),Z5288,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R Z6402 u21 21) u85 85),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3560,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3560,Z3560⟩⟩,⟨⟨Z883,Z4591,Z883,Z883⟩,⟨Z1873,Z5537,Z1873,Z1873⟩,⟨(R u113 Z2921 113),(R Z6698 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3821,(R Z7368 u75 75),Z3821,Z3821⟩⟩,⟨⟨Z1148,(R Z4875 u127 127),Z1148,Z1148⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z5834 u127 127),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3108,Z6872,Z3108,Z3108⟩,⟨Z4018,(R (R Z7510 u21 21) u85 85),Z4018,Z4018⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30261 ok30261)
