import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s12645 : Store4 := (node (node (node (node (node (lf 90117) (lf 4899528713) (lf 2105597) (lf 1044925280483360804)) (node (lf 1279072875734892573) (lf 5973401673) (lf 138552693194836) (lf 9003083092232709718120)) (node (lf 16040583343) (lf 66528037642313) (lf 141303216980042) (lf 16040583343)) (node (lf 16711622825) (lf 69277286588470) (lf 9076870015751124008968) (lf 16711622825))) (node (node (lf 13758734481) (lf 1695823) (lf 3391803) (lf 9003083054849314373668)) (node (lf 28590255439909) (lf 12765696389844770185298) (lf 8855365006862502707272) (lf 28590255439909)) (node (lf 3892740147) (lf 68726792233005) (lf 6051171642093026263048) (lf 3892740147)) (node (lf 8389107757) (lf 136905775456473) (lf 801718803963985934) (lf 8389107757))) (node (node (lf 11879456911) (lf 14027448521) (lf 3539297) (lf 1062947375842738226)) (node (lf 12416524453) (lf 16980353229) (lf 88520216100878) (lf 12416524453)) (node (lf 134702322573477) (lf 69276682272814) (lf 738665111182671880) (lf 134702322573477)) (node (lf 12819292335) (lf 138555311210682) (lf 738672806958759958) (lf 12819292335))) (node (node (lf 117659959230615) (lf 7852499029) (lf 138548666662936) (lf 1099009158747635782)) (node (lf 7315267629) (lf 778273) (lf 10805133382) (lf 7315267629)) (node (lf 12819292339) (lf 132507057856689) (lf 1071931485487415304) (lf 12819292339)) (node (lf 9445588753034933305504) (lf 69827243729007) (lf 801730898591891492) (lf 9445588753034933305504)))) (node (node (node (lf 303109) (lf 128107132035209) (lf 3449251) (lf 1125990074983989284)) (node (lf 12819095695) (lf 14564384981) (lf 139654889193596) (lf 12819095695)) (node (lf 7583703081) (lf 61579698176040) (lf 141304022384714) (lf 7583703081)) (node (lf 8254873651) (lf 140204444672183) (lf 675618014397382670) (lf 8254873651))) (node (node (lf 1671340) (lf 61029271330891) (lf 3522881) (lf 97861501501490)) (node (lf 99517413531813) (lf 137453853442267) (lf 9372062995410194464846) (lf 99517413531813)) (node (lf 12483723443) (lf 68177036410924) (lf 639585919380340744) (lf 12483723443)) (node (lf 16980091067) (lf 9445854497302006923448) (lf 1107963581578133518) (lf 16980091067))) (node (node (lf 7674638256168252850312) (lf 14027432081) (lf 3391869) (lf 9076870038840868192306)) (node (lf 15637815465) (lf 6376054863) (lf 90164651393057) (lf 15637815465)) (node (lf 16443187381) (lf 139654084812974) (lf 9076536749378697986056) (lf 16443187381)) (node (lf 17114325167) (lf 114852675792889672658419804) (lf 8707601875600417259542) (lf 17114325167))) (node (node (lf 10268893321) (lf 1761367) (lf 13825064988) (lf 134148203888714)) (node (lf 15906250925) (lf 1827025) (lf 17247649862) (lf 15906250925)) (node (lf 16577454263) (lf 2007157) (lf 1062924286098489352) (lf 16577454263)) (node (lf 5100863492) (lf 140204578824415) (lf 8781451909986754379812) (lf 5100863492)))) (node (node (node (lf 110511187435657) (lf 42886054371338) (lf 3457297) (lf 1107975676206137380)) (node (lf 270367) (lf 16711885013) (lf 8855337970971087274030) (lf 270367)) (node (lf 16174686383) (lf 136355549880520) (lf 1157554862176436328) (lf 16174686383)) (node (lf 12819325107) (lf 136356019486902) (lf 738668409180684302) (lf 12819325107))) (node (node (lf 113811198828687) (lf 131406606491791) (lf 3359067) (lf 1107983372787433522)) (node (lf 12215238824) (lf 8389369947) (lf 88519813447688) (lf 12215238824)) (node (lf 64325524299827) (lf 138554371571884) (lf 675614715594063880) (lf 64325524299827)) (node (lf 4228341807) (lf 69827377979451) (lf 1071934784022331406) (lf 4228341807))) (node (node (lf 1736884) (lf 5772050515) (lf 3359103) (lf 127550328815686)) (node (lf 128105521160329) (lf 17114587355) (lf 90170758610980) (lf 128105521160329)) (node (lf 1499191) (lf 1974385) (lf 801715505965973512) (lf 1499191)) (node (lf 1564857) (lf 139105067245805) (lf 82468875583510) (lf 1564857))) (node (node (lf 7969822190145161576584) (lf 47834326425623) (lf 16912449564) (lf 1108015258624950346)) (node (lf 1062952877965025444) (lf 2105565) (lf 141303082745926) (lf 1062952877965025444)) (node (lf 12416639157) (lf 65978550091828) (lf 1044909887320637448) (lf 12416639157)) (node (lf 47284235075655) (lf 9445881521099197104318) (lf 90165456977956) (lf 47284235075655)))) (node (node (node (lf 109962438312073) (lf 7315497035) (lf 3490077) (lf 9224416962136467374116)) (node (lf 1319071) (lf 1794139) (lf 9371873826633658515502) (lf 1319071)) (node (lf 16174686377) (lf 1941613) (lf 1157560360003092588) (lf 16174686377)) (node (lf 1548349) (lf 66528440295513) (lf 9002749776382260445198) (lf 1548349))) (node (node (lf 927837191354318991) (lf 5436465169) (lf 3408225) (lf 1062947375842672690)) (node (lf 1384489) (lf 14832853205) (lf 738678859104550926) (lf 1384489)) (node (lf 134702591025331) (lf 62129856700463) (lf 9076473698983914684424) (lf 134702591025331)) (node (lf 12819325111) (lf 140204578660539) (lf 1071934784022396942) (lf 12819325111))) (node (node (lf 118209782161559) (lf 5973385299) (lf 3539327) (lf 135247849734214)) (node (lf 3087368202) (lf 14967038111) (lf 1157555957124677668) (lf 3087368202)) (node (lf 12416639155) (lf 111225898279995991730552880) (lf 74771757318152) (lf 12416639155)) (node (lf 1548465) (lf 139104664527037) (lf 1044917583901966358) (lf 1548465))) (node (node (lf 14631256222) (lf 122060287959190) (lf 112163608428616) (lf 1071986461069115474)) (node (lf 11879702671) (lf 2105553) (lf 127550328750113) (lf 11879702671)) (node (lf 12416622761) (lf 138554908508340) (lf 1107960283043348488) (lf 12416622761)) (node (lf 1646665) (lf 1056893) (lf 1098968476817080356) (lf 1646665))))) (node (node (node (node (lf 81924) (lf 7047094345) (lf 2105593) (lf 1071946878650236964)) (node (lf 10671546511) (lf 5973385289) (lf 138552827412566) (lf 9076870070726705397868)) (node (lf 16040452239) (lf 62129453998121) (lf 135247849668641) (lf 16040452239)) (node (lf 16711622809) (lf 65978684325942) (lf 9076897037348888281096) (lf 16711622809))) (node (node (lf 1409168) (lf 44535523139655) (lf 3375425) (lf 9076870031144286797860)) (node (lf 24191940468740) (lf 12765696389844770185290) (lf 9371873840927309676616) (lf 24191940468740)) (node (lf 3892756531) (lf 68177238007884) (lf 6567680476157833232392) (lf 3892756531)) (node (lf 8389107741) (lf 136905641238745) (lf 78070292201486) (lf 8389107741))) (node (node (lf 14026940559) (lf 16174948559) (lf 3408241) (lf 1071954575231696946)) (node (lf 11342749833) (lf 6376087639) (lf 78073983221774) (lf 11342749833)) (node (lf 16443154611) (lf 140203907735759) (lf 8707601867903835865096) (lf 16443154611)) (node (lf 12819292319) (lf 139654822838458) (lf 738672807227195414) (lf 12819292319))) (node (node (lf 117659959279767) (lf 12544308438262711230546) (lf 10603446300) (lf 127550328815690)) (node (lf 7315234853) (lf 106390194915959185433296928) (lf 8657649734) (lf 7315234853)) (node (lf 12282388631) (lf 9445818464107209818288) (lf 1098953083654291464) (lf 12282388631)) (node (lf 5167980549) (lf 115457138711704186097745982) (lf 801730899128762404) (lf 5167980549)))) (node (node (node (lf 1122313) (lf 128107668906121) (lf 3482023) (lf 1044925280483426340)) (node (lf 14966579343) (lf 16711885015) (lf 1135039055815114780) (lf 14966579343)) (node (lf 11879702701) (lf 65977744687144) (lf 141303082745938) (lf 11879702701)) (node (lf 11585104751533025091634) (lf 140204310192311) (lf 8559964868217642598414) (lf 11585104751533025091634))) (node (node (lf 1171471) (lf 61028197556239) (lf 3547567) (lf 97862038372402)) (node (lf 11544101029) (lf 1810525) (lf 9298239996915272777818) (lf 11544101029)) (node (lf 12483739827) (lf 138554573168844) (lf 8781289765007005958152) (lf 12483739827)) (node (lf 12685058221) (lf 9445854496202495295672) (lf 1125977980356050958) (lf 12685058221))) (node (node (lf 1474712) (lf 14027399313) (lf 3416479) (lf 5503533126)) (node (lf 12416524425) (lf 8523603999) (lf 90170758578212) (lf 12416524425)) (node (lf 12685058213) (lf 131957436039342) (lf 9224110701968642834440) (lf 12685058213)) (node (lf 17114325151) (lf 114852675792889672658288700) (lf 8781388851895389683734) (lf 17114325151))) (node (node (lf 12416393367) (lf 65426915254355) (lf 14227767324) (lf 135247849734218)) (node (lf 12684992677) (lf 2105567) (lf 127550328717345) (lf 12684992677)) (node (lf 16577388695) (lf 68727329169461) (lf 1071931485487448072) (lf 16577388695)) (node (lf 5637734404) (lf 140204578824383) (lf 9076599815166644076580) (lf 5637734404)))) (node (node (node (lf 92369178460297) (lf 49483124137994) (lf 3408153) (lf 1125990074984054820)) (node (lf 270365) (lf 14564368537) (lf 9371846805035894243374) (lf 270365)) (node (lf 11879686313) (lf 136355549880488) (lf 1157555961688080488) (lf 11879686313)) (node (lf 16845889723) (lf 139654554370230) (lf 738668409717555214) (lf 16845889723))) (node (node (lf 95668115996815) (lf 130856783577295) (lf 3391835) (lf 1125997771565350962)) (node (lf 1425576) (lf 8389369941) (lf 141296371580936) (lf 1425576)) (node (lf 64324987412517) (lf 1957999) (lf 675614715862499336) (lf 64324987412517)) (node (lf 8523341883) (lf 68727731871803) (lf 1098956382189207566) (lf 8523341883))) (node (node (lf 47282624069655) (lf 6040485971) (lf 3383707) (lf 129749620506694)) (node (lf 8560118009301034107016) (lf 14967070879) (lf 141298250629156) (lf 8560118009301034107016)) (node (lf 65424767508531) (lf 62129856946281) (lf 8560090965708674318344) (lf 65424767508531)) (node (lf 1564849) (lf 139105067245789) (lf 1044917583901933590) (lf 1564849))) (node (node (lf 14698373279) (lf 65426781003799) (lf 17046683676) (lf 1108016358136594506)) (node (lf 1433647) (lf 1810593) (lf 141303216980038) (lf 1433647)) (node (lf 12416639145) (lf 138555110105300) (lf 1062924286098554888) (lf 12416639145)) (node (lf 5235081287) (lf 9445881518900173848766) (lf 1044925280483328036) (lf 5235081287)))) (node (node (node (lf 122891) (lf 15906513101) (lf 3522857) (lf 8781713118765142343716)) (node (lf 1319065) (lf 51133398278219) (lf 9150666020136072118318) (lf 1319065)) (node (lf 16174686353) (lf 68727060930637) (lf 1099009158747635745) (lf 16174686353)) (node (lf 8389107771) (lf 66528440295481) (lf 9076536752677232869390) (lf 8389107771))) (node (node (lf 113261375897743) (lf 5436448841) (lf 3473761) (lf 1098976173398507570)) (node (lf 57727112224777) (lf 14832853197) (lf 1157515273717448718) (lf 57727112224777)) (node (lf 12685058227) (lf 69826438094895) (lf 6567779555349635563528) (lf 12685058227)) (node (lf 12819325103) (lf 139654890217690) (lf 1125977980356149262) (lf 12819325103))) (node (node (lf 118209782210711) (lf 6241820755) (lf 9663905808) (lf 1071984262045827142)) (node (lf 3892674570) (lf 17114587343) (lf 97861501337633) (lf 3892674570)) (node (lf 135802102669491) (lf 132507192107241) (lf 74772294189064) (lf 135802102669491)) (node (lf 2105533) (lf 9445872513899808129212) (lf 1098960780235718678) (lf 2105533))) (node (node (lf 1786042) (lf 135254427492502) (lf 138551887888456) (lf 1108015258624950354)) (node (lf 16040468655) (lf 1712289) (lf 127552006717514) (lf 16040468655)) (node (lf 12416622745) (lf 2023543) (lf 1125974681821265928) (lf 12416622745)) (node (lf 5436416071) (lf 1056889) (lf 1107975676206039076) (lf 5436416071))))) (node (node (node (node (lf 2483101701) (lf 7047028745) (lf 2105585) (lf 1098968476817113124)) (node (lf 12819095703) (lf 5973385241) (lf 139654083887216) (lf 12819095703)) (node (lf 1071961176731410574) (lf 65978214719560) (lf 135248588226634) (lf 1071961176731410574)) (node (lf 1531963) (lf 69277219209270) (lf 6051207674188580175886) (lf 1531963))) (node (node (lf 1671312) (lf 61028197556295) (lf 3408193) (lf 9224443983734231646244)) (node (lf 28589986979844) (lf 16846135515) (lf 8855419052257054507084) (lf 28589986979844)) (node (lf 102266796671155) (lf 68177238007852) (lf 639585918575034376) (lf 102266796671155)) (node (lf 12685107381) (lf 136905641238713) (lf 1044913185855422478) (lf 12685107381))) (node (node (lf 11879456905) (lf 14027448465) (lf 3482023) (lf 1098976173398573106)) (node (lf 15637749925) (lf 6376087631) (lf 1157552657113350158) (lf 15637749925)) (node (lf 12416622757) (lf 140203907735727) (lf 8781388844198808289288) (lf 12416622757)) (node (lf 17114325175) (lf 2072701) (lf 738672807764066326) (lf 17114325175))) (node (node (lf 1253401) (lf 16443449557) (lf 11543085084) (lf 129749620506698)) (node (lf 7315365933) (lf 1827037) (lf 17247584326) (lf 7315365933)) (node (lf 16577388723) (lf 9445818464106941382832) (lf 1107960283043250184) (lf 16577388723)) (node (lf 5704851461) (lf 140204578889967) (lf 8560090981101837107236) (lf 5704851461)))) (node (node (node (lf 40134926016521) (lf 127557846040777) (lf 3514795) (lf 1062939679261343780)) (node (lf 8191210140627843072142) (lf 14564384921) (lf 9150503889449974857772) (lf 8191210140627843072142)) (node (lf 11879702697) (lf 136905372803273) (lf 130849266352161) (lf 11879702697)) (node (lf 12685107379) (lf 139654621749462) (lf 6567779558648170446862) (lf 12685107379))) (node (node (lf 207182076607324170) (lf 61029271330887) (lf 3457353) (lf 1044932977064722482)) (node (lf 12080971941) (lf 6241869909) (lf 9298276037806919712880) (lf 12080971941)) (node (lf 1482805) (lf 138554573168812) (lf 9002650693891923230728) (lf 1482805)) (node (lf 16980091053) (lf 2056315) (lf 78070829105166) (lf 16980091053))) (node (node (lf 1736856) (lf 16174948497) (lf 3441021) (lf 129749620441158)) (node (lf 15637881001) (lf 14967070935) (lf 90168611094564) (lf 15637881001)) (node (lf 16443220149) (lf 1144046262788145326) (lf 801715505160667144) (lf 16443220149)) (node (lf 1056825) (lf 114852675792889672121417788) (lf 9076536757075279380502) (lf 1056825))) (node (node (lf 12416393353) (lf 65427317907539) (lf 14362001436) (lf 1099005860212703306)) (node (lf 15906218149) (lf 1810649) (lf 127552006717510) (lf 15906218149)) (node (lf 9076653869361651925142) (lf 68177774944340) (lf 1098953083654324232) (lf 9076653869361651925142)) (node (lf 5637767172) (lf 140204578693311) (lf 9224173767756588924964) (lf 5637767172)))) (node (node (node (lf 109961364504713) (lf 49483258355722) (lf 3391773) (lf 8781695104366632828964)) (node (lf 270361) (lf 16711885001) (lf 9150512897748741242926) (lf 270361)) (node (lf 11879686289) (lf 131957033337000) (lf 1157562558757945448) (lf 11879686289)) (node (lf 16845856947) (lf 2039929) (lf 8707601871202370748430) (lf 16845856947))) (node (node (lf 113260302041231) (lf 122059751022734) (lf 3539291) (lf 97862038405170)) (node (lf 1491112) (lf 6241820701) (lf 1157552656710696968) (lf 1491112)) (node (lf 11363716799950966136868) (lf 69826572574799) (lf 675614716399370248) (lf 11363716799950966136868)) (node (lf 8523341879) (lf 69827243499579) (lf 1107963581578166286) (lf 8523341879))) (node (node (lf 47282624118807) (lf 6040502355) (lf 3408255) (lf 130849266352198)) (node (lf 3959808045) (lf 14967038159) (lf 1044925280483049505) (lf 3959808045)) (node (lf 65425170161715) (lf 62129722695761) (lf 8781451894593591590920) (lf 65425170161715)) (node (lf 2105535) (lf 139105067245757) (lf 1071939182068809750) (lf 2105535))) (node (node (lf 1523870) (lf 65426780905495) (lf 138549740404776) (lf 1108019656671526986)) (node (lf 7449485359) (lf 1777873) (lf 137447141326881) (lf 7449485359)) (node (lf 12416639129) (lf 138555110105268) (lf 1071931485487513608) (lf 12416639129)) (node (lf 5771952199) (lf 2105473) (lf 1062939679261245476) (lf 5771952199)))) (node (node (node (lf 5033287691) (lf 15906611405) (lf 3391797) (lf 9003074047650059616292)) (node (lf 1319057) (lf 52232909905995) (lf 9372062977818008420398) (lf 1319057)) (node (lf 32439284441139) (lf 68727060930605) (lf 1157559260625666158) (lf 32439284441139)) (node (lf 8389107765) (lf 136905775554793) (lf 9224110705267177717774) (lf 8389107765))) (node (node (lf 10035389090458612408328) (lf 7583965257) (lf 3490145) (lf 1107983372787466290)) (node (lf 10920724719606218129416) (lf 14832804045) (lf 141296774201358) (lf 10920724719606218129416)) (node (lf 134702859460787) (lf 69276749652014) (lf 738665110377365512) (lf 134702859460787)) (node (lf 12819325087) (lf 139654890217658) (lf 9003056021156922195982) (lf 12819325087))) (node (node (lf 100066162573463) (lf 7852433491) (lf 138548129792016) (lf 1099005860212703302)) (node (lf 3892690954) (lf 14966972575) (lf 97865192521778) (lf 3892690954)) (node (lf 12416639127) (lf 132507192107185) (lf 1044909887320539144) (lf 12416639127)) (node (lf 1515697) (lf 9445872510601273245884) (lf 1062931982679949334) (lf 1515697))) (node (node (lf 14631256222) (lf 135254830145686) (lf 139651667968076) (lf 1099009158747635794)) (node (lf 131403519221903) (lf 9445732885817342951584) (lf 141302814277706) (lf 131403519221903)) (node (lf 16711622837) (lf 69827109511255) (lf 9003056017858387312648) (lf 16711622837)) (node (lf 5973286983) (lf 1056881) (lf 1125990074983956516) (lf 5973286983))))) (node (node (node (node (lf 73733) (lf 99135754527527676485877768) (lf 3416479) (lf 1107975676206071844)) (node (lf 14966579351) (lf 8120901705) (lf 138555109113976) (lf 14966579351)) (node (lf 3288702993) (lf 65978214719528) (lf 141303753916490) (lf 3288702993)) (node (lf 4228341811) (lf 140204444672215) (lf 675618014128947214) (lf 4228341811))) (node (node (lf 13691617424) (lf 43435743043599) (lf 3506497) (lf 9076897052742051069988)) (node (lf 28590255415300) (lf 16846151899) (lf 9150666037728258162766) (lf 28590255415300)) (node (lf 12215287987) (lf 61579966644268) (lf 639585918843469832) (lf 12215287987)) (node (lf 12685107373) (lf 9445854497302812229816) (lf 1098956382189174798) (lf 12685107373))) (node (node (lf 14026940553) (lf 16174948557) (lf 3375485) (lf 1107983372787531826)) (node (lf 11879653513) (lf 8523604059) (lf 88520752939030) (lf 11879653513)) (node (lf 134702591025317) (lf 139654084813006) (lf 9002749773083725561864) (lf 134702591025317)) (node (lf 12819226783) (lf 68727732084845) (lf 8560027923010472411158) (lf 12819226783))) (node (node (lf 10330573028833030774792) (lf 134155184308437) (lf 13422362652) (lf 130849266352202)) (node (lf 11879686309) (lf 1827033) (lf 10805198918) (lf 11879686309)) (node (lf 12819292311) (lf 9445818463007429755056) (lf 74772294221832) (lf 12819292311)) (node (lf 5637767240) (lf 140204578889951) (lf 8707664933691781955620) (lf 5637767240)))) (node (node (node (lf 92919001391241) (lf 118761216090248) (lf 3547567) (lf 1071946878650302500)) (node (lf 1318945) (lf 14564368585) (lf 7600959373956556062766) (lf 1318945)) (node (lf 11879702673) (lf 136905372803241) (lf 130850541650002) (lf 11879702673)) (node (lf 16845873339) (lf 139654621749430) (lf 738668408912248846) (lf 16845873339))) (node (node (lf 96217938927759) (lf 61028197523471) (lf 3424597) (lf 1071954575231598642)) (node (lf 12081004709) (lf 6241869901) (lf 141296371548168) (lf 12081004709)) (node (lf 33538661834789) (lf 131957301805228) (lf 6051207670890045292552) (lf 33538661834789)) (node (lf 4228341815) (lf 69827377979483) (lf 1044913185855455246) (lf 4228341815))) (node (node (lf 14228553880) (lf 50033618231379) (lf 3506557) (lf 134148203823174)) (node (lf 15637749897) (lf 14967070927) (lf 141298250596388) (lf 15637749897)) (node (lf 16443154597) (lf 139654017433774) (lf 801715505429102600) (lf 16443154597)) (node (lf 96718788214909369626001440) (lf 114852675792886373586534460) (lf 801723202547367958) (lf 96718788214909369626001440))) (node (node (lf 14563877001) (lf 65426781003847) (lf 14630469660) (lf 1108013059601662026)) (node (lf 15906349229) (lf 1810641) (lf 141302814277702) (lf 15906349229)) (node (lf 3825655849) (lf 68177774944308) (lf 1107960283043282952) (lf 3825655849)) (node (lf 47834058006599) (lf 140204310388927) (lf 90164920107044) (lf 47834058006599)))) (node (node (node (lf 109962438246537) (lf 1679437) (lf 3473693) (lf 9076843009546522525732)) (node (lf 270353) (lf 16711884953) (lf 9298086850338686091310) (lf 270353)) (node (lf 11879653521) (lf 136355079848104) (lf 1157555961956515948) (lf 11879653521)) (node (lf 1126004373065261234) (lf 66528440393833) (lf 8781388847497343172622) (lf 1126004373065261234))) (node (node (lf 113261375783055) (lf 5436465225) (lf 3375457) (lf 1044932977064755250)) (node (lf 1491118) (lf 8389369885) (lf 738668406630522894) (lf 1491118)) (node (lf 12416622771) (lf 69826572574767) (lf 8559964864919107715080) (lf 12416622771)) (node (lf 8523341855) (lf 69277487677498) (lf 1125977980356083726) (lf 8523341855))) (node (node (lf 100615985504407) (lf 1744981) (lf 3506559) (lf 134148203888710)) (node (lf 3892690988) (lf 17114587351) (lf 1044925282161328164) (lf 3892690988)) (node (lf 65424633258007) (lf 62129722695729) (lf 9076599799773481287688) (lf 65424633258007)) (node (lf 1548473) (lf 139105067180221) (lf 82468875616278) (lf 1548473))) (node (node (lf 1786014) (lf 135254830153943) (lf 138550008840236) (lf 1071984262045827154)) (node (lf 7449468943) (lf 2105561) (lf 141304022384710) (lf 7449468943)) (node (lf 16711622839) (lf 136355885252788) (lf 1098953083654389768) (lf 16711622839)) (node (lf 5772001351) (lf 1056895) (lf 1071946878650204196) (lf 5772001351)))) (node (node (node (lf 614411) (lf 129757137731789) (lf 3359035) (lf 9076861023945032040484)) (node (lf 1351717) (lf 67626072694859) (lf 9150503897146556252218) (lf 1351717)) (node (lf 3624304691) (lf 62129722466349) (lf 5534662808028219293704) (lf 3624304691)) (node (lf 4094009373) (lf 136905775554777) (lf 801718803695550478) (lf 4094009373))) (node (node (lf 9731956873) (lf 14027448525) (lf 3514795) (lf 1044932977064820786)) (node (lf 11879653541) (lf 16980353237) (lf 78070291898382) (lf 11879653541)) (node (lf 12148170917) (lf 61580100878382) (lf 738665110645800968) (lf 12148170917)) (node (lf 17114325179) (lf 1144052860663316666) (lf 6567779563046216957974) (lf 17114325179))) (node (node (lf 117658348617879) (lf 7852466261) (lf 10200776728) (lf 1099008059235991622)) (node (lf 1417261) (lf 17114587295) (lf 4966629409) (lf 1417261)) (node (lf 16577405111) (lf 132507191877809) (lf 1062924286098456584) (lf 16577405111)) (node (lf 2105521) (lf 2089087) (lf 801730898323456036) (lf 2105521))) (node (node (lf 1279072875734892573) (lf 1777753) (lf 138552290541646) (lf 1108016358136594514)) (node (lf 12819226767) (lf 1908841) (lf 141303082745930) (lf 12819226767)) (node (lf 12416524441) (lf 69277286588502) (lf 8781713103371979554824) (lf 12416524441)) (node (lf 7047028807) (lf 2105599) (lf 90165457010724) (lf 7047028807))))))
set_option maxRecDepth 524288 in
private def p12645 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x620cdc3570d22036406d8327065203cc0d88355033602cc05c830b072e0e641cd851b085104d6135835701b2036c07980b702a20e0c1ca81350652066c0d9437184da00b400f83710882108a1b8c01f04e609bc134837b0432084c108824f04421afc06f84d7072e0dc409680ae89af079c10280ab0186158a263c39706e10dee1fd801f028e086410982110532088434682e30136026402f84c685c71034171426d805a09b432d826f06f61b34340437b84de0dec26b44eb844e084226bc25104ae053c34c804f06ee0a5c1d44453810600ca136c02d08a609b226ac0b701660224266c17302d909b6136801f0846094408186c304ba197411385bc899301240114453803e081a136c01f040e09b2206c18f08a50b8e1e183c107d60f540f04147828e1a5a136c6b304d7037c347420784de09ac13684ed09d6086410882130536093c0f381ed046e001c171840d040d12de124804888a7064c0f04439830a036a1fdc0fb05c302fc0594259838602320d7c219000e07a2016c02d035d080e0718258835f073c2fb826f04a2095412b829900f606140ca80510bd204b4090413584a2047c12b812d06ed038610081f4814309bc13985c0805b02840e7801f026a0b8421180f30206037421c8151035e02d405c845307360e6405a80b901ca038400f825507f60a7414d802d061207fc10184c9085100b61fd802c88a70dfc18383df06a20c7c22983468873061421c4423816e02cc0a8838507be0d3c1a4841f84861332170c135003e1aca0d9c38507060fdc0d9839b0316107c210842308aa0b841f1402d86aa10a40488097005a12da266c11906cd04d600f8135088303cc181c0dd030a0c0a09ac1cf04de110407280e1099209cc2e084cd016e02cc0a881630172177c212811f02460e5c1cd81870269110600f80d901e61102216c3df0859073e071801f01b203cc0e7442587020c1c1ef86b084b302ec111c0050145073e059815581721ae2050c0a10be609bc0aa843b0bc9055605085f304de095414d829d0532094426b84d5003e1acc07080e504320964108822104461b24212815502a6073a359c0db01b2061407986b30dbb054405b40a181c6007c06c80f301b6061436e80b70166054405c80a1025a1acc225826f0c591b760c286dd0d66086400481ed049e084a36ec151023a02c405c80a08db7040c05946d9816e03cc06c43d387a60f0235fc0d9064e03cc35f46d78206106236ac133023d1b4e0bd81e08da3058c09546cf82c61a82366c25d04a10d5e1ab80e1064d115e212845683cb094400181e503e91b2e09080db025a037c05746c982460e140c283df077e0d1c1e2835106451b1e0a883828d8b106435680f3030a03720a0c14108951af606f80288d3b093c34243038d7a0c0a229c2210421112e0ca812888770654350815108730e1412a83df05320f0a142c0930879019e142806687c70fdc1f1403d812e00f21e5c3f907950f261fc83c8879b0fe41e64433889610ca210c44b084110c6229843085c710ec171442788720b8a0e7c427039d11361ff844c87fb100c34e4049813a0122046c09901190d96202836486c710141b1410987fa04221eec40107b90eae20183aa87e70ffc1f943a988060ea21d3c403074d0fc61ff83f087b710041ed424d813a0932361c2190421110610c832704220d44110834a8853073c171844108511b0618486bf86a20d2a35ec29900f51aee12b82508d670e1412a83df05321aca35cc00901451ade00480028847108c0e7442b839e10ac21446b5810600d2013c03f004d1ace1df83c5064a1ac61a883488d5f1704356c08300f91aae0c2811f0d5304b4353c05100f6095c14c82528d4b09bc0fb420f8836083a1dbc3e1076d12a613a81f6894f0e5c1c1444f880a0ffc22744958952125419b84a68a3309c40fb451384420d36079834c89df020c03144b582a2048a24cc26f04a9125e00f840107fe126424b83af04291066041803a87670ed41d984188947145c11284f089431144196448f803e0842244c33b06721212227c48f09460cdc250444d85a20fca21fc2d704ed10be036804e849b093408d80488103024c0cf808080cf0ad4033441987fe10042444409889e10fc20c4263889a10242178262895f068c15b80930101019e04a8066890b10141ff848488fb10141ff81030691104627784fd044a144a02cc05900e10c4620284030621102e2058410885b05441c2440f881e0814216444589e2142c1378518885b0804277420f880a100c17c82f7041e0c4220dc4050806033c1894415880a100c062831288270ffc23e440f895e07fc25a440d888a10b2203c0ed065901fe207841a80cf019c2098407082a01fa1e7c093056e068c1e7844f081a1064040444988961122351c00903d11a860ca812a8d3f020c03b445181be036221ec43d01010d9e20283668883103c220443d85c610542258438884b103421e82e2883b114c2284135826a073c20e844b08491a7614a83a88d370fac1a44699828a1a5e06080ac8d27012c34980508d2b05fc349c29300e3026c038441f88a6107a348c3f907fa0c9221bc2e30862114c21b468f829e02ba346c40507fe0d1a345c009014d1a2612e82528d0f085c342c01f04250d66201840102820dd2181c219042508f601f8036821308f4084830306b1) (ReplayFast.packedGroup 6 0x5bc07a8405080213fc0d9819b09560a7c285419b875a066a0d9c0f509fe05bc242801f075e0ec407a840507fe06cc110832701ba0d3428b416f840e0a8407a816f03ab07fc278416f86020d4c18e83c706360c441d8816f075a03d420182f905e2077c0ed81d50826065c1ac80f1043e1232209c0f508060be4178821f093d0c4607a82f905e2087c209416f82de1472150c40308020c04243416f803e0a8420283ff003e0364289821481eb03d4188821102dd10d600481ec8863030c055441188fa08d2207c221042e123a188c16f03f20c42203c68d0821066e17882eb055105be0cd80f581ea03cc0b7419b880e066c2694407880a100420343bf801207aa1d9c1ff09e5054e004815286c707fc0f9433b83fe07a219cc16d01690cd6004839a864f007c06e848904290c1e22484268563062409141098212101420183ff09290a861d980da847b0a7c12a40f5841e03d2114c299030a0efa0d9c3af003e08520b7c01f080a100425041098912101420183ff09360cd424e40f585f203d4175823305ee08340b781090366084627e820783fe13920d9c2f705f2083407a82eb046605bc084801f081e10041ff81b303ce08f410380dd030a0ef2103c2f705f2083407a82eb046605bc08480f7040e07fc26241e789ee07fc28a41b385ee0be410680f505d608cc0b78109081e06cc10384970456079a103c2f705f2083407a82eb046605bc084840f01ee079e11e84bc83670bdc17c820d01ea0bac119816f0212103c11281ff092e03dc11e84c482df03d4202840102de101c26c416f801205bc20284010146037c196419b8012101420081e9042e0caa0b7c0b90165042620283ff089e12242488335092503d620283ff069103960bb83a8817b04441b1409f86a60c9a03fc02d00fe031425d80f3033501fe09a8109005a027c00f83ad04321b0c112807f0606194203fc01f0d8608a411282190d0a03d419c833b06460ac41508435086201fc22380e50ca2110c1cb8381060e05bc05e414181e61b72084c51b026a007c0d981410212089410c83030c5a081c21d4141826a007c07982190422089419d86dd026a139c016801f070a0e041398207072e079c0a0451b803e04d4273802d0366037c057812d023e04840ab818501aa042411282190d0a0c0c14c85a50d5a174a0d9c1b3026913b611282108367007c0d941418b3e05042d344eb811203fc01d44e984de07c2273c01f045603dc08480d889af054405a44cf818602ca228c221069d10de0d5810b03c1108e080869a86170e5c18543fb848e0d9a0cdc01f08a202aa09ac13503350e56133804c826b00b407984bb02690a761ca83168363007c13641af803e1b0a09ac0f3003e04d40d886770caa1b0c0ff8221044e06bc2dc41b181e600b400f829d03610dc6110823c865310dc150429d8632108c05980b901860a74361822103de1b0214ec33d0ae109b611386c2836303cc016865104321a1414c84e909ce0fec19480b3072e03041718656826b0dc40d8802d0632007c13682190d0a0a7414d813483630dc4016801f0362081a1b8c31906e1079e00f86c303ce08841028419047a14c20f3c2190d3a079a265c26f03e912ee06280b2835f06bc11e8574888708140d7431f81be10e201bc11b006d0426108831f067d00b62218109005a17c425cc01f08b308943614443803e042407181b2885b08640f6442b81e60372212c1c102090f161e083bd038a11321d3c177074d0426016801f0212183c36182210be2089c2c98103047a0dae2a0833d840206ba19bc069025a012a194c0b3016e02e40a88424855b0a6434341cf807e008a0cec26903e9042600f83ad01c6002410c821306520c9c0f481ed014e028c156819d06d60422016c02d067a086400f821304a2095c14c86c3045608940e7833701be133c22c858e805b086400f821305320c64016833d078a037c3618221039e007c128825704ba10b421584eb088613642cb845988821156020802288870dfc346844180f601dc0268051031e064c04c86d2885710ac2e0442d803e1084362844109d6165c2cc84b9097610b2220c4cb099e17dc2fc842d86fe0b8a215c19500f6177c0c2842982ae048a210c0cd02ba02d21cdc01f00050cf60e7801f04de09cc10c839b01421b0c19e8221045603cc20c858e87bf04b408f439b843209bc0e78319005a17dc050837f099e132c00f82130532093c1cd853d019e02d40ae840d00f50e6e00381ec832b065403d4337803e036406d80f3030a02dc0a8838507be0cec19b839b04290f1600f821301b2036c194829901e606141e280b7085a0efa1cdc299077e0f14192437f81f60dee06480b286df055c36a435781ba0d5614c818500f50396193832301ca0f2a0d9c0d9043206ca19ec01f0422084c06e822b05320614357858e8607007c1a9833d0426037419183df053206141e283be84d703dc06c41f1844a07da0dac22503e106ce1088339064d066e00f830282a704cc053410982120f2c2248442826b0eb409a81b3072e0d5c0a9819a836719840c5c1ff03e9054e072838306fe05441fb81b507c602dc05a845508b203cc05c842101ba0c1c0c5831d02a60474215836f0a35066e06c8327033603cc18086c7016d04d61d68134836309bc13985d50432084c12781e703f208142b080c300d2)) (q (ReplayFast.packedGroup 6 0x81a0f0c01503cd077e00a81e0833f00540ef417586b2084a04dc1330149005624f8015080d01e612b8434802b0054076819e802b01e410b801480f3037c10b809b00f1027614c821480f30ffc06d818500f20a64109409b881e100200ac4d1002a134425884e104021a8a00ac09d01360052060c0c101690436243812a818b024c05b81c703bd025e14a83a6812b0594049c0b5021a02da047c0c701f202ca02dc0c50159015e2138433054500460088097012600fc22d4045821e0412008c095002201140e1805705ba0232008c0110126011402d846c80230044022c0910126118a008c09502ea024c04780970386015c04683f505a601ec239845b08de11a4008804508ce077c0f381ef035213d41d78470812b024c04a845e80b305d402c417182e21242170c0f905c1056e0ad8137024d0a3608083b080b30a3402c451385720b440f0451180ea070c095450b82c602c2284c06900bd141e0e0811103bd0c2600483088a0305c40bb837489ff065c0de8076877701d4169807a80a7053c056404f80a6013c08f406587a20eea027c12d00ca013a24ec3d106610e0e13786cc853b04b424e41f9870607e414e44fd815a02bc06083c689ef05a407f80b689e707e40fa44f1873a0dca272c0b901610cae1e8832a89b303b434744cf822e012225dc35b062910c60e583f2867f0d4419f42db87a20b6c208440d87a20de21f8c25d0ce90dde14f8688803b0074206432185ae0fc217fc12d014d030e17f80c282170e741bb40c38642133c0618431016a02b408581c102f2077a06cc4bb018a02b406c80aa85b70eec0df83f282bb057423e41e9840a07a210ec0f705b5086e10d821c89af00fc01244a784e6055c253445784e609420dbc457036d134e110803a899b0f941e144c984ea062a262c00905f9130605b8173016512f601f8012896f09bc0c544b38002079613881e4895b02cc05b817301a5005600a84ab83f21a8a252c16b0169128e10081f284670b94177823283eb09c40fa421d843a0782250c023096e00a2078c1ab01e1127e04e802283b306ac24981d90356132224ec0b90149126e22683bc892f05a408080b68673074c0ee80c90671011e0678047002f082400b4495843e0a82249c0290492008a248c1b903bd123605b84cd0165122e06780b4891306e4243431b82ba0c6c05a4487837602da242c3e5077511f606580b488f3071c046444f81de03a40ef4449814a02e426b811e888b058c093444382ca049a220c2670526012a185c1ff061510f6138818a887708041df4439842e10d21e7c2710d9909ee0dc827a85b7006c06e42b787f20f3a0d1c2b70345090e16d824287eb072c1fa42eb83060baa21bc007040a07aa1edc2bf07b5107e1ad8312883709d40fa43e182d602da17dc0ed01550bce1ad834881330f841c24079813201e20cfc2fb05e6087a01ec19f0079105e1ce8312836f0b2c0db43d382ca1a820c6c2bb07a504a60c68128882b0b3413c441382d60c8a208c3d1078110361158214881704b412b8050880f0274012440587ca0d1a1acc00106b1100e13882548803027404c803487ff007c00d84c086870e741ba41a383460f2a13ec39d062d05e60bc8171016909ee0ef818d02d9090e1a182430465090613e82e704f508d6120823487eb0b7c04643c781ce03ac0ef438b838a0b5c1c583f2876701a40b643b182ce02da1bec27104a1036605a81c102e203621b3c17501690d6612e81ec869b0d1c1a7811106cd0d2e14f8252864f02bc0bc80aa8643030c1904323820602da190c0ab035602b218ec38f07260a2c1d5431b82fe0172188c29f04290c260ff81ea85b3033c059405b8386016c16c808c8603044c0d381de85ff027404d80c300250bf600d800285f307fc18442f787ca0e32178c349069e107c05942eb852e0eaa171c35b06950a860148025022a0122143c051009a05ec038422986b60cba111c0cd0423057c05a40d981b210da107c0d90881081e06c82e283cf036420641e181b20bf20efc0d903c106de0db83e283b700fc00a419f8816105a07ac0e30d71036610781db01b2067c110848f01ea144410c819e83b7083c0ed80f501b214440d7819e83b7036420341d581c6088a0cfc0d909fa106c202840301ea12cc20a84d3000a0c4c05c84ff033b038c051419b84e60952084c22703e5036606c819b05f20bc407a821f02120bdc17c82ff041a086423c419b81b2066c13480f508060ffc1c68444833703d40fa84f082df09bc128410989ca0424110816f0a0e066c3468500833703d427f80d906a61214182837d03e905be27280d908060ffc0ce838c821303640f984e481b310141ff82f905d60364208834681b3066c17c82eb04660ecc0b782ff0422042407980f5080a100c200819f09460d4c256801f06060c8406c419f833e04220d9c221035d067e079801f08020ffc06e82290429066e0b783ff0802066c14c83ba82df0bfc0b781e68337066c07a81d483370c040cd81b30645066e0b782ff03360c840cf840107fe08441de801f0871067e10c850883371a14103416f81ea101417c82f105d60eb40b78485033e0ebc0cd821f055212920cdc19b03670bfc10c8210833f066c0b78485075a1014201840107ea0bc417584ad050e0aa425582c706460c9411d82af0916024c0cf843c8337) (ReplayFast.packedGroup 6 0x6c135407385760d7a033c0cd074a0c4a032c091059606da030c2d505ae0d3a02fc289009900f61ea810c806f0f5c1de401580960a4c028401180fe194a006c2cf00ed002e1e88373081a05f4005800d054606fc0e58074801b0f441de81930545002e1e88373081a05f418c8369075a127419682470212005401b805f04860b7c0e5800d078206340ef827f052e0a541cf840100c21134011835d02b6067c0058011033200f4083847b090211fc241846100ce0ad41648237039a0a1201ec46b08e211b4233846907f20acc1e482c9046e0c1a006c015093a017c0e582df07a20cb41218373048e0424206817d06320da41d681a50772067c1b0835d0232046c0e48431073e077c1558065001a11bc235846508e2119c12782830342098a006c2b708f611fc23b847508ba08e4006803c80cb120c15b846c80bf0f4402f4037802a0f4401b805f877a01cc0324037802a0f441968373081a05f412183f500be0784088803680bf00541e88373093a0cb4123818d05be05a200ac3d106e612741968247021210340be805f018a00541e083bd05a207141c483f302da0d7409c4015834a06e400a80810165017e123806300be0a5c064816500c903260be81c50712060c07280c906b60fca084c28b021201941c3843e82130aec16681de818b0f441b981090189043e01d8035021e06ea084c241051610541c38064818b12741e8832d048e0dcc08480c509e20d6c1d182db0576077a062c49d07a20cb4123840d02e204641b280c5016e0d141de417187a20dcc24e832d048e07240d1817083930a5410641a380320a5c10d417187a20dcc038804c821312741e8832d048e0dcc206817d02120d84153817082130b9c0848393075105c6032841107da0e9a084c2e7021105a60ef82970099059615d82a703bd057e159826281930a9c173806508220f9c0b880e506c2032418a413d82d2057c0cf4139827204f40cf414787a20cb20a1c3b5068104de17382ed055104360c783bc82130f9c1f483a903ba0d92083c1a3095d03661c8838f037e0c82062c1a50912024c062403d820e00f2062c179033d00c616e803108f10176034805c8153050c093405b87de05a418e402b801200ac003853d0a82016c259852e80b702a402d8179012602dc0dd814f00ea067c04181d88153016c0a880090056001c05483df0a7502a602d8007001200ac0a18547018a058c0b2852f01521522062c05b018304ec09b8093021a067a05fc4f70126067a054c54100560024003853d04ea1b3202dc007001200ac29f802b0012001c02d844b00a2152c12b834b0a81016e004802b000e1504004802b000e014412b804b0a7a14fc02d80a9001200ac003853f0a7a00041be81f70d8614bc134854300d60f840b584ef0726024c0e482a3094102a611382250a421514081841309821a4a02dc0090056001c29f853d0a9209bc0fb8221044e08942908545020600ec19184c1083202240b6402b800e0314015825d0182081402d854d0212115c2b2405b80b602a434c869281530814003802b018203642ae80c5094e15940a280a9015602fc0a384f7094102a607380a904f60d340a780b0840b00ac06083cf0189042609f84428183016c01580c504ba001c298800701b214cc29b81ff02de042429c851f09ee0b840a3405b8056031406c80c100b609741298355049907be07f83b0828f1a640a3405b800e15342a9854f03fe132c08482050aae148c20985548057001c015805b0aa214d4060c0c1027e058c0f7405b800e00ac29a855b0d3203642b881730ace0424102824d0a5215d40c480fd0af500ae003802b00b61544003855b0a5203642b3857102e60934102841b031215d42bc857b02060f9422881f280b7016c2ad41c78372070e0e18074829f06ec0e380748057001c2ad802b000e053c2b9826d81da0bec05f84a0829f001c000826d0acd016e09f844300b615e42648570818b0fec0a7805b0d1e03b406f8301018a001c00083fd080a10cc2b5826d0afd10ce000826a880b157c2ac84e70ac10ff608082f1038a02da1fdc007018a03642be856d0ac607c61138362818b001c062852d0aee03642be856305c21a640ff84cb0b0613dc0a3c3010296067a062c0070d1e053c0a3830101d60cbc14681670762031407f80630a4a149c295826903e10cbe0a781470d25093600086ca82b709340248249065d03060ac80c081fb020c07e812b83c201d207ec0fd008200ca04ac15b0886059404a812b037602da0b8c1a502e10d7e167823f03bd0d360af816904f50b061a6823f043e0a941608484869b0f94202834d06be0fea1e5c3b102ce071c02e424b8032004c125820c837b01dc0de807a8677086419d4205844a07ca0b9c1ff040a156a040c11902e6067a01ec03d01010d261f28348861b11040284183861a0ff2038c183052e01c20dec1bd0119098e13183ca837706940dd819e83df02bc0568125090e07ba109c29f04250d1e1ad8346885b0a9c1e04427853e100a204c00908590afe15f8050880f069c01441a38812068a200c08300bd0ffe06380cb033d0f1e35d804c875f089c18843a7834a067a00ac0150a0d0d6600a851282e300540b840c5802a0312180c01509f9086e00a821a81b3005406c42a3802a113a13dc015078d081e00a827a83df005418041e7802a))) (q (q (ReplayFast.packedGroup 6 0x2cc22a400f806a023c007803f09ae008c10b80790bfe004c247810306e100d600780690c5618d42a88201006a173c20d864709ee022a01ac01f01061a7c14c8075030a0a52009c0070be1003e00780350026135c10b805d0c6606a4314405d807e008c26b8217011e017403cc1db00de01b405d807900a102ee0d580f1033e086c24483ba80bb17b42df84270bc1004e00980d8806b00d427b805d0117032c0e7405d81761a7a01ac00f00ba00d40818119098208340bb80830d3e07bc36b8075033e0314203405d801e0ccc02e80830d3e07bc03a8299030a065c0d281a700a200a412b8217011618c41db863281170ccc21a800680bb073c0688142806b18bc2aa81b90c91003e034800f007e135c14b80c50069003e00784f700d2023c01f807b0046069c09a4013810605ac02e400f80d2003c06c808b011e004c0da801901fe00fc03d81b7033d0366041818a80d3074c03484f7019602ee041831b07c205ac209807501a602ec06c81a5073a05e2034c1d300d2078c0a180c501a20094081804102ed050e27581c90285078e04184ef017a01d20e9c69f039f01ec24481be8147048c0a884e501450636129811f04ae054412a804d00a209a4037814d031a0e420bcc05105720c3208fc11f0816094a065c1bf07760aa417682b9050d022e068803f052e00d601a808b0551006608d817901960064217828f0495034611980d0839306fc03a83bb005e0aa415d8024837f065c0d281be82ef02dc26081770919070e0968448826b0ffc09a41b5816e130410382928027122c06782d901fe01dc0b6802f0236004a0c5c69f00d21422069c3e1094a0c6c07c80d2800b14cc00285d8801f040c16c810309821b6c1918119011e003c0b68177840e070a007c08300ee00cc034800f0801046636d8103095a046408b845282cf04cc32b416184ea07e420d40c785b203fc24580cf0416031c18b83a102d9050e26a803a8277170c2e6807f0b9104e62fd802d0be904d6009811b033d034616782a8817b061425a4069859a0aa41768276800f01a430780070b96034400f81e4800f01a43078007026a02f42f4413580d2183c068800700c6188c13786cd0c42072431281350c360f4425b8615091604e40fb40d180d2180a05ec0950c4609bc0b1848b03161852034c00700d202f42e285ff0566178c2ff801f044a11641b1860d0c16122c16c81f70382061406840bd80d2001c05e813b012a074c27485cc8277170c0f2801b0b8610f42c8860109160b640ac816101f204a40cf40bd80d2001c05e813b044a074c1b185c682770abc24582d90382007c0fb8459030a074c2e480d180ea0344089c3bb04b1034606882a3039d02f600380690b8609c421e86cd0c02181406780bd09e609f205ec48b05b207042e185e10c0e05b415a80c700ce182410482430179031e2458177019e0c5a034c069018e001c08981630d9e122c309860b03fe050c2c9813b0369044e06385fe80d3031c2ff85e3000e031c1128069008a0d8c3054069803e01a404181d708020174309838b02ba023c0f0823d0785031e0638063000d031e0638007003e13a4276839b042e078c0f984d702250116034848b019e0b640b3804500250ade034840104d20ada09cc1850789049e09c8126818f031c00342b780d20f1a063c069009a095c0b7860700c701a40b583e1094a031c1e5805d01060412003c063000e0e6c031860283eb0a6410b8029063e01ea031c06301c3007c14140638bfe14fc10081f30b22018c0fa85c280c717fc03180e10a7d018e041826904de018c30342b5831210a2039c24900e61ad2159c137012a1842157c1d30b7d0aae30e802d0c4d0a4e3568292853f04cc33442978576135a14ac0dd042a03cc269429382da022403e428b803e0502144c18502830504091428580560bf2141c02b00050a0600d81d684ff075c30441138012166a003c0070a8902ce08980b282b7067c07d815a84d7166c0168594809f055c027410783a2041a02dc1d100b5098e19c848b084a0b62130c2e90929097e016860c849f153c126c21709ad0346068806d002600bc03a424387a21402120c2a7011601da0edc4ab03b508f614c8228847710d41df825104a60b0c15782810476015a11cc33f028d08de10b86bc845f0e0c31d4229844a085210ec00b0c9d07ce11781f28427085c04f41d78312075a106c0f906f5081614f819a8283050406e41f7896a122a099c1330891050e07b821d003a08ac0a140a5830a0294096812483af075c0ecc1510561075e21580b683a7089428c41cd81c6042a0e5c21908121a8c0d7868504be098411b82c50651042e004810b04ae10220e4c26f0479071612b800a812f12ec04b841e837f075c34941bb82d6122a0dcc201099506de0d380228353007c109408d811a01d20d1c1a907b5042e17f810a83430f541ba419984ae0c220c6c2eb07560604125413b84d213ba094c13b0251060e11386a480ab09c402a417d80121122060c0c1024d05c6041807482d30cc412b843882cb0b8c207822882b70ffc059414f872e0e0209bc2250951046e0bf8366823302dc26084ad03a605b2084c133000903961ba83790522039205fc2c707c502ee07c813d017d018e0b58062800b02ec00280a4820f074c0a7406587ee0192064c1910a21031609b80728123) (ReplayFast.packedGroup 6 0x2e40ce86650066026c334401180161b6c05c800f020600142f885ff00220d241f2835105f2182c17982d906d61832008c6db0206011c007400b800a004400586430c5618d400b801f006e089424782170946009c2a8400b800a004c016800902ce0014016801300221954325801f001e00ec329800b07a200dc0b4403b81c608640e6809f0ca100b60028013066a00b201bc0df01d203bc09e86d8805b003c0028013002200b4004829f0016031c12b83090cc500b600783ad005a00ec01b850f0a1a19e40e5867c805b00b401b867901c6042c004833b0ced00de00f8225045207d4247402d801e1994071868b018e04b4331819900a1004600280110c5618d43218225091e085c25184d70aa1004600880050026003c0168659006e195c1b785d100c2156c084805d0ca100de004800b04ae00fc0f584350ca209340b9402d800a00440098335001e19ac016866906de175c030856702120174331402d8016095c184803f0cc500460028013001e005c00880370c9619640168652806f00dc01dc665019a19a200bc6430c5618d425c864080230014009800f002e192c0088658802f005c01bc01f001e00dc33d84590cfd00de03f8679044a04dc25185dd00c215ca00bc369001e0eb4333866b0cca038c004819d014e02e409780170cc60d4c0ff8309064a0c141cc815e802f02d40a8805d02c2175a002c00f000a00dc00b802f00b200ec31440598066016401dc01f020601e401d8221013a01da02cc22f0c7900ce08184c10db6003c00583d1005e01e4019803b022e09140f081e7077a09941ac4017800a01bc0028059006e18a400b863b04ba10d421d824e802f003c005825700e210ec1df854f03fe005c31b40718016095c0b7863c806f0014007803700e2040c00f86b70bce01f41f281b3069d01f62f3807f0bd501c631c85e101c6055436d406f866a016201bc00500b2003c19a803680b3001c2ef40378c72178407184dd09b60eb40374005801e0164002808b005f040c26086db064613dc1a483e5006d0016007800500b201c40178009003e05040628448805f007c03e84f7009e17e412e80810be6050421b81850a7a023c017408189ee0834111801703c2067c015817103da1a4c10b81ab0051013e0058257009d01f62fd80810bf21b34344826901420a642778083017a01f2040c5fb001600fc12b85f304a2028421b82b70a7901c626f84e30bde0eb411d825704ba087202cc00f00b20014007808100e203440658009014602ea065c01f0bee17d42fc821902ea0a64065820d0446078403d40d18bde193432780cd81c6054a038c071003e1adc06640a3803e038c10c86d902a2028c34240cd803e17dc2fa8219018e032e2f9809f060603540a040c789ee0834111839d033e05340d04071875a01c205dc1330cbd020600783ad000a01c419a813880e317bc27184df0c9a038c037c23b08161a2a01bc35d0102078401b405f831e078409e847c809f094c14c82890821011e03c84c100e10016002833500bd00fe1e8820d007e02dc05a80ff019a078424d8410807f0f4428081e107890016002800f008e13dc02f803f011e005c0278257003207840cf804d07ae01bc1e0842d00a20a940d581df065a091c198404f875a0c2427c84fb047500fe0078009009e02ec01f81330cda10f42ed40bb801213dc106822303c2067c1eb83c10532094c12b81c300a1013e004800b07a2095c027803f06120df42ec404f83860d0a023c00500be003c06383ad0176095c00583f104ae023c13784990532011c12e804f0bb5031e1d680bb038a0024099856d037219d205dc16f0a06141411d4005801e001402cc10306461b6c045841306920f94178834f05b20c3c118805905ed022e03c810309821b6c038c033022e04aa030c08f01060574095405d841a020c210812a808f020c04586ac800b017c007800500ba011a017c019005d017604784f7002e00640f0802f833e01ec14c818c802f023c11182d9019e06ec0f080c7048201ec03a82a5005e005c0ef4047808e00fc02e812d02f90176025811b0d25011e106822303c201ec14c817104a6095c12a804d023e09a40388151072100fe04180d2800b00fc02f800f000a023c02383350ce619c433784d701c6084a023c49902de0a6412b820e800b00fc02f8335000a19c433782030add001605d849902ae0a64002805d037215a2002c185023a1ab4002403f801e018416c80ff019e122c106803f008e12f409a80250236063c10f82a505250186106805f001e032c0a880b5017203340f0806100f5032e3558122818b061435440bb8932028e1aa812280c30a64030801f093208a4341833d0b01018624c867103aa15ba02fc00f000e017c03083230db6040c05184f706920f9404080b387ae0432051c119011e040c26081e100ea01e6081807880c3001c08184c1001e0834179835b07d6067c1eb80ef0659017e003800f00be0184047800f07fa040c26082f107ca12340f0817080c3040c17883e50231017e00383230206003c36d82d90146104c1a483e5061e0e34030805980b2017c13c40a3801e001c1068323020613040f082930532028c201813a8147040c26080fc81170c6c0f0407981061352034c223033d017607180db01ae000407980a2801f003c01ac0c9018204a40ac819f01f2)) (q (ReplayFast.packedGroup 6 0x6401240078006005c17782f500860094003823f050e0024133804b0d2a014a004c0230006051413d8089020e00e2001c0010006002c011802501d6004c00d82bb0011006e00580250002000c01180eb0026006615d80ed043d002e00580030002006c15d8249043e0bec00b84ce8017000c0008029003203ac009801700920bbc004c2e90551000e00b800305da0bd4150826d043d000e0018027001600240118493099e02aa013c287037a0ae4197826680070b9417382a700ee021c143826709b2000a00fc2ed057a0a1a00ec019002e01d40b880850542067c17782f500d605241ca4019804a04540144001803200d4000401b8022004a00cc13f015a012c057817f04f606440e38124802f030c002401389fe01ea008c14b01d602ba007c19f03c20036044807480170514035804a8013039c13d81e1010a01d2003c2f500e50016002800080070b9413040018012002c2c9800b0002001c00484b30006007c2c840078012002c2c740018012002c0038585051a00040b18093024e1664367859d06ee1642005c0070002004414240078012001c2c78009000e17dc00e85ee8013131400483350b590026004839b098a000400580170b11002e2628001001602542da400b8016131400680010032132c10080110a4d0036262800100261314000800d07a616d2006c00b04e200041d684c5001a0ccc3508151099605bc1c281fd03f6096c0328054801b12fc26185b1099605bc28c819b03fa07ec12d822d00ad002e26280090002002c2d185ab012a003a005c00d098a000400985870da2061400f800a80271b3c2c4400d898a000404a85a90002131400980090b4600342d5401380020f4c26285a90002004c0cd40198b6e09cc2d880990d9a054405485b28017002406e80f30015005e0b180c08023030409480c90021004e14c8194802305640ad400f8b52003600f82050b0e058c05a80b7017203cc05280dc8003009c00780010b1a178c00d85e1044e003418885ec801b000400785e10bc61634013800705fa00ac0c180110bd5000600780010b22007c006800f0002164c0098027000e006400b80110b350066000800f002616440138007002209aa00bc00f0002164400f802704de1b3402785988027003c00080e10b2100360eb859c8003003c00682fd0056000401380130916054400b822703ee0d5410a401785621822009c00104fe089c1b18018801b009c0078017000e00342ff802d00560044308801304bd00b6007800d073617fa006c027001e005c00382fd00560b641bf8101001a0f940dd805f07860a9c046400d802e009c00782fd0056001c16c8101091600b40fb8185001a00f40c181b10c3d0036013800f0056001c00682ab0306187c03d8219053205d2016c60704de0f1c03683b2802f009c0078007050a005c300860b0022060c30b4017804e003c142802d03e2001c2ff8017096e181a016c027001e001c0ff802d06c6132c11380110c0d00b62ff81b10c190066300860b075e1862007c009001d0046008801787ca00b2009c02f007d0046009848b044606ec008811300e9004e1f28016801f0bf4007839b0b41003e17e803b004e003c009848b073607642db4013873616bc0ff8036801f00ec17e800f008a004c24581510892031409140138032004435484488023064c009400f85fa00ec013800f002216e42dd85ad044a007c0c4848f046e036a008c03100661124008812d00c6014412b830906fa162a008c031089204b402886a7002212240d183d9032d003e17e800f008b0e6c2d6400f80760bf4018800f0067033c24582d9038200ca007c03b008a112409686a7030a017c0078122808b00ec02283370891011601d8449025a1a9c00c819303c205b4049403182660e6c2d9400d8916033c20f84bb05b200fc2528389068e00c40068234807700241cd803b05fa168201dc39b05fa009c2938201006f0efc205817c804f009c01b85df0bfa0a042c74037801200dc17e859e806f009c26285ab03120a2c2d14033820a044420b804504c5009e01980270bbd00ce01384c50b3d009e01980270be217bc2c7801b006e013c01d403d86b60dfc033832b055a079a01dc13907ca00f401d849704460dfc0cf403b8bea08642f9803b0a7a00ac0f4403b80320ff40ad40378bde163c2fb8037045603dc11c80df012100de2fb85ef045606bc2fa4027806617c401985ef0b1e006c01b803b004e0d6c211804707ca0d2405980fb00d1011e141803f819e025c24540278bf20974199831900360eb42f9803f0bf6009c21b853c807f0974263839702621a241b6829b079a111c0a0841d030e047405f814e807700cc2fc858f003617dc07b83570d11007607b801b06ae007201bc0330bf217bc2fa8139006e08640ba8299090a13340c2818f02420f7409682be806f00cc2fa85ef0b1e139c2fb4033898a0cd42d1402f86b6108c03382a3028d009e1f2805b004d00b624b802781660ffc108815a802f0b0400c83fd0052056c0d6810c8027063c0ad401186ea039414883a9030202c40e881dd0209003e0a880928017111414e850a800b00d4002800b0db602e400885e30c56004c00780f50c81004e31a85e30db602e4081864701ea190401986450d72037c0b2830b0c7d003e005802f001d004600883350022001400580090db6) (q (ReplayFast.packedGroup 2 0xc32003c003000e0b4c1678075001202bc193810e8013001c1698075059e0a9c001800101d613ac0cb4007802e002c01480eb000e0bb415c804d00a20a1c0bd801d091209ea003c00b0052000c0048041000e0aa40ef8015028a0784006827a8017000c0048041057600841548011064e003a004c0070046) (ReplayFast.packedGroup 1 0xa000c00380770112000434c827a8003001c03d800300ee022400b8001010606fc0c7802908aa1a3c00f819f028a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12645 : (runProg 5 (evenMask 217) (s12645,get4 s12645 0) p12645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h70 h74 h77 h83 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
  have u6 := (R u70 Z247 70)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u78 := (R u77 (R u74 (R u70 Z702 70) 74) 77)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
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
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have u114 := (R u113 (R u97 Z2509 97) 113)
  have u117 := (R u113 (R u97 Z2516 97) 113)
  have u121 := (R u113 (R u97 Z2518 97) 113)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s12645 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u34 Z1822 34),(R u112 (R u96 Z3306 96) 112),(R Z7540 u101 101)⟩,⟨(R (R Z697 u6 6) u10 10),(R u48 Z2247 48),(R u97 Z4668 97),Z7837⟩,⟨(R u83 Z1192 83),Z2645,(R Z6616 u101 101),(R u83 Z1192 83)⟩,⟨(R u96 Z1457 96),(R (R (R Z3021 u51 51) u57 57) u187 187),Z6879,(R u96 Z1457 96)⟩⟩,⟨⟨(R u70 Z289 70),Z1977,Z3591,Z7561⟩,⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z2318 u13 13),Z5764,(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z2754,Z6734,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u32 Z1534 32),Z3086,(R Z7120 u101 101),(R u32 Z1534 32)⟩⟩,⟨⟨(R u70 Z382 70),(R u112 Z2061 112),Z3764,(R Z7713 u105 105)⟩,⟨(R u83 Z1017 83),(R u112 Z2388 112),(R Z6138 u101 101),(R u83 Z1017 83)⟩,⟨Z1342,(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z6799 u105 105),Z1342⟩,⟨(R u96 Z1603 96),(R (R Z3156 u117 117) u121 121),(R Z7311 u99 99),(R u96 Z1603 96)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u34 Z2153 34),(R u97 Z4116 97),(R Z7791 u99 99)⟩,⟨(R u21 Z1099 21),(R u48 Z2460 48),(R (R Z6570 u99 99) u101 101),(R u21 Z1099 21)⟩,⟨(R u83 Z1397 83),Z2879,(R Z6852 u99 99),(R u83 Z1397 83)⟩,⟨(R u96 Z1658 96),Z3222,(R Z7514 u101 101),(R u96 Z1658 96)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z1863,Z3333,(R Z7545 u101 101)⟩,⟨(R u77 Z764 77),(R u112 Z2269 112),(R u97 Z4732 97),(R u77 Z764 77)⟩,⟨(R u32 Z1219 32),(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6628 u101 101),(R u32 Z1219 32)⟩,⟨(R u21 Z1484 21),Z3032,(R Z7060 u101 101),(R u21 Z1484 21)⟩⟩,⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78),Z1991,Z3619,(R (R Z7697 u99 99) u101 101)⟩,⟨Z920,(R (R Z2342 u101 101) u105 105),Z5836,Z920⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6741 u105 105),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u96 Z1549 96),Z3103,(R Z7143 u99 99),(R u96 Z1549 96)⟩⟩,⟨⟨Z404,(R u112 Z2071 112),Z3874,Z7728⟩,⟨(R u83 Z1022 83),(R u48 Z2406 48),(R Z6365 u99 99),(R u83 Z1022 83)⟩,⟨(R u74 Z1349 74),(R (R Z2835 u115 115) u117 117),Z6804,(R u74 Z1349 74)⟩,⟨(R u96 Z1607 96),Z3179,Z7315,(R u96 Z1607 96)⟩⟩,⟨⟨(R u74 Z593 74),Z2189,(R u97 (R Z4160 u78 78) 97),(R (R Z7800 u101 101) u105 105)⟩,⟨(R u70 Z1137 70),(R u112 Z2474 112),(R (R Z6576 u99 99) u105 105),(R u70 Z1137 70)⟩,⟨(R u83 Z1404 83),Z2946,(R Z6858 u101 101),(R u83 Z1404 83)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162),Z3251,Z7518,(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162)⟩⟩⟩,⟨⟨⟨Z185,(R (R (R Z1894 u33 33) u53 53) u165 165),Z3395,(R Z7550 u105 105)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2280 112),Z5547,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1236 96),(R (R Z2675 u114 114) u115 115),Z6656,(R u96 Z1236 96)⟩,⟨(R u77 Z1504 77),(R (R Z3049 u115 115) u121 121),(R Z7087 u101 101),(R u77 Z1504 77)⟩⟩,⟨⟨Z346,Z2023,Z3733,(R Z7703 u99 99)⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R u48 Z2351 48),(R Z5998 u101 101),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1314,(R (R Z2785 u114 114) u117 117),(R Z6770 u99 99),Z1314⟩,⟨(R u32 Z1574 32),Z3109,(R Z7148 u101 101),(R u32 Z1574 32)⟩⟩,⟨⟨(R (R u74 (R (R Z510 u66 66) u73 73) 74) u78 78),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3880,(R (R Z7776 u99 99) u105 105)⟩,⟨Z1035,(R u112 Z2430 112),(R Z6370 u101 101),Z1035⟩,⟨Z1360,Z2840,(R Z6832 u105 105),Z1360⟩,⟨(R u96 Z1644 96),Z3189,(R (R Z7363 u99 99) u105 105),(R u96 Z1644 96)⟩⟩,⟨⟨Z616,Z2204,(R u97 (R Z4184 u78 78) 97),(R Z7810 u101 101)⟩,⟨(R Z1143 u85 85),(R u112 Z2479 112),(R Z6584 u99 99),(R Z1143 u85 85)⟩,⟨(R u96 Z1440 96),(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6863 u105 105),(R u96 Z1440 96)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z3261,(R (R Z7532 u99 99) u105 105),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u34 Z1930 34),Z3456,Z7556⟩,⟨(R u112 (R u96 Z813 96) 112),Z2295,Z5565,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1245 96),Z2734,Z6684,(R u96 Z1245 96)⟩,⟨Z1519,Z3060,Z7092,Z1519⟩⟩,⟨⟨(R Z351 u67 67),(R u48 Z2039 48),Z3759,(R Z7707 u101 101)⟩,⟨Z989,(R u112 Z2375 112),Z6114,Z989⟩,⟨Z1337,Z2797,Z6777,Z1337⟩,⟨(R u96 Z1599 96),Z3147,(R Z7154 u105 105),(R u96 Z1599 96)⟩⟩,⟨⟨Z548,(R u34 Z2138 34),Z3886,(R (R Z7780 u99 99) u105 105)⟩,⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R u112 Z2434 112),Z6388,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨(R u83 Z1388 83),Z2865,(R (R Z6848 u99 99) u101 101),(R u83 Z1388 83)⟩,⟨(R u96 Z1649 96),Z3202,(R Z7371 u101 101),(R u96 Z1649 96)⟩⟩,⟨⟨(R (R u77 (R Z667 u73 73) 77) u78 78),(R (R Z2237 u99 99) u105 105),(R u97 Z4556 97),(R Z7823 u105 105)⟩,⟨(R u83 Z1180 83),(R u112 Z2484 112),(R Z6605 u101 101),(R u83 Z1180 83)⟩,⟨(R u96 Z1450 96),(R (R Z2997 u114 114) u121 121),(R Z6867 u105 105),(R u96 Z1450 96)⟩,⟨Z1818,(R u48 (R u32 Z3280 32) 48),(R Z7536 u99 99),Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),(R u34 Z1830 34),(R u112 (R u96 Z3309 96) 112),(R Z7542 u101 101)⟩,⟨(R u77 Z761 77),(R u48 Z2253 48),(R u97 Z4688 97),Z7844⟩,⟨(R u83 Z1193 83),Z2647,(R Z6621 u101 101),(R u83 Z1193 83)⟩,⟨(R u96 Z1458 96),(R (R (R Z3023 u51 51) u57 57) u187 187),Z6881,(R u96 Z1458 96)⟩⟩,⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78),Z1978,Z3614,Z7562⟩,⟨(R (R (R Z906 u17 17) u50 50) u146 146),(R Z2319 u13 13),Z5767,(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R Z2755 u50 50) u53 53) u182 182),Z6737,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u32 Z1535 32),Z3092,(R (R Z7137 u99 99) u101 101),(R u32 Z1535 32)⟩⟩,⟨⟨(R u70 Z383 70),(R u112 Z2064 112),Z3827,(R Z7714 u105 105)⟩,⟨(R u83 Z1018 83),(R u48 Z2402 48),(R Z6139 u101 101),(R u83 Z1018 83)⟩,⟨(R u74 Z1343 74),Z2821,Z6801,(R u74 Z1343 74)⟩,⟨(R u96 Z1604 96),(R (R Z3157 u117 117) u121 121),(R Z7312 u101 101),(R u96 Z1604 96)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z2159 u10 10),(R u97 (R Z4124 u78 78) 97),(R (R Z7797 u101 101) u105 105)⟩,⟨(R u21 Z1102 21),(R u48 Z2471 48),(R (R Z6571 u99 99) u101 101),(R u21 Z1102 21)⟩,⟨(R u83 Z1400 83),Z2890,(R Z6853 u99 99),(R u83 Z1400 83)⟩,⟨(R u34 Z1725 34),Z3235,(R Z7515 u105 105),(R u34 Z1725 34)⟩⟩⟩,⟨⟨⟨Z141,Z1864,Z3335,(R Z7546 u105 105)⟩,⟨(R u77 Z765 77),(R u112 Z2274 112),(R Z5188 u78 78),(R u77 Z765 77)⟩,⟨(R u96 Z1229 96),(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6636 u105 105),(R u96 Z1229 96)⟩,⟨(R Z1489 u13 13),Z3044,Z7062,(R Z1489 u13 13)⟩⟩,⟨⟨Z300,Z1993,Z3620,(R (R Z7698 u99 99) u105 105)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z2348,Z5864,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R Z2781 u114 114) u117 117),Z6744,(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u96 Z1556 96),Z3104,(R Z7144 u99 99),(R u96 Z1556 96)⟩⟩,⟨⟨(R (R u74 (R (R Z506 u66 66) u73 73) 74) u78 78),(R u112 Z2074 112),Z3875,(R (R (R Z7769 u99 99) u101 101) u105 105)⟩,⟨(R u83 Z1023 83),(R u48 Z2411 48),(R Z6366 u99 99),(R u83 Z1023 83)⟩,⟨(R u74 Z1350 74),(R (R Z2836 u115 115) u117 117),Z6805,(R u74 Z1350 74)⟩,⟨(R u96 Z1608 96),Z3181,Z7316,(R u96 Z1608 96)⟩⟩,⟨⟨(R u74 Z594 74),Z2192,(R u97 (R Z4164 u78 78) 97),(R (R Z7801 u101 101) u105 105)⟩,⟨(R u70 Z1138 70),(R u112 Z2475 112),(R Z6577 u99 99),(R u70 Z1138 70)⟩,⟨(R u83 Z1406 83),Z2965,(R Z6859 u101 101),(R u83 Z1406 83)⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162),Z3252,Z7520,(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z1896 u33 33) u53 53) u165 165),Z3433,(R Z7551 u105 105)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2281 112),Z5550,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1238 96),(R (R Z2676 u114 114) u115 115),Z6660,(R u96 Z1238 96)⟩,⟨(R u77 Z1508 77),(R (R Z3051 u115 115) u121 121),(R Z7088 u105 105),(R u77 Z1508 77)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z2024 u99 99) u101 101),Z3735,(R Z7704 u99 99)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u48 Z2360 48),(R Z6000 u101 101),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1316,Z2787,(R Z6771 u101 101),Z1316⟩,⟨(R u32 Z1576 32),Z3115,(R Z7149 u101 101),(R u32 Z1576 32)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3881,(R (R Z7777 u99 99) u105 105)⟩,⟨Z1041,(R u112 Z2431 112),(R Z6372 u101 101),Z1041⟩,⟨Z1364,Z2841,Z6833,Z1364⟩,⟨(R u96 Z1645 96),Z3190,(R Z7364 u99 99),(R u96 Z1645 96)⟩⟩,⟨⟨(R u77 Z660 77),Z2205,(R u97 (R Z4188 u78 78) 97),(R Z7813 u101 101)⟩,⟨Z1148,(R u112 Z2480 112),(R Z6588 u99 99),Z1148⟩,⟨(R u96 Z1444 96),(R (R Z2993 u114 114) u121 121),(R Z6864 u105 105),(R u96 Z1444 96)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z3262,(R Z7533 u99 99),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R u70 Z1966 70),Z3515,Z7557⟩,⟨(R u112 (R u96 Z822 96) 112),Z2300,Z5581,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1247 96),Z2748,Z6689,(R u96 Z1247 96)⟩,⟨(R u32 Z1523 32),Z3061,Z7093,(R u32 Z1523 32)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u48 Z2041 48),Z3761,(R Z7709 u101 101)⟩,⟨Z1005,(R u112 Z2376 112),Z6116,Z1005⟩,⟨(R u74 Z1339 74),Z2807,Z6795,(R u74 Z1339 74)⟩,⟨(R u96 Z1600 96),(R (R Z3152 u117 117) u121 121),(R Z7157 u105 105),(R u96 Z1600 96)⟩⟩,⟨⟨Z557,(R u34 Z2141 34),(R u97 (R Z3980 u78 78) 97),(R Z7783 u99 99)⟩,⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R u112 Z2435 112),(R Z6501 u101 101),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨Z1390,Z2867,(R (R Z6849 u99 99) u105 105),Z1390⟩,⟨(R u96 Z1651 96),Z3208,(R Z7374 u101 101),(R u96 Z1651 96)⟩⟩,⟨⟨(R (R u77 (R (R Z669 u69 69) u73 73) 77) u78 78),(R (R Z2239 u99 99) u105 105),(R u97 Z4584 97),(R Z7825 u105 105)⟩,⟨(R u83 Z1181 83),(R u112 Z2485 112),(R Z6607 u101 101),(R u83 Z1181 83)⟩,⟨(R u96 Z1451 96),Z2999,(R Z6868 u105 105),(R u96 Z1451 96)⟩,⟨(R u34 Z1819 34),(R u48 (R u32 Z3283 32) 48),(R Z7537 u99 99),(R u34 Z1819 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u34 Z1834 34),(R u112 (R u96 Z3310 96) 112),(R Z7543 u101 101)⟩,⟨(R u77 Z762 77),(R u48 Z2255 48),(R u97 Z4720 97),(R u77 Z762 77)⟩,⟨(R Z1198 u85 85),(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6623 u101 101),(R Z1198 u85 85)⟩,⟨Z1466,(R (R (R Z3025 u51 51) u57 57) u187 187),Z7054,Z1466⟩⟩,⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78),Z1989,Z3615,Z7563⟩,⟨(R (R (R Z907 u17 17) u50 50) u146 146),(R u77 Z2331 77),Z5807,(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R (R Z1301 u73 73) u81 81),(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z6739 u99 99),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u96 Z1546 96),Z3093,(R Z7139 u99 99),(R u96 Z1546 96)⟩⟩,⟨⟨(R u70 Z391 70),(R u112 Z2065 112),Z3830,(R Z7715 u105 105)⟩,⟨(R u83 Z1019 83),(R u48 Z2403 48),Z6148,(R u83 Z1019 83)⟩,⟨(R u74 Z1347 74),Z2822,Z6802,(R u74 Z1347 74)⟩,⟨(R u96 Z1605 96),Z3158,(R Z7313 u105 105),(R u96 Z1605 96)⟩⟩,⟨⟨Z565,(R u74 Z2178 74),(R u97 (R Z4132 u78 78) 97),(R (R Z7798 u101 101) u105 105)⟩,⟨(R u21 Z1104 21),(R u112 Z2472 112),(R (R Z6572 u99 99) u101 101),(R u21 Z1104 21)⟩,⟨(R u83 Z1401 83),Z2891,(R Z6854 u99 99),(R u83 Z1401 83)⟩,⟨(R u34 Z1727 34),Z3248,Z7516,(R u34 Z1727 34)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z1865 u98 98) u99 99),Z3337,(R Z7547 u105 105)⟩,⟨Z775,(R u112 Z2275 112),Z5478,Z775⟩,⟨(R u96 Z1232 96),Z2671,(R Z6637 u105 105),(R u96 Z1232 96)⟩,⟨(R u77 Z1498 77),(R (R Z3046 u115 115) u121 121),Z7084,(R u77 Z1498 77)⟩⟩,⟨⟨(R (R Z321 u3 3) u135 135),Z1994,Z3656,(R Z7699 u99 99)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u48 Z2349 48),Z5869,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1307,(R (R Z2782 u114 114) u117 117),Z6745,Z1307⟩,⟨(R u96 Z1560 96),Z3105,(R (R Z7145 u101 101) u105 105),(R u96 Z1560 96)⟩⟩,⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u78 78),(R u112 Z2076 112),Z3876,(R (R Z7771 u99 99) u101 101)⟩,⟨(R u83 Z1024 83),(R u112 Z2428 112),(R Z6367 u99 99),(R u83 Z1024 83)⟩,⟨(R u74 Z1352 74),(R Z2838 u115 115),(R Z6830 u99 99),(R u74 Z1352 74)⟩,⟨(R u32 Z1638 32),Z3182,Z7318,(R u32 Z1638 32)⟩⟩,⟨⟨(R u74 Z605 74),Z2201,(R u97 (R Z4168 u78 78) 97),(R Z7805 u101 101)⟩,⟨(R u70 Z1140 70),(R u112 Z2477 112),(R Z6579 u99 99),(R u70 Z1140 70)⟩,⟨Z1409,(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z6860 u101 101),Z1409⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162),Z3253,Z7521,(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z1897 u33 33) u53 53) u165 165),Z3452,Z7553⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2285 112),Z5563,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1241 96),(R (R Z2677 u114 114) u115 115),Z6672,(R u96 Z1241 96)⟩,⟨(R u77 Z1511 77),Z3052,Z7090,(R u77 Z1511 77)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z2025 u99 99) u101 101),Z3741,(R (R Z7705 u101 101) u105 105)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u48 Z2361 48),Z6008,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1333 u10 10),Z2795,(R Z6772 u105 105),(R Z1333 u10 10)⟩,⟨(R u32 Z1579 32),Z3121,(R Z7150 u101 101),(R u32 Z1579 32)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3882,(R (R Z7778 u99 99) u105 105)⟩,⟨(R u21 Z1044 21),(R u112 Z2432 112),Z6377,(R u21 Z1044 21)⟩,⟨Z1373,Z2852,Z6835,Z1373⟩,⟨(R u96 Z1647 96),Z3191,(R Z7366 u99 99),(R u96 Z1647 96)⟩⟩,⟨⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u78 78),Z2209,(R u97 Z4308 97),(R Z7815 u101 101)⟩,⟨(R u21 Z1152 21),(R u112 Z2481 112),(R Z6597 u99 99),(R u21 Z1152 21)⟩,⟨(R u96 Z1445 96),(R (R Z2994 u114 114) u121 121),(R Z6865 u105 105),(R u96 Z1445 96)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z3264,(R Z7534 u99 99),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u70 Z1970 70),Z3564,Z7558⟩,⟨(R u112 (R u96 Z823 96) 112),Z2306,Z5585,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1255,Z2749,Z6692,Z1255⟩,⟨(R u32 Z1532 32),Z3080,Z7094,(R u32 Z1532 32)⟩⟩,⟨⟨(R Z379 u6 6),(R u48 Z2047 48),Z3762,(R Z7710 u101 101)⟩,⟨(R Z1010 u19 19),(R u112 Z2385 112),(R Z6136 u99 99),(R Z1010 u19 19)⟩,⟨Z1340,(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6797 u99 99),Z1340⟩,⟨(R u96 Z1601 96),(R (R Z3153 u117 117) u121 121),Z7160,(R u96 Z1601 96)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u34 Z2144 34),(R u97 Z4044 97),(R Z7784 u99 99)⟩,⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R u112 Z2436 112),(R Z6503 u101 101),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨(R u83 Z1394 83),Z2870,(R Z6850 u99 99),(R u83 Z1394 83)⟩,⟨(R u96 Z1652 96),Z3210,(R Z7378 u105 105),(R u96 Z1652 96)⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R (R Z2241 u99 99) u105 105),(R u97 Z4620 97),(R Z7827 u105 105)⟩,⟨Z1184,(R u112 Z2487 112),(R Z6608 u101 101),Z1184⟩,⟨(R u96 Z1452 96),Z3005,Z6871,(R u96 Z1452 96)⟩,⟨(R u34 Z1820 34),(R u48 (R u32 Z3284 32) 48),(R Z7538 u99 99),(R u34 Z1820 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z1843,Z3331,(R Z7544 u101 101)⟩,⟨(R u77 Z763 77),(R u48 Z2259 48),(R u97 Z4724 97),(R u77 Z763 77)⟩,⟨(R u32 Z1215 32),(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6624 u101 101),(R u32 Z1215 32)⟩,⟨(R u21 Z1477 21),Z3031,(R Z7059 u99 99),(R u21 Z1477 21)⟩⟩,⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z1990,Z3618,Z7564⟩,⟨(R (R (R Z908 u17 17) u50 50) u146 146),(R u77 Z2337 77),Z5832,(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z6740 u101 101),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u96 Z1547 96),Z3101,(R Z7142 u99 99),(R u96 Z1547 96)⟩⟩,⟨⟨(R u70 Z392 70),(R u112 Z2070 112),Z3873,(R Z7716 u105 105)⟩,⟨(R u83 Z1021 83),(R u48 Z2404 48),(R Z6258 u99 99),(R u83 Z1021 83)⟩,⟨Z1348,(R (R Z2834 u115 115) u117 117),Z6803,Z1348⟩,⟨(R u96 Z1606 96),Z3163,Z7314,(R u96 Z1606 96)⟩⟩,⟨⟨(R Z591 u10 10),(R (R Z2183 u98 98) u105 105),(R u97 (R Z4152 u78 78) 97),(R (R Z7799 u101 101) u105 105)⟩,⟨(R u70 Z1133 70),(R u112 Z2473 112),(R (R Z6574 u99 99) u105 105),(R u70 Z1133 70)⟩,⟨(R u83 Z1403 83),Z2892,(R (R Z6856 u101 101) u105 105),(R u83 Z1403 83)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),Z3249,Z7517,(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1866 u98 98) u99 99),Z3339,(R Z7548 u105 105)⟩,⟨Z777,(R u112 Z2279 112),Z5543,Z777⟩,⟨(R u96 Z1235 96),Z2672,(R Z6639 u105 105),(R u96 Z1235 96)⟩,⟨(R u77 Z1502 77),(R (R Z3047 u115 115) u121 121),(R Z7086 u99 99),(R u77 Z1502 77)⟩⟩,⟨⟨Z334,Z1996,Z3710,(R Z7701 u99 99)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u48 Z2350 48),(R Z5996 u99 99),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1312,(R (R Z2783 u114 114) u117 117),Z6765,Z1312⟩,⟨(R u32 Z1573 32),Z3108,(R Z7146 u101 101),(R u32 Z1573 32)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z2084,Z3878,(R (R Z7773 u99 99) u101 101)⟩,⟨(R u83 Z1025 83),(R u112 Z2429 112),(R Z6368 u99 99),(R u83 Z1025 83)⟩,⟨(R u74 Z1353 74),(R (R Z2839 u115 115) u117 117),(R Z6831 u101 101),(R u74 Z1353 74)⟩,⟨(R u32 Z1642 32),Z3184,(R Z7346 u105 105),(R u32 Z1642 32)⟩⟩,⟨⟨(R u74 Z606 74),Z2203,(R u97 (R Z4172 u78 78) 97),(R Z7806 u101 101)⟩,⟨(R u70 Z1141 70),(R u112 Z2478 112),(R Z6580 u99 99),(R u70 Z1141 70)⟩,⟨(R u32 Z1418 32),(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z6861 u101 101),(R u32 Z1418 32)⟩,⟨Z1770,Z3255,(R (R Z7531 u99 99) u101 101),Z1770⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1924,Z3455,Z7555⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2287 112),Z5564,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1244 96),(R (R Z2678 u114 114) u115 115),Z6676,(R u96 Z1244 96)⟩,⟨(R Z1514 u85 85),Z3054,Z7091,(R Z1514 u85 85)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u48 Z2035 48),Z3758,(R Z7706 u101 101)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u48 Z2364 48),Z6113,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u74 Z1336 74),Z2796,Z6773,(R u74 Z1336 74)⟩,⟨(R u32 Z1582 32),(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7151 u101 101),(R u32 Z1582 32)⟩⟩,⟨⟨Z544,Z2136,Z3885,(R (R Z7779 u99 99) u105 105)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R u112 Z2433 112),Z6379,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1376,Z2853,Z6837,Z1376⟩,⟨(R u96 Z1648 96),Z3193,(R (R Z7370 u101 101) u105 105),(R u96 Z1648 96)⟩⟩,⟨⟨(R (R u77 (R (R Z666 u69 69) u73 73) 77) u78 78),(R (R Z2236 u99 99) u105 105),(R u97 Z4364 97),(R Z7819 u105 105)⟩,⟨(R u21 Z1164 21),(R u112 Z2482 112),(R Z6600 u99 99),(R u21 Z1164 21)⟩,⟨(R u96 Z1446 96),(R (R Z2996 u114 114) u121 121),(R Z6866 u105 105),(R u96 Z1446 96)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R u48 (R u32 Z3274 32) 48),(R Z7535 u99 99),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R (R Z1971 u98 98) u101 101),Z3589,Z7559⟩,⟨Z883,Z2312,Z5722,Z883⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z2750,Z6732,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u32 Z1533 32),Z3081,(R Z7119 u99 99),(R u32 Z1533 32)⟩⟩,⟨⟨(R u70 Z380 70),(R u112 Z2058 112),Z3763,(R Z7712 u105 105)⟩,⟨(R u83 Z1016 83),(R u112 Z2386 112),(R Z6137 u101 101),(R u83 Z1016 83)⟩,⟨(R u74 Z1341 74),(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6798 u101 101),(R u74 Z1341 74)⟩,⟨(R u96 Z1602 96),(R Z3155 u117 117),Z7309,(R u96 Z1602 96)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u34 Z2150 34),(R u97 (R Z4052 u78 78) 97),(R Z7788 u99 99)⟩,⟨Z1095,(R u112 Z2437 112),(R (R Z6569 u99 99) u101 101),Z1095⟩,⟨(R u83 Z1395 83),Z2876,(R Z6851 u99 99),(R u83 Z1395 83)⟩,⟨(R u96 Z1656 96),Z3211,(R Z7513 u99 99),(R u96 Z1656 96)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z2242,(R u97 Z4644 97),(R Z7828 u105 105)⟩,⟨(R u83 Z1191 83),Z2628,(R Z6612 u101 101),(R u83 Z1191 83)⟩,⟨(R u96 Z1456 96),(R (R (R Z3020 u51 51) u57 57) u187 187),Z6874,(R u96 Z1456 96)⟩,⟨(R u34 Z1821 34),(R u112 (R u96 Z3300 96) 112),(R (R Z7539 u101 101) u105 105),(R u34 Z1821 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12645 ok12645)
