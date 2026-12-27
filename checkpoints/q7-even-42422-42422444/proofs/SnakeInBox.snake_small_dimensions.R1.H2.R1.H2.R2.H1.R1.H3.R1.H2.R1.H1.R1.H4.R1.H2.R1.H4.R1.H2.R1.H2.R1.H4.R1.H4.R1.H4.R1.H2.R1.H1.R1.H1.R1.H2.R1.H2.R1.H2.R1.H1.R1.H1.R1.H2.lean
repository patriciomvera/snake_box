import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s25663 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 846773498580074636) (lf 8043699237328807100446) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858267791) (lf 9002749773083725561864) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011328954544) (lf 1949898) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 112711552966797) (lf 5829873772398985314328) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 7896107282434980642868) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 1107962482066341900) (lf 14564368581) (lf 14564368581)) (lf 9445854497302006923448)) (node (node (lf 117659959279767) (lf 7600878297068635340824) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325179) (lf 88519813251080) (lf 17114325179) (lf 17114325179)) (node (lf 12765570287955625000986) (lf 13557219350) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3457297)) (node (node (lf 105014032031887) (lf 7822257242551085383708) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729796874311) (lf 107762944606258) (lf 57729796874311) (lf 57729796874311)) (node (lf 778273) (lf 115459727441956) (lf 778273) (lf 778273)) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 878301993364799516) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 7600878305864728363048) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 1126008767621152776) (lf 5436465229) (lf 5436465229)) (node (lf 134706483601589) (lf 134155988795496) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 96217938927759) (lf 7526983234382605828120) (lf 96217938927759) (lf 96217938927759)) (node (lf 33539064487963) (lf 8855274924974350483510) (lf 33539064487963) (lf 33539064487963)) (node (lf 65427317907479) (lf 127552744914956) (lf 65427317907479) (lf 65427317907479)) (lf 139105067245757)) (node (node (lf 32437539397643) (lf 8043681219631762702360) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564857) (lf 882794047046451212) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675210) (lf 7748371185964799000602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293467)) (node (node (lf 29140078370853) (lf 6862945487022662680606) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035269) (lf 127556906131560) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777873) (lf 13288128562) (lf 1777873) (lf 1777873)) (lf 3375445))) (node (node (node (lf 1812045835) (lf 6715299469142098378768) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 9150512894450206359592) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 1126034056388968456) (lf 16174948553) (lf 16174948553)) (lf 2023543)) (node (node (lf 82209907429036952849055752) (lf 7600815246673852039192) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 9150503897146556252218) (lf 8389107771) (lf 8389107771)) (node (lf 122609976533143) (lf 1098956382189010958) (lf 122609976533143) (lf 122609976533143)) (lf 1056889)) (node (node (lf 120409073885339) (lf 6198817663272125448220) (lf 120409073885339) (lf 120409073885339)) (node (lf 1728707) (lf 725164211931660302) (lf 1728707) (lf 1728707)) (node (lf 16980353243) (lf 8560181047596826542106) (lf 16980353243) (lf 16980353243)) (lf 3309867)) (node (node (lf 1491112) (lf 7379508364282998194206) (lf 1491112) (lf 1491112)) (node (lf 8043708269824413548682) (lf 2048033) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 137455463219250) (lf 1908841) (lf 1908841)) (lf 3539297))) (node (node (node (lf 42332338626565) (lf 7822230214356251344912) (lf 42332338626565) (lf 42332338626565)) (node (lf 65424767508503) (lf 9298276000423524368428) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972369477) (lf 1071941383104970764) (lf 48933972369477) (lf 48933972369477)) (lf 1144050661371822262)) (node (node (lf 1237015) (lf 7527055291976643887128) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 9298276008120105762874) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 135249460641806) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 14832345243) (lf 6862945485923151052828) (lf 14832345243) (lf 14832345243)) (node (lf 1026937276964839618) (lf 1157515274522755098) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8523604047) (lf 882795691481907236) (lf 8523604047) (lf 8523604047)) (lf 3359031)) (node (node (lf 128104447385737) (lf 7600896314765679738910) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989769924) (lf 909805199181332488) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1117020815994978472) (lf 1126035159927144516) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3309943)))) (node (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 11879702671) (lf 8855419026968287068190) (lf 11879702671) (lf 11879702671)) (node (lf 131406606491851) (lf 1044909887320375304) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846348531) (lf 135255903780982) (lf 16846348531) (lf 16846348531))) (node (node (lf 918828892453707914) (lf 6862891440528599253016) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639513) (lf 9150503893848021368884) (lf 8120639513) (lf 8120639513)) (node (lf 16443482325) (lf 8560172032700990390284) (lf 16443482325) (lf 16443482325)) (lf 140204578857179)) (node (node (lf 84628054252200188107210760) (lf 9150404799263056248856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226783) (lf 1044923633363648520) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439131) (lf 137452510691350) (lf 121510733439131) (lf 121510733439131)) (lf 3227927)) (node (node (lf 8191210140627843104910) (lf 9150422815860589019164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877828) (lf 127554154201138) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1056857) (lf 134151425392676) (lf 1056857) (lf 1056857)) (lf 3342663))) (node (node (node (lf 9740205152083657170948) (lf 981891931754414110) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879702673) (lf 7379535391378320605224) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 130855440809992) (lf 5436448841) (lf 5436448841)) (node (lf 136905641205941) (lf 16510730358) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 113811198697611) (lf 8043492068447412797464) (lf 113811198697611) (lf 113811198697611)) (node (lf 138001394393243) (lf 9150503894947532996662) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804250415315) (lf 16778362892) (lf 135804250415315) (lf 135804250415315)) (lf 14093889002893308837950)) (node (node (lf 50029859659787) (lf 7600977376260437671960) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548473) (lf 945844441829752844) (lf 1548473) (lf 1548473)) (node (lf 1810525) (lf 882790193923768346) (lf 1810525) (lf 1810525)) (lf 3473693)) (node (node (lf 99517413531813) (lf 8043537107742221467678) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 2105546) (lf 128106595131529) (lf 128106595131529)) (node (lf 9445732885817342951584) (lf 16778870834) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3490133))) (node (node (node (lf 221195) (lf 8043483056850111528976) (lf 221195) (lf 221195)) (node (lf 11363716799950966136882) (lf 7600869300864496861228) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1728595) (lf 78074720927756) (lf 1728595) (lf 1728595)) (lf 69826975031351)) (node (node (lf 7674638256168252850316) (lf 8855193843688383250456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 8043735281518988918842) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571222) (lf 108861181181966) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105593)) (node (node (lf 981886983952629915) (lf 6715326497336932417564) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11953868503918762827780) (lf 891801246435426318) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14832803997) (lf 115459056353306) (lf 14832803997) (lf 14832803997)) (lf 3506477)) (node (node (lf 10920724719606218129416) (lf 9150395795362336374814) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1679437) (lf 137455328985121) (lf 1679437) (lf 1679437)) (node (lf 1621357445551554600) (lf 1107996572161851460) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3285391))) (node (node (node (lf 42333143932933) (lf 7600878292670588829712) (lf 42333143932933) (lf 42333143932933)) (node (lf 93696104730989123407855638) (lf 7527172397661583638574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158341) (lf 738667308058443788) (lf 64327135158341) (lf 64327135158341)) (lf 2039929)) (node (node (lf 47832447049751) (lf 8043564126041450856472) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 9298113889528636407886) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 1126034056791621646) (lf 16711885015) (lf 16711885015)) (lf 3514795)) (node (node (lf 14832607389) (lf 8043555121041219354652) (lf 14832607389) (lf 14832607389)) (node (lf 179225630408775) (lf 891801247240732698) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070927) (lf 1126007669988556836) (lf 14967070927) (lf 14967070927)) (lf 3375425)) (node (node (lf 483375) (lf 8855274911780210950174) (lf 483375) (lf 483375)) (node (lf 990904631520952460) (lf 82472499068936) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507191861423) (lf 127556637229126) (lf 132507191861423) (lf 132507191861423)) (lf 3449251)))) (node (node (node (node (lf 4630618117) (lf 878297595049787416) (lf 4630618117) (lf 4630618117)) (node (lf 16040452239) (lf 7379472340983537303592) (lf 16040452239) (lf 16040452239)) (node (lf 131405532684431) (lf 7305793433487435923464) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867093) (lf 137455463907446) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43432789811215) (lf 8043483061248158040088) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622839) (lf 9150512901047276126260) (lf 16711622839) (lf 16711622839)) (node (lf 48934106587159) (lf 9076680866765797359628) (lf 48934106587159) (lf 48934106587159)) (lf 1144052860663316666)) (node (node (lf 14563877015) (lf 7600896311467144855576) (lf 14563877015) (lf 14563877015)) (node (lf 516153) (lf 725157614727577612) (lf 516153) (lf 516153)) (node (lf 138003676356819) (lf 134150485868566) (lf 138003676356819) (lf 138003676356819)) (lf 3408153)) (node (node (lf 270365) (lf 8043708243428550230044) (lf 270365) (lf 270365)) (node (lf 119310502125765) (lf 111063829061700) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827033) (lf 9076897052742051069988) (lf 1827033) (lf 1827033)) (lf 3490125))) (node (node (node (lf 110512261243017) (lf 954870335466537012) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686381) (lf 7527172394363048755240) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 115457848393736) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 16779231350) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 927837191354318991) (lf 9371657641756916432920) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1126004373065261210) (lf 9298113876334496874550) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415255) (lf 84671925010446) (lf 135804250415255) (lf 135804250415255)) (lf 140204578824415)) (node (node (lf 10404368998033204142090) (lf 9150512885654113337368) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1515697) (lf 10805673996) (lf 1515697) (lf 1515697)) (node (lf 6241820749) (lf 7748515301152875118618) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 1026919682631073957) (lf 7379472335485979164702) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8560262138234951729288) (lf 14094180434) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16242213058) (lf 130857453813810) (lf 16242213058) (lf 16242213058)) (lf 3391835))) (node (node (node (lf 10403045515) (lf 6862900443329807499280) (lf 10403045515) (lf 10403045515)) (node (lf 16443187381) (lf 7600878308063751618604) (lf 16443187381) (lf 16443187381)) (node (lf 185823505596499) (lf 9002686724887965515788) (lf 185823505596499) (lf 185823505596499)) (lf 1684415537855774774)) (node (node (lf 14295474329) (lf 6420241640352802766872) (lf 14295474329) (lf 14295474329)) (node (lf 12685107373) (lf 8855401027962940342330) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 130855440859150) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 33537051025421) (lf 7600770212876601507868) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747322053) (lf 130852689395726) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 15973171226) (lf 1826911) (lf 1826911)) (lf 3277107)) (node (node (lf 11342749833) (lf 7527091324072197799966) (lf 11342749833) (lf 11342749833)) (node (lf 12249052440094493409292) (lf 630578717978099720) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835899561) (lf 127556503011396) (lf 136904835899561) (lf 136904835899561)) (lf 3482023))) (node (node (node (lf 81000834017446539126980612) (lf 8043618164838932889616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16577454263) (lf 8043681231726390607918) (lf 16577454263) (lf 16577454263)) (node (lf 12544308438262711230532) (lf 7748371178268217606156) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 113643749955258445145505848)) (node (node (lf 1252047979033116695) (lf 6715425574329711493144) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309023) (lf 9298276023513268551766) (lf 4228309023) (lf 4228309023)) (node (lf 14564368537) (lf 1125984579304505366) (lf 14564368537) (lf 14564368537)) (lf 3211529)) (node (node (lf 34636696870935) (lf 6862999529118679597084) (lf 34636696870935) (lf 34636696870935)) (node (lf 963883583378350274) (lf 1157559254988521498) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587351) (lf 1126008769500200996) (lf 17114587351) (lf 17114587351)) (lf 3506497)) (node (node (lf 11068316686594672459788) (lf 7527172388865490616350) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232104501263) (lf 84671522357256) (lf 52232104501263) (lf 52232104501263)) (node (lf 131957436039342) (lf 16778838086) (lf 131957436039342) (lf 131957436039342)) (lf 3219847)))) (node (node (node (node (lf 22541129293829) (lf 927848735823216664) (lf 22541129293829) (lf 22541129293829)) (node (lf 3288703017) (lf 7379508369780556333096) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 909835985507368968) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1675405039931916340) (lf 135254024044626) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 9961593105863934074890) (lf 6641539518842936737816) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416524441) (lf 9298239976024551850036) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 130855440842764) (lf 65426781003847) (lf 65426781003847)) (lf 1711438235534524476)) (node (node (lf 7969822190145161576584) (lf 7527172385566955733016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 466977) (lf 738678858970333196) (lf 466977) (lf 466977)) (node (lf 138003407855819) (lf 137454926610454) (lf 138003407855819) (lf 138003407855819)) (lf 3522841)) (node (node (lf 1319069) (lf 9371927859933582409756) (lf 1319069) (lf 1319069)) (node (lf 114912455614601) (lf 13288874054) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810649) (lf 1044942872669356082) (lf 1810649) (lf 1810649)) (lf 3195219))) (node (node (node (lf 109962438312073) (lf 981891933633462330) (lf 109962438312073) (lf 109962438312073)) (node (lf 32439284441139) (lf 8043681228427855724584) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 135249057988616) (lf 14027448465) (lf 14027448465)) (lf 9298276040563618382004)) (node (node (lf 26939175854089) (lf 6715371531134182948888) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548349) (lf 8043681238323460374586) (lf 1548349) (lf 1548349)) (node (lf 135804116164807) (lf 9076536752677232869390) (lf 135804116164807) (lf 135804116164807)) (lf 9445881518900173848766)) (node (node (lf 102815008792731) (lf 8043744270026546003992) (lf 102815008792731) (lf 102815008792731)) (node (lf 9445588753034933305504) (lf 1157559254048997388) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 9002893898167406329882) (lf 6241755165) (lf 6241755165)) (lf 3424553)) (node (node (lf 12282355881) (lf 6862972508620426952734) (lf 12282355881) (lf 12282355881)) (node (lf 113813212455051) (lf 2105582) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443547845) (lf 16509747250) (lf 16443547845) (lf 16443547845)) (lf 3440993))) (node (node (node (lf 1155085) (lf 7895918111459421437968) (lf 1155085) (lf 1155085)) (node (lf 16443154597) (lf 9150422824656682041388) (lf 16443154597) (lf 16443154597)) (node (lf 1089988771796639938) (lf 7231817308207136849932) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 140204310421719)) (node (node (lf 14228357272) (lf 6641611576436974796824) (lf 14228357272) (lf 14228357272)) (node (lf 12685058205) (lf 9371927876426256826426) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 115458251046926) (lf 5973385289) (lf 5973385289)) (lf 3260675)) (node (node (lf 10478164998020239958042) (lf 8855148809891132719132) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8412670172896167502018) (lf 10805755926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087583) (lf 1099009161297821722) (lf 6376087583) (lf 6376087583)) (lf 3391797)) (node (node (lf 12416524425) (lf 9150404802561591132190) (lf 12416524425) (lf 12416524425)) (node (lf 112713566560397) (lf 1071933686255026184) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789159081) (lf 16778821700) (lf 132506789159081) (lf 132506789159081)) (lf 3309941))) (node (node (node (lf 95118293049483) (lf 9298113855443775946768) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825655861) (lf 8043618184630142189620) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 9076536751577721241612) (lf 134704470319301) (lf 134704470319301)) (lf 9445854497302812360920)) (node (node (lf 100066162573463) (lf 9297969744653746339864) (lf 100066162573463) (lf 100066162573463)) (node (lf 8523341855) (lf 16778535041) (lf 8523341855) (lf 8523341855)) (node (lf 1794139) (lf 10066739222) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 34636696838159) (lf 7896026204447548293148) (lf 34636696838159) (lf 34636696838159)) (node (lf 117661570228418) (lf 1157532867380150308) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587295) (lf 130855441039396) (lf 17114587295) (lf 17114587295)) (lf 3195205)) (node (node (lf 103365905588388) (lf 8043681222930297585694) (lf 103365905588388) (lf 103365905588388)) (node (lf 12322848423588720590862) (lf 7305649318299359805448) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161131920359472) (lf 15570911336) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3441021))))) (node (node (node (node (node (lf 17314168836) (lf 3383707) (lf 17314168836) (lf 17314168836)) (node (lf 1433647) (lf 8043708244528061857822) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 9076536749378697986056) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577896691) (lf 16376217716) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523466) (lf 6198808653873847435288) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639541) (lf 8855337974269622157364) (lf 8120639541) (lf 8120639541)) (node (lf 16443449557) (lf 137448349122572) (lf 16443449557) (lf 16443449557)) (lf 9445854496202495295672)) (node (node (lf 1253401) (lf 7822239225953552613400) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 882794046778015752) (lf 12819292335) (lf 12819292335)) (node (lf 1558297154291458074) (lf 130855440924694) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3490065)) (node (node (lf 7010483411371519295630) (lf 7896044218846057807900) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 57730333745223) (lf 13557309490) (lf 57730333745223) (lf 57730333745223)) (node (lf 761945) (lf 9076743930354720194596) (lf 761945) (lf 761945)) (lf 3227975))) (node (node (node (lf 9740061028098951421956) (lf 878304192388087836) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7583703057) (lf 7822239234749645635624) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 945866981549686792) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028053) (lf 135255500439656) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113810124972175) (lf 7600770210677578252312) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341787) (lf 7822320307239519846454) (lf 4228341787) (lf 4228341787)) (node (lf 65426780905495) (lf 15973056524) (lf 65426780905495) (lf 65426780905495)) (lf 1153060609606779068)) (node (node (lf 50029725442059) (lf 9150485864056349065240) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564849) (lf 1157532865769537548) (lf 1564849) (lf 1564849)) (node (lf 8191345281055680184474) (lf 90170288537626) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375389)) (node (node (lf 1315075283132653572) (lf 7379454321087469649950) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 114912455598217) (lf 1654817) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105561) (lf 1654834) (lf 2105561) (lf 2105561)) (lf 3391829))) (node (node (node (lf 106507) (lf 7895891089861657165840) (lf 106507) (lf 106507)) (node (lf 31339638579237) (lf 7896161319033439420456) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027399313) (lf 1126035155900612616) (lf 14027399313) (lf 14027399313)) (lf 69827109511255)) (node (node (lf 114908697059465) (lf 7822176175558769311768) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094074925) (lf 8043708259921224646714) (lf 4094074925) (lf 4094074925)) (node (lf 135804116066455) (lf 107761669537806) (lf 135804116066455) (lf 135804116066455)) (lf 1056881)) (node (node (lf 120407194820747) (lf 6346391615862070296604) (lf 120407194820747) (lf 120407194820747)) (node (lf 1613893) (lf 738678859104550926) (lf 1613893) (lf 1613893)) (node (lf 14832853149) (lf 108861986488346) (lf 14832853149) (lf 14832853149)) (lf 3391789)) (node (node (lf 1491118) (lf 7527082316872943042590) (lf 1491118) (lf 1491118)) (node (lf 927853687049044106) (lf 2048161) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642313) (lf 108864805060676) (lf 66528037642313) (lf 66528037642313)) (lf 3178857))) (node (node (node (lf 24740957921293) (lf 8855247882485865283600) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 7379508373079091216430) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610195) (lf 9002704739286475030540) (lf 64327403610195) (lf 64327403610195)) (lf 1117028513516011702)) (node (node (lf 30238650343447) (lf 7600842268271616311320) (lf 30238650343447) (lf 30238650343447)) (node (lf 9298010295745849426076) (lf 9150539933640156676168) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901657) (lf 16778379278) (lf 8120901657) (lf 8120901657)) (lf 3416479)) (node (node (lf 103914386186381) (lf 7379454319987958022172) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 88521021210650) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 11006263332) (lf 6375989279) (lf 6375989279)) (lf 3424567)) (node (node (lf 8560118009301034107016) (lf 7822257243650597011486) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8117504253868195217548) (lf 78074452492296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117024664621220008) (lf 13557612614) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3342711)))) (node (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 16040468655) (lf 9150566932148176764958) (lf 16040468655) (lf 16040468655)) (node (lf 131405532717199) (lf 9127215112) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 16779165898) (lf 16577880275) (lf 16577880275))) (node (node (lf 918828892453732493) (lf 7379400274593406222360) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639157) (lf 9298077846437966217268) (lf 12416639157) (lf 12416639157)) (node (lf 16443416773) (lf 107761535320076) (lf 16443416773) (lf 16443416773)) (lf 140204578660539)) (node (node (lf 10330573028833030774792) (lf 9297978751853001097240) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325167) (lf 1098966828892192776) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139083) (lf 115458787917846) (lf 138003542139083) (lf 138003542139083)) (lf 3277079)) (node (node (lf 8191210140627843072142) (lf 9297996768450533867548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135164195684672269221896) (lf 409633) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 729121) (lf 135250937036836) (lf 729121) (lf 729121)) (lf 3424585))) (node (node (node (lf 92919001391241) (lf 878300894926897196) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686383) (lf 7600896320263237877800) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 1098989368880562184) (lf 7583965261) (lf 7583965261)) (node (lf 136905641074869) (lf 2048238) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 783713206245908618) (lf 8855148807692109463576) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 138001528610971) (lf 8855364996966898057270) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441748119) (lf 1099009160358297612) (lf 119311441748119) (lf 119311441748119)) (lf 1720445434923302974)) (node (node (lf 50031738740763) (lf 7822347312344609701912) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 1157540562351046668) (lf 1548465) (lf 1548465)) (node (lf 6241869909) (lf 10335174682) (lf 6241869909) (lf 6241869909)) (lf 3490077)) (node (node (lf 125905692598437) (lf 9150341752166807830558) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769540) (lf 16778870817) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990885) (lf 14093533234) (lf 1990885) (lf 1990885)) (lf 3539285))) (node (node (node (lf 9597722763) (lf 6346391609265000529936) (lf 9597722763) (lf 9597722763)) (node (lf 11363716799950966136868) (lf 7822230229749414133804) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 9002650696090946486284) (lf 50033618231379) (lf 50033618231379)) (lf 1684415537923154006)) (node (node (lf 7674638256168252850312) (lf 9150341748868272947224) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 8855392020763685584954) (lf 8389107757) (lf 8389107757)) (node (lf 9076770979996205891734) (lf 9002902898769591320590) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105585)) (node (node (lf 981886983818403978) (lf 6862900449926877265948) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1459208065542299652) (lf 945844441963970574) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16980353229) (lf 127553684439066) (lf 16980353229) (lf 16980353229)) (lf 3506479)) (node (node (lf 89464347826477860678565896) (lf 9297969747952281223198) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535388872717) (lf 137455329091700) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621361843598065704) (lf 137452511068228) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375473))) (node (node (node (lf 42334217805837) (lf 7896026197850478526480) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639127) (lf 7600959373956556062766) (lf 12416639127) (lf 12416639127)) (node (lf 64327672045637) (lf 7231862344203410636812) (lf 64327672045637) (lf 64327672045637)) (lf 66528440393833)) (node (node (lf 1252030385236410391) (lf 9150368770466037219352) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341791) (lf 9298276019115222040654) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 1126035156303265806) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 9297933718055750565916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 179226167279687) (lf 945844442769276954) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587355) (lf 108862657576996) (lf 17114587355) (lf 17114587355)) (lf 3408193)) (node (node (lf 1342104577880981514) (lf 9150422816960100646942) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 990906280989720716) (lf 7305604282303086018568) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203773255855) (lf 15973531718) (lf 140203773255855) (lf 140203773255855)) (lf 3506553)))) (node (node (node (node (lf 4630814725) (lf 878300893584719896) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176731410574) (lf 7600833269868454576168) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491791) (lf 909834885995724808) (lf 131406606491791) (lf 131406606491791)) (node (lf 68727597867061) (lf 127557442535506) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43433863553039) (lf 6198817661073102192664) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622761) (lf 9298086853637220974644) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254343) (lf 108861046964236) (lf 65426915254343) (lf 65426915254343)) (lf 1135045111048782010)) (node (node (lf 12416393353) (lf 7896044216647034552344) (lf 12416393353) (lf 12416393353)) (node (lf 516145) (lf 725164211797442572) (lf 516145) (lf 516145)) (node (lf 122610245066907) (lf 135249997512726) (lf 122610245066907) (lf 122610245066907)) (lf 3424537)) (node (node (lf 270361) (lf 8855419025868775440412) (lf 270361) (lf 270361)) (node (lf 128106595147973) (lf 945863684692525124) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827025) (lf 891820483057057842) (lf 1827025) (lf 1827025)) (lf 3359055))) (node (node (node (lf 92369178460297) (lf 1080971125033140276) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879653521) (lf 7600959370658021179432) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 127552476479496) (lf 14027448525) (lf 14027448525)) (node (lf 134705544077493) (lf 137455329984628) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 927837191354310794) (lf 6346436649659320827928) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1126004373065261210) (lf 9150666024534118629430) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122609976631495) (lf 7305649321597894688782) (lf 122609976631495) (lf 122609976631495)) (lf 140204578824383)) (node (node (lf 10404369013426366930954) (lf 9298086838244058185752) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1515681) (lf 17248124940) (lf 1515681) (lf 1515681)) (node (lf 8389369941) (lf 8560172040397571784730) (lf 8389369941) (lf 8389369941)) (lf 3260709)) (node (node (lf 125355869667493) (lf 7527046288075924013086) (lf 125355869667493) (lf 125355869667493)) (node (lf 8560262142083443769480) (lf 14093918290) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443580645) (lf 137454523580466) (lf 16443580645) (lf 16443580645)) (lf 3318163))) (node (node (node (lf 13624270987) (lf 7379409277394614468624) (lf 13624270987) (lf 13624270987)) (node (lf 12685058213) (lf 9150404810258172526636) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 1125982379610128396) (lf 120410953392339) (lf 120410953392339)) (lf 140204444672215)) (node (node (lf 14295670937) (lf 7379472332187444281368) (lf 14295670937) (lf 14295670937)) (node (lf 12685107357) (lf 8855419042361449857082) (lf 12685107357) (lf 12685107357)) (node (lf 5973401685) (lf 1098989369283215374) (lf 5973401685) (lf 5973401685)) (lf 3219847)) (node (node (lf 51129237069837) (lf 7822131141761518780444) (lf 51129237069837) (lf 51129237069837)) (node (lf 125907840344261) (lf 1107974028549603342) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087639) (lf 134150754304026) (lf 6376087639) (lf 6376087639)) (lf 3309875)) (node (node (lf 15637749925) (lf 7822239229252087496734) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 7231754255613330292744) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 15973515332) (lf 128108474212521) (lf 128108474212521)) (lf 3506545))) (node (node (node (lf 86321394720907) (lf 8855274904083629555728) (lf 86321394720907) (lf 86321394720907)) (node (lf 16577388695) (lf 9150485876150976970798) (lf 16577388695) (lf 16577388695)) (node (lf 119311307530437) (lf 90169349013516) (lf 119311307530437) (lf 119311307530437)) (lf 113643749955257345633878072)) (node (node (lf 118208171548823) (lf 7379508360984463310872) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341879) (lf 9298276037806919712880) (lf 8523341879) (lf 8523341879)) (node (lf 16711885001) (lf 909817294748942358) (lf 16711885001) (lf 16711885001)) (lf 3178765)) (node (node (lf 52228882915351) (lf 8043591149838238384156) (lf 52228882915351) (lf 52228882915351)) (node (lf 963883583378350274) (lf 1157560354500165658) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967038111) (lf 945866983428735012) (lf 14967038111) (lf 14967038111)) (lf 3522881)) (node (node (lf 97318390243469) (lf 7600959365160463040542) (lf 97318390243469) (lf 97318390243469)) (node (lf 1504253957957607494) (lf 9002704737087451774984) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 139654017433774) (lf 9076897071433748742214) (lf 139654017433774) (lf 139654017433774)) (lf 3375485)))) (node (node (node (node (lf 40133315338245) (lf 963877532842246168) (lf 40133315338245) (lf 40133315338245)) (node (lf 3288702993) (lf 7600869298665473605672) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 108860778528776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641320629) (lf 16778936402) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9961593105864873598986) (lf 6715326495137909162008) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16711622825) (lf 9298276004821570879540) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 1098989369148997644) (lf 47834326425623) (lf 47834326425623)) (lf 14020102025498824769596)) (node (node (lf 1269787) (lf 7600959361861928157208) (lf 1269787) (lf 1269787)) (node (lf 401441) (lf 1157515273583230988) (lf 401441) (lf 401441)) (node (lf 120410684874907) (lf 7231862351899992031258) (lf 120410684874907) (lf 120410684874907)) (lf 3195163)) (node (node (lf 1319065) (lf 6346436652957855711262) (lf 1319065) (lf 1319065)) (node (lf 128107668906183) (lf 17248600134) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810641) (lf 13153894450) (lf 1810641) (lf 1810641)) (lf 3277139))) (node (node (node (lf 900812294652559497) (lf 1080971125435793466) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 168228903354419) (lf 9150485872852442087464) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432137) (lf 16778330120) (lf 14027432137) (lf 14027432137)) (lf 9150688575524852891828)) (node (node (lf 44531361898505) (lf 6862945483724127797272) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124085) (lf 8855337977568157040698) (lf 4094124085) (lf 4094124085)) (node (lf 118211661586583) (lf 882783596854001678) (lf 118211661586583) (lf 118211661586583)) (lf 2105473)) (node (node (lf 120407194837147) (lf 9150548914451132366872) (lf 120407194837147) (lf 120407194837147)) (node (lf 1614019) (lf 1107974028415385612) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 9076680874462378754074) (lf 8389369885) (lf 8389369885)) (lf 3457321)) (node (node (lf 12215238824) (lf 7379481342685233922078) (lf 12215238824) (lf 12215238824)) (node (lf 120410282221707) (lf 17248977012) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443547813) (lf 2048050) (lf 16443547813) (lf 16443547813)) (lf 3473761))) (node (node (node (lf 24740152582155) (lf 8043492064049366286352) (lf 24740152582155) (lf 24740152582155)) (node (lf 1098981675520925860) (lf 9150539918246993887276) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089990970819895490) (lf 7305604284502109274124) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 135805995245751)) (node (node (lf 116560313417880) (lf 6715398552731947221016) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091061) (lf 9150666026733141884986) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 127552879132686) (lf 8120901717) (lf 8120901717)) (lf 3293443)) (node (node (lf 10478164998020239958028) (lf 9150296715071022415900) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 954875284611965122) (lf 10067386390) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376054863) (lf 137454926643226) (lf 6376054863) (lf 6376054863)) (lf 3424565)) (node (node (lf 15637881001) (lf 9297978755151535980574) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 9002641686692668473352) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835670185) (lf 1099009164116394052) (lf 136904835670185) (lf 136904835670185)) (lf 3211639))) (node (node (node (lf 112710479093899) (lf 9150548910053085855760) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825655833) (lf 8855274923874838855732) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 1044912086343630860) (lf 14295916741) (lf 14295916741)) (lf 9445854497302812360888)) (node (node (lf 117658348617879) (lf 6863008534118911098904) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819325111) (lf 725156514947497992) (lf 12819325111) (lf 12819325111)) (node (lf 51133398278171) (lf 107762206408726) (lf 51133398278171) (lf 51133398278171)) (lf 3375377)) (node (node (lf 52228882882575) (lf 8043600157037493141532) (lf 52228882882575) (lf 52228882882575)) (node (lf 1646665) (lf 891802896977936420) (lf 1646665) (lf 1646665)) (node (lf 778333) (lf 1098989370759610404) (lf 778333) (lf 778333)) (lf 3293509)) (node (node (lf 96768634421388) (lf 9150485867354883948574) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912858300615) (lf 909817293809418248) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191877809) (lf 1099005865984163944) (lf 132507191877809) (lf 132507191877809)) (lf 3473789))))) (node (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 4228243471) (lf 8043735266125826129950) (lf 4228243471) (lf 4228243471)) (node (lf 131405532717255) (lf 882780298319118344) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 16510435446) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095555379338) (lf 6420169582758764707864) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825541145) (lf 9298059832039456702516) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 7305793435686459179020) (lf 134705007206597) (lf 134705007206597)) (lf 140204713140443)) (node (node (lf 10330573015638421454856) (lf 7896026202248525037592) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12819292319) (lf 111061480046600) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439179) (lf 1098989369820086294) (lf 121510733439179) (lf 121510733439179)) (lf 3522833)) (node (node (lf 8191075032088930599054) (lf 8043618171436002656284) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259986953) (lf 17248632882) (lf 57729259986953) (lf 57729259986953)) (node (lf 1056861) (lf 127554355527716) (lf 1056861) (lf 1056861)) (lf 3260743))) (node (node (node (lf 9740205143287027277828) (lf 981891931620196380) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879702701) (lf 8043600163634562908200) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 1044946173352017928) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028021) (lf 16779116648) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113811198713999) (lf 7822131139562495524888) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959840795) (lf 7896107283534492270646) (lf 3959840795) (lf 3959840795)) (node (lf 103367511432038939215052822) (lf 134149814779916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1153060609204125884)) (node (node (lf 50031738724379) (lf 9298059816646293913624) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 891801246301208588) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029675162) (lf 1071946881602715674) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391773)) (node (node (lf 1315079681179164676) (lf 7527028273677414498334) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128107668906181) (lf 1654945) (lf 128107668906181) (lf 128107668906181)) (node (lf 1777825) (lf 15973564466) (lf 1777825) (lf 1777825)) (lf 3424597))) (node (node (node (lf 1812062219) (lf 5829873768000938803216) (lf 1812062219) (lf 1812062219)) (node (lf 64324987412517) (lf 8043744278822639026216) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 6051171644292049518604) (lf 16174948497) (lf 16174948497)) (lf 69827109511223)) (node (node (lf 6493974569610265067656) (lf 7895963151853741735960) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094074909) (lf 8855364999165921312826) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571270) (lf 1126007668512161806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105599)) (node (node (lf 837756402579759242) (lf 6420178592157042720796) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 46734412161093) (lf 88520215904270) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 9002902905366661087258) (lf 14832804045) (lf 14832804045)) (lf 3440941)) (node (node (lf 1384489) (lf 7822230222052832739358) (lf 1384489) (lf 1384489)) (node (lf 981896882577490058) (lf 2048129) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 66528037642281) (lf 13557596228) (lf 66528037642281) (lf 66528037642281)) (lf 3309929))) (node (node (node (lf 42333143965709) (lf 9150395787665754980368) (lf 42333143965709) (lf 42333143965709)) (node (lf 65425170161687) (lf 8043618181331607306286) (lf 65425170161687) (lf 65425170161687)) (node (lf 51132995625029) (lf 9076491715581447454732) (lf 51132995625029) (lf 51132995625029)) (lf 1144050661371592886)) (node (node (lf 47830836387863) (lf 7822203197156533583896) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 9150548940839411433544) (lf 1564735) (lf 1564735)) (node (lf 14564384981) (lf 137454926544910) (lf 14564384981) (lf 14564384981)) (lf 3449251)) (node (node (lf 12684861581) (lf 8043537106642709839900) (lf 12684861581) (lf 12684861581)) (node (lf 47834058006599) (lf 882794047985975322) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 909834887874773028) (lf 8523603999) (lf 8523603999)) (lf 3359035)) (node (node (lf 3959808045) (lf 7896044219945569435678) (lf 3959808045) (lf 3959808045)) (node (lf 936861435992506508) (lf 1125977981295116296) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735759) (lf 1107996572296069190) (lf 140203907735759) (lf 140203907735759)) (lf 3408249)))) (node (node (node (node (lf 4630585349) (lf 878288798956634136) (lf 4630585349) (lf 4630585349)) (node (lf 12819226767) (lf 9298140884738121613342) (lf 12819226767) (lf 12819226767)) (node (lf 131406606491847) (lf 1098953083654127624) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846315731) (lf 1108019662308687988) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 7600761203478323494936) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 7822347327737772490804) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 1071964472849498124) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1144052860663513306)) (node (node (lf 10268893321) (lf 9371765728147973521432) (lf 10268893321) (lf 10268893321)) (node (lf 17114325151) (lf 1107974028146950152) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139035) (lf 127553416003606) (lf 138003542139035) (lf 138003542139035)) (lf 3326231)) (node (node (lf 1318945) (lf 9371783744745506291740) (lf 1318945) (lf 1318945)) (node (lf 99135754527527676485877768) (lf 2105394) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106390194915959185433296928) (lf 16778559524) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457353))) (node (node (node (lf 110511187435657) (lf 900827139535339566) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686313) (lf 8043618178033072422952) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 1107996568135319560) (lf 5436448785) (lf 5436448785)) (node (lf 139104664461525) (lf 135256305746036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 927828394321764490) (lf 9150296712871999160344) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 104466222637210) (lf 9150512902146787754038) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415303) (lf 137454926528524) (lf 135804250415303) (lf 135804250415303)) (lf 14093889002893308837950)) (node (node (lf 50031738707979) (lf 7896134288639582126104) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548449) (lf 1044923633632083980) (lf 1548449) (lf 1548449)) (node (lf 8389369947) (lf 130852218880026) (lf 8389369947) (lf 8389369947)) (lf 3359007)) (node (node (lf 125906229469349) (lf 6641602572536254922782) (lf 125906229469349) (lf 125906229469349)) (node (lf 7969930299079227113608) (lf 1044950573076250706) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876163) (lf 137453047005234) (lf 1876163) (lf 1876163)) (lf 3359063))) (node (node (node (lf 10403029131) (lf 6641539514444890226704) (lf 10403029131) (lf 10403029131)) (node (lf 12416622757) (lf 9150395803058917769260) (lf 12416622757) (lf 12416622757)) (node (lf 185823237144659) (lf 1125977981563551756) (lf 185823237144659) (lf 185823237144659)) (lf 1684415537923153974)) (node (node (lf 7674638256168252833928) (lf 9297915701458217795608) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 9150539925943575281722) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061472918) (lf 945866981952339982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371)) (node (node (lf 981886983952621706) (lf 7379409283991684235292) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1459212463588810756) (lf 1044923633766301710) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14832738461) (lf 1071984264998617114) (lf 14832738461) (lf 14832738461)) (lf 3162419)) (node (node (lf 11879653541) (lf 6863008537417445982238) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 5239505895649074839560) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388489) (lf 115461874925636) (lf 132506789388489) (lf 132506789388489)) (lf 3408241))) (node (node (node (lf 80999653353768227677749252) (lf 9150404794865009737744) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16577405111) (lf 7822320302841473335342) (lf 16577405111) (lf 16577405111)) (node (lf 12544200349672429731908) (lf 7305649320498383061004) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 66528305946681)) (node (node (lf 1252047977422454807) (lf 9297942723055982067736) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341883) (lf 9150666041026793046100) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 84672461881366) (lf 14564368585) (lf 14564368585)) (lf 3383707)) (node (node (lf 1302559) (lf 6862972507520915324956) (lf 1302559) (lf 1302559)) (node (lf 179226167328839) (lf 1157540563290570778) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967070879) (lf 9002902910864219226148) (lf 14967070879) (lf 14967070879)) (lf 3440961)) (node (node (lf 1417261) (lf 9297996769550045495326) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 7748326140072920563720) (lf 1695823) (lf 1695823)) (node (lf 139654084813006) (lf 134153707094086) (lf 139654084813006) (lf 139654084813006)) (lf 3539321)))) (node (node (node (node (lf 1122313) (lf 878301993096364056) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 7379481348182792060968) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 107761266884616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528305913909) (lf 15973630034) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9961448981879765196810) (lf 6346391613663047041048) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12416622745) (lf 9298113875234985246772) (lf 12416622745) (lf 12416622745)) (node (lf 48934106488855) (lf 9002902897670079692812) (lf 48934106488855) (lf 48934106488855)) (lf 1144052310303523002)) (node (node (lf 14563877001) (lf 8043618169236979400728) (lf 14563877001) (lf 14563877001)) (node (lf 1056829) (lf 693631317086257164) (lf 1056829) (lf 1056829)) (node (lf 138003676356811) (lf 16778444822) (lf 138003676356811) (lf 138003676356811)) (lf 3473689)) (node (node (lf 270353) (lf 9150566931048665137180) (lf 270353) (lf 270353)) (node (lf 110514274869385) (lf 137452108128324) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105567) (lf 111063828299826) (lf 2105567) (lf 2105567)) (lf 3539279))) (node (node (node (lf 109961364504713) (lf 1135014320561684532) (lf 109961364504713) (lf 109961364504713)) (node (lf 16174686377) (lf 7822320299542938452008) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 15973023752) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618513108) (lf 137455464202358) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1187857) (lf 6420223625954293252120) (lf 1187857) (lf 1187857)) (node (lf 137451571470490) (lf 9298276005921082507318) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804653068499) (lf 909817294212071438) (lf 135804653068499) (lf 135804653068499)) (lf 9445881521099733975230)) (node (node (lf 10404369013426501148682) (lf 9371873814539030609944) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105529) (lf 130852689379340) (lf 2105529) (lf 2105529)) (node (lf 6241820701) (lf 107762474844186) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 125356406538405) (lf 7895981169550786134046) (lf 125356406538405) (lf 125356406538405)) (node (lf 8560262142083443753096) (lf 17248698450) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241477) (lf 1949746) (lf 15638241477) (lf 15638241477)) (lf 3375457))) (node (node (node (lf 13624369291) (lf 7526983229984559317008) (lf 13624369291) (lf 13624369291)) (node (lf 134702859460773) (lf 8043618180232095678508) (lf 134702859460773) (lf 134702859460773)) (node (lf 133605092925651) (lf 6051225687487578062860) (lf 133605092925651) (lf 133605092925651)) (lf 140204444672183)) (node (node (lf 14295670941) (lf 7600833261072361553944) (lf 14295670941) (lf 14295670941)) (node (lf 16980091067) (lf 9150566947541339553850) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 1107996568537972750) (lf 8120901719) (lf 8120901719)) (lf 3227907)) (node (node (lf 10478020867438799962124) (lf 7895918118056491204636) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 125908377215173) (lf 882794047717539862) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087631) (lf 135250265948186) (lf 6376087631) (lf 6376087631)) (lf 3326259)) (node (node (lf 11879653513) (lf 7896026205547059920926) (lf 11879653513) (lf 11879653513)) (node (lf 114912724082829) (lf 909804099669688328) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 134153572876356) (lf 136905372803273) (lf 136905372803273)) (lf 3539313))) (node (node (node (lf 95117487743115) (lf 9150422809263519252496) (lf 95117487743115) (lf 95117487743115)) (node (lf 1107989974287310998) (lf 7379517383576880857140) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 121510330785989) (lf 1071946880663191564) (lf 121510330785989) (lf 121510330785989)) (lf 136905775554793)) (node (node (lf 118209782161559) (lf 7600869289869380583448) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 88520216551438) (lf 4228243487) (lf 4228243487)) (node (lf 14564270233) (lf 90170020102166) (lf 14564270233) (lf 14564270233)) (lf 3244301)) (node (node (lf 34636696870927) (lf 9297969746852769595420) (lf 34636696870927) (lf 34636696870927)) (node (lf 113263121064130) (lf 90170758414372) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114587343) (lf 1044946175231066148) (lf 17114587343) (lf 17114587343)) (lf 3547567)) (node (node (lf 103915460010125) (lf 7822320294045380313118) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322848423588720590862) (lf 9076491713382424199176) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1657395039200477232) (lf 1126035160061362246) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3391869)))) (node (node (node (node (lf 40133852209157) (lf 878288799225069596) (lf 40133852209157) (lf 40133852209157)) (node (lf 7583703085) (lf 7896017203845363302440) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 9002902895471056437256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576213) (lf 1099009165055918162) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87420906365067) (lf 6862900447727854010392) (lf 87420906365067) (lf 87420906365067)) (node (lf 16711622809) (lf 7379535399074901999670) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 1107996568403755020) (lf 65426781003799) (lf 65426781003799)) (lf 1711438235534327868)) (node (node (lf 32437673631771) (lf 7822320290746845429784) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 88520081686540) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407855771) (lf 7305649328194964455450) (lf 138003407855771) (lf 138003407855771)) (lf 3244315)) (node (node (lf 1319057) (lf 6641584558137745408030) (lf 1319057) (lf 1319057)) (node (lf 119310502125705) (lf 130855172579398) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105565) (lf 137452107366450) (lf 2105565) (lf 2105565)) (lf 3293523))) (node (node (node (lf 1138699) (lf 1135014320964337722) (lf 1138699) (lf 1138699)) (node (lf 168229171789875) (lf 9298059825442386935848) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948557) (lf 1099009160089862152) (lf 16174948557) (lf 16174948557)) (lf 9298262528114529304756)) (node (node (lf 82209907429036952849072140) (lf 7379454317788934766616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124077) (lf 8043699252721969889338) (lf 4094124077) (lf 4094124077)) (node (lf 135804116164759) (lf 945833992576712718) (lf 135804116164759) (lf 135804116164759)) (lf 1056895)) (node (node (lf 102814874558603) (lf 9371909843336049639448) (lf 102814874558603) (lf 102814874558603)) (node (lf 1630403) (lf 1157560353560641548) (lf 1630403) (lf 1630403)) (node (lf 14832853205) (lf 1126007669317468186) (lf 14832853205) (lf 14832853205)) (lf 3506473)) (node (node (lf 12215238824) (lf 8043564129339985739806) (lf 12215238824) (lf 12215238824)) (node (lf 120410416439435) (lf 16510099574) (lf 120410416439435) (lf 120410416439435)) (node (lf 15369543845) (lf 134156391448626) (lf 15369543845) (lf 15369543845)) (lf 3490145))) (node (node (node (lf 15944059559941) (lf 9150296708473952649232) (lf 15944059559941) (lf 15944059559941)) (node (lf 1499191) (lf 9298113870836938735660) (lf 1499191) (lf 1499191)) (node (lf 1089990970954113218) (lf 7748326142271943819276) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 140204310192311)) (node (node (lf 14228553880) (lf 6862972505321892069400) (lf 14228553880) (lf 14228553880)) (node (lf 12684992669) (lf 9298239979323086733370) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 15973072910) (lf 5973385241) (lf 5973385241)) (lf 3318163)) (node (node (lf 10537361549) (lf 9297870667660967264284) (lf 10537361549) (lf 10537361549)) (node (lf 1026932878649893058) (lf 137449759227926) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8523604055) (lf 1126034057596928026) (lf 8523604055) (lf 8523604055)) (lf 3473717)) (node (node (lf 15637749897) (lf 7379535385880762466334) (lf 15637749897) (lf 15637749897)) (node (lf 114912724033677) (lf 1125976881783472136) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664621449416) (lf 1108016363371151428) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3252619))) (node (node (node (lf 112711552835723) (lf 9150666003643397701648) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639543) (lf 9297996781644673400884) (lf 8120639543) (lf 8120639543)) (node (lf 16443416787) (lf 9395650572) (lf 16443416787) (lf 16443416787)) (lf 9445854497302812229816)) (node (node (lf 117659959230615) (lf 7379517368183718068248) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819325103) (lf 725157614459142152) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905947) (lf 1126007669049032726) (lf 52232909905947) (lf 52232909905947)) (lf 3408145)) (node (node (lf 86441664369572614550765582) (lf 7379535384781250838556) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259987013) (lf 111061681578020) (lf 57729259987013) (lf 57729259987013)) (node (lf 778329) (lf 1107996570014367780) (lf 778329) (lf 778329)) (lf 3342661)) (node (node (lf 103365905588364) (lf 9298059819944828796958) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967755) (lf 90169080578056) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731607728) (lf 1108013065238921320) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3506557))))) (node (node (node (node (node (lf 1589386) (lf 3473791) (lf 1589386) (lf 1589386)) (node (lf 1360121175547961358) (lf 8043744273325080887326) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 113813078204559) (lf 891787497708077064) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 2048202) (lf 16443662547) (lf 16443662547))) (node (node (lf 918828891648401546) (lf 6715317487938654404632) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639529) (lf 7822338320538517733428) (lf 8120639529) (lf 8120639529)) (node (lf 14832804037) (lf 909834886264160268) (lf 14832804037) (lf 14832804037)) (lf 139105067032763)) (node (node (lf 10330573028833030774806) (lf 8043600154838469885976) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17114325175) (lf 945844441561317384) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139091) (lf 1107996569074843670) (lf 138003542139091) (lf 138003542139091)) (lf 3211543)) (node (node (lf 8191210140627843104918) (lf 8855274910680699322396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 115459526115378) (lf 57729259970569) (lf 57729259970569)) (node (lf 729169) (lf 15973253156) (lf 729169) (lf 729169)) (lf 3293511))) (node (node (node (lf 9740205152083120300036) (lf 878304192522305566) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11879702697) (lf 9150404808059149271080) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 13557104648) (lf 5436465169) (lf 5436465169)) (node (lf 136905641205973) (lf 16376512628) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 113810124955787) (lf 7895918115857467949080) (lf 113810124955787) (lf 113810124955787)) (node (lf 11584834534455804051482) (lf 9150485880549023481910) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 119311441748167) (lf 135249326424076) (lf 119311441748167) (lf 119311441748167)) (lf 2089087)) (node (node (lf 32437673615371) (lf 9371846792941266337816) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105535) (lf 111061480079372) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029609626) (lf 9076536759274302636058) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440925)) (node (node (lf 1315079681447600132) (lf 7822176178857304195102) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 119310502109321) (lf 1654913) (lf 119310502109321) (lf 119310502109321)) (node (lf 1712289) (lf 135253487173682) (lf 1712289) (lf 1712289)) (lf 3473749))) (node (node (node (lf 122891) (lf 6862891436130552741904) (lf 122891) (lf 122891)) (node (lf 11363464596172608782372) (lf 9150548923247225389096) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8855378520966094717072) (lf 7305550241306580729868) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 66528440148023)) (node (node (lf 7674566190327676371080) (lf 8043537104443686584344) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107765) (lf 9150512904345811009594) (lf 8389107765) (lf 8389107765)) (node (lf 8191327264458147414166) (lf 7748524301755060109326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105597)) (node (node (lf 981871590655615114) (lf 6641539521041959993372) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 46734143692805) (lf 882794047180668942) (lf 46734143692805) (lf 46734143692805)) (node (lf 16980353237) (lf 13557252122) (lf 16980353237) (lf 16980353237)) (lf 3457325)) (node (node (lf 57727112224777) (lf 8043591150937750011934) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982089117834) (lf 2105594) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1621361844068098120) (lf 130855441301572) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3342697))) (node (node (node (lf 42334217707533) (lf 9297969740255699828752) (lf 42334217707533) (lf 42334217707533)) (node (lf 11437260579666835947542) (lf 8855274920576303972398) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 64327672045651) (lf 1125984578633416716) (lf 64327672045651) (lf 64327672045651)) (lf 1144050111280234678)) (node (node (lf 47832447000599) (lf 7895990173451506008088) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 9150539936938691559502) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 9076897040647423164430) (lf 14564384969) (lf 14564384969)) (lf 3482023)) (node (node (lf 14832345229) (lf 6862963500321660567580) (lf 14832345229) (lf 14832345229)) (node (lf 1468220762757857351) (lf 1157532866709061658) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070935) (lf 107763145932836) (lf 14967070935) (lf 14967070935)) (lf 3350935)) (node (node (lf 483373) (lf 8043618172535514284062) (lf 483373) (lf 483373)) (node (lf 990906280989769868) (lf 909809597227909128) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203907735727) (lf 115462009143366) (lf 140203907735727) (lf 140203907735727)) (lf 3424633)))) (node (node (node (node (lf 2483134469) (lf 878294296514854936) (lf 2483134469) (lf 2483134469)) (node (lf 16040583343) (lf 9371927861033094037534) (lf 16040583343) (lf 16040583343)) (node (lf 122609439662223) (lf 137448080687112) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007157) (lf 137455329689716) (lf 2007157) (lf 2007157))) (node (node (lf 25840603766799) (lf 7895909108658213191704) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639129) (lf 8855364995867386429492) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 9002893890470824935436) (lf 1761367) (lf 1761367)) (lf 1144052860663513274)) (node (node (lf 12416393367) (lf 7379535382582227583000) (lf 12416393367) (lf 12416393367)) (node (lf 9371806279240076607646) (lf 137449759113224) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066955) (lf 15973138454) (lf 122610245066955) (lf 122610245066955)) (lf 3375385)) (node (node (lf 270367) (lf 8043699236229295472668) (lf 270367) (lf 270367)) (node (lf 114912455614661) (lf 891820489163980868) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827037) (lf 137454926725156) (lf 1827037) (lf 1827037)) (lf 3457357))) (node (node (node (lf 110512261177481) (lf 927848737702264884) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686289) (lf 8855274917277769089064) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 137452510576648) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461493) (lf 16779214964) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 927837190414786698) (lf 9297870665461944008728) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 137451705696443) (lf 9150539923744552026166) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441649815) (lf 82472901722126) (lf 119311441649815) (lf 119311441649815)) (lf 140204578889967)) (node (node (lf 10404224882845128286218) (lf 8043708241229526974488) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105533) (lf 1157552656979132428) (lf 2105533) (lf 2105533)) (node (lf 6241869853) (lf 7305793443383040573466) (lf 6241869853) (lf 6241869853)) (lf 3178789)) (node (node (lf 98967590600869) (lf 6862963501421172195358) (lf 98967590600869) (lf 98967590600869)) (node (lf 8560226109437932765320) (lf 14093533217) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990851) (lf 15570108466) (lf 1990851) (lf 1990851)) (lf 3359067))) (node (node (node (lf 13624254603) (lf 6715326490739862650896) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 9297969755648862617644) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823505580115) (lf 82472767504396) (lf 185823505580115) (lf 185823505580115)) (lf 1684412239320891446)) (node (node (lf 12147990681) (lf 9371702677753190219800) (lf 12147990681) (lf 12147990681)) (node (lf 12685107381) (lf 9298113878533520130106) (lf 12685107381) (lf 12685107381)) (node (lf 9076798001593970114710) (lf 13557153806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 1286173) (lf 7526983236581629083676) (lf 1286173) (lf 1286173)) (node (lf 1459212463857246212) (lf 10805690382) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16980353181) (lf 1126027460527063066) (lf 16980353181) (lf 16980353181)) (lf 3195187)) (node (node (lf 12416524453) (lf 7379517371482252951582) (lf 12416524453) (lf 12416524453)) (node (lf 1495245659191222284) (lf 6051162634893771505672) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 132506789388457) (lf 9076743947946906239044) (lf 132506789388457) (lf 132506789388457)) (lf 3457393))) (node (node (node (lf 81000833945388945089052676) (lf 7600896307069098344464) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819292311) (lf 7896107279136445759534) (lf 12819292311) (lf 12819292311)) (node (lf 12544308438262711230546) (lf 909817294077853708) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 113643749955258445950812216)) (node (node (lf 1252047979033067543) (lf 9371729699350954491928) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309039) (lf 9298239993616737894484) (lf 4228309039) (lf 4228309039)) (node (lf 16711885013) (lf 1071941383776059414) (lf 16711885013) (lf 16711885013)) (lf 3178761)) (node (node (lf 17044242358287) (lf 8043564128240474112028) (lf 17044242358287) (lf 17044242358287)) (node (lf 118211393167559) (lf 10805788698) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038159) (lf 9076689887159191650340) (lf 14967038159) (lf 14967038159)) (lf 3473729)) (node (node (lf 3020201997) (lf 9371783745845017919518) (lf 3020201997) (lf 3020201997)) (node (lf 44535523106831) (lf 8559982879317617229832) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654084812974) (lf 135253218738246) (lf 139654084812974) (lf 139654084812974)) (lf 3187075)))) (node (node (node (node (lf 13745036271621) (lf 900827138058944536) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288719377) (lf 6715425583125804515368) (lf 3288719377) (lf 3288719377)) (node (lf 8781587041621250719886) (lf 1126007668109508616) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 68727329169461) (lf 134154512400466) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961593097067841052682) (lf 6420178589958019465240) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16711622837) (lf 9150666023434607001652) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 13557137420) (lf 52232641470487) (lf 52232641470487)) (lf 2072701)) (node (node (lf 14564139161) (lf 8855274908481676066840) (lf 14564139161) (lf 14564139161)) (node (lf 466993) (lf 1157509776025010188) (lf 466993) (lf 466993)) (node (lf 122610245001371) (lf 1099009161029386262) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)) (node (node (lf 1319071) (lf 9298140883638609985564) (lf 1319071) (lf 1319071)) (node (lf 128107132035271) (lf 945864784204152902) (lf 128107132035271) (lf 128107132035271)) (node (lf 1826977) (lf 945863679390810162) (lf 1826977) (lf 1826977)) (lf 3162451))) (node (node (node (lf 109962438246537) (lf 1135014320695902262) (lf 109962438246537) (lf 109962438246537)) (node (lf 16174686353) (lf 7896107275837910876200) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 134149546344456) (lf 16174948559) (lf 16174948559)) (lf 9298276040563618513076)) (node (node (lf 9346855575561) (lf 6641584554839210524696) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705688218) (lf 7896107285733515526202) (lf 137451705688218) (lf 137451705688218)) (node (lf 122609976631447) (lf 90169483231246) (lf 122609976631447) (lf 122609976631447)) (lf 9445881521099197104318)) (node (node (lf 87421711769739) (lf 7896161310237346398232) (lf 87421711769739) (lf 87421711769739)) (node (lf 1450145) (lf 1098966829160628236) (lf 1450145) (lf 1450145)) (node (lf 8389369933) (lf 1071964473789022234) (lf 8389369933) (lf 8389369933)) (lf 3326245)) (node (node (lf 125356406571173) (lf 8043555122140730982430) (lf 125356406571173) (lf 125356406571173)) (node (lf 120410416455883) (lf 1108000967859552338) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638241445) (lf 16375513138) (lf 15638241445) (lf 15638241445)) (lf 3408225))) (node (node (node (lf 909811796654784651) (lf 7600770206279531741200) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16443220149) (lf 8855274919476792344620) (lf 16443220149) (lf 16443220149)) (node (lf 981902380739748034) (lf 693631311784656908) (lf 981902380739748034) (lf 981902380739748034)) (lf 136905775308983)) (node (node (lf 12080873624) (lf 7895981166252251250712) (lf 12080873624) (lf 12080873624)) (node (lf 12685058221) (lf 9298140900131284402234) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 137452510625806) (lf 5973401625) (lf 5973401625)) (lf 3252619)) (node (node (lf 10478164982626875817996) (lf 8043492070646436053020) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125908377247941) (lf 10066599958) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604059) (lf 16778477594) (lf 8523604059) (lf 8523604059)) (lf 3375413)) (node (node (lf 15637815465) (lf 8043600158137004769310) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849541) (lf 76974940848136) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803241) (lf 135253084520516) (lf 136905372803241) (lf 136905372803241)) (lf 3178869))) (node (node (node (lf 112709673787531) (lf 9150539902853831098384) (lf 112709673787531) (lf 112709673787531)) (node (lf 1515577) (lf 9297978767246163886132) (lf 1515577) (lf 1515577)) (node (lf 14832804051) (lf 9002749775282748817420) (lf 14832804051) (lf 14832804051)) (lf 136905641238713)) (node (node (lf 118209782210711) (lf 7896017195049270280216) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 88521021857818) (lf 8523341871) (lf 8523341871)) (node (lf 16711884953) (lf 1071946881334280214) (lf 16711884953) (lf 16711884953)) (lf 3211535)) (node (node (lf 52231030431771) (lf 6863008536317934354460) (lf 52231030431771) (lf 52231030431771)) (node (lf 117661167575234) (lf 882795697723179044) (lf 117661167575234) (lf 117661167575234)) (node (lf 14966972575) (lf 13557334052) (lf 14966972575) (lf 14966972575)) (lf 3178821)) (node (node (lf 846773498580074636) (lf 7896107270340352737310) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1504253957957607438) (lf 7231862342004387381256) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 13577380161131920359472) (lf 14094516306) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3416479)))) (node (node (node (node (lf 22541666230281) (lf 878300893853155356) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 7379517376979811090472) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 9076689871766028861448) (lf 1712209) (lf 1712209)) (node (lf 139104664576181) (lf 15973810280) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96216999387275) (lf 7379409281792660979736) (lf 96216999387275) (lf 96216999387275)) (node (lf 1531963) (lf 8043618185729653817398) (lf 1531963) (lf 1531963)) (node (lf 65427317907527) (lf 115458116829196) (lf 65427317907527) (lf 65427317907527)) (lf 14020102025498824769596)) (node (node (lf 50029859676187) (lf 7896107267041817853976) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 141296639819788) (lf 1564861) (lf 1564861)) (node (lf 138003407790235) (lf 909817295017377818) (lf 138003407790235) (lf 138003407790235)) (lf 3277083)) (node (node (lf 1351717) (lf 6715371534432717832222) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 1107994370789785670) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810593) (lf 1044943972181000242) (lf 1810593) (lf 1810593)) (lf 3342675))) (node (node (node (lf 1006739467) (lf 5829855753602429288464) (lf 1006739467) (lf 1006739467)) (node (lf 168229171806259) (lf 7822347321140702724136) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432081) (lf 9076897037348888281096) (lf 14027432081) (lf 14027432081)) (lf 9298276040562678857908)) (node (node (lf 82209907429036952849072136) (lf 7527028270378879615000) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 8855355991966666555450) (lf 4094124061) (lf 4094124061)) (node (lf 135804653068487) (lf 9529868302) (lf 135804653068487) (lf 135804653068487)) (lf 1056893)) (node (node (lf 120407060603019) (lf 9372062965723380514840) (lf 120407060603019) (lf 120407060603019)) (node (lf 1663171) (lf 137449759145996) (lf 1663171) (lf 1663171)) (node (lf 14832853197) (lf 909835986715328538) (lf 14832853197) (lf 14832853197)) (lf 3244331)) (node (node (lf 1425576) (lf 6862999530218191224862) (lf 1425576) (lf 1425576)) (node (lf 981897982156300482) (lf 17248993398) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1099005867796758692) (lf 16779165746) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3514795))) (node (node (node (lf 24740152582149) (lf 9150359758868735950864) (lf 24740152582149) (lf 24740152582149)) (node (lf 31339772796951) (lf 9150548925446248644652) (lf 31339772796951) (lf 31339772796951)) (node (lf 1744981) (lf 84671790792716) (lf 1744981) (lf 1744981)) (lf 1144050661371822294)) (node (node (lf 14228553884) (lf 7379481339386699038744) (lf 14228553884) (lf 14228553884)) (node (lf 16980091053) (lf 9372026955618059157562) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 134149948997646) (lf 8120901705) (lf 8120901705)) (lf 3326211)) (node (node (lf 12684861595) (lf 9371657643955939688476) (lf 12684861595) (lf 12684861595)) (node (lf 1026937276696404162) (lf 738678859909857306) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6376054815) (lf 1126035157108572186) (lf 6376054815) (lf 6376054815)) (lf 3506485)) (node (node (lf 128104984289445) (lf 7527109338470707314718) (lf 128104984289445) (lf 128104984289445)) (node (lf 121509793800333) (lf 639585917232857096) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992018976014504) (lf 137454926987332) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3277175))) (node (node (node (lf 112710479126669) (lf 9298275985030361579536) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639465) (lf 7822320306140008218676) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 1098955282677383180) (lf 134704738771141) (lf 134704738771141)) (lf 9187586568371679461560)) (node (node (lf 963870386419859607) (lf 7527091320773662916632) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325087) (lf 738678858701897736) (lf 12819325087) (lf 12819325087)) (node (lf 1558297154291458130) (lf 108861718052886) (lf 1558297154291458130) (lf 1558297154291458130)) (lf 3440913)) (node (node (lf 87421577519247) (lf 7600896313666168111132) (lf 87421577519247) (lf 87421577519247)) (node (lf 40136939708425) (lf 945846092506480676) (lf 40136939708425) (lf 40136939708425)) (node (lf 778321) (lf 137452510806052) (lf 778321) (lf 778321)) (lf 3162439)) (node (node (lf 103365704188044) (lf 7896125284738862252062) (lf 103365704188044) (lf 103365704188044)) (node (lf 131405666967751) (lf 1071946880394756104) (lf 131405666967751) (lf 131405666967751)) (node (lf 9445818464106941382832) (lf 137454524383336) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p25663 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf420ddc015001600240068195017602e400c80170036034c07081bb18d20c9c18f816f0e4e224c44f8ea1029e035c06c8c8918d6323e245825a991313b444a880d04b2074c34188ad1d46323c1d883b51912166c21a866b091a0de425c8c909d470b241a888a11cbb14e472e4ea1802e005407081bb02de00640058009001a065405d801b01a631a43938893029e3a840d48c6b01b2122c74e4ea1802a005c07081bb02de002c004800d032a02ec00c801b01a631a4393814f01ad1c9e0a780e11cea134427884f509ee13ac06f89a313ee27d44fd85350d823a4c4d882c90e4d3a4e191831f1d2531a60b7808d18d13a1e2ed868298d3053c0708e871126035c75082cf04a631a444e4ea182363a2c7508ea306720734634c2a518d13a8e1528b1c9d430a9458f4e9f845a0b5c0d48e9b96362c6419c4e97845a0b5c749c1a903ed3a1e0a780e11cea3a1c26884f109ea13dc27589b113ee27d44fd82c90a6a1b04393c15b0e4a1c9c37186e50f6e1e9424b846c9d1316cc2d84de1833639d42d183388eb7174c2d846218fd21d6a2c2c6090b6106ee08d808d032e3a4c0c140d382de046c0708017003202e40ca808d0012002c069827706420ca474a82ad1d1e0afc2c2889305260a3444c81bb1135034e069814f02de046c070801b002e006405c8195016a02340068009001600546f0831f064a3a247498893113e036406b862109da3a7412d8e9b01153a4e08d8e93024a3a5a744c5af0b56053c73a859109e213d40c280df134627d41af85351d1226c41648e5c9d1306a474e86051ad137860a7811b01c23a547448893113e036406b862109da3a74045854506a210ec24683b50c16183422a85db04ea378445388ad0c8e226a74ec1a905ae096a744c14f1cea3a1c27884f5136227d416485351cb9034e0a7816f0236038400b80190172065404680090016034c19083291d2a0ab474785851ce7224c4e7c29301ad161615f8277052a0a64147899d133e06ee11c82e70b0a091a069c1bb029e05bc070801b002e006405a808d001a002c00a8e890116020c002804f1ce60c7c06980d901ae096c2458d6481a70c94191831f029e046c0708e750b2213c427a818501be268c069825b03c604942d989ce9ce7053c08d8e951d3a036444f854506a239ca74ec11b1d2a053c73a84f109ea037c06981251d160b3c4ee4e8982360234744831f064607e2744ce951d0e035c44982d7045a07e2743c19b1cea168c27884f501be268c742c2d7045a0ce20ddc14f02de046c070801b002e006405a808d002a06ec0458083009e3a140a780b50106013c002808b029e05bc08d80e1011a39ec74481251d0e3a5c06980d9113e13b421d8351076a074c44940d381a639d427584590b22166427a852313f13a5e192808d030a0c242c8856d0aee39d44748093125d3a1e08d8e951d0e39ec74b80d9113e13b474dc43b06a23a660e983b49d2f094c0cd8e750b4639da74ac19703053a260708e7b04a605bc08d808d1d163a4c74380e11cf606b42d84dcf88760d441da49cf864603840698e7509d611642c8859909ea148c1af89f713ba27d44fc82b505f6112c74489cf1b2e098c6e74e93864a02340c282ff061216442bb8e751d23244404988dc9d170ab47458183113a04644ee4e8f93420a6444e4e8d8e560c7437487709d17065c0cd889c9d0b0c84199824d0306035c06f82990a8a06d44d185bd1ce710ec1f04d958a961a92466c8cd023228f25c2c6b30bdd06ee0f981f5029e05bc08d80e10036005c00c808d002a39cc6ca804f1d0a06ec0e781c083773a1473d8b85035206ec1848e869b2b00540468019002e006c070811b02de053c0fa8e7303e639f46ca8e859d0a39ec5c281a9060a3a1a6cac015011a006400b801b01c2046c0b7814f03ea39cc0068e8b06420ccc1268e7f039e060c2de899d133e08e46ca4e8b802a03840a78e7b035207025c2c2a5170a2e0c19c4e898cce070c740c30b0d5e084a739ce731d020c84199824d0306035c14c89a09ce70ab473983211cf606a4743c9a30232224a742c24d051e035a741c2fb05593a0673d81a9117604645144e7f849a073c0da4e7b81ae39ec06f48979376046444b4e618676398273ec33f000d39ee2788e749cf30cec0034e77839a0ce208cc19b09ea046273ac19b023139ce0cb82ff030539c63c18e6f8fba1be224bc49709221632736c6af0ccd39ae401876486e30cf41b846ad8d7a15843564e698d7a1ab2733c6bf0a760c740ad876b1ccb1fdc3924e638d8617dc18e87cf0fa21dba730c47b08b5125624d849509fe16343d788030f69397e2dd85b08f5b200c3d6479390061e4a72ec15b1cb71ca4373874703e116163ac875b0dc61b943b58727063a16140ad470b8f921c2a3c3c7b30f0d1b5636a80028dbb391438e46db80061b7436d46f78fe21bda72cc6cb0d8a17b272bc36d1cab11443bbc7810fe21e6239bc34f0d9f1ddc36786cd8d9a000a370c6e10e6d394e19f83d906c11e5e72187969c7b000c71e81a68f3b1ecc3ce4e518f921e6a727c3bb000d3936228823f1c971e743d987529c931d34397c7ef0e5d391e122823c8de71fbc37947518f921d42722c7dd0da9390e3f787769c830a9411f4e3f800638f639787ef0d9938ee02580069c731fc43c0473f8fba1cfa71bc4bb08b9) (q (ReplayFast.packedGroup 6 0xb3c19c822d044e3aac4fe888515c63b2c16481550e461bb44008ecf13e209d415786090cbd3b3e1798ea91cd13b2e468809311a92b8e2ed83b3067a2b8a49fc6bd0d8224fa762c6eb0f813aee34380d69547074c5514e8d8d7a29fa571c5db15470de41d94a7f91fa23cc187890e8d0f023400a8687134b0a643f3c28f03811c9e37287e68e37055c2c687250fee1eda343c19701c239d42c88ead031511b65718a7f15461b0412341838a56060a1a9ce8d02a90c563fb874284cb14a42a18549115222940c1c55308d9034e0ca80bb0172006400b816f01a6060c04680e102360c8474a826511260a6c456800b05262264146889b0d820c3c747832905590c3e173824684cb0ca413b811b001a002c000829505320a3c14e8941133e26744d580d1134e185426d81e505860aec4cd812f01021c6c4d286d30a621c1c73980ec83cb1b0412587590dc61dac3f2831d04ca19ba0c1c1e506a60c8c18f816f002e00540058009001a065405d80b90032006c08d80d31362060c440819911260354452830f112a1c9c450874905960c54457854f02d50c5605a8727002a002c004800d002e006c0ca80bb0172006408d816f01a626c40c1888111260d4c18f832303ca0c3c043804f02ce035445288a10a6222540708001062a0af4165889d025e22bc18082fd0e3622c444b86d301261c1c45180ed0aba11b445485690d0e149a393c16f002e0054005800d032a02ec05c80190036046c06989b1030622041a9831f03322034762430f81aa05bc44f880d023606a40f185d301020d847648c6a810306642a6808102d5079600a800b001200340ca80bb0172006400b801b023605bc06989b10306227c070835311323b1c44b8093114610d41938323063e22040cc8893061e225416187271156079475d816b0a921534452874911411c9e2ec8600861f0d4c18f816f002e00540058009001a065405d80b90032006c08d80d31362060c44081991d962294187816b0a5215342a788a1115e3b3c35f86170d361c9c3fd430f82de005c0c18015001600340ca80bb0172006400d811b01a626c476588a5113e03841a98ec7112e024c4518435064e22040cc800102ce020445085311d9e3b4414f8ed311620c3c35e825d01d61c1c369871b0262155c23688a709ce15bc2d4446d89a6112c2c6846d1dab1edc3d1c7f70f453b4e21a832705ca0c1c2ba889b0b52091c27986c111593b461728001113a04bc17d83010e36226c45886d304f21af4383831d01da1dc4269855d0f7b1ba43de858c9d8f0bf4763889c9d9f14c41a982e503060054005800d032a02ec05c8019002e006c08d816f01a626c400083150576227409782fb06021c6c44d88b10da61c1c07684d30aba1924766c58d0f6a1bb44008e689d970d4c18f816f002e0054005800d032a02ec05c80190036046c06989b1030622040cc880d0a9205ac764c079000d3b1e17283030616226c4588e8b8d7a091a6c1cd6f0936360a1a9c16f002e00540058009001a065405d80b90032006c08d80d31362060c440835305b2066444f8893101a023406a88a51d6e2254745874911423b162a68ec502d51d2629887489d8b01ec0034ec38b221052745c015002e006c07080191126220416c800b00120034406889f01aa3adc44a811b057a3a2a3a2c6c70d9222bc45685330596184426d847103e21e943f487449d6f0b641168e9f035202045bc81e318ef174c1b0435382de005c00a800b001200340ca80bb0172006400d811b01a626c40c18899113e224c4408eb705720cac16e82e102ca22544578791114210ec7618ec506a20d4c45281b70c2e078c63b85db0c7d3b1663583b50ba606da761c4d109ce13cc27688a7115a229414186150a6639ca3c8c5370e9307c41e887490f7e1e4275bc1950172005c0b780d3002a002c004800d0176006400d811b1362060c44c8eb71102066444f889301c20ce41168235044e2254455889705861b0c04988a303ca3aec0b585290a92153c45288af0c2e07c434f87470fa21fea75dc19902ce3aea0f2c6c3058600042a885750ade22c445382f71d8603ac38386d30e3607940974ec384f21924760c31d1cd23afe3b48ebd9006200275dc4350b523ae627680dc9d6f002c00086bb0d8a1b1c36488b1115e22b416386130506092c3ac86e30ed60c7417682f3025e03ac38d8eb58fe21c1a759c6bb0d8a1b1c36488b1115e22b417b8eb1858e0a0c757c6131d49060e08d80e1011a065c0c18ead860a0c240e14eab91be024c48d4ea98c8a192449d4ea1867639e403d8360848f0aec13c8239063a3a841234ea78fee1d624fec8ef012624d24f8c8db01262402446c8d9012623d2442c885012622324d8c0e1011a066c73a84d10b2216642d184f109ea13dc2758185134627dc4fa89fb129a1b0406789c10c2a0a0c1028e730a6214cc4f889fd05c20ce40b582e5010226c41618ea584960c74750c7590fee1daa739c6c108e21e8c37187b70fca1634250866e840b08b411389b1112e0b0c12587590dc61dac102831c9cbb13cc340471d8fba1c725bccb7916ee0ce20ddc5b506bd034e0b7811b01c2006c00b801901720654046800d0012002c06981bb06423a540a78e7306620ca40a782950532268c4ce82c501be07f40d7899b18d60d4472e89a498d31ca4393c6e70f1e) (ReplayFast.packedGroup 6 0x3b4c74d4e858ace16a2551c227042614f42768253035a2c8c73d847b0a4216c43048689099217b42208aa29667089c00482cf16622ccc19c46018d9611043004e77816a03645bc80e1011a2d9c3838e850292051429e8569000a015458d81cd1ced2c6e58d8b1914d631aa73bc5690a7a094c0d68b2308f639dc2904e85816a03645bc80e11a5e001402a8e85039a31ba742c2cf16460d5473b82ae96472c8459183389cf716542cb83389cef16c40e1860904e9396e1a8854507c534be21a84ed13e239e41d64b79809a3b44042822d03520b5c1a88b7898cb15a421a83b7041e1062630c6cb0c012d9e0498091112d238e29e853f06c1221621d89f10ad20edc20a476586160bf41818e5a8e0f228c04788e28d0f1dac18e450196ce346c62c8b650a01022e1b9813701a6006c00b80b9032a002434382e50116227c04788df0da70c2c17e83030ec9022e5b082410d0e0c9c192837301a6005c05a800d0012002c00a80d909da022c21a888518aa316412c848708f63a1c62b85a918ba15d42b786d30cca3aac63246d384ba08ec3a786d30e0e03bc24e827118c9221621a80d909da34bc74c8d1a81170dcc06c8b610d0e04dc069801701720034004800b002a022c62a8c59035222141078c60954b17642f64885832a22147658ea3011e2a92045c0d909da0c9c19280b51cee346c0d482590106022c002843b0a8a16a41d6848d09660de273bc323063e0d440458d31835207e2697c48b06a23a740454b6186e6035a4f9c0e912011a1e1b9813701a6006c00b80b9032a0234004800b13e6227c445808f02f205ec04888df1236035c57188d303522d843434ae3844e0b240aa87230e4a1bb437188010ed6084c0dc85eb11fa249c35e8e6904c20c724f9c37301a60034004800b002a27cc06b4a6b886a2b8c2d449f3816a03644f98b13162e31541298e7691b7226c04788da93e727cc5358b6093e71a1c4f9808a9a53126c4964aa58122238a535cb6703520d4404549f389da10ec1a88d1b076a2d9412981df06711a1e0d48b5f1d0914060fa833886e704dc06980e10036023400680090016005473a85910b32168427884f509ee13ac34389f306e6140476e8edf000d140606f832313760bf40a28005009a015428081e3037631aa280c1ad06be321a1b9c323011a2234552800501be14040d6804f06be34a468f8d3114d60dca68fc45708b218342934aa58646223407080b51cf50dce4dd8373060634bc332849b1a76098c55249f3802a038473a84eb09ea13c42d185a10b3216440cd813701a6006c05a808d001a00240058d1f01be3a1476889f3044e26ec76f81471db23b7619e833f08293b66006800900160734635835b1daf0edc1f349f39cea13c406f84f51bc20b3c12989f29a3f39d427a84f10b46066c05a808d1db2037c68f89ba8d0f038473a84eb09ea16842c880b5011a1a1c76e832306023b5c76f81449daf39d427584f509e216842c8888d1dc2001406f8ed70a013b8673a84f509e239ee73d85010352020a76ece7509d613d42d085911db23b7476fc00500aa29aa76ece7509e2037c0a381450d160b3c1574ed99cea13ac27a84f10b4616842c8819b01be3a142808083000a3b5e0278a6b86ee1052343c0e11cea13d427885a3033602d44dd82270616378434380df1d0a0b3c1298ed113e705140f18c6b000a06ea4ddc9f3012602444dd49f393e6023c535488d9a360cec4464d1f9d0a14041138083000a347a343c0e11cea13d427885a30336037c74285010106001402786871a3f39d427a84f11bc2094c446c1e30376346a343c1cd1a3d140662a8c59035a04e619d835e826f034c070801b002e006405c80bb032a02340068009001600540cb8687111a09dc1908e95031615442b685730af2140409c81371dae233c46388c511761af41768ed905220a2c46588b70c863b6e15d8ec09d7f3afc18e4ed9919e1af44628183118622e418780d5116d3b5e0ca8293051a396c00385930b220cec19e83ac8a03038404681970642062c2bc85730ada15440ca89cf0a013b3e0d481e29d4334ec69381ad1d413ab606a815d192231e419d8ed8911b3ab444647659116249c48788fd0d7a0afc0aa87230e4a1bb437187650ed60c7412f82a69d57127413189049d1b14f406c4e5b9d1a249a571c391082927c619e8006911b1a1c0cb80e10036005c00c80b901760654046800d0012002c00a8e95031616442c985950ada15cc2bb85791cb604dc09c888d13e2233c46388c50d7a060c06a88c293e30b6419c80e1044e3aac4f88ae31dad27f619e83b293e3089c4fe89f10c363aa40ae8665039a31e2446c88d1d77203c003488d9d7606544468eab1d2306e453f488d832a2b8c7678227111a3a4418789f11daf09d432f85af000d3b3e0af83389cb703840468197031615e42b9856d0aa21a1c0698017003202ec0ca80091cb6140644188cf118e231435e852f02ae1c8c39286ed0dc61ebc3db84970a013aee35e893f15c6249a72dc0150016002405c80170036038406986871d763b3c05a808d1d2a065c0c585951d0a3b442bb856d032a3b5c11388851d960b2472d81549db306b41b04ed78012002c19c814b00aa3b4e1298c6e9da30134041461b8bb63a1c340861b0ccd3b3e0468197031615e42bb85730b2a164c2c88551032a))) (q (ReplayFast.packedGroup 6 0x184c37187590495091e21a85db13fa091a1b9c227033206e448082790e520dcc49886c1061e244416983390d8e11b4499472986160bf449a8e8b12211b5e070881311ea0d4c356c8f701d206e44784353886a15bc1b784c7099a0ecc305875a848f089c36485db1d0e0dcc12386810c060c2c1818666845b023c0cc80e1032a023438388d9086a08b426885910b32168c27384f309da239c47588e50d820a0c30a81831ce623a429888e104cb0edc53583e300f62212116c435011e20440bd8179032a023413288eb0d820a0c28088e701d2236c1a9822d0d8e23b4236c2c71d5d08b60cc822d0b510d4e2a1854911d2060c472422d85061b042ba88ef0c861aa446e846d045a0d4c46846a985061b0476d4501886a15bc1b7824708361b1436585ee84cb10d4047881102f605e40cc8195011a1b242ed8e87048e1a041da860f11ce19042dc80e911c6236c474865511de1af40c188e50c4609944764079802a002c004800d017602e400c8017003604dc045814101a6065444c80790406089c76381b91136140445684f306e514060458199026e005c05c8195001600043608283061e140444e809b05a61be419c86d70d8e1c2445780ed058e184c26a81e48a030a0c3608199061e227416983390d8a1b1c45888af05e619141638ebf0d590dce0cc86c90bb63a1c19c81e30b760b740db407981c206543838079112d0996163852d040b1aa434d880110061fca03cceb9033222647598205115a1b0421a880d048e229c03c837304ca16a21b9c2830d8215442ba88b10c860bdc1b9846d1db62272236c19905a60bec19c437385ee0a0c360822d112a0d4e1618ec0848f10d40cc856f06de16a41d983ad0a92153463b4079913206647598205115a1b0444d830f113a0a0c21a88a709aa01e445286151ce6060c2948b1f115101e6456889b114e191c21a81990a9216a42ba866505a601e40ae813d1cf2324203cc549033205ac6938d3b1cf20d5403c81b6840b10d427985db1d0e0ed424580dc828303840ca8e750232033c06884d10b2216642d084f709d605040478179040a089c23681b906a6091c13c8283154d091e1a98373048e1b0457280e9154d11b616982fd1bc1091e123846d05762a9c30a8ea486e72a740748ab686a729d40748a80840b06544dd8a6d14de20b45318a730c2a0a0c3608e73030614c45388a69076e05540ae83e682ab347c291414181c239d427584f701a2033c08c814f13ee27d44d889c113f618540af82830d8208140c18de113f20b940a089dd05763a92045c13701a6006c00b801901720654004808b04ee05541a988bd1346258c14a829d02f228641b98a3a86a709dc1498299053623cc44f888b0a02248a0aac08b04ee04dc0698017003202e40ca800902aa1f9c4498883011e05e404888b511821c6c1a982c5116e1c8e14581c08e3710d419a83310d7a1b0436188cf119623242f585ff8baa17fa369c5b7036919b61948321055914060bc8373858a1b041a9415581160a644e7408b826e034c070801b002e006405d8195001200540458155117a268c4b18e7502f6134427884f7146a28ec29a86c10e350556045813701a6038400b8019017202ec0ca80b5011a0034004800b002a0464449808f02f205ec04888b502aa23020abc2fd0671055621a80e10232220c449815506e6036475d80551cb622fc29c8c6902ad125e11281fc86e72c4c58b8c5518b22c542de81b50366238c1298225118e0ce462b852f06160c0c0ab88cf11721c8c13186ed10021aa20aac0e10232125c0aa804d06e6036224bc435064a0c9c18188b901d22314273856f06de16a41d983ad082a16d42438e5282ab038408c888301ae19fc45d82bf02aa1c9439486e30dce1dac3db874701c2046444180d70cfe22ec15f80d906e61b4c112850100fa125c24588bf0d761b245b88539063a232c336858c8da707c44594497809e10d4112850105ae01f473d833908f622fc20a8b6b15ee14e41b78497118919fe16782ac86e713b421a89f1010a0d441d6408b826e034c00d801701720654046800900160dcc045867f113e023c0bc817b0122237c48d888b102e035c55186d315c63a7c4694aa3809a001a33fc67f064e0c940458373026e006c00b801501b213b458d82fd029214f45518435163f15a42d44aa386e6022c06c81370cfe0054004800d002e006c0708b611546013458d82fd029214f474b84ed064e0c9419180b9032a002c58f81e318d60e841c9847b165e16a46368c710122159c6944b1f86e6022c06c81370cfe0054004800d002e006c0708b611546013458d82fd029214f41818e97000a13b419383250172002c12c8b1f091a114c0e9837907612c7e0ca8b1f0ace2c8c597c8811d46225258fc47b0a7a13b407081950b520e3c2638b1f1647024448080e912592c7e6448880963713b4193832501c21c1c21a8b1b029215a429e85a896370bec0e14aa381b2051417e8d2f0e0f2d9c38348e3867610d42b488e314d616a41db84ed06c119fe5b0808b06e604dc00d8017016a023400680090016005406c84ed16f239dc1138b330292051429e800500aa06e455185691636094c0d6825903a62c8c2d8847b0a42182433f8b3706722c7c59c8b3d1d322cba59bcb1d166e2cec5968e9984c619ac4844aa381b2089c070808d1546) (q (ReplayFast.packedGroup 6 0x284a069c29d051e0a6414a8331065209dc4ce899f13561b0418780d11d1e269c26d861503ca0b0c4cd80cf8cda05740fe4079811604dc06980e10036005c00c80b90176065405a808d001a0024005801500f2033c44988bd011e05e40bd8091116a23040a0813f0d761b1c36488cd1196035426a88c2827f0b64407819902ae035446181ad0b22166427388c501d2060c45c88c706060ce4112813f033205540b583bd076e021a0a0c0e1116e050435d86c70d92233475888ca828322dc45e84350332055c0a088c3035a13442c8859909ce13cc46288cb03060a0c30a88c71ce614c445f83b714d60f820d6c8c3086a203c11681a9118e060c4624141917a13b40a041578d82055c46541a9886a06642b7836f0b520ecc1d6854d0b6a0d820abc4350d7a1b0c46788c90bd608ac2ff4141916e22f421a819901c215242d485750ade233c46286bd01d222e41818141067208940d788b30586055c46582830c863b020abc15702ba31ac245847b0d0631c41c9849b18d9055e68d847b09163484341849b072634720a0c8bd05720b7417081af116623343c888bf06a2057c68d40cf833203840ca808d1cea046406780d109a216442d085a309ee13ac4d18a19146a28ec51b808f01221854360828301d2060c50a8a331ce6287c51c85330a620c0c51e8a3105c20edc19c820b083101e60458199026e034c00d8017003202e405d8195011a0034004800b002a050403c8817113e023c0bc817b0122237c48d822702ae0b64102833903520c2c18184d1124e23f4074891f09ca13a448e89230c8a1d1449081ad027f04fc00341ad89ca16842c88227111a06b41af8d3b095a083c20d42058d761b1c36489251246035426a891c83530b64113881703320ce418582fd0606249c48788fd01d2247c2b782051246191406a891d09b61d14490822d086624641ad824711a606a4749815d1a35081648782d903320ce406a891d040a05842d484331232091c469815d1d25091e15e8748840b223412c81d30d05055e113819911e61d940ab83390d761b1c36489251d62248a0abc2d305c2249435f8e9080f300540058009001a02ec05c8019002e006c09b808b0282066406980e1032a023403c82d902ae05e40bd8091040a13442c885990b46139c27984ed05ca089c1b9833906160c0c33285170b3a206c482893d1d521d1449c8c65048d167618583030cca24fc16c80e90a022054486890918ca190c123cead048d0b9604780e1032a1c1c40888e711d6239436081830d5a23a2102c09102f605e4070819505ca081435d86c70d9203542ce8353126224cc49584d589b613522cec1b90d921b14332859d120a24f475487588b3b1b24362859d01d2243448486430e8e1ca228bc90301d224da102c22705b20664070833906160bf41818205127e145c1a98935120224c432280d51256136c3a2892f0a86159c2d4843b0dae24a228bc2d90332089c19c830b01c20bf41818205127e0dcc21a822d01aa1404482893b127a24dc49c84db1d521d12280c0e91206060c48342058bb63a1c315861b0d02183c31283530c8224cc49a891112561afc10242e582f6023c0708195011a1c1c408850111ce035447284d305ca1aec36386c911da23ac26ac6110a6611b62c68ed508e10b9621a822d11d2060c35f86c111da23ac3128e8682af0b640cc8195101a18a411381b91136055c2c885990b46139c27984ed0672229c45688a506161b0432381830cca22a4123813f1cf205746484247833205ac0aa8d3b009e39e20abc80d0372226c17288a306a6229c0ab88ad0c8e11b412388a685cb06e444d822705ca1aec36286c70d921b2c45888af115a22ac2b082f304fa191473488010dda1da43e5831d0bee0b2c2e08ecf11290b960dc889b044e0b640cc833905ca0c2c17e88b1113a158426a8517115a191406a88a509b61b8c3a288a90a863a123a2c6bd0a563b3228bc6bd0bb63a1c31586810c1e18944528641115e081616085330409135616c8199044e0ce418588b10d7a0b940dc889b114e192430d88ad0cca135406a88a5030622a42a186e30b521ca409f85171d5a39e40ae83e28e530b640cc8ea102d51b8e2b086bd0876228436bc5311d9918a64068195011a1c1c31485910b32139c27984ed114e22b445286c1030622a4356c007027e0ef40aa4629886a203428088a70c5222b436080d5114a060c454822d064e1d1475b88948c5310d43648e870c5608b431288a5115222bc35f818288db1b143328758848f22b43608435045a22a40c180d5114908b60cc86e282af10d40cc86c90bb63a1c30d862b0c520ed42ba83610a9a16a203cc0150016002400680bb0172006400b801b026e022c0a080d3032a023403c817902f60244116824709a2168c27384f309da1ab41b981b9044e06642368905127624dc13c86c10c2a0c3c0f289130572055a236c227033203a448489030d820a0c236861503060ce473989070a62319447f4373925a06e44f94247844e038436b8373048e0d4c0dc872886a715bc1b783530eb70d04263472983321ca4482893b0d820c3c48982d305fa0ce43628665127a19143ac472981d2242423687290d8a243433286430eb32dcc3a3c15d16791ca60cc833906160bf448688fb0c861aa2371c543163d11b614186c105720b8418e890b0ed6) (ReplayFast.packedGroup 6 0x1eba38fc7c90e3d1bd63ee86f48de31fc437847bb8fde1f5a3dcc7ef0f8516363e0858c8f6f1eec2c647b58f7216323b8c7b70b191dbe3da858c863b1dc418e46df8ede0c72001c6df00051b463688002817f065405f417d831e05f2400c6c5100122963648e5c8feb1b1c3fa480d833a20323e7c19d0f9d0f0619f83c091470b1c3cd4761832a1d820d6c6c3035906ee19d81ba91431b1c6ca40cd833a0332063c19d018d03160ce80c481970674065435d86760d72064c19d019105ae0cc816a87870cfc1e1418b832e062a0c3c197030d17f636585fc86b70cec1ad436186760d8222cc34108b1115e1a0845686b30cec1ac4377867a0dda1bac33d06e9116e1a0845a88bb0d0422e43bf867e0efa1e3c33f078d0f1619f83c48d4b1b1c35246838d921a0a35cc6c50d711a0636486808cfb1b2433e467b8d9219ea33cc6c90cf106160cb81848313065c0c446b78d8a1ada35ac6c50d691a8e36386a289ab0cec26a408185ba020239cc7e90e711dce18e858d1d8a1dca3bac15d02951da63b4831c883b0c743ba877286f30cf42088378882f10742c984168df3011437c489b87b2080244cc25d047d1e3636386c50f19225e36386c50a3e182434648959c721d3a449c61715e12236251836c91172764048886c910b19ac32748838a360f1a416c6c70d8a1464346481b86da206632787df8f0a1f243ef4817809204da40ac36d0f03000c3c087f10da1204e048809313791be60b7809b0006391437c481183220a14085480f8042086c03182468c3b187431685b0901b08bc06448018ad61ae21d8c11301b90ebe1d785a107611fd617086a28fb710ec29f85a88bef1b0c2fb47cf888603223e5c6c7052e189433e47bf859a1a72332c6650e1d13562da84d48d53139c2b784350b510f461a2842907a114e62c686a902f9056e0ca80650a72056a3d4c32d065610fc03f80cc8f371afc29986170d3d1b7600186dd025d1e46303834108fa116a1e0c04f07811e36304868e8ef70f9c1ad43ad875a0d32143c28703951db61ec876b809e02123b2c7d30e071efc3814761844610c405e47598c063a2234dc1910d351b9e0c9828909c6041c37386728d3714ec166869a8e571efc39547498c0616c23a3c5b90b611cb63968999131a04ac4af472d8e5a27bc08f8ad88e8b16e41f5474386a20faa39dc33d0c0e38da396c125023a283a394c39500691c963fc86e58dca1c9234dc69b02b11c963d2846e8e370d14238435f8b7a0d7a38cc6130506092a380c7b90e011c5e3e8873a8e271fa438947078eda0c72382c7430fee1bf2380c5370b19091e0c982468ddf1c4c3f486fe8dd31ba43d446ed90061d8234dc72b0dd21ff434d46eb851219bc08586e78fd61b8e3df87168db3014c00346d781ea39d20d4c61303511aee37481930e2e042a356c58d017a19b43dd46a98cca1ed2336c6e70e011996401872c8c8f050c00346458ca218fe3a786398fe21f6a314c1d10a2d186e2268e4b047517fe06a844c8bf31b64001459d821a03f2161c33b058514a65cd8bb509322efa28bc5bb03690b0e24582c28a03055c1a544d587520d720abc15703490ede3758704875b055c0d143738e4a1fdc38843538dce1f3a19ac075000d0b963e8878c859718fc2d58638858716e41b04277809e001a132c055000d091e06086ff0dca1c4c085420580fa001a0fcc36b069a0796721877e835b088c21885f883530b1c34f41838fca05ee3fb87f482f311bc3d187e482af1cd40a0c7b30ef504fe30385b0827b1bac38c413788a20356001879b0f921b62069c7ef0ddd033e25d80788177014400340b98d8a15d42d4408b81160b0415e896a8117259c165898a80f30cf41bc40198036005c00c80b901760654046800d0016005409b808b033201e413b8335019e035444988bd011e05e40bd8091116a230438d843501a6230c0d684d10b22166427384f3118a232c07481831172231c14588b70c2a39cc2988265117d034e21a880f066a06642a484ed0b5215d42b788cf118a03a445c82910516232c45b86430d5222ec06983291d0503560678195011a0a4c146829b027a05e40bd8091027e205c49186c101aa29fa09fc29b051a0a4c19a827701c205040ab813f0352145c48288f71276136c30a81e50586235c1988329039e07e20d4c4e706a504fe14d828d05260cc41948277103223d448089311256136c30a81e5058604fc46a41578332123c0748517120223c448484db0c2a39cc21a86c10a5214c428088ff0ad209920a0c29b051a0a4c07084ed0282055c1a9881b120a23dc49d86c1061e0354489415785360a34149881911ea240449886c1061e0354488414189da152414d828d05260cd40cc80e9120220544788909086a16a42ba890d0c861aa406a88fa827b0a6c1468293032a226444d88ad0d820c3c09e8e8e827f073c76481f6827b203406ac66d01a704f400340cf86620ca413b8195052a0a64147829d01a605ec04880d51432287c51d86c1061e28a40688a3509b618540f282c3019e284206ac29d051e0a6414a833504ee038427a80d101aa10d4116813f028215bc1b7875b0351050650e8a471486291436084db0c2a14ac236413f81d2289450b8a23144e14ac26d86151ce50356198832904ee290450d8a21147e1b0426d8615061e079451582c3019e)))) (q (q (ReplayFast.packedGroup 6 0x17440f14a1f8aea287a14cc29901f11f1633587c50b952dce1be834c96e314644824b6d83ba06fa5b5c4e70b45105e1eb8391067103de1828577082e10640c5843501ee0dda5b3c1d30bc12ce60ce819b03a200ca1a7cb39069d2d863cf844c967b011c0014b398f2e113a59bc49b1cad2cce1578144965f06640cd80d88f8b1e1c3e24b2b80121b42594c57303092c8e2728b1f8ade0ce258dc6af0cbd22ee2f785f3117606fa58bc51907890eb600983ac962b014c1e24af78cae247a578c4e90d0127be2c185890b160bb44f74ae38c1611623b3c29b0ecd2b660bd869c95af0a0c309866e957b08742fa4a2b8ae228aa057c0b1015e15cc07b830500a2061a515c3070cba1ad24eac4e709ea03f24d1cc61124f1a8c489c8fb0d49242e0b280d691c7130c03c437386e6041a45ac4f70d0506c62db81b08c3f187c2d84893822a0e9c01a482d8a32244a3edc53f0a8a116a117c089010a08bc065478d88ee037c06c82951ce91b2e37b8eb5013622d407846c783b61b1613681c0864f0c9c4d14517864e145a354c327124d16a6193890a85570c9c15545a3864e1f6a2cac3270d5114a619388e2845b0c9c1164339864e16a215bc32706710ad615a831f056d0cbe02a82ac864f2ee45e38e5907da16545d4882d0b461e3436584c511260c9c30286c70d8a2e6c5c6852917760db472b878509f228ac1974893978e2ea44168bb48d9305bc13189d4865f1b2436387511ca208f4226861511250c9e5d48bc70d8e1b1419783270d1a1a3c28f82ac956f0f241f683c2954f047c4c541578026055c1a64a9d83a20702500c56505f23b323f4c4690fd125262b282f90ee5223e4aa80e3111d221e4a480e5110d263e4c78a01023a2af2540c51d028d26de4a189b7024a26ba53fc4530a4529d601e86da94e72b5c08e899694e312ec22e4a6f80260d2a536c7270f6929ae234834c94d31d4411d4803809a200a531c15d01bd291e2d68006948b015428d83c4948716b413b4a41809e0f641e14a3f88fa116251ec021048d28ee0e88038947307440d9489791a20db23c6c32f064e1e3444b82ac905b183441646cb8d961b1420285ec946f011436d4a3582f61dc2495c92b0b9528ce00981a280e300fc0384a319d7a1aaa515c29f0d2128a6389810a8d771aec18e4a278022240a512c37d0696288e0f2836894430b3429d87fd0d39287e2f586b8943b0a443404a1b8192031c1198038943305ac16c80dc942f1b640c44a15845617f2509c213044e0702508c3090311283e27684e506e127f6306851d08b527ee3c08368916f080c45b49f789320db24fac895047527ce181827493df1a7c0bd868693b309740e049cf8c1a39824e0c45f08b126ee28e8904936307440df49ab84c608fa4d3c341154502ee1a080ba93470b5c1128338933f1a543478541124126765958b290671266e5b68b6b067126661078b84931b19ac2e5443d887a31824b5c2310bf9259e27584c492c732ec1bf8bde92bf043401a493f86fe2fba49ec49906d524ee21b83749273074c0df49379d7e1aaa49ac5bd0c0208d411881b29267117c498c4f9089d24be20883750c0217c2496c44d12570dec247837692531d442fc49278c1a116c22c84a7121524961ff88f292471a4c347830710010b5634a868d05aa1a92490c2db0d49247e148867c923b0ffc1cb83749237183422c4919872a0dda489c60d08b5244623c8138921f11dc22d490d88f606ea319c6330b7d242e28385110b51242634986a5063e1ae2483c47908b12416306845c92071b3c1a54901801a1b5247fc6a70ca123f60eb81be91f7181474448f784c6239247ac395027123ce1c7837491e30e4c1ba48ef80161b6a476ceb501e11fc63f887e091d70e4c1bb48e989f21142473c33b0b6a16c2472c245047523861bd845f0271237e1be836a8c97193c32586bd05e6237640786aa91b70e141b5462984b218a246cc2630475235e1c38bea91ab07440d746198cd61862469c35d06c20dec22f836b11a31ddc22648cf801a1b6a466c6db0ea608ea465c45f089906060e181bf03022326146827485570aa415545178c0a1a5434986b30d420ce2127c24f039e145a155c2ab0671231e35885ec918b082c0e681be918718643dd874c91830f7c1b048bf848208f245ec37f06d522ee21b823518c122e60e3800b034522de12e81c2916b123c1f680788deb08440df4071816e002436a86f500e122ce11d88b19c92069a457c04d1cf122b619d86050e8d22ae19e87dc910711a42264811821a0362407c7bd1011200e0ae80888fef16f41b047f18f3a11323f7c6d11c720daa3f4c44d0f2e0d3a3eec6051cbd1dd602687748faf0cf455147d186a61eda3e4c65108a21a9c27c8694892b154c24a47c3885e203a3bdc33b0ef51bae36086ea8323064473347c180aa220a3dfc4dd10211b9e36086e68e330b1c38c43d18a620f423d9c6bf0f7d06a636081a88ecf1b2474346738d8219ca338c6c10ce105660c881588d571af4355466f8d8219ba34cc6bf0d3103060ca80c0817b065405e410b8326042a082c1930209041e0c981068213064c084469f8d7e1a7a34ec6bf0d3917d636185f480071d9c00147558ece1d52386c7670e191c863d987208f1f1f443c747a58fd21e923c5c7e90f151d8e3f487628f631fdc3d847af9006) (q (ReplayFast.packedGroup 6 0x20a442d81210afa16242c184dd09ae13842718a05140e27e4505820106221cb4150855d083a087c11189a90ce228222aec5a5032e0a1414089a9138e18ac3b342a18b4a0ccc0cb880b0ffe39a4320867d0c1e188c15043118b4a165c199832505d7194c15ec681050f3a5c33e4201832e20a40cc82e705da275c35d872c8243065c134811d033a216c41482bf112206340cc81211352007c10f828505d61cb41888a090d8610c415e82e713ae1aec50585c5048e0a1410f801f032e0664196833700b2018c4db810b04021c540cf8717050d0af614282bc862306740cb885b031a169c19b85fd0bca18c450180b1137a109c40982e915ea1b7a175c891050a06740cb811d10b60afc0c686bd05da0af2090c19704d204740ce885b105222440c68199065a167c1758121062209ec144828113ae282c4e38ea9141210c435d872d0e0e190432b8a070aba39a440487bd11521cae31286a48e0f065c08e819d10b60afc2d283330f961a0448f88a9141a1704307869f0ff60d4c0d646bb8b4a165c19983250caa1a0474b891e82430a8c09046318b4e0cdc2f385fc824309a408e82eb033a065c42d818d03320cb42d3859f066e048410b8223137a28242fe86710bd2179c4fc8a030e5a319421785610d461aac454880e85431a7c506412184d204740cb82a1138e22440ce885b031a0bac15f87070e260c741a4872b083a1eac3ff8121065a167c35d86a50c1e18c4502853502b50a860c68269023a0bac15f87070e262244150810a82b7042c0ad8471002e240a35dc269023a065c45487b3141919c62d383370bb231821a4c02102150bae0cb86c30d8228247548a0a8543065c134811d10520cb42d3859f066e0a8436186bf1412268c50642a184d2065c08e8891033a216c090801700061df401089f9002a090441482bf0b4a06340cc85a70b3e0c74395815b131e0a84502834906a22e541da85d30b6223ec306848c854306640cd8e4884d30664196859f033609a44cb86a50542189431180da857b007c10f86ba854306641348997032e255c17588910b4e0cdc4ca867118c2264c3ca82bd05760a844b489730faa25942e28b888fab0cb419b8d308f2b06640ce88490862088c14486c1031a10743ea85f48d2f316435146718332167c19686a30d4a1814412869507ef165c19287591d2d09a60cb819912ae0bac0ce88491122169c34b82c104d226545e18691177a17041fb821b042e088c4b4896f1326179c4b543f78d2e1a4427182890d7e06640ce8849032e255c2cb818d064a10743f687950faa19c432086b91d56398c4c985e51322158c04883f6977b0a245e186bf03320674424818d0b4e0cdc6308993044610c420e8e630ffe1a5c34c866b177a3abe30486929d5b05cc08342698d2e09a44bdc691178509a634b85a50b2e0ccc19282690d6a19f4302869284d30b0435f81970332255c175819d109222440c685a7066e066c32086550ca625ec07f80e304f62d7435785fd1326088c15287690dda09a2553c19d032e214411189e89313065c0cc89eb023e262244ec19703322a9a444c1970332066c444811f11393aae0ce8199109206b421389930bca2642454c11d0a762832448c1970332066c454811d112129b6360828909c629b43384ea98b4e0cdc2eb8c608dbf02fc33686de954f2a9c4f64ea39b3e0ce2750c1ef034532267458c889d3f159c2634e9d8326063c24d80ec82631c740984e998a8605aa74bc8fb0d693a4e14b862b0d051216022800288ff11fc24283389d2301240014e8f84e62ed2745c377086a01e2744c3c508660f1a743c5bd08f60d825c2c00d17093a16234861897df14fc1af843b17dd1f0619f87c09d070e4409c4b23886618343ed860d120a2c8c22d4e7b88e606ea1afc33b06bd39de35785ec9ce706740cd80349ccf12747264e5f891e03ea056c19d032e02b272ec19d032e101c05648b1916208f272dc1070e261c1a72cc2cd0d3d395e1f680ac9c93117c06d40a588720292391c2930e4529fe29e856714fd210e1cf8374901b00cc01c8443101907fe42c80e3108507ee0fd832b03fd391601c803309ce110c19c46ef8b5e16b431a863b05b60a4c15b44cf8512138c08486ef017d132e2678591099538de27384c49bc30a243374d9f89da13941bb4d99896601e20fac1f303ea0ada3cbc44d0f2e0d326cac053080e0f0a2cac33d06de16541ae854506bd1806300893b18c134ee1ba807909ce0ed2205c40b078534be13781c29a53126c2264d1f918a031268ec1d1147226c446281b5041e1f9c1934d1b83a216dc49c81b5147232460e0830305160c9a51dc5bd03691f9e3f380330f9e28ea644c3b506ed31de1868579031131c622f80dc953b23541458a9c98db16ec3a440a584520294064434b86fa0d2a634c4f309de0d7a50fc30b143d31963488c598d2a181435245758aea0c1c35a4c578bda31562f9822b18c12fbe2b3833909ce13941af45958b2a15bc1af84e506712fae2de87f7078a0d7427685690a7a10d419c4bdf86ea01e45b5c56716d52f1e2b98a10946b28d434f4bbf870e0d2a5ddc0b7004d2ee60e882d6976b08440e14ba99b3e0dfc6cc4b9b8a8a0ce216bc1b305ae06d2187c21d061d0fa6219841887cb0fa42cd83e4971b198433384e90d051d8e3b18706970b0dfc1a54b798536) (ReplayFast.packedGroup 6 0x1afc0ce8845033622040c6857f084e10bc4a8894d023e17a4058872d128a256c1768217051224da045c11d033a065c0c68199065a169c2cf83371112022c413894b10a2054404789890512024c2bf8431084e27a44f085fd023e17a44d1872d1372227417b8217059a24da049c1970116047444481991296023c4c484e302a214bc0c680930e5a155c3de832d0b3e1a5c510889c8127054408e8889011e262427181970332022c4a5852f031a048c2c6813d076e1ef43f58289033a214441385a7066e05cc4f0815b18c218c42e08153137219cc44e8217012618441a480bd13c604844ee415b832e022c0a8811d1112023c4c484e30332252c297818d02461ef43e9815a82e7054408e8889011e262427181970332022c4a5852f031a048c3de87d3023e056e4f48aa70be9048e08e808f1312065c0cc808b129614bc41388890aa613f42aa89e513c2047c4f4812302b605d45e186af02e505d60cb836f080a27742e18ba082e716942cb832d0b3e1314306869302e2116a0adc4e3032e209c2cb832d0b3e0c9435c86b70c82196434985b10d4a183c3168de102f2278a091c08b032e04742aa89e1023e1704045819713d204740cc894b0a5e0674428882702a606b444e87cd02f61eca08fc5a7066e17942fe408f82a2065c0458827023a066408f8123011e154c2ab89e506221cb20a8c1970116209c0cc832d0b4e167c19b86c30d7a1afc4f4872d13da31841fb86a48247065c04581991296209c08e88890b4a0ccc26e84d709c2278c4f289dd06221cb40588aa70242048c34086831d26195c31189bf139a2274163828105e60642091c0b1154e065c4f4811f033a21442e085db1342007c06087030fa617da090c197033a21440cc894b0b4e167c02c80650e86277a058c5a7066e02c208fc197033a21442d38337086210bc4f489dd01631754630408f823a065c0cc808b129614bc0c687bd0ee216343fe8e650f4604f408e81970332022c4a581230a5e2224196859f011e183c35287b31139023e0cb819d10a206644a5832d0b3e39644f686a50c4618944f189bf05020b141a4815a811706740cc811d023e211c04789870862088c0cb808b0e5a1af4090855911121694199818d065a167c355880710120d4c2fb85c101c61a8c44e852d0f7a138c4c480b10d05038e196859f18c902c6307880502f620240c681990a5a1a7c3de82c709ba25c43158980811f0664045811d023e208c2d3833718c2054c4bd408b833a066408e811f108e065c2d383370116261c2fe86310bca25b4058808f169d022e0908199023a047c41188890b4a165c1998197064a066c0a8808b02e6262435d831112ee03fc0718b5d0d5e0af20b9c19d0332047c423896d011e10c411186c30ab222240c684e302e61ef43a582068117047408f8597064a022a0a8c121023a047c2cb832502a2022e35c864102ea26240b9811d1112138c144819d0332047c423843104461b0c0908559031a0cb42cf833714da1dcc3de85c50fd62584337860f0d4a227404582c71a6225c20bac199023e208c444819703361aec188897701fe038c5ac4151833a066408f884708621b0c4118559111206342f5897f012205cc0a889890d760c444bb898301c6135c29c415189c605420b9c19910460cb42cf852d0a56262c4c081718c3a1a920a8c19d0332211c21882230d8616940c685a70f7a1dbc2c687d30f260edc2fb83f9017e17042e18363002a0ecc4be4121833a066408e811f108e208c444819706260be40ba817105ea0bc4396896d12ee18c435d8987131210c4267801f0372258208ec197033204744f3815115a6048417c82f50e5a18c45324121833204744c2819713ce20e42d3833702a22b4c2fe8c6102a629cc166853b033624540908ad509c60a24100819d10e206340b9872d0aca1aac404880b0f7a10742138217158617a453241738b4e0cdc2fe819d10e2065c4f3818d0c6217945328ac3042e158c213877282a70cb42cf892682a3066c08e891502422b542718289040206644c2819d10e2065c4f3818d065a0cdc111843102e6054c16282c902a229e452a8247003e34c45164173833624540ce8871032e279c0ba817105ea0bc42678a65153e007c0dc8a2c82a705cc21882230ee60c740a987030dc61d840b7810682e7088c0bb81731cb5087e37181068243080408e8839033624540cc8985033a21c40cb89e70b4a0ccc0c6832d0b3e09a4090828504f60a045168a9f14f23aa435d8ad30e5a10c42b2821f0d4a19f43b38a730c822ae429d84e11401087e0cd8915033226140cb89e7031a183c3158625159229cc29a84dd1469080608e8839032e279c0cc832d0b4e167c19b86c30d7e2be45698a7312263182090c11d054209a4090819b122a06644c2819d10e2065c4f3818d065a167c18e86870dc605ec10f8a2d003e1efc56482010d4a29cc29d87b2843f04741508269024206744388ea9043e10c456942a19072065c4f3819905f20bc439686bb153d09a60cc811d130a065c4f3832d0b3e0b141668a790e5629ca10fc19b122a06644c2819d10e2065c4f385a5031a0c7434386e302f6087c55c876704022b2429a84dd1d5a1dca10fc6e309c20d22100c60f0c4629cc29d869e82430674438821f044628b47548ad2823b06740cb818d03322244134811d057e))) (q (q (ReplayFast.packedGroup 6 0x54e1be87890efa0da455b815290b7011442d816f124d25266ea85b31ba10a360e1828d037d251e11988a8928b16f46e848ed91da1d3a4a0c5b30b72374249bc1d10de9249e73880968bdf1abc2f7491584ba040c077491381da03c413d810a920f000c315c7890f3e18aa474c49b1caa20e2464ca23170922d60e28032915306fc0e1828d03c522766b385b51b09049e3cc8e4d1d6a049c078489184e60702444c37f06d122061be8a2302a521c63578c551ced216e24d836c90931b3c0b9434f878e0f0c27c83c9069d035606a8d28908f0d340f2883989360daa414c58f0b32131a2f1c84303ba06fc0e0818d0bc5209e25d8376904b013c1ea833907f60f0a40ec40307a9204e12d82d901b101ce27584e701b201cc01a480f852a13ac73a4157870e071c0ab408383320674041480b829e04ca2a9c18f0aa51c5e2d5871682cf392c226408982ce0222403c37f120520166658469198d1fd6138820f0385075e2d581c10386075c2e88e810cc10f6e17d82b687ab0f541ed47e7880636623eac1c3119206fa3e9c1dd03811ece17d87b28f9b0c7c195832904ea078c0e047cb8b56129c6cf8458821f043408780f50382070c11381e28f870a9411e47bf878e3a2458f429984d60a640e047b385fa070a3d5c6af0d191e560ec81c08ecf1df41a6476580920a94494823c8e5b066c0cc80d68bc70dbc396836f0bc610dc2f485fc8ec3129c1cd83768e97013c34b4743834a29a4399472d8456178a395c2450dd51c5e35786608e2b1cd43a986eb8dd60692383c5ab0cc619842758571098d1bae0e289d9047512c62d582730d5e0a840e086610962174414d86828aff1abc2bf46df894e0dda35dc48d09e2035a35bc53d0a8a0f12355ccd308d23332351c40500f11a6e1cd85cd067215ac2f64697880a19c61e38bdf078518c602783fd07aa0f0a317c0dd0c5b040c014462b86da0fb447483c68c4b288c1a646238a322c5c59183c68c3f14f419c45f78e5e1d3472345e5873e0dda2e2c049054a24a47234595854a391a2bfc04f0b5615fc1e243db87b60ce22c4c5250115160e5b583c68aff0f6c16a457d9cea04641b8c4eb06e1159627c85588abb126c7488b608ab30f241e2455786f6240a2a9c6bd1291048e26e81228a770cfc50b452f83a21f9a28bc5171a3d14ae19d8bee8a2f2ce468e44cf8b7a165220bc38f082d0fde5f583c2876f022c28b434989c21f0a188c1930dd50ba630389068163088c05842cd801e3a82164c03f16550b1e35f869a858b16e4245813885830e9473d42bf89c6378215ec5b716cd0a863048e6c850b182458d426980a63972103cb391a3508062798766835b0a7445a4191867631a20c6c4e915ed05e62de835c82ef153c3fa4175927a12644684173801a0e1c1a64171887203220adc33d0b61054e1be8a6e816310c405e876501610546251836a829309cc0e1412583260a043434123821611c4090c7a30e21047e1b183f4823b013c1e240e38c1612e422e40b1844617d2049c3410b61022e0cb81990292022c5b7408f8b4e167c19f833b07c1022e2d28333033a065c0c68199065a167c0cd811d011604ac0928881108a023c4ac86c3044610c404980b10e5a038c17686a30d56257440288071d7a14b4160817b06a61dbc34f85f709c6183c2e0868312b502c60498199023a022c095819d032e0494422808f12b210c4361881d031a0cb42cf811f016206b43e981510f7902c608e808b0256049405880930332065c047895902421abc5e141218b82047c0cc8197103a066c44085a50b2e0ccc196859f064a1ad4340895b0512170c4a6812102460546296852b12ba05c44a94123823e06640ce8197108a10c4361819b1102063451487b4824306640ce8197108a10c436185a5031a0cb42d3859f002a0ed445686a512ba14b41608ad90ee102c6196859f01621a944bd859f065a1a942cb83250d723abc35b411f8332065c40e819b1102135c27189550622256a058c09303320474045812b033a065c0928845011e256421882230d8620740cd8881031a183c058895d0a5a0b0434f87fd0f7a137426b84e312a625544ad862b0622251c396828113dd02c60cc811d011604ac0cb8125103a0cb42cf86a30c0a02c431785b081630474045812b024a06640cb881d0336187406d4093823a022c0958199032e049440e819b0b2e0cb42cf83250aa6155c4aa872d01261ae435b86590b621a4c352862d0c5e036a049c199023a022c092812b032e2074196859f01260b0415d895d128e1a94317861e8127022c08e812b024a065c0cc85570e5a15544a885eb128a0ba40cd8881103a154c4aa831112b60a242be819d108a023c4ac843104461b0c2d2818d0b4e398c18e85c10b861b8c4a6836f07660054085408f823a022c092812b032e06642d383370bfa023c2ab85550e5a17944a8408f823a022c09581250126023c0cb8199103a169c19b85fd18c2054c4ae82c10a5a1afc0ce8845033622042d28333031a1ef42c687fd027a1a7c30780b1129a008408f895b1d5219f401d8b0f0d5e1a4208fc197033606644408289021502c6049819703320674422819b110202c4338895b12820a2400f810a8127065c0cd819911021384271894d0162256a047c08b032e04740958125033220742d383370bfa31840a9895d0582) (ReplayFast.packedGroup 6 0xa943c3823e8acb075c24d81270022004c094833f001a15942c285b717f91596093800d187504a636c833f040e1f4c003825d009e3114152816f130d049e0eb81290aca38142b281d7108e25dc09380490252196462148478aca075c09380490252126c00180d5026e1e2423484f9187e0dfc4a98902824f15940eb80e103ba06fc3e98127060609d439182910bc20dec423845f076115960eb88bf0aca075c4f7804901aa11a432c8c2a93df1f4c12e8049137b1b6c2c4c7531c8115960eb85650b66049c2c48c3709360dfc0248e91026e240c3c484f912a70f241b387e987da0efa093c1d70b821f4c12e89bd08d21fa406a83c9007a254c09349bd8936280c36c89bc8acb0cfc0eb858513de1d642c48c4106fe159467480450f01159624d8053009215924f7c33f0b0a075c24d81dd0fa6097450185890eb233a437a8e3282cf04ac0b348ed836a0904152823d0f0f1e1c3a948bf8b66180c024855d054a1b6c22f8753117e27ba32cc37f0f0118ee3868755047a03b42f2c241020603722c4c4690ab9075e070844903ae16240088013001a18ec19e80070bca23b4511804f14d21962511cbcf15f61e5a2f2c5e512e316cc2f148ed98062c343cbc5b713c918ee2c4800d0026075c536879711da16cc302863b14462fe2476c971040e23b46b64a6d9ade081c60f4a69867a23ec61745898c9e162232cc8ed1855162632c833d03ae162453488fb1c21179642185e5073e07742b785e109d21322534c58903ae19644bb8583140a33aa2c4c6590b122816022816f090a1b6c2fc892d0ea61c2c22f82a5132f264c36e89970479162632c81d7140a3a442c48e0c940b075c32c89ed8b06281467349bf88d219de001892c8c7716cc07081dd037e1f4c18182750e4619dc31d845f02cd25de19f88fa8cb3193c32c4971983a23b623481668cb3075c6f2865903ae0cfc47d8df48cb3075c6f982a500921b6c2e287531ade08f40e989ec873716dc2d841d78b820d0c32c81d7073625dc20785b70b66275c4b88bfb08d223b24bbc6e112ee103e304815a873719646f181d78b820d0c207865b0b6e16cc4eb8583073629a40eb825d14f226fc5368a72937f004400689bf009e2f3a539ca73125929e60098a73125a11a47134a738eaa3902536c46912fd26fe00889be94d3101473b85cd06e926fe0068bcf15fe207232ec14f0482037a207c65b0b6e103c4df8d6a881f103c32dc33f0b09196671586591c0e37c4202807906ea174c2e681c10cba17b232cce2b1c0e37c4202815b06ea01e432d8659154a07024f6c2410da51b6619f86d8880f101c03c48ed801a27b23cbcd71040e30822c1c0530b0505d61be8174868f004c3cb412d84ba06f2095c49b04c604a41a3878711d220e43a9878513561c2c09580f08253126c1318a0d024e04b409488ed1355049e24d812708a1193e0248a0c8c7f18fc3274167854a059a532c1b5036e073c0fa4a5584e208340e145fd8bc208d42fe4a2d89321132511c25903a606d23c3c7870f3a20e41a38d2892b700444ad4a2184c6399a3b3c0030ecd285e05280368e0b1c140f846b98466032a186c30d0d71283624e82630bf204dc385875101e204ac4d54a0b925226aa370c01308d21b8449646cb82de1b2a504c5230115281e0e981b2826b05bc09a4a0588d227b22c4c469125912b623484ac85630c942cf832d05621622501c04502de280c2fc45658aca240a4c9c04502de264c2fc48dd8d7a2372501c70b01e12806006884882cf12740b389aa93cf2ce44f349f98c0627be33a863a93db3a4449640999cde02624f3cbb91362074451c81c1036a08941818723056d279649c81d3036a32440d949e38e460c9a180c3010d7127862a583ea93bf104410885f0852f18f431a829715e12776135879493b332dc2dd8cde9323264411f49d78bc616fa4e6c45f0699271e62b88710ae21322497c5b7118a084449749bf80261712370c6e10eaa1caa4deccdb0b66337a4dcc3c914dd103e2d98dec8803103c2008338936f0a9444c49a98a3e0f124d1c10301b526862348824932f09040a7844b01b6040c07642df85be1a3a412cb3d1259207640e85150a1620922f1c5e30bc9251e0228902815f0de42088211176a1bd44ca8947015d26561bc841104222ed437a80af005e0dd24c9c71f02692646365874e8fe3127413187f1110920761e3881d07890e761ce83768b0709a42c1492d8f3e1df4256c92d06990e6e1cd84ad06ed160e6ca840706ea160c03c498f8b6a36ba4c5c2910d0526260c787bc8fd3126c3f449459b8a16f46bb489d913a16dc4a24949929216e42da8e20930f23b411f498581e204ac11f49839aee16ec701497192e216dc2dd8dfa93030df441c497f92fe16dc2dd8e2092ff36242d98d8492fb37e42db8d768f031e0441c497b9bf225de2d98e0292e7004c0088c6e92e335ec2d98d7492df31cc2de8c8a929705bc4a5496d808a317240cc81902a125ae6d785b31b6d25a6007804303de38f24b2cdcd0b72385a4b0cd4b0b66354a4aec6af0d2907260d081c892b70104001477790721ddc69448d1893611a4468883892b300cc3e7803892af16ec63945658aca04da4a9c4f9078925164a2889c92a316e4645494d88d22dca37bc6f7012d252e25180f0924f147c1e348c986fe2322364c4a30d91)) (q (ReplayFast.packedGroup 6 0x66c58e844f1702256c3cf8e5f08a1113e47684f90c362c743968b75089e002459c8b00889f186c5b18b8711a206640cd80d90db2117c5a2844f090a1e7a396c32d066606640cd819f0e5a323c06c4913865a0c9428c808b055a0cbc48949918482233230dc9910c3623b60cb8199033623b24cbc5b7140d2646196832501160ab40cb8199028e01545d2432f865a0c9419749878332066c23d80d89253391c493c00b125119be49382b08513138c144866f043e1faa002c0050b61261657e83851699249e32d88d08c372ec40cc819b01b21cb422f8241032e066c07c80fb04ba123c30d42af8562065c0cc832d064a249c157895380aa0512158c5970561149e4a989850a4d254e00289530b6126162c2833b068222fa4a9c60b0c12249a49dc49b09462eda497c1d30379149e2938913124d149e2cb832d0b3e0c9429349278b2e0cb42cf8325055e148404548d18b2e0cb42cf832511a1244e0cb8199065a0c945408b328a4f0acc293808a91db03ec22980d891a30ab4504489b865a0cdc44d48c784b61cb23d5c6090f55023e03e8337065a07f203ec07d011e001a45fc5a50332167c0cd872d01b20964246485b89f20a7c0454849855a022a243c11109060362240c481090e0ce208bc11701b9211e40281c306120ada07fc4f101fd20363408af109de1162402c1c1044e070a3dfc4eb09e21162369c1d30da51ec611980cc8f0f13942a383388ed30c1407e8184849309e411c82488ddf0cfc13245038a061dc236ec09f000d0fe61b283f88a071ec428146778ff21a7a222c69f0ff2188412543db8b7a06ca0c1c1830ce508de2228236851f0a3c33b4089809e020c19c83d501110a2e14583da8daf083c69746b7821a2032355c0d701ba15240b5467789d61b5a09ac045026903de07b85771422070a20dcea30835178635b85e08bd310dc2f48a148cb3132c26484e706e9193e15d864e8a9f153c0b5464f84fe1da231dc10d01f508de11b80c88c53181c22d45e589e619e2150c40d118d0a46142858505420a442da86828bc313943df455d870a27ea2acc53d09ca159c19c452f82720d845b5845a8a5704e41ae84e5173511961cb893b0bb90dc61ec835c86233a242a683ea80e71394039425f866214ba10bc52b0fed075e02a89a882570154493412789ea0dc204dc0ef0bca08ea04bc097093603ac0eb812706fa26043bb88d111d21dfc3c187850f121194230812b09fa1ee4737870b0ea2256c74889850002003412e825f0136117c2248217000e0c4402586ab18da3352188cc9b18da327210bc5ad0382070c4f381c5039a2f845828c2b0b96083433486ee83af03ac04b849b024e0df44c0877711a223a43bf87830f0a1e242328461025613f43dc8e6f0e161d444ad898504ba097c74880010026003404d8cb5176a35e2093c0eb024e37e2075c09709360cfc0eb837d13021ddc46888e90efe1e0c3c2878908ca118409584f909fa390c3dc8e6f0e161d444ad80eb130a0004006825f0db2085c04d82770ab1026e74e849b02de026c076891307de0c4438985c70d861ed22accbcd0c52312a10bc33f000e025c0eb837d0eee23a427c89810f12256c24d877f1c8603ac00986d908be013c62282a502de18ea0ebc33f024e075c0088007009e32820ebc0970aba3a44152849b024e18ac02981d719b5026e24d816f10b6026c07682170622091c21885c681d7000c1a5803d0ab1025e093811b012e0004008800d01d60cf400382a50bc2193c32c8167199e05bc61381d113620704101825d1321196602b84291931193e2f08097002635da2f0c0eb067a025c003800d0022000409380e108920d0c36c804f0bc2193c5ec84050d460dd469d84e70b2611042648e7717b9193e15281d113620704101825d047e1d3c3658c488bc303ac19e8097000e013c0098565802231ca0b3c33d1c7503ae6f18097002239f40278c92812f025c0b380ea8853277c37a8235846a18020b3c4290092059a214c565054a10a466745659c0e049c700833d015e24bc2c24429890a075c496422b829e268a075cde3012f025c0758a050b0610a40248565141a0cfc11545658c9e27b2214c127089203842c18ce10852337420286a306ea139c2648593138d10a61528a21135613e43a98ce5028210141ba83bf06f626e2115ccb90fba33aa075c049012e28346f7409781d628142c18097009208ac19f860f13b21d22115c0970b060cfc33b846913b216146744097885208ac022809689230e1c0e38bba8457049c2c18cdd080a338c3578e77117608ac3004429824e160c5028cda81d7012407586d9067e1124152842903ae159465944298bf21d44152823f04ba1b5439f80030f3e1cdc227844d079213e4074811d077e1b741f681c304061be40f5806b188d03ae02481270db237a466480978bc21b4475a86cd0e5e1b5473784850efa1e7c0b788490e6e0f24227844d069a13e42488429077e0fb437c80970406085c0df81c3038a097451981a501d6019c12182468bc30a940eb456598da20120ebc0450bf21d44385845f02de265a0b3ca0d1c0904a61cf85e0824f075c0938013001a04a432c878717f504a62b28127001a004c00881d7093604a40b387878b6e074c476416782ce300a2b2c127001a004c2b2865917f616dc58289e48cb3049c0eb87d304ba) (ReplayFast.packedGroup 6 0x7d600b8bde83c3005c0fa419d802e39120cdc01716d5066600b8216832f005c2674131802e105a097c01707ed03ae00b832681d3005c35440b9802e16a2056c0170555023e00b85a28117005c2944089802e02e2042c0170671020e00b82b680fb005c03c85691d1611643e5861e80d309cc0e086630ba20a6c31384ef0d05019622f8ae280c723fc34a405d867616e43a44023838a008a020c0030f120d9a00bc131002d00ee3a989aa803712e44dd4017808201a45b7803b0b4a01f42cb801b099a2e940318b7100a6214c0208199033a1db402e8017032e019449d8e571029019600d8b9880c700ec2d2807d0b2e006c2668ba5008206640ce876d00ba020c031806510a6005c242879f130e2e5c24e808480cb214c0b78041033206743b68017094603ac3f78a0304c2065c0ce88590336229c1968337069207f44da406390a6020c0b78041033206745d2876d00ba00ec2d2807d0b2e006c2668017032e2e7c59d80eb130e24ec42c8065016e018c4ff8b0d136a2ce444d408591962cba041c853008206640ce8ba50eda017401d85a500fa165c00d84cd002e2d245a984a30da217e43f78e391ca20dec5b88b4b089a117c42984a3033a066c01a808280bb0124056401b865a0c9442480410b2e167c02e801a80c322b4352405d80ba165c03e85a50076146426486a300fa00ec1348325066609d419b821303850176196832500ba022a01dc061007501a64c382b080c30ccc02085bd065a16e4463405d930e010201dc041130e19ba00dc9870a45005e0208199033a1cb400b8041003600ec0078009010a2bfa01dc01b00822c64005808515f5006e0208987007605e4162801b0b4a0ccc33e82bc80770c941998041130e0cb419b803b133a214c1c98b2506f606640cd806101b100ee01d8041130e16d402e81f70cdd01760048b071602214c03e85a50b2e0ccc192827509922c3424e8263025d00ee020819d03360ea40f0803a802f023c00b80890082214c03e85a50b2e0ccc0ce819703320c940cd898700d209d426480e9025e0394443805d108107de02085bd0dde149a034c041130e16f419d8068825f06740cc897900ba21aa074c853033a065c0cc819b01d2223c02e81fe811302245928041011e261c2de807d0b4a165c0ad8b35167e2c9c30484c90d450226020808f06660cb419b8325130e267459c8b2d06c6010442985a50b4e2bec1d9838506be018622f8776803b1c140604017811e018400b804106be117c0bc885316722c244c3848b160e2c0458587f1161a006e04482ae802f065c0cd801d002e006c44f4089808216f42d3859f0cb60f9a030c041011e16f419d885306660cb419b8325011201844c3899d093a2cec034c585055d0186020806106a22cba030c19d032e0664034884500c2253a034c19d032e01a402e88548113023c0978089008216f403e85a50b2e261c264866f02631bbc5d2412f811e04c402085bd00fa16942cb8987099204bc3374131833a065c0cd8859114e005c59c8afa811f0104429807d0b4a165c199819d032e0cb419b83250336023c007800b165a2bec4c387291ce6267426382ad06f6126c41c877f0f0a1ee4385813110b203c4453827b116a17242e584310446138c1234131811e003c09886d9164d04c64298b1102de2c4c097c6ef164d023e020885300fa16942cb8333033a0cb419b832503363a6c0048aff130e1ca45bf84c7055a126c044808f0db22df2047c853168605bc5af86ef16f902260ce81970332216402e895480d7155c1ba404180d6010404785a50b2e169c2cf808907d502b60218b1280d701042cf85a707c10106020806b015a1dac59040ad978601ac0eb832d064a02b427c8848815b01045c080ad001e00245bb8b39160502b602080ad178601ac0eb8b65054a186a056c04100d62f0c429805304d202b458a8b17171e0fb427c8b37172503ae42985f90e3e04ba035cb9100832e945e1891300820044009876b117e2c62020c853065a0cdc5d2813100b20104075816f00d607dc45f8913178503ae5e18ba503ae2dba020c13117862e940eb885306660cb419b832500822d040298269162a010c58b8b6909f20acc4cd404182622f0c5d288530816014c0208b4b01d62d12020c51916e20efc24783ed00822d4420288151691102e098804117862e940ce819b162e0f0c1f6840b169609a45cb80030f120da41bd837f06fa2c1c5d681dd0075102e5d283c3081609a42028b5088172e94429852109362d242058b9c8a432e941e284f90262010409b413196621dac5d2406b80d61482097c16f025e216c098406b833a065c0cc806b129e018c42a406b833a065c0cc806b00ce2112425c2411c790ace24d813681170acc045440b80a6102a056c053015914860ce8197033226cc4a18065109504c60b781310da9022e0458597032e06642cf852512a614823b5c19d03321daa429c07d16b120fe0e280268e5b1db45d2461b80fa2d945a3899316a900760ce81970336214c00e883e889f126c3154027804e0cbe06986cc855b2c940078b7a810b0ea4739407d80fa186c5c1407d80fa022c0cb8199065a0c94156832f028d020e57e836b117a0dec4c281bb168d01f630d807d1706146c28f82ae80fb23b4468844f009e06740cc808300fa0212227c61b16c623b45c384f9032e))))) (q (q (q (ReplayFast.packedGroup 6 0x7455d842f05ba295c10d80c10042245c0b280d1017a2b2c00f8abe817b153416982d914f60b8456e818315b6184c141801d1576137c21782dd14ae086c0608021122e02f40ca86bf063e057c0b280d115960b2c2998163039615443de87710fd61e8c339838708e1072e631808d010a062408889e902de31420b1c08d02c5060e169801d157610bc16e8a57043603040108917017a02340ca82e115ba1afc16c8a7b063e13dc0af816502d2034456584d90a66007c55f80890f7a1ff445141638b2610cc0c48ac5012227a2044c551010a062421989e90ac62b1200fc3c9068a0d6c645401d85ba0b4c52b82e115ba0b6453d82b9063e060c55f8537003e161c00e8593086a110c56288730436019c2718adb03961bf405e808d012206c44f48ad30312058c04441cb82f60c5434f81f10c1e10b20d8c08d012227a409d818883430ca418f82ea83370a1c578408989f20efc64b401d85a6007c2e48ad10306161c00e84d105c20b7452b8abf0656066c2b785670ae21a4470383c1019a32a40338872803f0b4c1708add05ba295c0c18abf0a6e0b6453d8089003e2b1421a819b057213d427984ed09ce245c56d8acb15a20a0430981a907c605ec2e8824a833705a4042401f81120b4c1708add05ba295c0c18abf0a6e1afc16c8a7b06520ae4210801d0336072c451869f03522b2c3078adb0a9213b41008683010a28bc0d8844303422ff4439801f0b4d072e21087fb0ffa19b43de855b0ac615842aa8ad113d22b7c56984e70a8604ec0428c7708860234439821b00ce02f20cdc2d306560654439844302ca0332044c2d305c22b740c18abf0a6e0b7435f82d90aa2072c3fe808915a215bc2b9819a83970b4c1708add03062afc29b82b90d3902262a88add0a6e1afc0bd808915a615b42b489e9158a063c210877081132b7435f85370ffa022456f87f31d7a05ec2c8855114ae29ec27c869117821dc42108ac50aee27a417c8e690c8219243218aa115b628742ed81b1145e06846c640898b2215442c9858f011215e40cdcac513d210844c4418385a60b8456e82b90396186c0cd8ad30b462b2c2c5818315a2112c29687250d3d060e2c581830b460b4c1708add0c36066c569852d0b2215440e5854d0d7e0b7452b82d914f60ca415c856f0ae615c456289e915be063c17c85a5088a1a7c51782190ffd162e0c182d305c22b7430d819b15a614b42c8855103961afc16e8a5705b229ec19482b90b16172456885730ae227a456f82f90d3e1fcc3ff8ebd1cd2190434085db145e086613f82190839060e1698adb0306138e26d84e30b51060e16982d914f62b6c1708add0c36066c569852d0c3e17040c1461f85a6187c56582e115ba186c0cd8ad30a5a16440e582b91b9e005406889170cee0b4c16c8a7b050628a230fc2d305b229ec1708add03960b7452b85e10ba2187c3fc86210e31187e16982e115ba0b644518a7a8ba30a0c3f286730b820ca4195819f034228bc0f180310ba2245a30dc1cb0876153416e82d314ae0b8456e82d914f6021426884f509e613b4273891715b62b2c56882810a660f8c38c819f034228bc2e885e182f6228a2e8c32906561f9438886730216170400a81e287c71d7c75386e30dd21f94083846f093a0afa0cdc2d303362b442e481cb0a9a0b8456e86bf05ba295c16c8a7b06520ae42a885910ad615b42b48adf13d22b140c782f90b462b2c29985a507c62b6c2228a2f04fe08640d08ea4888b10ec2ed82010d02180c3a2863c87c7172416982e115ba1afc16e8a5705b229ec15c82830c862b5c3f587ed0f7a1074213821910e628bc01787a8839710ec2a682d305c22b7416c8a7b0652183c309861715b62b2c277867d06a20f8c042848d0c1612d422e401d85a60b6453d82b905ba295c55f82e115ba007448b8281002a14dc19485d110e6110c01781af145e08640d081cb0c1e11120e5c2810326005435f8d890c26185c56d8acb09de1a0c33e8549010a17041d485510396123439e84b50f7a135c56845d18a6e086c03380c10dfa05ec18a869f035207c43078adb085b06841008a2e803b0054018802d145e21cc10c81a1085a00722e4c2d30b910076033801c8b93134c26b85a99596169e06889168b4b063c02c807f10e6086c04884270d59168e2a6843b06a205941f543e38a9a10ec0428351091a059428783e28b3f10cc11642fd859e0bf404143db837e070451d83db06730c0c19c412f87b204ba2cbc4390f6115660068011179d155e21a80848a5f30141be8c068a572ea4294c385070e364a293c78f0ff50ffe1ff80848a4312cc04244cf885a14dc05e869d02f61bf2240c7690311060e14181a90c26060a23fcc83054a319a218c1ef1b19106e691841783de317a205c4d30dca1ed200bc47b002d01d603a80328803014c0278c4887ef380c1228d7686ab07540ec8082865b0d54196837687c318244ae43378ade0d74219833687ab13942624017802e11621b3c435088239da1a4c6310a16021200bc0170a5d0ce600b89e2866f005c2954333802e1202196c0170f0d0c9e00b85e0864b005c2ac428b802e0a2a15ec01708350ade00b88468563005c53242af802e1e5a156c0170ce10aae00b84008537005c40e4269802e188a130c01707a9091e00b869a842f005c3a541ff802e1a5a0fbc01708fd) (q (ReplayFast.packedGroup 6 0x72e0e5837d127d072e46b8d40839300e40198443075506ee086845b08b2037406c84b705b2150c12d8293033906c608781479026037204ec147013a052a0d4c051199d01360268c968343123c4e0834c83370cac198825a832712bc1ce418d870e071c280418b87da04aa0b8c5ab0a3605c422e4187897601f20c1c47b13f905f623e89fc82f7286406c41718b56146c02a832708b501f62d5807d08b9058e1e183bf00aa028a0acc53506e6056209ec2e101bd049618f832b0425047e24b8225063e084a085c39506e9042611480c8820b0c2c35a40e588ea03941b040f386461ad2072c5ab121d03461ac80cd8b56116a065c40511e611d4239808509661a8a061c34106761aec06f40c18c0e28fa05fc3a5037502f611185c31cc500b6195802d019a38ec06540a58976115a051c56d031102860c784270122158c29c409d85fe062a044c43b010901fe27b829d0cf9016e21585f48043194c27485710335007e0f78c92803b0b4c16c8a7b05c22b7416e8a57003a2aec00f887300422b2c02d853309b21afc41d82b90656228c3fc87fd0ffe05ec39c807f087e1ea4064808901422b1421187bd0ac602744f440a1814a028c53389e905ea085420e812504fe245c0158a2e811300540c983190636245c01581c9145d01fe56e8acb11461fe43d28abb0c2e14cc26c871b157d016e02c807f157e0f4429388a28043059416982dd14ae016c10a8a67062e0c6c010801f10e6007455d82e115ba1afc195831f01a2029448b8ac5084602f404489e901420324062843f01862afc389870081130c7c169801f10e60b7452b805b042a299c0528ac5017a0c4c18d802105c22b7441d82d914f60cac0448ad109ca02fc36e80c8817f20ec19482b90b2610fc05f8abf10121ff429b869f0352183c56d867d034219047348ade81130c7c169801f10e60b7452b805b042a299c0528ac5017a007455d842301a2245c18b8313063600841708add0d7e0b6453d832905720cac0728365043e1ff404485a1087e2afc29b876f0d3e06a43d6860f15b61294320867c8113039406480cd011a00540be86650395016e2a482d3003e21cc195831f00b615440b280bd158a10e40b8808501461394079405b82ca00842a482d3003e21cc00e8abb05c22b7416c8a7b01a2245c02d89e90182022202dc32b05a6007c43982d914f60b8456e801d1576152401080d1122e016c064883b013b0274003405b8502064c35f82b906560c7c20f843f017e016c55f87fd011214dc4f4858d027a030c06280a114ce0bbc17b8aa1020a2b7a061c593002a030c08480e1031502263fe818f0d7e0ae41958281063a0be417882f515be2a8453380a5158a108c08280cd002a0222082c3290572168421f8abf0a6e061c34f8adb0c1e195433e408988460ae419580c90112023456881cb06ca041438740c1831e00842a482d3003e21cc00e8abb05c22b7416c8a7b05720cac37180bf019a005406889170502072c0448ad0817f1afc20f843f01821ef2044c4e5010a0c942b7857115a62b1456f852d0846154a02dc6bf083e10fc060877280430b4c00e8abb09c2169a00fc2d3003a2aec00f84d909c216a200fc2d305ba295c00f8067157e007455d842f043606541708add0d7e0b6453d82b9063e0224565810b0042016c05f852d0f7a1ff4296869c817f164455f842f15a6159c2cf856d15a22b144f48365012202fc37d81058f260fd202dc2d3003a2aec0448acb00420c7c16c8a7b05c22b7400f805905ba295c0338abf0216153402f805b04360ae40b18105158a2b6c0c18ad303622b4c565842f017e1bec37f87930e4e2b5c32083f915a2114c08f83d4820b0c7c16982b905ba0b8416c8a7b003a2aec00f805914ae016c02f8067157e15340448acb15ba042c0b18ac50436060c56981b1085e008405f86fb0f2604141fc8ad0820b0c7c16982b905ba0b8416c8a7b003a2aec00f805914ae016c02f8067157e15340448acb15ba042c0b18ac50436060c56981b1085e0ca42778021017e1bfc3c587130e06065435f883b03422b7c08285c115e2195c550827905e60c72082c453071a0d8c74f80e101a2041448b40218042169a0c1c42f032a1afc41d8329057214b43de87b710121ff41728183030e2b6c0f88ad103422b7c34f860f0cfa06343208aa105e639a20f8c6bf032a10bc29687b705ca1ef43fe832905720d9434f860f0d06170439b8388830f1afc3de87fd0572184c34f4183959610bc27884e5122e2b4401083650e6e0e2a0b1c42f032a2b7435f8433010a13bc56d861303e22b4c2968a34821715342a8857b017a2b14219808509de060c56d87f9035102f62a8855b0ac615540b18ad113d22b4c29d8a7e81130b4c16e8a57003e019c55f854d003a2aec217821b032a0b8456e86bf05b229ec15c831f0a66042c48b815f017a228c3fe87bd0aa2022408884eb030e03ce568855f13d102262a88329063e0224042808d086602fc56280150ab6158c73a8ad101e627a2085c2810042042c2f0871083e310cc76b41cb81ca04220c1c7130e4e13c427784e5122e2b6c56880210c260afc14084a10211058e2b1855513d204ec56940c18a6e2afa00fc01f05a6007455d842f05ba295c10d82e115ba0b6453d82b9017a2b2c068891709c20a0451e40bd8dfa05ec3cd401f85a6) (ReplayFast.packedGroup 6 0x37c06e823b022a17e436d87510e6a08fc0f381a2815f16ec2d98c49015e328a08ac10d189e045412e82630636329c25f84b9010a327c0b0809718bd15264ab824104ae1d0c12e81c103860d541078ca284770e641ba83fb192d06360c68c9f0476100624780c08477183c294837d12ae004c0f2c5ad0fde00f400341a58802325a0c6c60f0a52255c0098157189e06342478499194e09cc2ce418d8c1e14a44ab801302ae313c1be85ad068e117c003810d01ba07c412b851306aa027a0abc37d0f02126c474855103c9039e4ab80130c1e14a40c6815701ce183c4ab8529034a117c2a48c9f0e6a1e7439784510aa21b32073c60f0a52255c0098387091e069439886f1038e00a408189570c1e14a40d287330ea2039c62780fd04ba08ea073c5290a76255c009838702ae117c2a48c9f034a1ccc3a887350f3a1cc4378818d038e233c014855108a2039c11dc23b18f9154601e83c909f20f1464b454992ae069439987510e6238e42d58459091e236c64982290972329c46c8c7c8a7725446524229989e061c649409f807200cc04f82290f9d14e622c8c9e8a6f28ac2ba807884d301541344535893218aa078c16f093603c2297c4b900f914b665085b718e514a64bd85ad0a5a010c024852915462582296c52d04de14a2296c97f03de252400986cd0daa1cbc39f82cd038a06fc10181eb12d60a9437789608a5332942d98ca087bb0f741ad44c586ea1312293c33d0eb500ae01580f881670144059451386aa06fa09fc5bb027d140623d847d0b7d13de2d582d489e716e42da88710b420a42278c3910dbd138e204808489c30cbc01444df89be138452d861714c1138630a861314b9137e5278a4d0c22292a26cc00b001e2f420c2cb29030a15dc03c44d783860a34454832304e91356335849d04c618fc47b44d189d61ca2267c6af04e904d61528134895b17f42ee44a58a0a0212238c24503491116335892b11090c7e26188e30c7604342bb848081930c7c19581890b260322221c2730201094612883b0834b071c00581a4810316f4040429186760a42133c2e704cd07de02781f6827b168409e410789ba041a21fc00d100d056626e815885d70024175443d8a5214ba189c3950625013602a804c869314541a4424d867e1d22034c5ab00d1045e1268116835301540d444378026156221ac013069910be2d989f8885b10441ba430d8af20c32123c397048d0b6e33a86030b6618d416d89f88857198c2b88660805f110c01786b8883b303466080b718fd099e11c8266818f32dc0f78c48806b031c01a440d812202c21ffc56f0ae217b21d2c4370be50aee3578b8c833b345c6ac8ddb012e3872063c08509d60324063823303390a9e35083a48437019c10d84ce8163019c058424985760b9c12482390eae39ac153427b89ae09ea180c57106010fe629f856701090636006818c87eb0ce4138c513010909b6138826d01050f8e28c83be87a30114365405380a607fa1e1c1410f3a12b21e0c60b08b90e762c9839c87572c5c28c83c9078e0fb451243a98682182c2d842818962161209ec3a71126045406481d500710486162835b0a96248409e88a0820f0a042378121020d0e96154868e873b102462b42ed8d7a0bb4518864e8697164c2d084c683cb0d2c0f288de871b0f4c04243718bca19e4239813883ef29041b88e53086a07da1c5c3bf064a01e215fc60b057d0e2623c862886e70fec47942cf859e1ecc402833086db057406b436580a609a219cc45d08b60cde259847501090cc63918082864f14643c840178c0e16e400b431d8b561164259845b0f960b94282838f010906861be81a111bd0c6e1bb80310381096e2da825a863316e448843178b561162097c04f025d0c5620683fe8627246419b83748613152424642fb9d6a03b217bc49910360db444b861513e9096626186a283e700340f98259009e309a0dac5ab038206d40df833903650966006801117ad07ce006801303e639f45fd41f3801a27c460d831306120bdc00682590b6e1b4c4cb8e7f03e6078460582fb012e2fc212cc309062609642348d290f3238e44c0800d18650c4e1898007001a0cfc5f34313861227c412c860f05ee003452382af000e0cfc2d78313184a0cfc234800d183205d461643139cfe05241398b8d100a0c2c17fce7f05fd0c2618982fd8682001a17dc24d02ba0bf449782fb060a051217ec2fd06120512189c00d1861096618982590da60bdc2dd82b1001a001c19f8c29060f083c45d830703850c4e0068007067e30aa17fc2b104a6020a17cc66b15c90bde008800d000e0cfc5ea42f58cd6128c131881883bf077c0d940938c1a024a179c5a11d8509de0ee827685df15b450842eb807e02dc37b86d085cb0d6c1dc8374857f12e414ec45d0537116403c8e8b0ad214f46cf808484f709ec07381068527013c14d428b859e0a2a016c4430059026e385875101350a1e027826884ff16f44f341f783ee0d4428a83c484ef06fc19d83a909aa00dc21f8007013e01dc084426f867e09da12dc8eb11e20e4c19b4225911a22544d5421f848a003c0f788b2842b09b413881e0818b08cc06241b78d5e39dc62b85fb0879065e1ba83770866065a040c0810a9a0cec00381b700f6085210cc54d01b1085616c816a840334fc0278c5a83e334bc137830901f1))) (q (ReplayFast.packedGroup 6 0x1fc26282471156043a016c0c30b5a0c2c40082110ad606e4307802d005e056403fc53d020203fc0ce8325124a1232017c51d08a6036c080402d8372183c03f80c30b5a0c2c40085e704221a2c2b5868501c2089c04182b9143e023c0168091005e0dd40ac819c818b06e42b58a1f06162004108802f06ea067406180bd8b5a0562048c171017a031430b8acd155e2bb40488876818b05c455a8af315c221fc048c279012102f630a8613050621e45678ab115de0246133819504460b9c3b1402d81ba06e4307807f143e1a1408480a1011e030c2d6830b1002179c108856b044e020c15c8111021a0564080819d098a07d42e9802d03c606ac26f80910c22272454b8865081a2a22048c9c510c22a1c048821a811f030c18588010bce0844345856b0d0a089c0418a1f0372147422c84ab105a061c06d80b901f2043404780bd088e03140b280de817b16b405e80571cf20f9205ec165040a0b8a050c30b100208442f381570d0a05c4061868b0ad6089c04182b903722a5454c8a9b14fa29dc13e82e70276028428e87bf01b6272c0c781870b5a089c04182b9021a023c54285c3017a398c433821d018a0cd4527408f8ba6023c1d78e8703c502860dc82270616020c15c86851002084453b827d02761a2c53e82e709b6030c2d6856b01c2287c0888159020206744e584c503ea00b454588670a6202820acc64705dd04ee07080f911f20bbc09d897502360562061c30b100208442b581b90b62056c1a0819d05de04ec28681750c1e030a03fc67d00fe13a407e41758616200410881b90ad6056c2d88341033a0bbc09d811b0d161a140ba8823058e20f20bac2270616020c34281b90ad6056c2d88341100208442f3833f143e05d40bb818c833b03e44b38100831b037c0b4815f0a4505de1a0833f0a7a0f542918101023604ec1248837058e20820bac341067e20bc0ab8833106a05d429e83d50a46040408d813b058e207a0bac835057220c4299869f0ff60d4c55e882b05ba037a0b8c6c30d7e1b045794157884a108c2138a83005e218a07fc4e501fd04260848a8d15221844549410982ae042457341578c2a185c57541098c262ba2077c6050d4218da073c00b0b89036e2bc830d04222842057c19d1b7902a66a38d011b46025c6fb4069891e2dc2014c02918f9018624788de806f079c71e40298052018464b40298212327c06d80af0026322c2da8ca1005200044948bd7048a067c01b874d0f761d4c3ce860f0152313c4ee810d028e117c2268619091e01a465340a98b5a036c01480af000224a45eb80070212327c0098c8b0b6a32840cf80370ea61e743a78eb509aa329c07780a901cd03be247849b1232324a054c1d901c216b400385b50c1e16ac226845f028e040c01881ad01de0d6c12e81c308561c1c33082e506ea02a42f583e88213036c0578013191600a4000892917ae067c01b874f1d6a183c2d685ab1cc211ec22c81bb091e313c00380e703b2051c018835b0776325a073c1bf0382245404f40db806e1d4c2d68a75000d00de0148e4712de31cc11f825d038207440f985ad000e00dc0d240298a7600a465240618b560a7c1528c5f195201540eb851f1d121a4c0a582e10a9601841f540af92de31cc2d681f302e226c40e880070382027c12e8303134a09d40578c9f0a5e324c06d8755047e0a9418d40db92de14b42d5878911be123c22e8c970a3232a2057c96f18e605c4627809718be1bbc64b4037815e255c652852d12de00dc64f815708d2324c4968003007a27c201bc0af011a291c296896f18e600f436680030bf2390c3c480db069a28041bd837d17ae324c11d89b103a2042401b40db92de14b42d5845f08b2123c46f809b1926098c2978ca6815f14b44b78c730b56313c0b880db193e08a41be80af08be116424781e481b725bc639852d02e2255c652846901ce324c4a6837d0efa189400183ed007a036a073c96f18e6039c0b8c5ad03e6001c08689b103a2027a073c96f12ae268465240db869e325a057c34d0efa325c242817118bd00a64ab80130c1e02bc5eb852900520e1c649817501ce071c0c683d0805305d406d860f015e2f5c0738529070e255c0e380130b5605dc64f8459091e236c0fc877f01a6390c0148bbf0a62041a0bbc60f015e2f5c29480db189e0e1c4ab80130b7605dc46d87ef0efe1e147218e510a922efa0bbc5ab091e12646538273112220145bc866282eb183c0578bd712ae036c6278529070e16cc1a1845f090611f464f8347091e32240348c9302ea329a06dc60f0a5202bc5eb838712ae16cc1a180db08be05cc3bc8e39090611f464f898119263224247834681b7183c0578bd701ce0904294838712ae071c009822d192614e43bf80d31c861ee40148bbf0b96040c1e4866901b60b2c17081770a9e075c64b45398c1e02bc5eb85290b56236c4c0848f0a7115262a88450845b08b41e8cca303fe325a116c60f015e2f5c0738529070e255c0e38013031b00f412081158d9a034c31740af92ae004c2dd85b3031a324c63e80af13e200f411d86db0d9a000c39a87531c8624b4375834d193e09041bd87cb0a021e4406f822d06e902be0c68c9313e200f422f8957002604540e280af038206fc12e8203013e043462786d107a20c6e0268c5e822b063464989f1007a31f44ab80130a92) (q (ReplayFast.packedGroup 6 0x3f60c78376813717fc04d85f881f303e45e380fc832f065c0bc41ff81fa071431641f7893222f20fac5b906760434003848b06c2204406e82d900f5079e19d875883cb1f1449e41df89320e143e288da839b0dfc21a41bb821a051a0dbc47b037503d625c84b3094e16e423c80f5017a02120d8c60705361cea09fc341027d063e0c78374835b12ec14d8a70835716cc0ad40a78986238c18f80a70c750696042831507320dd20cec33b0a2a142c0658e4f06b5032e1d380ca83331abc14284ef02b105ae1e28e8913c101ee2a6807b02d5065616980d6831f129c155418d83de31f20bbc45302f5050e24080fa81470c140a180a282eb36ec0b8c2a51aad056632f898b0ccd055e0f183211425042e1df83fd09c5041608589190806041203fc47b02ae0d6c1ca807e820b0fec1b7833306b501fe082847b096612ec1ad8361071e0dbc2d5833900fe02120abc47b062e0d82016c1050059039628280e4820b11cc1c887cb06b100b61b981050122100c016415586ee049e093843b06a20e4413884568277042423d853f0ad20552093c53f0a8a115a087c4f502f5042623d845681a3042425984a701120fec1b7833701220342084c4b3094e0224082c37301220efa07fcc9f03de360203fc54300fd03d62dc8607052e15041c440f3872a03bc47a835b0ef616ac3ed40cd88ea033423a88c0817b0e3c05e835881df0e3c05e835a81cf0b54180890881b7202c06f40cb87460212062c08908ea0f8c2ab835c80cf0e4c18c403180ce00c2061c5b903ed02f621988f281130f5c1c6406b89f21fa2029c60d0a0e243a018c4b9060100b60728084803b014c202801d00ce01ac070837504b201e4260821706f600c42478237088202c404485c1108617342ea80a1005a376421b81fb195210c46718d8d18760d1c05b82c908d2217c37886e70049022630080f318ad01ae10b801d00d602f46ec84050d460dd404483be817b13e40358067003a101402980bd0d46123c0618103018a042c69e8451198a33f43cc816f05f5031600e80bd00ce112435185670a4a14f42a1840500fd030e05e8067089200742b385250a863a3203fc0df00fe0362035c06b017b01540ff406b803a01ac6ab409b88be026a035c01d00ce01ac0088c53012e320a035c067080a01ac35183bf09f2123c40b406b809210141e4806a8163176411a40a183660b5c0174067803a019c0508e1a8063007420285f10bda00c408240a18162101403c8375094e028404840b1880a1f041e383bf007a013c1e4837506f602c45138c5e8163014c00e8405077e0f241ba837b016200444a38ce281630f1c0278ca88143164c00e8405088217c42f6807909720412048c50f0949019e0338091019610141ba81ff0d460c740448360812300746ec4089805a04c42b8839c80cf386c00ec40500ce014c1ba83bf0a16145435184e7010a11042f686b30be200741c7839707c60d9c264812b178e0cfc34480890b61023e047800f00122fda047cc6b00162f4a044c20b0532020c12982570c6606c2033c26f00cd01fe14a857c80cf019c03f801d080a04ac351808f101e08640bd406780fe0f2400e840502560cfc1ba81ff00f213042578089042e07d421d803d011e04c42a6854b076a036447d80f500ce0b3c348406781b20a541ba8079095e0ed41bd86b301221a4c2d5806704a600bc0ef808280cf02840338d66814310dc48140918d6619fa03fc4051086085c1ba86a309ce10ec1ca808f105a01fc042854d036e036408684c880ff163c1f5401d880a01fc194809101ba037c09382d305c205a400e837503ea10ec34886b1010902261ba80790982022200ec405024e0efc28a83750d460214220839906ce17c42f68e75051e1a2400e81c081230ca4195840502560cfc22f8a0f05260dd40ff86a3012200f4247808f07c60efc1c584f90a7a0e3c1cc8367091a229430787dd01de078c0e0825d014202c46cb8d6109b204da058c9651c9a0a9469a40a183fe00f4202837506f607cc3b3408f86ea0d44047407f80fe10141ba80a106e60d441c540a180fe1014507829301221a8c1ba812b0d560cfc04783e3077e0e2c28a853d06ce196424687dd021d023e1ba843b011d0246202802d123a0e2c047c54507d501fe202812b01ba037c093829302d63a642a683be80cf30546ea8d3501ce366a018c3ff0d4500be24b81fd046217c2016c40511e100860e681cf0b760ac412a8082803b00bc04780c30b5a0c2c400821102b20314017802d018616b418588010bce0844345856b0d0a06e4070822701060ae450f80f902020674010836306ea07d416585d30062043c0cf819901be06ac69d8165083e0074033807f01422a4a03fc6990fe61fec3c98353017a292455e8a8e80cf21344e189ad00ce00a200ec171057201fc141824b0eae1d7475386210f261bb41a987f9012202c400e80db04ce276c4e889d30a621a7a06dc9e9157a26ba00ec2b9017a036c13382f1003a088c34340db94a22af455540b1816202f4434826710dd02f62b183f281632144133884e8123063c0ca858107e6215a03fc09110ba063c03f4091883a024411c8aad14a62aa444580b1156502464f5801d158e2b042068a5880ff217c4368875061e21f2017c0c306162004108856b143e06e429e802f017a03e408080ff033a) (ReplayFast.packedGroup 6 0x5ea068c4a70b56034204ec063003a015404e40f382321664276817a81b3018c00e8dd281a3018c13780d1121e02141fd837508760efa068c50502ed028e4d28e748063028c031801d089200c2051c8ab0009018e667800500c6049c03f40639c0e001403185b70125018e05182bf00c63842051c0a300c6001430680f3035a37246fe8d071b4e01d461680471202280438e845f13fa116c6a384f90269028e03182bf1c11018e03180d1000a0cf468484bb030e0ddc74589e7076a275427684f508ae03ec051800681a3190400280d101c201d46d4826301b2123c250837706f6372c0f98dff008e2cf40d88a0b1756383c3e387e30cd611142e3864d04420bb206ccdcb03e637fc1318b3d1c1e1f8c44240d1827e0012031c005012606b4306864100ea0a742478da31a02067c4a281f3060a351c4fe845f167a1df44be8173184d00160318005017b007466e400580c6001466880e919ad018e002802d00c602f415f8e10817b078c0024063800a018c016c0d1017a00b203cc079077227c205ec37700f2100c098406380c60364002812709e205542d580bc81b3018c70581830009018e6a38641000a018c6d482b5054a049c03381851a12383c278825b02de19e46ff866b13d5018e00280e91c01014e00e8e2a800b014c002801b803a368a002c053000a0074667400580a6007400d800519e600740d68d7e800b014c00d8063003a00140d68e06800b011c00e8d0902fa341410d800480c7006c029801d1a8e018c022801d043603640d68d0080c700740028d0900c630ba06cc01d1a12063c7074005803a06b40028be680c703dc067401b857a014c00e80631afe00746b2860d0a3a27f400d845f1afa011c1638b3d14161df414f834d0d260dec2a380d8858f269c17442ad8fae0ba2031c2bd00a60afc156801d1c0e007470289bb091e1474131860d067a001c01e86db14161f8414f8062857b014c00e82bd1a8e00746b28d7f003a024c03e852f091e35f41318a03000a07ca15ec053003a351c02982ad057e0af402286db0ea6007450188e5091e01f414e80930c0e383a15ec0450bf21c7c00e8263026a171427c87911c190ab600e80130016372c0028c12813b146c52282ad1d12100c04e854d057a02142538456814b146c3c8405380a636fc16e82c7067a0bec67b84bb1d16033c0038403077a029423b82bc85f70b7416380530dde09bc68c8d5b195a063c152800f03de047471942dd858e014c19e82bf0dde001c01e8d8f1bbe38d46ad8013054a282a163ce0b00a7014c224882d08fa0bea073c5190c1a112419e815b0a5e2dc441682dd0c3a0bea029c33d000e183414e82bf058e015c0be80530a3a12cc30680e685d325cc643800f1ac90b9650188b70df1055e402815703810b1e1438e00827735a40058c1681ef03dc163407580ea0b9203fc13b00fd01d64f381d11362291c0e0830304ea2a744d2807485cb074412f89b113e60702079c60d067a0e6c049860d097203cc18041898106082c2894155924a0ba207bc0f70aee1b5c0c4407f8b7a0334278807e827716f405e40d986ee0dd42538314810313d40a1407f9cfe11ec03f8e750102036205ec31308f601fc1728e83017a14840aa40e98126249403e813b01d10c161318a028603182c0cc8458800b014c00289f085f7007401840c588e60312172c59905c9042e239810a833318240cc42f1802212420edc1db0cf104ee239833681cb0f5c072408f886e023a07ec4a701f9049e25d8377024e04ea174c3f50a120ce2093c4bb024e01fa0edc67d123e076c0e042e783de0472172c1610f190b8e1a08e3a842f085c06040a7814e27c2170c2411d0903f625980fc85bf151c16ec68d06021a4a08ec24502390b6653189330ee908ae120822a8557182435782df05550b561bf800b00061fbc3be848f13820732167c00b184d0ae635783a50bdd0016306800483c711ec0f14005800a1f2c30682b90009066e195819b0d550b1e25d863a857301f425981a485630cec2c2805d05220bcc27942ab8d5e18241f0868f0a821a9214dc0131b890a6602a8d22852f16d42c2429580aa39e2149c5651acd09f613e8bfe8507003413c427d801231d213cc37f087e2adc4fd427187da157206dc45f0896036a133c63110e1096628c89ce84ab1e7c3c4824b945a238449e42498ae20b52123cb71105a123c22f88150e6e0fb41e483e2820b0ee4082423b801e324a08ec5f7034d022e1ec8a41023a16d4045835c846f091471e40e383da212a018c82d16e2183428c80e3096600c211ac01d1c2900c607385470d2600c4346410b86ae11d408541e381de03a2065c9a503c502e6304847b08b2398425a84a90a0e02e406583dc82cb0cec4568280822316e4162848b1cf207d41b0843b07661664088848702f6059403d40f5893204da033c06701e908c622f89dd037508b633581c70b9508a6335864a835b18340d642278db61c52111c98119d9087610488fc8437091400588ef0e2907760ee8b6d0bc60e7c42185b30bd2177a058c42d13be02c437a42198b9e17ba10bc48f11b504a60ee81288357181c0d542059a5a33bc0d8c263119903f6042839701f903ce22c86270509033603f847b0626246407780f30f9612cc1fc80cd010904ee03f833b097604ec06740f581ea0ba20c7c4bb0361)))) (q (q (ReplayFast.packedGroup 6 0x2c45683f70dd503ce0798c26826303cc00e826f04b622b414a812d04ba051413e800b0261051600e825b025a0974456826f008e04d436d85891a4904d60238131043623bc3a9823f054a3562098cc3d043e2f62096c157038504a6009800b1821049e01f896c820b00146098c230dc230aa079c0f300cd03ee12b890a8107181410980830386095c3508195124501be22f80df01ba053c081806f068a0092059c1c7004d02b619782f0807703ec01d8031015a0d9470040ad8682084437a86af024e22ea025c52b06d100ee36c8da3006204b437a81c5176a097401d86d9068204a41228743001e001c0258c96807700ec36c8e02807702cc01d80fb015a368a01dc0fb015a03e40098031068204141088bb50dea23ec146825d038a22ec3a182410f221a1401d410581f602b470040f9915a3712059c0fb1aee02b61938031806202c42c18e00815738fc45c4051801e002c5ea40318db237dc01886d91b4500c601886d91bc500c609486d901f604b41088bb50dea0a340188e8f0bde1abc45d85f316da049c2eb8413050a0a3c29384e501f2051a018c0511a8e2ed412e821100622db445d86a7054a381411f84990c8900c60288d47176a097401882a5184e249c11f4051820a0144108828d0dea02ac11980ad028a02cc5b6830702be0622059c211051a014437a80ab046602b40a2815d016504b636c8e00820b084408241298db235da093c2190b0904660018534821f12643e441099bb60b9c646410582fe060207ec45f039903ee36c8e068073269439181d900720ec427681c880670d5401940b380a202cc0558597037d03e652a821d0d8e0b6c04140f7893207dc46d8dd081e70e541ba810513e100ce01989a5010503be131894a819709cc0a48891100a032c07c40d1897a052406882ef088503a6247845f03f1039e101812c81cb09cc0ff889081c304ac0eb80d987da0f2446440d1897a0f02051c00900f9024623d80e50dde16d413b80910582394c051817a8123243416083a101ca021404884b70211027619f8aa281370cfc3a3407f8916394a03ec3850fdd01e622f882c80cf019c6d14075821a257c03c837480cf019c6a3807700ea279c1bd833d033e2a8c03e800700a201fc04d8011199e260c5358b3d0ef9026e0cf894480ff00a44f34075867a2a8c03a40798872286a03bc079068601dc03c8395058a39e401e807f001e02061fb822680ff01e40338d47067a2a8c014831280f301f404e807900fe35f419e85851afd01fe03f833d0dc2381404085851c1d020619e874880ff37242078dca80f3027403e80671a8e034419e800500f22a8c6378043055a07746ba809b00fe064c08680810c1e0f0c06c87d905c103460338d4713e200f419e8dc5002601f4370809d1c0216c4701860501360344684409b84c6127404d409d80fa019c6a38dc513e225c419e8aa305d2275c0d4809d08be209206cc0dd0612035a068c9dd021a1b5c0c4815f04ae035a067c16101bd02761288e01060e062412b815f01bd01d61ba89b103a2285a01ac4eb0b3200d2033cda300ce0e5403a842d1c0101de4a2831280eb019c1ca811b067a01dc189891906ea12fc003805700ea29fc7008e07124a0cb43d5407780ce046c03e8395067a0c4c1bb83750b56123c2b780071c02381c02b892500ea0cb422f8a7f0d261a34226829f143e1e7c0e18755113101d62b7839501de0d6c20c83df00ee134418a40679b46019c6e2807501390336461823c813b279c6bb4081867a16c44f38d7f0c0a35ea03fc9e719e501d603e80751c0e0cf42d886051c0501e64f38d6480eb004c1e187530b29019e700807f00fa251404b806713ba1b5c0c48995023601d403c8a4680eb01fc6bb4067932a046c679807500ce291a03fcdc51c02067c4b8811b000a02a42df89dd0dae0624195819312e2381c30082a1034a05a4244830701be094412b818880fb00146fb406783a223140e0826d00ae0854033407980ae0784033c25311a900b602b8006800b00b425d8005080e019c002802d09760de47054067835a00b615f802c80c7014c703403b8c0e11f440682ca806301246a3402d807600c4031802c806300142088bb501d2084429b85f2805b00ec00284f100ce028c016807f02ce02ec0184067805a033201dc005016201e46d280791a0601f403c80810076046c0338e0a807701e46e38e090ec2076c04e80791a8e30a41528049119e00ea04ec971025102060d5807d800a160c00284291c0101e62c1800480cf039c30680051a8e26ec28e89fd05be03f2031c4f100ce076c2da839308ca12b2018c4d70f9a082410683310d5500160028063003a039c672400580c600b403e803100c600140688081097601e2040c09d19e101e60c380791d16033c41389e7148a0202068c11b006201f4031801d000a346425d81871d16033c41389e701030abc1da8403010101f615f80e10062027403e8d5f000a038403a8063003a027403e8ddd055e09bc068837719121664276810e81a307cc242877d01c2123c25382e501460fb407b407d81c202740028075055e018c13780d100fa0ddc6448e7f01e5034600280e1055e018c137807501b207cc4f8803d013a1f9c00e848f094e028c06880fb02b6115406e8241040903ee0f982e5090a0fb43be80f786ea34ec1bd859b139a) (q (ReplayFast.packedGroup 6 0x30e6d880a71b65030612c8c0e80ff0124000801b00fe03046608cbd12c6010465d40c1800201fc00d80c11b5501b636686f301a602dc0f7896900da08ac01240c1890a1df46058d9b020e36da045c37f008101fe0008cbf000236ac00d8c0b090a1e7c3c48049067e022c02780a91b72063403f40a98932092c03e898e8117006c6058049090a0cfc29a8db900fe06340458a4104e236ba03fc049015636bc14b8dba80df0e14116406b905a03a45b8406186fe1e243be8889156e29ba020c6cf14d50006000804100162fc2000c041059e0004005800f0026018409d85b900fe2f5a030cc1501862f5a000c00b001e004c0008c15054a2f5c61b8c35009e0f647238631078a1d4c11784f90e42202a020c04119620104667804100c201ac037801b064e012430382d517c901be1938017198901ae03080410036338c19f897700d60d0c748878917c6336407b809719c20414657406b915a330a030c041054a01242e286db00ee09bc6254041803601046a3806100de01ac0228079984e181c16a406f8082351c030806b146e0a943a984850efa1e246fb801b047a090461381cd03ee117c05480cb1c0901ae07c8e0680c301046a38a370ea60a941fb823c8083006c020806100de01aa038c33f0b6101be1b18b3d0efa01bc6ab8977039601e421a406f864e005c69e406b80c2010400d806b008e2cf42fc877d0ea201bc01bc245006e391a037cbf3039a117c4168d5c80d72fc469a80470d9a1cbc03580a71aba0914494847112d2353c045847e80d7011c6ac8245006e24a2030c04100360184037806b090a1df40e6845f105a1124022843f090a1df40e6853106fe17143c4888906d62f2c5e483f107de102a037c4850f120cfc03786070b62085c4a0406f8b8a01bc6ea80a71c5d01be2e28e2680c31714242878900de042c30385c5067e16c42948061018101be61b8017182901ae303804505a901060768d49003601c40768bf1008e1b3439785f90ea22cf43be8789067e04441bf843f03ee29ac1e486eb00de010467681051aa9010624d82b300d60102037c241167a1df40e680470d9a1bcc36886f104de318c05b806e8223011c59e87c70f12086c69c81111a660e140e3893d024504464bb8d3c820f11a40e640ed8036011436886f1146e1d4c242877d0f1201c407681110b8a0a946e6837f039a10fc44487ef0a620fc41f784d30f8611bc3d087a70f5e1e3c1e780b7004a13fc4c98106822301142fc871f146e1d4c242877d054a08f41208077022204561378c8a82230dfc0e680db0fdd03b651b8045054a01dc1378bd680e3006c07681150222122c2dc8e5306c20f2420b807118bd044608882451aa504562428a370f120454162848b0b720dec7298361079204a407f8071193d04a6022893d054a01dc02e8ca6822b04542e28e16822b28dc3a984850f8e011419f85c5054a08fc12e8077022a07040e281230a5216c471686091c5d048e1c285cb09c21e0414441158a6a013c6524111808e089a076c33f01da2fb402385f90da21b343a88e390e5e1cac5f982c50b721d241bd893d17e903b60858c31058a0dec3078a370ea612143c4834306c624f43e1824301aa2fa408881e712ee310a06ac0450bf21c2c0b782b301da0352085ca37008a17141378bdb02130a9403b40ed893613ec09180ec80a714a40a98052819710bc06541058eb2032a029cdd10aba305200dc01b00a637c2079c4f5076502b601f800f0159039e5518c4c80a7006c703801b00a5009e01f8026803f22b403a401b8036007c6d0401b803e006c00f8db481af00e41838188817b181415340758d5e182419d88e702ca0ac42d88829069613dc43882f31d3d007e00f80751bc5007e03a8cc900ea007c6b540838c120aea00fc075003e020c19f89770c0a16c46f380af8a0220b2053c0930a32042c416401f808e0cfc03a80830c0a25dc057826f115a02f42d88307003e1bbc6a1401f814e007c15288b10052370c1208077012e1e7467f8039021a062406e80d70656117c1698931076d02f603a8dea815f1814307833f115a16c40578a43192502be09480470a52370c0568c1a804f02dc01340a78026003c642408380ea09bc023833f000e015404182011a8a003c0f782368107020c11d85c481070a940238c95001e1b6c03bc1ef0e6a1d043a982cd03d608fc0e280e680eb01d466780bd00eb001407980751bee03cc03a8d7701e601d403b833d0106309c47d804711de1d4c39a800b0dd609040058047000637140538df8810701dc04140a7925a071c1c3845f0229020e02381050436380a03ac075003a001470a4075803a361c00e812d00ea1bbc6a886ef04de00746e980971a1e27c408689dd014e07c4041832b03aa027c2894075825a09bc00e80750dc23234007821f0212097414f82a503861e5469b81250a3e015415b814c80eb09bc00e80051bb632ac0f789f100aa02bc08689dd00ea066c0a3837b12b2117c0e283ac8263147c0eb80550622052a096c0470262086c0968977003a389a096c047026223bc3a9801d025a097411f829f054a04d4302826f008e23bc39a81450a3e01540b58692828b106c45c8d4c826b09bc02388ef0ea608fc14f821b003a04d428f812b00aa05341f6816d05d632aa098c01d186903ce0988d7701e6011c47787530e6a) (ReplayFast.packedGroup 6 0x4c016800f009a001a009c00b00260144137800f0052024a009c01300160146137800f1951004e19f800b001e004c2c2826f0051004e3778012806f013c1a483c5078e10241304013801600dc137800f0026322a01bc001001609dc13788ad001e00dc62789dd194e328462f8ca503760a94122866b08be033201bcca7193e328426a8ca4801700dc0058ce2806f002c65f800b006e333c137851904d2031c65882a5023a1e4466f4037801600dc3778cce806f002c65f800b19c6006c000800b006e333c66c8cb104de025c024805112ee031c15288b1195e336c624824106fa01dc0a0810d18e20d32028c26f018e0a9408e8cde806f002c01b8cc2801701440058da3008e2cf436d87e30e6a1d046da80ab18fa063416681c5037e0704101825d03d636ec14f860d0a321a5448283e10d4e123c3288db880a3002c00d803700a2371402386db0e6a1d4c3958e07012614a42e0837d0b7e10043f740518016014401e82fc80a3000400586db0e6a1d043a980510e5609bc030802900da3292030c6ef04de0bf40f782cd038a06fc0e082030606027c0f589a5021a0a7c0b8808704e901463778d510b8a38ac1938e268017002c01b801b1b4636ac0238d9b04de1b6c00186d10e6a1d043f087890f3e3ad45c58c7d031a0b346dd81c5037e0704101825d03d60a7c0988d2b01e20a8c67c88911b72126407a89f7145a194427e84fb07de118446e400b803600dc000800b1bee011c70086db0e6a1d4c37582410e56000c3cf8e071b8a01446a38e0300de018464b406f8c0a1f8439a82cd00ee071414f8239037e0704087820b1c0a09b435780bc80c30db416c89a505521ecc0c44051812e380c68086d7021a2774152818900ee03ec64b400b808e002c0288001067e006c01b83630db61cd43a98e1b0e56385c47d860504de0c1c07f81a3038a06fc0e0820b04ba08fc14f80d700722564350810d099e1a3a028c6ef0036000401b80470db61cd43a9872b00061e2419f805104de01bc654802900c23292037c0070e6a0b3403b81c5054a05c40df8d5311f6027c6a5810d0445014636d8e7d009e34d40848c8a80171bbc01b801b1c2a011c36d87350ea638ac0288e1f12ee002a028cdd31aa21b3472185f90e3e1b6c3a9873506fa1fbc1a686eb04820a9406d4037806e014465f405d88ea14645b8824901890156001825480a300dc6d1829500a200dc6d14051806e01446da80a71b75014601b8051115a36ea028c0371b4600dc0008055003636ac6dd826f008e09dc1b1800300ba01bc01ac6af00a20e742cc85a1074e00d427b8199033901be36d87351b7606346dc81a70482012a02ecdbb0676161412a8db880ab36d401bc03700ba015466780a719c5017602a803700ba005c023808080bb01fc023805c80db181c038405d814e1b6c39a87530e5638ba02ac0371c020964715403780aa00dc14a8cce80ab00dc02a826f199d015601b8cb1018e0a9408e8ce3115a337a01bc037115e00dc1378d47146e1cd43a986eb07ee22b47034037806e000414a80470db61cd43a986eb04820fdc162848b05860e8c06783e6805b0cec0164037806e049c36d873501fe069c12280791c2d00de01b80010676006c0168277008e1b6c39a87530dd6090c120872b027a0d8c1838055082e068c0e281c1037e082c4ac8113021a09d402e80511ab9015613b86db0ea61cd439580030686005406a805503ea16e412682551a25015636d87530e6a1cac71786db0ea61cd43958363009638b4028c16505220d2c263856f138d012e001879f0f1203d424c853504aa11344fb893d09f216ac22f83ed06f60efc09080df0d260b4c03d40379c2a000400d80470db61cd43a98d510dd6090c3958343002a002c06a81f5115a3462005c72b1c4d000601b800b002600040258c13013a023a025c33b006e00040258aa300a1014e24d8906806f000401b86ef1b4500de02980370002006c0368ccf00de2f9402a833f198a09e402180e680df25dc09581d707da0f2466d8881198501b601b8053115a338a029c03700a6000400d8017014a05f402386071b960b546174053803600dc000806f00a50186302807080a7014c7038053167a015461d80611bb1014e0238b3d0efa014c6e28c27087e0dfc0e683c908be01b464b8a6301c6200a029c6050c1e01544bb812b07da014c038406f803600dc000806f00f322b470d406f967a22b470385b900aa093429a8e30806f00dc0258cce806f011c36d8753006e012c701406981b22912025c6ef00030004025800b1815012e0008d2b000232fc03780010036012c0348017009201e46cd40698096006c037800100fe02446dd804912ee0d8c29580690fdd02462428789181e0d8c4bb8c09087a01a41b5407f8c0e026a025c0011b4600046dd801b000201bc03f8c0b090a1e244bb833f06c6012c1f680910e92366c6da8daf04ce02b401440919b7203dc6d5407f981612143cf8789009201744568dad01523702037c06f0002368a037c001197e01fc000801b00de302c04880ab850e36ea048c4850efa01240558d9d19060dfc04881cc8157366c07e882c8123117c03640878a320f82037c01b00fe00040608091009236dc03780ab018501be24287c7009207b40f7806f009e0f640438daf016a0e14059406f98f600a403783a91901))) (q (q (ReplayFast.packedGroup 6 0xdec0138ca280471bbc0da8023028500861bf806a80171834008800d075600f4005401b805a38040108ccf0dea074c6fc8e071c02008466782110dea074c45d86af1c0a1a9c00880b11bc62ed412e8385003637dc24c893d0fbe194200dce071c02008466780b11bc6024c30682e3017616f40148d4700363712010c08d1c0e000401280211bc622ac4f8804d1a8e380c0128c971c02023400080211bc600e4462800500de004402482ff0b7a371401dc00d137d00e61078939060d00860468001005600946d18e010022381c1b18047192e00ec7028021041e1b5c35985f31a020fb4251888d102a08943c1801903d20262010ce051b4600841578df8804300847018ba3174e381c00883850062340401c81c503ca37dc04989a7128a016c6a340398022070412e826b03c201b40d78945048200e201dc001055e1fd40108051041600ec00081cf00c100ee15787f500421b143578609010607840d7828b133d00862dd824f004201b201cc00d119900c61c282f4804b00fc0088009011a0004703802500623712012ce07011a00fc0088009000200946f1800500de22ac4df8e02804b00fc0088009000600441bf80251a8e00fc00480591c02023401580011c0e1e24444836b07da123c4dd8df70082009c4c1803a804b004405b803f00120164046811b00ae368c24282c90db61e243be86f10ea600e46e289f11bc60dfc21f88890fde00941a683cd07960fc45d38ba309ba0a943da823f0e2609ea01cc03f0022002404680011c0e00c619d85bd012616146fb8e0500aa378c1ed819706f600d2008c03900621b64000804503a2279c13f81c1148e376412e826f0dde00f46548d571b7600444de4045987600c601c80670002011400e80311836017c61880930c1a09a414385bd0b6e2fc45eb8c15003630ca02fc039008a00740188c1b00ce000403c8013003a0cfc00085bd0b0a1124017805d025e00cc3ee8c3717c62f5c61c8c33008e126433588d300aa0f4c0448e7f0666064409c887b06f624d4079805f03ca266406e8a5f038a03ac0df40798072011400e803118360cfc03380010fba000403c8c37182a1df40f9894d055e30ca03ccbe3182a07cc59e40318072019c000804504de00c403c404580ce000401c833f186a07440da8045148e16c2022c0011b6a074419f803d009e328c02285bd136207046e98125092e0974008899111a90116018800103a216145dc8a39023e07f40de8323008a09d2033c6d90071001e24c80070bfe1fbc09b881508c6119c1c085550a0500e6613802d1c02381c033827f040e00e403cc9e71362083c2dd81d1038224dc0c4825311aa078416886b7055609d2003c499090a1fbc40a81370bfe1f8c1c083f109f6001a017c6b10739004e2de812f03a6265c16b802f0812004a02dc00d0cd60df40248e9100fa27ec21f877d0f8e124c24f842102e6171c4c6846b04421f4402d40178b7a005a031c0631be101de2c28dd680eb01240238cb080bb38dc1ea8138802f005c306805d105901a603487c08047040c011407388be280200dc011003501be11a8df680db07840d940618372020a028c6af0c120ae42f982f3082a15bc0ac404b8b7a196a022c6b7036500ee0e280a0806b07140134013802605e43fb83a10665009e00480268067145c000403184be0002016c03b000100ae0cf8000803f00c4000401b92b6007a009c3d307ae0ccc05f80848017000c00f4007870608a423640018002358c0008cb7000236340008d770036000400580130126001c143804700560a4c123402b8b822272009c001002635da00fc77d0f120682009c00b015e024a005c01b0002001c0058d771ace360419f8265002600441378c728027348c4bb8045012e28dc24287530056004c4db87d28027004c00f402b92ee0cfc6c3828119e9007e601808b1b21004e3cf878903ee12644418c008017002c009400f854a04cc32e823c80171bbc00d80011b0e0c1c0038d23008e359c6c28d8106fa025c1378cf50526240c4fd87ef07920fb4247849902c6110c6c5400780023634000801f000235dc19d8265000e09dc00d800106c6361c007826f060e22b400589dd03120cac6c5810d028e256422f81c51b0236246c28499145a07943cc837b0c72257c44280c904ba00aa005c00704ee006c00083631b0e003c1378047060e3a540058cf51a46361c3ea820b04060d8c26581fb02de00b43848e6f012a02d4019832904ea1b2463c8d8300be26d2005c6d100063ad467a802d1a42002c693402d81de362a007c26f115a09dc01a865a800f003c0038001003f361c0538d76800f001c1378013800235da003c0070002004c0048c72802700045fe4007800e003e0008d8c800f006c0008d8706c622b40038d7318de00fc00780751af9003e1a1894500a9001e00d8001008e360400382951a45002e14c8534800f361c36d875302360a9411e823f0482097402581c1100a362c32d8b790e2d0006000800b001e31f41378da28003002c009829b0026381c00380130002006c1b1801f0126291c0c18056803f183417e801708f6398405c81b71236144403984cc800f001c0098e06800f002c009829b00360d8c009802d115a001c00f800104ee0cec6fb8aa31a8e38141528df907ee380c26a866b1a0208c4066402d80263802003c00b0676) (ReplayFast.packedGroup 5 0x16f42c280131c3236ac0188e12801f005c00d86d9003a00540038bb3175e33646858011000a3734006837f01c235242428a37128e0a0c2fc89fb0fde1df43a980230e3e0fbc1a683cd08be36ac24a800e802b007400d86d9000200140088047008601d462480e1025e330a003c01b00161b64000833f003a1f7400b802b002200141b18015000e007c00680090042126c227870d003237546458cc3006e00942db889d075e0e14474877709f2117c2bf81170996375c33d82f8804b0cfc03b8d9b04c603bc17b818b1a69006600d800b0db20004010801100120cfc00e87dd002e00141b1812f0b7a31246528585006639fc00c80130996329c33d8ca10cd621ea010c0110012003400d8c4f025e33ea00fc01b000a00440038053003a1b64000828302320082003c01b0db200041578023003e001c657402380361b64000801d055e013c19f87dd000a00446508c4f005231f465285850062329a003c01b0db2000400e82af067e1f74008800500121b34721801f1a222d5c6868b5b129a001c010ccfb0096344a00fc011000a00242fc8e5109361e0469480a306f60dfc22f835f1ba1007600d800b0db2000400b8e1b003a37641378ca9000a00441bf800d19c6011c02089fb004e38bc1f681c50b76028200ec01b0db2338c0008005002204bc2de82af195201c471281b5070a00d200bc01b00161b640008011027e007400b812f0b7a38bc6718ca9075200cc05b80131c620dc4712866b0dde05d415a8874803b006c36c8011000a00746ec8ce3001a0dfc03480471aae007c68a8e910f121df43f78151069a123c0328e30803f0074002801b002237640348d570db200345e28bc1000204fc71780d11b7638c43b2805b04821b4c712401d80361b640028011005a024c134828700ea00a45b8848f003a028c6e8401d8036004400480210009002e002801b1c5600740168e1f04b2002c6e9401d803638ac0088005067e385400f801d1ba604bc2de8ca30b0a002402180551c51007600d8e2b00220014006837f01c2354402487ef0d9a1e04247849901a6343c0728e28800b006c19f801100c600746f5800500de160c00f8cdd0fba00940238e270076374a00ec01b003a00e46f38063067e1b6400087dd1bda0044664803d1b8604bc2de8c9300e216140198009016e0b240098def0de237a4017866b00ba39fc33d887b093a008c67f403d8036007401c8de700c60cfc36c80010fba37b46648047002200340208387055e37a201cc01b003a018c36c8cc9008e0004008802d002e14643068de91b8601cc22d402d86ca0abc000402599ba001400d8011003e0f6c0cb826f038a)) (q (ReplayFast.packedGroup 3 0x2465281df194100366708e23194e0e14013400380360044001800d00120452001c01b0db20004008800500060e141bf82af1ba1000e002801500061e243668e4301a6003c003801b00161b64000833f003a1f743f7893d091e004c6eb84b100ed004e007800700361b64000833f003a1f740088a6b01ca38b2007c00b003a001c36b8015002e006c36c8011000a33646d5800f1b9a00341bf80e11a9228dc152843f13f61fbc3a9823f07920fb4247825d02c60402007c6d919b2000409785bd055e327c0388e13001202dc0da8385107d001e00a801b00161b64000833f003a1f7400b80050022001c6858e17001e) (ReplayFast.packedGroup 1 0xb0022001400d833f0db2000400e87dd002a001c0078003025e16f40b282af00e206d40e2800d00aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25663 : (runProg 6 (evenMask 217) (s25663,get4 s25663 0) p25663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 60] [63] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h83 h85 h89 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s25663 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1147 u118 118),Z5280,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2010,Z6803,Z2010,Z2010⟩,⟨(R Z2892 u118 118),(R (R (R (R Z7808 u37 37) u54 54) u55 55) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z293,Z4904,Z293,Z293⟩,⟨(R u32 Z1425 32),Z5611,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2177 74),(R Z6990 u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3103⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4994,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1602 96),(R Z5986 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2318 u61 61),(R (R (R Z7372 u37 37) u54 54) u118 118),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3395⟩,⟨⟨Z764,Z5141,Z764,Z764⟩,⟨Z1824,(R Z6494 u89 89),Z1824,Z1824⟩,⟨(R u48 Z2460 48),(R (R Z7547 u54 54) u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3644⟩⟩,⟨⟨⟨Z159,Z4144,Z159,Z159⟩,⟨(R u32 Z1219 32),Z5355,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),(R Z6855 u61 61),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2982,(R (R Z7834 u54 54) u118 118),Z2982,Z2982⟩⟩,⟨⟨Z334,Z4928,Z334,Z334⟩,⟨Z1472,Z5659,Z1472,Z1472⟩,⟨Z2208,(R (R Z7022 u54 54) u118 118),Z2208,Z2208⟩,Z3191⟩,⟨⟨Z626,Z5016,Z626,Z626⟩,⟨(R u96 Z1644 96),Z6062,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2342,Z7404,Z2342,Z2342⟩,Z3447⟩,⟨⟨Z894,Z5197,Z894,Z894⟩,⟨Z1856,(R Z6606 u37 37),Z1856,Z1856⟩,⟨(R u112 Z2481 112),(R (R (R Z7700 u54 54) u89 89) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4739,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1307,Z5394,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R Z6882 u61 61),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2999⟩,⟨⟨Z379,Z4944,Z379,Z379⟩,⟨(R u32 Z1523 32),Z5722,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2233,(R Z7125 u89 89),Z2233,Z2233⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z654,Z5057,Z654,Z654⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6110,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2377 112),Z7455,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3524⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5237,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1919,(R (R (R Z6685 u54 54) u61 61) u118 118),Z1919,Z1919⟩,⟨Z2628,(R (R Z7732 u61 61) u89 89),Z2628,Z2628⟩,Z3764⟩⟩,⟨⟨⟨Z260,Z4831,Z260,Z260⟩,⟨Z1370,Z5506,Z1370,Z1370⟩,⟨Z2138,(R Z6942 u55 55),Z2138,Z2138⟩,(R Z3047 u115 115)⟩,⟨⟨Z512,Z4970,Z512,Z512⟩,⟨(R u96 Z1561 96),Z5750,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),(R (R Z7165 u54 54) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3328⟩,⟨⟨(R u74 Z704 74),Z5077,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1763 u66 66),Z6296,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2409 48),(R Z7512 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3572⟩,⟨⟨Z1031,Z5260,Z1031,Z1031⟩,⟨(R Z1971 u118 118),(R Z6740 u37 37),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2678 u115 115),(R Z7768 u61 61),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 Z1180 83),Z5303,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2017,(R Z6833 u89 89),Z2017,Z2017⟩,⟨(R u113 Z2930 113),(R (R Z7813 u37 37) u55 55),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z298 u66 66),Z4910,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1432 32),Z5622,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2181 74),Z6995,(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3143⟩,⟨⟨Z590,Z4999,Z590,Z590⟩,⟨(R u96 Z1606 96),Z6006,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2328,(R (R Z7376 u37 37) u61 61),Z2328,Z2328⟩,Z3425⟩,⟨⟨Z774,Z5145,Z774,Z774⟩,⟨Z1839,(R Z6510 u89 89),Z1839,Z1839⟩,⟨(R u48 Z2466 48),(R (R Z7558 u54 54) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3651⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4236,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1235 96),Z5363,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R (R Z6859 u37 37) u55 55),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2987,(R (R (R Z7844 u54 54) u55 55) u118 118),Z2987,Z2987⟩⟩,⟨⟨Z342,Z4932,Z342,Z342⟩,⟨Z1502,Z5677,Z1502,Z1502⟩,⟨Z2218,(R (R (R Z7030 u54 54) u61 61) u118 118),Z2218,Z2218⟩,(R Z3234 u61 61)⟩,⟨⟨Z633,Z5021,Z633,Z633⟩,⟨(R u96 Z1648 96),Z6074,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2348,(R Z7434 u89 89),Z2348,Z2348⟩,Z3455⟩,⟨⟨Z920,Z5203,Z920,Z920⟩,⟨Z1860,(R (R (R Z6612 u37 37) u54 54) u118 118),Z1860,Z1860⟩,⟨(R u112 Z2487 112),(R (R (R Z7711 u37 37) u61 61) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3713⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4763,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R Z1330 u10 10),Z5435,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2083,(R (R Z6896 u54 54) u118 118),Z2083,Z2083⟩,Z3018⟩,⟨⟨Z403,Z4948,Z403,Z403⟩,⟨(R u32 Z1533 32),Z5733,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2238,(R (R Z7140 u54 54) u118 118),Z2238,Z2238⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z667 u73 73),Z5061,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1734 u33 33),Z6134,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2387 112),(R (R Z7469 u54 54) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3533⟩,⟨⟨(R Z1010 u19 19),Z5244,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1924,(R Z6705 u61 61),Z1924,Z1924⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7746 u37 37),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3823⟩⟩,⟨⟨⟨Z265,Z4841,Z265,Z265⟩,⟨Z1383,Z5542,Z1383,Z1383⟩,⟨Z2144,(R Z6948 u89 89),Z2144,Z2144⟩,Z3052⟩,⟨⟨Z531,Z4974,Z531,Z531⟩,⟨(R u32 Z1574 32),Z5821,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2274 112),(R Z7171 u61 61),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3337⟩,⟨⟨(R u74 Z716 74),Z5097,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6314,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),(R Z7530 u61 61),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3614⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z5264,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨(R Z1975 u118 118),(R (R Z6774 u54 54) u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2823,(R (R Z7782 u54 54) u118 118),Z2823,Z2823⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4068,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u83 Z1193 83),Z5317,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2022,Z6839,Z2022,Z2022⟩,⟨Z2958,(R (R Z7817 u37 37) u61 61),Z2958,Z2958⟩⟩,⟨⟨Z309,Z4916,Z309,Z309⟩,⟨(R u96 Z1446 96),Z5629,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2193,Z6999,Z2193,Z2193⟩,(R Z3155 u117 117)⟩,⟨⟨(R u74 Z595 74),Z5004,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1628 32),Z6030,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2333,(R (R Z7389 u54 54) u118 118),Z2333,Z2333⟩,Z3433⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5167,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1846,(R Z6538 u37 37),Z1846,Z1846⟩,⟨(R u112 Z2473 112),Z7564,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3677⟩⟩,⟨⟨⟨Z187,Z4444,Z187,Z187⟩,⟨(R u96 Z1242 96),Z5373,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R (R Z6864 u54 54) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,(R (R (R Z7848 u54 54) u61 61) u118 118),Z2991,Z2991⟩⟩,⟨⟨(R Z351 u67 67),Z4936,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1515 u89 89),Z5691,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2225,(R (R Z7077 u54 54) u118 118),Z2225,Z2225⟩,Z3251⟩,⟨⟨(R Z640 u9 9),Z5033,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1652 96),(R (R Z6082 u54 54) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2359 48),Z7446,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3489⟩,⟨⟨(R Z931 u81 81),Z5212,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1868,(R (R Z6634 u54 54) u118 118),Z1868,Z1868⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R Z7719 u55 55) u89 89),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4773,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u74 Z1349 74),Z5446,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6929,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R u74 Z498 74),Z4952,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1547 96),Z5739,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2242,(R (R Z7148 u37 37) u55 55),Z2242,Z2242⟩,Z3319⟩,⟨⟨Z679,Z5065,Z679,Z679⟩,⟨Z1749,(R Z6154 u55 55),Z1749,Z1749⟩,⟨Z2401,(R (R (R Z7479 u54 54) u55 55) u118 118),Z2401,Z2401⟩,Z3559⟩,⟨⟨(R u83 Z1018 83),Z5249,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R Z1950 u54 54),(R Z6720 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2669,(R (R Z7754 u54 54) u118 118),Z2669,Z2669⟩,Z3830⟩⟩,⟨⟨⟨Z270,Z4854,Z270,Z270⟩,⟨(R u83 Z1404 83),Z5546,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2162 u10 10),Z6952,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3077⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4979,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),Z5860,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2281 112),(R Z7306 u61 61),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3352⟩,⟨⟨Z736,Z5116,Z736,Z736⟩,⟨(R Z1812 u115 115),Z6340,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2433 112),(R Z7538 u61 61),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3618⟩,⟨⟨(R Z1121 u54 54),Z5268,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1995,(R (R Z6788 u54 54) u118 118),Z1995,Z1995⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R Z7790 u54 54) u61 61) u118 118),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨Z153,Z4092,Z153,Z153⟩,⟨(R u32 Z1212 32),Z5342,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2027,(R Z6848 u37 37),Z2027,Z2027⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7825 u54 54) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z323 u3 3),Z4924,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1456 96),Z5648,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,(R (R Z7012 u37 37) u55 55),Z2203,Z2203⟩,(R (R Z3180 u54 54) u61 61)⟩,⟨⟨Z616,Z5012,Z616,Z616⟩,⟨(R u32 Z1637 32),Z6046,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2338,(R (R Z7394 u55 55) u61 61),Z2338,Z2338⟩,Z3439⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5186,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1851,(R (R Z6582 u54 54) u118 118),Z1851,Z1851⟩,⟨(R u112 Z2477 112),(R Z7691 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3699⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4536,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1255,Z5377,Z1255,Z1255⟩,⟨(R u112 Z2065 112),(R (R Z6876 u54 54) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2995⟩,⟨⟨Z359,Z4940,Z359,Z359⟩,⟨Z1519,Z5712,Z1519,Z1519⟩,⟨Z2229,Z7093,Z2229,Z2229⟩,Z3262⟩,⟨⟨Z647,Z5042,Z647,Z647⟩,⟨(R u96 Z1658 96),Z6092,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),Z7450,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3510⟩,⟨⟨(R u83 Z967 83),Z5224,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1901,(R (R (R Z6676 u54 54) u55 55) u118 118),Z1901,Z1901⟩,⟨(R u113 Z2556 113),(R (R (R Z7725 u54 54) u89 89) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3760⟩⟩,⟨⟨⟨Z247,Z4778,Z247,Z247⟩,⟨(R u74 Z1353 74),Z5461,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2133 u73 73),Z6936,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3037⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4966,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1557 96),Z5746,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),(R (R Z7153 u54 54) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3323⟩,⟨⟨(R Z694 u10 10),Z5069,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1759,(R (R Z6274 u54 54) u118 118),Z1759,Z1759⟩,⟨(R u48 Z2405 48),(R Z7483 u55 55),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3564⟩,⟨⟨(R u83 Z1023 83),Z5255,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1957,(R Z6727 u55 55),Z1957,Z1957⟩,⟨Z2673,(R (R (R Z7762 u54 54) u61 61) u118 118),Z2673,Z2673⟩,Z3848⟩⟩,⟨⟨⟨Z281,Z4887,Z281,Z281⟩,⟨(R u32 Z1414 32),Z5603,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2170,Z6957,Z2170,Z2170⟩,Z3099⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4989,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1582 32),(R Z5951 u61 61),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2295,(R (R (R Z7348 u54 54) u89 89) u118 118),Z2295,Z2295⟩,Z3385⟩,⟨⟨Z741,Z5132,Z741,Z741⟩,⟨(R (R Z1817 u67 67) u115 115),Z6364,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2437 112),(R (R Z7542 u37 37) u55 55),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3633⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5272,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z2002 u55 55),Z6797,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2866 u54 54),(R (R (R Z7803 u37 37) u54 54) u118 118),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3881,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1148,Z5287,Z1148,Z1148⟩,⟨Z2014,Z6804,Z2014,Z2014⟩,⟨(R u113 Z2921 113),(R (R (R Z7809 u37 37) u54 54) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z294 u66 66),Z4905,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1426 32),Z5613,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2178 74),(R (R Z6991 u61 61) u89 89),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3104⟩,⟨⟨Z565,Z4995,Z565,Z565⟩,⟨(R u96 Z1603 96),Z5990,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2319 u37 37) u61 61),(R (R Z7373 u37 37) u55 55),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,Z3397⟩,⟨⟨Z771,Z5142,Z771,Z771⟩,⟨Z1826,(R (R Z6502 u37 37) u89 89),Z1826,Z1826⟩,⟨(R u48 Z2461 48),Z7550,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3645⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4148,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1221 32),Z5356,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),(R Z6856 u37 37),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2984,(R (R Z7835 u54 54) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z335,Z4929,Z335,Z335⟩,⟨(R u21 Z1480 21),Z5665,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2209,(R (R (R Z7027 u54 54) u55 55) u118 118),Z2209,Z2209⟩,(R Z3208 u118 118)⟩,⟨⟨Z627,Z5018,Z627,Z627⟩,⟨(R u96 Z1645 96),Z6064,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2343,(R (R Z7406 u54 54) u118 118),Z2343,Z2343⟩,Z3451⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5198,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1857,(R (R (R Z6609 u37 37) u54 54) u118 118),Z1857,Z1857⟩,⟨(R u112 Z2482 112),(R (R (R (R Z7707 u37 37) u54 54) u89 89) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3708⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4745,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1309,Z5397,Z1309,Z1309⟩,⟨(R u112 Z2074 112),(R Z6883 u61 61),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3005⟩,⟨⟨Z386,Z4945,Z386,Z386⟩,⟨(R u32 Z1530 32),Z5727,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2235,(R (R Z7132 u54 54) u118 118),Z2235,Z2235⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z659,Z5058,Z659,Z659⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨(R u112 Z2378 112),(R (R Z7456 u54 54) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3528⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5238,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1920 u117 117),(R (R (R Z6686 u54 54) u61 61) u118 118),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2645,(R (R Z7736 u54 54) u118 118),Z2645,Z2645⟩,Z3793⟩⟩,⟨⟨⟨Z261,Z4834,Z261,Z261⟩,⟨Z1376,Z5511,Z1376,Z1376⟩,⟨Z2139,Z6943,Z2139,Z2139⟩,(R Z3049 u115 115)⟩,⟨⟨Z518,Z4971,Z518,Z518⟩,⟨Z1570,Z5771,Z1570,Z1570⟩,⟨(R u48 Z2261 48),(R (R (R Z7166 u54 54) u61 61) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3331⟩,⟨⟨Z705,Z5078,Z705,Z705⟩,⟨Z1765,(R Z6306 u89 89),Z1765,Z1765⟩,⟨(R u48 Z2410 48),(R (R (R Z7517 u54 54) u89 89) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3575⟩,⟨⟨Z1041,Z5261,Z1041,Z1041⟩,⟨Z1972,(R (R Z6743 u54 54) u118 118),Z1972,Z1972⟩,⟨(R Z2679 u115 115),(R (R (R Z7771 u37 37) u54 54) u118 118),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u83 Z1181 83),Z5304,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2019,(R (R (R Z6834 u54 54) u89 89) u118 118),Z2019,Z2019⟩,⟨(R u113 Z2933 113),(R (R (R Z7814 u37 37) u55 55) u61 61),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z299 u66 66),Z4911,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1440 96),Z5623,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2182 74),(R (R Z6996 u54 54) u118 118),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3147⟩,⟨⟨(R Z591 u10 10),Z5000,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1607 96),Z6018,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2329,(R (R Z7378 u54 54) u118 118),Z2329,Z2329⟩,Z3427⟩,⟨⟨Z775,Z5146,Z775,Z775⟩,⟨Z1840,(R (R (R Z6513 u54 54) u89 89) u118 118),Z1840,Z1840⟩,⟨(R u48 Z2467 48),(R (R Z7559 u54 54) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3654⟩⟩,⟨⟨⟨Z184,Z4320,Z184,Z184⟩,⟨(R u96 Z1236 96),Z5365,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R Z6860 u37 37),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2988,(R (R (R (R Z7845 u54 54) u55 55) u61 61) u118 118),Z2988,Z2988⟩⟩,⟨⟨(R Z347 u67 67),Z4933,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1508,Z5683,Z1508,Z1508⟩,⟨Z2219,(R Z7031 u55 55),Z2219,Z2219⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨Z634,Z5029,Z634,Z634⟩,⟨(R u96 Z1649 96),Z6076,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z7439 u54 54) u89 89) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3456⟩,⟨⟨Z922,Z5205,Z922,Z922⟩,⟨Z1865,(R (R Z6625 u37 37) u61 61),Z1865,Z1865⟩,⟨(R u113 Z2508 113),(R (R (R Z7713 u54 54) u89 89) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1333 u10 10),Z5436,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2084,Z6898,Z2084,Z2084⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z404,Z4949,Z404,Z404⟩,⟨(R u32 Z1534 32),Z5734,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2239,Z7142,Z2239,Z2239⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z669 u73 73),Z5062,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6142,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),(R (R Z7474 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3542⟩,⟨⟨Z1015,Z5245,Z1015,Z1015⟩,⟨Z1937,(R Z6707 u61 61),Z1937,Z1937⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7747 u37 37) u61 61),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3826⟩⟩,⟨⟨⟨Z267,Z4843,Z267,Z267⟩,⟨(R u83 Z1394 83),Z5543,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2153,Z6949,Z2153,Z2153⟩,Z3054⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4976,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),Z5835,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2275 112),(R Z7172 u61 61),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3339⟩,⟨⟨Z721,Z5100,Z721,Z721⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6322,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),(R (R Z7534 u54 54) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3615⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5265,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1976 u118 118),Z6784,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2833,(R (R (R Z7787 u54 54) u55 55) u118 118),Z2833,Z2833⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u85 85),Z5319,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2023,(R Z6840 u37 37),Z2023,Z2023⟩,⟨Z2959,(R (R Z7818 u54 54) u118 118),Z2959,Z2959⟩⟩,⟨⟨Z310,Z4921,Z310,Z310⟩,⟨(R u96 Z1450 96),Z5630,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2197,(R (R Z7004 u54 54) u118 118),Z2197,Z2197⟩,(R Z3156 u117 117)⟩,⟨⟨(R u74 Z605 74),Z5006,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1629 32),Z6042,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2334,(R (R Z7390 u54 54) u118 118),Z2334,Z2334⟩,Z3434⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5183,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1847,Z6542,Z1847,Z1847⟩,⟨(R u112 Z2474 112),(R Z7688 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4456,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z5374,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),(R (R Z6869 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2992,(R (R Z7850 u55 55) u61 61),Z2992,Z2992⟩⟩,⟨⟨(R Z352 u67 67),Z4937,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1516 u85 85),Z5702,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2226,Z7086,Z2226,Z2226⟩,Z3252⟩,⟨⟨(R Z643 u9 9),Z5034,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1653 96),(R (R Z6084 u54 54) u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2360 48),Z7447,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3493⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5213,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1869,(R (R Z6635 u54 54) u118 118),Z1869,Z1869⟩,⟨(R u113 Z2550 113),(R (R Z7722 u61 61) u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4774,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u74 Z1350 74),Z5451,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2110,(R Z6931 u61 61),Z2110,Z2110⟩,Z3031⟩,⟨⟨(R u74 Z501 74),Z4956,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1548 96),Z5743,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2243 48),(R Z7149 u37 37),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3320⟩,⟨⟨Z680,Z5066,Z680,Z680⟩,⟨Z1750,Z6162,Z1750,Z1750⟩,⟨(R u48 Z2402 48),(R (R Z7480 u54 54) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3560⟩,⟨⟨(R u83 Z1019 83),Z5251,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1951,Z6721,Z1951,Z1951⟩,⟨Z2670,(R (R (R Z7759 u54 54) u55 55) u118 118),Z2670,Z2670⟩,Z3831⟩⟩,⟨⟨⟨Z275,Z4855,Z275,Z275⟩,⟨(R u83 Z1406 83),Z5548,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2164,(R (R Z6954 u54 54) u118 118),Z2164,Z2164⟩,Z3078⟩,⟨⟨Z545,Z4981,Z545,Z545⟩,⟨(R u32 Z1579 32),Z5869,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2285 112),(R Z7312 u37 37),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3372⟩,⟨⟨Z737,Z5122,Z737,Z737⟩,⟨(R Z1813 u67 67),Z6344,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2434 112),(R Z7539 u37 37),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3619⟩,⟨⟨Z1133,Z5269,Z1133,Z1133⟩,⟨(R (R Z1998 u37 37) u55 55),Z6790,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7794,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨Z154,Z4100,Z154,Z154⟩,⟨(R u32 Z1215 32),Z5344,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2028,(R (R Z6851 u54 54) u118 118),Z2028,Z2028⟩,⟨Z2976,(R (R (R Z7826 u54 54) u61 61) u118 118),Z2976,Z2976⟩⟩,⟨⟨(R Z326 u3 3),Z4925,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1457 96),Z5650,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,(R Z7013 u37 37),Z2204,Z2204⟩,(R Z3181 u61 61)⟩,⟨⟨Z618,Z5013,Z618,Z618⟩,⟨(R u32 Z1639 32),Z6048,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2339,Z7401,Z2339,Z2339⟩,Z3443⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5193,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1852,(R (R Z6584 u54 54) u118 118),Z1852,Z1852⟩,⟨(R u112 Z2478 112),(R (R (R Z7692 u54 54) u89 89) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3703⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4540,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5379,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R (R (R Z6877 u54 54) u61 61) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2996⟩,⟨⟨Z360,Z4941,Z360,Z360⟩,⟨(R u32 Z1520 32),Z5713,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2230,(R Z7118 u89 89),Z2230,Z2230⟩,Z3264⟩,⟨⟨Z648,Z5044,Z648,Z648⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6094,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2364 48),Z7451,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3512⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5225,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1906,(R (R Z6680 u54 54) u118 118),Z1906,Z1906⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7726 u54 54) u61 61) u89 89) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3761⟩⟩,⟨⟨⟨Z250,Z4779,Z250,Z250⟩,⟨(R Z1355 u89 89),Z5491,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2134 u73 73),Z6937,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3041⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4967,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1558 96),Z5747,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),(R (R Z7158 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3325⟩,⟨⟨(R Z697 u10 10),Z5070,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1760 u66 66),(R (R Z6275 u54 54) u118 118),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2406 48),(R (R Z7485 u55 55) u61 61),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3566⟩,⟨⟨(R u83 Z1024 83),Z5256,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1959,Z6728,Z1959,Z1959⟩,⟨Z2674,(R Z7763 u55 55),Z2674,Z2674⟩,Z3852⟩⟩,⟨⟨⟨Z282,Z4891,Z282,Z282⟩,⟨(R u32 Z1419 32),Z5604,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2171 74),(R Z6986 u89 89),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3100⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4991,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),Z5954,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2302,(R (R Z7357 u54 54) u118 118),Z2302,Z2302⟩,Z3392⟩,⟨⟨Z742,Z5133,Z742,Z742⟩,⟨Z1818,Z6366,Z1818,Z1818⟩,⟨(R u48 Z2456 48),(R Z7543 u37 37),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3639⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5274,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2004,(R Z6798 u37 37),Z2004,Z2004⟩,⟨Z2876,(R Z7805 u37 37),Z2876,Z2876⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1162 21),Z5293,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2015,(R Z6829 u89 89),Z2015,Z2015⟩,⟨(R u113 Z2924 113),(R (R (R Z7810 u37 37) u54 54) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z295 u66 66),Z4907,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1430 32),Z5615,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2179,Z6992,Z2179,Z2179⟩,Z3134⟩,⟨⟨(R Z587 u10 10),Z4996,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1604 96),(R Z5998 u37 37),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2326,(R Z7374 u37 37),Z2326,Z2326⟩,Z3399⟩,⟨⟨Z772,Z5143,Z772,Z772⟩,⟨Z1828,(R (R Z6504 u37 37) u89 89),Z1828,Z1828⟩,⟨(R u48 Z2463 48),(R (R Z7552 u54 54) u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3647⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4172,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1229 96),Z5358,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),(R Z6857 u37 37),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2985,(R (R (R Z7836 u54 54) u61 61) u118 118),Z2985,Z2985⟩⟩,⟨⟨Z336,Z4930,Z336,Z336⟩,⟨(R u21 Z1483 21),Z5666,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2214,(R (R Z7028 u54 54) u118 118),Z2214,Z2214⟩,(R Z3210 u118 118)⟩,⟨⟨Z628,Z5019,Z628,Z628⟩,⟨(R u96 Z1646 96),Z6066,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2344,(R Z7407 u55 55),Z2344,Z2344⟩,Z3452⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5199,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1858,(R (R (R Z6610 u37 37) u54 54) u118 118),Z1858,Z1858⟩,⟨(R u112 Z2483 112),(R (R (R Z7708 u37 37) u55 55) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4751,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1316,Z5403,Z1316,Z1316⟩,⟨(R u112 Z2076 112),Z6887,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3006⟩,⟨⟨Z400,Z4946,Z400,Z400⟩,⟨(R u32 Z1531 32),Z5728,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2236,(R Z7136 u61 61),Z2236,Z2236⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z665 u73 73),Z5059,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1723,(R Z6126 u89 89),Z1723,Z1723⟩,⟨(R u112 Z2385 112),Z7458,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3530⟩,⟨⟨Z989,Z5240,Z989,Z989⟩,⟨(R Z1922 u117 117),(R (R (R Z6687 u54 54) u61 61) u118 118),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2646,(R (R (R Z7743 u37 37) u54 54) u118 118),Z2646,Z2646⟩,Z3799⟩⟩,⟨⟨⟨Z262,Z4835,Z262,Z262⟩,⟨Z1379,Z5537,Z1379,Z1379⟩,⟨Z2141,Z6944,Z2141,Z2141⟩,(R Z3050 u115 115)⟩,⟨⟨Z519,Z4972,Z519,Z519⟩,⟨Z1572,Z5776,Z1572,Z1572⟩,⟨(R u112 Z2269 112),(R (R Z7169 u55 55) u61 61),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3333⟩,⟨⟨(R u74 Z714 74),Z5083,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1770,Z6310,Z1770,Z1770⟩,⟨(R u48 Z2411 48),(R Z7523 u37 37),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3589⟩,⟨⟨(R u21 Z1044 21),Z5262,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1973 u118 118),(R Z6747 u61 61),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2821,(R Z7774 u37 37),Z2821,Z2821⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u83 Z1191 83),Z5305,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2020,(R Z6836 u89 89),Z2020,Z2020⟩,⟨(R u113 Z2936 113),(R Z7815 u37 37),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z300,Z4913,Z300,Z300⟩,⟨(R u96 Z1444 96),Z5625,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2183,(R Z6997 u55 55),Z2183,Z2183⟩,(R Z3152 u117 117)⟩,⟨⟨(R u74 Z593 74),Z5001,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1608 96),Z6022,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2331,(R (R Z7383 u54 54) u118 118),Z2331,Z2331⟩,Z3430⟩,⟨⟨Z777,Z5147,Z777,Z777⟩,⟨Z1843,(R (R (R Z6516 u54 54) u89 89) u118 118),Z1843,Z1843⟩,⟨(R u48 Z2471 48),(R (R (R Z7560 u54 54) u61 61) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3656⟩⟩,⟨⟨⟨Z185,Z4384,Z185,Z185⟩,⟨(R u96 Z1238 96),Z5368,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),(R Z6861 u37 37),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2989,(R (R Z7846 u54 54) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R Z348 u67 67),Z4934,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5684,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2223,(R (R Z7033 u55 55) u61 61),Z2223,Z2223⟩,(R Z3236 u55 55)⟩,⟨⟨Z638,Z5030,Z638,Z638⟩,⟨(R u96 Z1650 96),Z6078,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2351 48),(R (R Z7440 u55 55) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3460⟩,⟨⟨Z924,Z5209,Z924,Z924⟩,⟨Z1866,Z6630,Z1866,Z1866⟩,⟨(R u113 Z2509 113),(R (R Z7717 u61 61) u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4771,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u74 Z1347 74),Z5440,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6900 u61 61),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z405,Z4950,Z405,Z405⟩,⟨(R u32 Z1535 32),Z5735,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2240,(R Z7145 u37 37),Z2240,Z2240⟩,Z3317⟩,⟨⟨(R Z670 u73 73),Z5063,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6146,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R Z7475 u55 55),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3553⟩,⟨⟨(R u83 Z1016 83),Z5247,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1942,Z6713,Z1942,Z1942⟩,⟨Z2666,(R (R Z7749 u54 54) u118 118),Z2666,Z2666⟩,Z3827⟩⟩,⟨⟨⟨Z268,Z4846,Z268,Z268⟩,⟨(R u83 Z1395 83),Z5544,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R Z2158 u10 10),Z6950,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3068⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4977,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z5847,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2279 112),(R (R Z7302 u54 54) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3341⟩,⟨⟨Z724,Z5104,Z724,Z724⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6324,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),Z7536,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3616⟩,⟨⟨Z1095,Z5266,Z1095,Z1095⟩,⟨Z1977,Z6786,Z1977,Z1977⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7788 u54 54) u118 118),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨Z141,Z4076,Z141,Z141⟩,⟨(R u32 Z1203 32),Z5330,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,(R (R Z6843 u54 54) u118 118),Z2025,Z2025⟩,⟨Z2962,(R (R (R Z7823 u54 54) u55 55) u118 118),Z2962,Z2962⟩⟩,⟨⟨(R Z321 u3 3),Z4922,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1451 96),Z5636,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2198,Z7006,Z2198,Z2198⟩,(R Z3157 u117 117)⟩,⟨⟨(R u74 Z606 74),Z5007,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1635 32),Z6043,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2335,(R (R (R Z7391 u54 54) u61 61) u118 118),Z2335,Z2335⟩,Z3436⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5184,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1848,(R Z6566 u61 61),Z1848,Z1848⟩,⟨(R u112 Z2475 112),(R (R Z7689 u37 37) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4464,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z5375,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),(R (R (R Z6874 u54 54) u55 55) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2993,(R (R Z7851 u55 55) u61 61),Z2993,Z2993⟩⟩,⟨⟨Z353,Z4938,Z353,Z353⟩,⟨(R (R Z1517 u85 85) u89 89),Z5705,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2227,(R Z7087 u37 37),Z2227,Z2227⟩,Z3260⟩,⟨⟨(R Z644 u9 9),Z5035,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1654 96),(R Z6086 u55 55),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2361 48),(R (R Z7448 u54 54) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3495⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5216,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1870,(R (R Z6636 u54 54) u118 118),Z1870,Z1870⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7723 u54 54) u55 55) u89 89) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4775,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1351,Z5459,Z1351,Z1351⟩,⟨Z2112,Z6932,Z2112,Z2112⟩,Z3032⟩,⟨⟨(R u74 Z504 74),Z4958,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1549 96),Z5744,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),(R Z7150 u37 37),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3321⟩,⟨⟨(R Z692 u10 10),Z5067,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1752,Z6254,Z1752,Z1752⟩,⟨(R u48 Z2403 48),(R (R Z7481 u54 54) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3561⟩,⟨⟨(R u83 Z1021 83),Z5252,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1954,(R Z6723 u37 37),Z1954,Z1954⟩,⟨Z2671,(R (R Z7760 u54 54) u118 118),Z2671,Z2671⟩,Z3832⟩⟩,⟨⟨⟨Z276,Z4856,Z276,Z276⟩,⟨(R Z1409 u89 89),Z5588,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2167,(R Z6955 u55 55),Z2167,Z2167⟩,Z3080⟩,⟨⟨Z548,Z4983,Z548,Z548⟩,⟨(R u32 Z1580 32),Z5883,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2286 112),(R (R Z7315 u54 54) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3375⟩,⟨⟨Z738,Z5125,Z738,Z738⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6358 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2435 112),(R Z7540 u37 37),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3620⟩,⟨⟨Z1138,Z5270,Z1138,Z1138⟩,⟨(R Z1999 u37 37),Z6791,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7796 u61 61),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z156,Z4124,Z156,Z156⟩,⟨(R u32 Z1216 32),Z5346,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2029,Z6853,Z2029,Z2029⟩,⟨Z2978,(R Z7827 u55 55),Z2978,Z2978⟩⟩,⟨⟨Z328,Z4926,Z328,Z328⟩,⟨(R u96 Z1458 96),Z5653,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,(R Z7014 u37 37),Z2205,Z2205⟩,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨Z621,Z5014,Z621,Z621⟩,⟨(R u32 Z1642 32),(R Z6058 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2340,Z7402,Z2340,Z2340⟩,Z3445⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5195,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1853,(R Z6586 u55 55),Z1853,Z1853⟩,⟨(R u112 Z2479 112),(R (R Z7696 u61 61) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3704⟩⟩,⟨⟨⟨Z194,Z4548,Z194,Z194⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5380,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R Z6878 u55 55),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2997⟩,⟨⟨Z377,Z4942,Z377,Z377⟩,⟨(R u32 Z1521 32),Z5720,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2231,(R Z7121 u89 89),Z2231,Z2231⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z652,Z5046,Z652,Z652⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6096,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2375 112),(R Z7452 u61 61),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3514⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5230,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1912,(R (R Z6682 u54 54) u118 118),Z1912,Z1912⟩,⟨(R u113 Z2558 113),(R (R Z7727 u55 55) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3762⟩⟩,⟨⟨⟨Z258,Z4781,Z258,Z258⟩,⟨Z1360,Z5492,Z1360,Z1360⟩,⟨(R Z2135 u73 73),Z6939,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3044⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4968,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1559 96),Z5748,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z7163 u54 54) u55 55) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3326⟩,⟨⟨(R u74 Z702 74),Z5071,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1761 u66 66),(R Z6290 u61 61),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2407 48),(R Z7487 u61 61),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3568⟩,⟨⟨(R u83 Z1025 83),Z5258,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1963,(R Z6730 u61 61),Z1963,Z1963⟩,⟨(R Z2675 u115 115),(R Z7764 u55 55),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3854⟩⟩,⟨⟨⟨Z283,Z4898,Z283,Z283⟩,⟨(R u32 Z1420 32),Z5606,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2172 74),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3101⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4992,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1600 96),Z5958,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2308,(R Z7361 u61 61),Z2308,Z2308⟩,Z3393⟩,⟨⟨Z749,Z5138,Z749,Z749⟩,⟨Z1821,(R Z6370 u37 37),Z1821,Z1821⟩,⟨(R u48 Z2457 48),(R Z7544 u37 37),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3641⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5275,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2006,(R (R Z6801 u54 54) u118 118),Z2006,Z2006⟩,⟨(R Z2890 u118 118),(R Z7806 u37 37),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3884,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R (R Z1173 u19 19) u55 55),Z5298,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z2016,(R Z6830 u89 89),Z2016,Z2016⟩,⟨(R u113 Z2927 113),(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z296 u66 66),Z4909,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1431 32),Z5618,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2180 74),(R Z6993 u37 37),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3141⟩,⟨⟨(R Z588 u10 10),Z4997,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1605 96),Z6002,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2327,(R Z7375 u37 37),Z2327,Z2327⟩,Z3424⟩,⟨⟨Z773,Z5144,Z773,Z773⟩,⟨Z1834,(R Z6506 u89 89),Z1834,Z1834⟩,⟨(R u48 Z2465 48),(R (R (R Z7557 u54 54) u55 55) u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3649⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4212,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1232 96),Z5360,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R (R (R Z6858 u37 37) u54 54) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2986,(R (R (R Z7843 u54 54) u55 55) u118 118),Z2986,Z2986⟩⟩,⟨⟨Z341,Z4931,Z341,Z341⟩,⟨(R Z1489 u61 61),Z5669,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2217,(R (R Z7029 u54 54) u118 118),Z2217,Z2217⟩,Z3211⟩,⟨⟨Z632,Z5020,Z632,Z632⟩,⟨(R u96 Z1647 96),(R Z6070 u37 37),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2345,Z7409,Z2345,Z2345⟩,Z3454⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5201,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1859,(R (R (R Z6611 u37 37) u54 54) u118 118),Z1859,Z1859⟩,⟨(R u112 Z2485 112),(R (R Z7710 u37 37) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3712⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4757,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R Z1328 u10 10),Z5405,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2079,Z6892,Z2079,Z2079⟩,Z3009⟩,⟨⟨Z401,Z4947,Z401,Z401⟩,⟨(R u32 Z1532 32),Z5729,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2237,Z7138,Z2237,Z2237⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z666 u73 73),Z5060,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1727,Z6130,Z1727,Z1727⟩,⟨(R u112 Z2386 112),(R (R (R Z7463 u37 37) u54 54) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3531⟩,⟨⟨Z1005,Z5242,Z1005,Z1005⟩,⟨(R Z1923 u117 117),(R (R (R Z6688 u54 54) u61 61) u118 118),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7744 u37 37) u55 55),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3800⟩⟩,⟨⟨⟨Z263,Z4836,Z263,Z263⟩,⟨(R Z1381 u19 19),Z5538,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2142,(R Z6945 u61 61),Z2142,Z2142⟩,(R Z3051 u115 115)⟩,⟨⟨Z522,Z4973,Z522,Z522⟩,⟨(R u32 Z1573 32),Z5820,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),Z7170,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3335⟩,⟨⟨(R u74 Z715 74),Z5091,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6312,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2428 112),(R (R Z7526 u54 54) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3613⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z5263,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R Z1974 u118 118),(R Z6771 u37 37),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2822,(R (R Z7777 u54 54) u118 118),Z2822,Z2822⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4060,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u83 Z1192 83),Z5306,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2021,(R (R Z6838 u61 61) u89 89),Z2021,Z2021⟩,⟨Z2946,(R (R Z7816 u37 37) u61 61),Z2946,Z2946⟩⟩,⟨⟨Z308,Z4915,Z308,Z308⟩,⟨(R u96 Z1445 96),Z5628,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,Z6998,Z2189,Z2189⟩,(R Z3153 u117 117)⟩,⟨⟨(R u74 Z594 74),Z5002,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1624,(R Z6026 u61 61),Z1624,Z1624⟩,⟨Z2332,(R (R (R Z7388 u54 54) u55 55) u118 118),Z2332,Z2332⟩,Z3432⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5160,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1845,Z6534,Z1845,Z1845⟩,⟨(R u112 Z2472 112),(R (R Z7563 u55 55) u61 61),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3675⟩⟩,⟨⟨⟨Z186,Z4440,Z186,Z186⟩,⟨(R u96 Z1241 96),Z5369,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),(R (R Z6862 u37 37) u61 61),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2990,(R (R (R Z7847 u54 54) u61 61) u118 118),Z2990,Z2990⟩⟩,⟨⟨(R Z349 u67 67),Z4935,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5690,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2224,(R (R Z7063 u54 54) u118 118),Z2224,Z2224⟩,Z3248⟩,⟨⟨(R Z639 u9 9),Z5031,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1651 96),Z6080,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2352 48),Z7444,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3488⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5211,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1867,(R (R Z6633 u54 54) u118 118),Z1867,Z1867⟩,⟨(R u113 Z2518 113),(R (R (R Z7718 u54 54) u89 89) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4772,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,Z5441,Z1348,Z1348⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6927 u54 54) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R u74 Z497 74),Z4951,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1546 96),Z5736,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2241,(R (R (R Z7147 u37 37) u54 54) u118 118),Z2241,Z2241⟩,Z3318⟩,⟨⟨Z671,Z5064,Z671,Z671⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6150 u54 54) u118 118),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2390 112),(R Z7478 u61 61),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3555⟩,⟨⟨(R u83 Z1017 83),Z5248,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R (R Z1948 u37 37) u54 54),Z6717,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2667,Z7752,Z2667,Z2667⟩,Z3829⟩⟩,⟨⟨⟨Z269,Z4851,Z269,Z269⟩,⟨(R u83 Z1403 83),Z5545,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R Z2159 u10 10),(R Z6951 u37 37),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3075⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4978,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z5848,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2280 112),(R Z7303 u55 55),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3351⟩,⟨⟨Z735,Z5110,Z735,Z735⟩,⟨Z1796,(R (R Z6330 u54 54) u118 118),Z1796,Z1796⟩,⟨(R u112 Z2432 112),Z7537,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3617⟩,⟨⟨(R u21 Z1101 21),Z5267,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1984,Z6787,Z1984,Z1984⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7789 u54 54) u118 118),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨Z152,Z4084,Z152,Z152⟩,⟨(R u32 Z1209 32),Z5340,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2026,(R Z6847 u61 61),Z2026,Z2026⟩,⟨Z2965,(R (R Z7824 u54 54) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z322 u3 3),Z4923,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1452 96),Z5647,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2202,(R (R (R Z7011 u37 37) u54 54) u118 118),Z2202,Z2202⟩,Z3158⟩,⟨⟨(R u74 Z607 74),Z5008,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1636 32),Z6044,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2336,(R Z7392 u55 55),Z2336,Z2336⟩,Z3437⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5185,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1850,Z6574,Z1850,Z1850⟩,⟨(R u112 Z2476 112),(R Z7690 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4508,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z5376,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),(R (R Z6875 u54 54) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2994⟩,⟨⟨Z354,Z4939,Z354,Z354⟩,⟨(R (R Z1518 u85 85) u89 89),Z5711,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2228,(R (R Z7090 u54 54) u118 118),Z2228,Z2228⟩,Z3261⟩,⟨⟨Z646,Z5036,Z646,Z646⟩,⟨(R u96 Z1655 96),Z6090,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2362 48),(R Z7449 u55 55),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3496⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5217,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1899,Z6646,Z1899,Z1899⟩,⟨(R u113 Z2552 113),(R (R (R Z7724 u54 54) u89 89) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4776,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u74 Z1352 74),Z5460,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2131 u73 73),(R Z6935 u89 89),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3035⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4960,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1556 96),Z5745,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),(R (R Z7151 u37 37) u61 61),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3322⟩,⟨⟨(R Z693 u10 10),Z5068,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1755,(R (R Z6273 u54 54) u118 118),Z1755,Z1755⟩,⟨(R u48 Z2404 48),(R (R (R Z7482 u54 54) u61 61) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3563⟩,⟨⟨(R u83 Z1022 83),Z5253,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1955,(R (R Z6726 u54 54) u118 118),Z1955,Z1955⟩,⟨Z2672,(R (R Z7761 u54 54) u118 118),Z2672,Z2672⟩,Z3842⟩⟩,⟨⟨⟨Z277,Z4886,Z277,Z277⟩,⟨Z1413,Z5596,Z1413,Z1413⟩,⟨(R u74 Z2169 74),Z6956,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3093⟩,⟨⟨Z557,Z4985,Z557,Z557⟩,⟨(R u32 Z1581 32),Z5895,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2287 112),(R Z7316 u55 55),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3384⟩,⟨⟨Z740,Z5127,Z740,Z740⟩,⟨(R (R Z1815 u67 67) u115 115),Z6362,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2436 112),(R (R (R Z7541 u37 37) u54 54) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3632⟩,⟨⟨(R Z1142 u85 85),Z5271,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2001 u37 37) u55 55),Z6796,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R Z2865 u55 55),(R (R (R Z7798 u37 37) u54 54) u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨Z158,Z4140,Z158,Z158⟩,⟨(R u32 Z1218 32),Z5353,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,Z6854,Z2030,Z2030⟩,⟨Z2979,(R (R (R Z7833 u54 54) u55 55) u118 118),Z2979,Z2979⟩⟩,⟨⟨Z329,Z4927,Z329,Z329⟩,⟨Z1466,Z5658,Z1466,Z1466⟩,⟨Z2206,(R (R Z7017 u54 54) u118 118),Z2206,Z2206⟩,(R Z3184 u54 54)⟩,⟨⟨Z622,Z5015,Z622,Z622⟩,⟨(R u96 Z1643 96),(R Z6060 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2341,(R Z7403 u37 37),Z2341,Z2341⟩,Z3446⟩,⟨⟨Z883,Z5196,Z883,Z883⟩,⟨Z1854,Z6594,Z1854,Z1854⟩,⟨(R u112 Z2480 112),(R Z7699 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4734,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5390,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z6881,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2998⟩,⟨⟨Z378,Z4943,Z378,Z378⟩,⟨(R u32 Z1522 32),Z5721,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2232,(R (R (R Z7123 u54 54) u89 89) u118 118),Z2232,Z2232⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z653,Z5055,Z653,Z653⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6098 u61 61),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2376 112),(R Z7453 u37 37),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3521⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5236,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1918 u117 117),(R (R Z6684 u54 54) u118 118),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2574 u118 118),(R (R (R Z7729 u55 55) u61 61) u89 89),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3763⟩⟩,⟨⟨⟨Z259,Z4810,Z259,Z259⟩,⟨Z1363,Z5496,Z1363,Z1363⟩,⟨Z2136,(R (R Z6941 u54 54) u118 118),Z2136,Z2136⟩,(R Z3046 u115 115)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4969,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1560 96),Z5749,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),(R (R Z7164 u54 54) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3327⟩,⟨⟨(R u74 Z703 74),Z5072,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1762 u66 66),Z6294,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2408 48),(R Z7488 u61 61),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3569⟩,⟨⟨Z1028,Z5259,Z1028,Z1028⟩,⟨Z1968,(R Z6737 u89 89),Z1968,Z1968⟩,⟨(R Z2677 u115 115),(R (R Z7765 u55 55) u61 61),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3855⟩⟩,⟨⟨⟨Z288,Z4901,Z288,Z288⟩,⟨(R u32 Z1424 32),Z5610,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,(R Z6989 u89 89),Z2176,Z2176⟩,Z3102⟩,⟨⟨(R Z563 u67 67),Z4993,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1601 96),Z5974,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2316 u37 37) u61 61),(R (R Z7365 u54 54) u118 118),(R (R Z2316 u37 37) u61 61),(R (R Z2316 u37 37) u61 61)⟩,Z3394⟩,⟨⟨Z761,Z5140,Z761,Z761⟩,⟨Z1822,Z6374,Z1822,Z1822⟩,⟨(R u48 Z2458 48),(R (R Z7545 u37 37) u61 61),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3642⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5279,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2009,(R Z6802 u55 55),Z2009,Z2009⟩,⟨Z2891,(R (R Z7807 u37 37) u61 61),Z2891,Z2891⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25663 ok25663)
