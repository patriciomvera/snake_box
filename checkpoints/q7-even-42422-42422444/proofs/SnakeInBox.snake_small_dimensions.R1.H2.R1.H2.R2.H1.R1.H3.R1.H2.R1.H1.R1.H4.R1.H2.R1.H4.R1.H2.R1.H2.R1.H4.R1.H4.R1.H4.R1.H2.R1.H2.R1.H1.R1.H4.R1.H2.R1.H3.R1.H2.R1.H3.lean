import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s20291 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8043681238323460374586) (lf 1106053) (lf 1106053)) (node (lf 11879702673) (lf 76972793446412) (lf 11879702673) (lf 11879702673)) (node (lf 50033349713947) (lf 1126010965705277514) (lf 50033349713947) (lf 50033349713947)) (lf 3178821)) (node (node (lf 7527046286980976582794) (lf 945844441829752844) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12685058221) (lf 909805195020779534) (lf 12685058221) (lf 12685058221)) (lf 2105565) (lf 3506553)) (node (node (lf 972878685320454280) (lf 1157559254988521498) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 972891882211803272) (lf 134148338384918) (lf 972891882211803272) (lf 972891882211803272)) (lf 13798732086666477846582) (lf 9372080980121890029592)) (node (node (lf 99517413531813) (lf 630578716099051528) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107603027) (lf 1125990074983956516) (lf 6107603027) (lf 6107603027)) (lf 3547567) (lf 7379517376979811090472))) (node (node (node (lf 22541666230281) (lf 9298140910026889052236) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685058213) (lf 738667312621846540) (lf 12685058213) (lf 12685058213)) (lf 138003407855819) (lf 3293515)) (node (node (lf 6420178585566483398790) (lf 141296773939214) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516157) (lf 9002956941965119864846) (lf 516157) (lf 516157)) (lf 1621361843598065704) (lf 7895891089861657165840)) (node (node (lf 120409073901723) (lf 1157562554194542628) (lf 120409073901723) (lf 120409073901723)) (node (lf 119860593516682) (lf 84669374971930) (lf 119860593516682) (lf 119860593516682)) (lf 68727732068411) (lf 8043564128240474112028)) (node (node (lf 57727112241161) (lf 74774709714952) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307530437) (lf 945863679390810150) (lf 119311307530437) (lf 119311307530437)) (lf 3408153) (lf 8043564137036567134252))) (node (node (node (lf 7379454313395251101828) (lf 10805583894) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8120639513) (lf 9002956940865608237068) (lf 8120639513) (lf 8120639513)) (lf 14832853197) (lf 3440993)) (node (node (lf 97316510998665) (lf 88521021014038) (lf 97316510998665) (lf 97316510998665)) (node (lf 2105505) (lf 90164651393046) (lf 2105505) (lf 2105505)) (lf 7986913395) (lf 6862963493724590800912)) (node (node (lf 12684861581) (lf 945863684692525124) (lf 12684861581) (lf 12684861581)) (node (lf 936861435992506508) (lf 7748542322750639390746) (lf 936861435992506508) (lf 936861435992506508)) (lf 8389566557) (lf 7379454321087469649950)) (node (node (lf 1417261) (lf 9224110701968642834440) (lf 1417261) (lf 1417261)) (node (lf 52232641470535) (lf 115456640434214) (lf 52232641470535) (lf 52232641470535)) (lf 3227941) (lf 9372026947921477763116))) (node (node (node (lf 1207006484530167821) (lf 1157559253780561928) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12685107355) (lf 693632410490978318) (lf 12685107355) (lf 12685107355)) (lf 14967070879) (lf 3309933)) (node (node (lf 116560313417880) (lf 10805493782) (lf 116560313417880) (lf 116560313417880)) (node (lf 1468220762757857351) (lf 909834881834975254) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 139104664330421) (lf 6862891440528599253016)) (node (node (lf 999903581619609742) (lf 141300801126474) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5436465229) (lf 945846087204519972) (lf 5436465229) (lf 5436465229)) (lf 1056893) (lf 9150422816960100646942)) (node (node (lf 4228243495) (lf 1125974681821446152) (lf 4228243495) (lf 4228243495)) (node (lf 8120901705) (lf 111057654333510) (lf 8120901705) (lf 8120901705)) (lf 3326251) (lf 9372062977818008420398)))) (node (node (node (node (lf 9463472261) (lf 9298140900131284402234) (lf 9463472261) (lf 9463472261)) (node (lf 16174686377) (lf 693631310979350540) (lf 16174686377) (lf 16174686377)) (node (lf 104576584825608357357961242) (lf 9224471030620763357266) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3342661)) (node (node (lf 25840603766799) (lf 1098955282677243916) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228341791) (lf 78073244729358) (lf 4228341791) (lf 4228341791)) (lf 1777825) (lf 3277179)) (node (node (lf 50029859676187) (lf 1157562553523453978) (lf 50029859676187) (lf 50029859676187)) (node (lf 972891882211803272) (lf 7231862351899992031258) (lf 972891882211803272) (lf 972891882211803272)) (lf 66528440393833) (lf 7526983236581629083676)) (node (node (lf 98967322140804) (lf 7748263089678137262088) (lf 98967322140804) (lf 98967322140804)) (node (lf 7718264915) (lf 909817292601770020) (lf 7718264915) (lf 7718264915)) (lf 3293453) (lf 7379535391378320605224))) (node (node (node (lf 1188989886728962057) (lf 9372026966613175435342) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 2007221) (lf 945832893064986636) (lf 2007221) (lf 2007221)) (lf 9224371956933029675210) (lf 3293523)) (node (node (lf 7600842271574581174406) (lf 1157536164438687758) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1564849) (lf 1125977980356329486) (lf 1564849) (lf 1564849)) (lf 8389238829) (lf 7379400270195359711248)) (node (node (lf 981886983952629915) (lf 115459526115366) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 42336231399437) (lf 882790194058133530) (lf 42336231399437) (lf 42336231399437)) (lf 13946306041455445950554) (lf 9371783744745506291740)) (node (node (lf 828759099802157192) (lf 693629114103578632) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832804051) (lf 111055641034790) (lf 14832804051) (lf 14832804051)) (lf 3375389) (lf 7896026213243641315372))) (node (node (node (lf 9597722763) (lf 1157502079175065608) (lf 9597722763) (lf 9597722763)) (node (lf 16711622839) (lf 1125976880844701708) (lf 16711622839) (lf 16711622839)) (lf 16980353237) (lf 3539297)) (node (node (lf 7674638256168252833928) (lf 10804838422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1459212463857270853) (lf 1098968476816801814) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 7986896979) (lf 7895981161854204739600)) (node (node (lf 34636696870927) (lf 1157562556342026308) (lf 34636696870927) (lf 34636696870927)) (node (lf 1695823) (lf 945840591123136538) (lf 1695823) (lf 1695823)) (lf 1153060609606975676) (lf 7600833264370896437278)) (node (node (lf 368653) (lf 7748515291257270468616) (lf 368653) (lf 368653)) (node (lf 65426781003799) (lf 134148338384934) (lf 65426781003799) (lf 65426781003799)) (lf 3211559) (lf 8043618181331607306286))) (node (node (node (lf 112710479093899) (lf 88520081457164) (lf 112710479093899) (lf 112710479093899)) (node (lf 16845856923) (lf 693632414920163342) (lf 16845856923) (lf 16845856923)) (lf 17114587343) (lf 3482023)) (node (node (lf 5838675991) (lf 1157515274522755098) (lf 5838675991) (lf 5838675991)) (node (lf 1646665) (lf 107760058925078) (lf 1646665) (lf 1646665)) (lf 136355885252788) (lf 6862900447727854010392)) (node (node (lf 270361) (lf 141301337882706) (lf 270361) (lf 270361)) (node (lf 7583965257) (lf 882795691616272420) (lf 7583965257) (lf 7583965257)) (lf 2105597) (lf 7896125284738862252062)) (node (node (lf 12819226767) (lf 639588115450806284) (lf 12819226767) (lf 12819226767)) (node (lf 16711885015) (lf 134148204068934) (lf 16711885015) (lf 16711885015)) (lf 3359035) (lf 8855337975369133785142)))) (node (node (node (node (lf 1155205) (lf 8855401035659521736776) (lf 1155205) (lf 1155205)) (node (lf 1491124) (lf 693631315408535564) (lf 1491124) (lf 1491124)) (lf 121510733439131) (lf 3260743)) (node (node (lf 1216014783430656015) (lf 1157562552583929868) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12819325111) (lf 882783599270068238) (lf 12819325111) (lf 12819325111)) (lf 2900082) (lf 3441021)) (node (node (lf 3959676955) (lf 90170758578212) (lf 3959676955) (lf 3959676955)) (node (lf 181425459003467) (lf 738675008263716890) (lf 181425459003467) (lf 181425459003467)) (lf 113643749955258445950812216) (lf 9297870667660967264284)) (node (node (lf 161631833489447) (lf 738665108095549448) (lf 161631833489447) (lf 161631833489447)) (node (lf 14631469267) (lf 945846089620799524) (lf 14631469267) (lf 14631469267)) (lf 3293455) (lf 9371846801737359360040))) (node (node (node (lf 110511187370119) (lf 9372026971011221946454) (lf 110511187370119) (lf 110511187370119)) (node (lf 1499191) (lf 1125976880844161036) (lf 1499191) (lf 1499191)) (lf 6241869909) (lf 3539285)) (node (node (lf 44531361898505) (lf 1157540562485264398) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548465) (lf 882790193923571734) (lf 1548465) (lf 1548465)) (lf 200119438377004) (lf 6862900443329807499280)) (node (node (lf 33537051025421) (lf 17247944742) (lf 33537051025421) (lf 33537051025421)) (node (lf 114912724082885) (lf 9002893898167406329882) (lf 114912724082885) (lf 114912724082885)) (lf 139105067032763) (lf 9371864809538799108124)) (node (node (lf 101166882300040) (lf 738665108229881864) (lf 101166882300040) (lf 101166882300040)) (node (lf 14564368581) (lf 7919419430) (lf 14564368581) (lf 14564368581)) (lf 3490077) (lf 9297996777246626889772))) (node (node (node (lf 13624270987) (lf 1157532865501102088) (lf 13624270987) (lf 13624270987)) (node (lf 16711622825) (lf 78067875889166) (lf 16711622825) (lf 16711622825)) (lf 6376087631) (lf 3260771)) (node (node (lf 12147990681) (lf 17247551510) (lf 12147990681) (lf 12147990681)) (node (lf 117111747322053) (lf 4697931798) (lf 117111747322053) (lf 117111747322053)) (lf 68727329415253) (lf 9371765723749927010320)) (node (node (lf 86441664234464075638292494) (lf 141301337702470) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12322848423588720590862) (lf 84670315036698) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 2089087) (lf 8043564129339985739806)) (node (node (lf 846773498580074636) (lf 1098953083654291464) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122060287959250) (lf 107759119417412) (lf 122060287959250) (lf 122060287959250)) (lf 3326247) (lf 9150512897748741242926))) (node (node (node (lf 112711552868493) (lf 738678858970333196) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107771) (lf 7453223274187839537166) (lf 8389107771) (lf 8389107771)) (lf 106390194915959185433296928) (lf 3162487)) (node (node (lf 47832447049751) (lf 1157532866709061658) (lf 47832447049751) (lf 47832447049751)) (node (lf 40136939708425) (lf 6979895318) (lf 40136939708425) (lf 40136939708425)) (lf 66528440377399) (lf 6420241640352802766872)) (node (node (lf 1319065) (lf 1126015366369067090) (lf 1319065) (lf 1319065)) (node (lf 14027448521) (lf 9002893903664964468772) (lf 14027448521) (lf 14027448521)) (lf 3219847) (lf 8855419026968287068190)) (node (node (lf 7583703087) (lf 639588119879991308) (lf 7583703087) (lf 7583703087)) (node (lf 14564368537) (lf 137447141720134) (lf 14564368537) (lf 14564368537)) (lf 3350935) (lf 9371900852629469298742)))) (node (node (node (node (lf 1613957) (lf 9372062992111659581512) (lf 1613957) (lf 1613957)) (node (lf 64325524299813) (lf 738667309400621068) (lf 64325524299813) (lf 64325524299813)) (lf 138003676356819) (lf 3539273)) (node (node (lf 96217938911371) (lf 1157509776159227918) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819292319) (lf 78072305467406) (lf 12819292319) (lf 12819292319)) (lf 66527500509225) (lf 3539327)) (node (node (lf 87421711769739) (lf 945846092506480676) (lf 87421711769739) (lf 87421711769739)) (node (lf 120410416439435) (lf 882790193923670042) (lf 120410416439435) (lf 120410416439435)) (lf 2056315) (lf 7527046286976412385308)) (node (node (lf 31338833174565) (lf 909801896485765128) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327403610181) (lf 9224471005331995918372) (lf 64327403610181) (lf 64327403610181)) (lf 3457297) (lf 9372062974519473537064))) (node (node (node (lf 110512261177481) (lf 9298276037806919712880) (lf 110512261177481) (lf 110512261177481)) (node (lf 12752191671) (lf 945832893065248780) (lf 12752191671) (lf 12752191671)) (lf 6241820701) (lf 3539291)) (node (node (lf 79724190736521) (lf 1098956382188871694) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515681) (lf 1098962979258581014) (lf 1515681) (lf 1515681)) (lf 139654084542638) (lf 8855148803294062952464)) (node (node (lf 10478164998020239958028) (lf 107760797139012) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 121509793849485) (lf 945840589646643226) (lf 121509793849485) (lf 121509793849485)) (lf 138555311210682) (lf 9371927859933582409756)) (node (node (lf 163831125229612) (lf 7748371176069194350600) (lf 163831125229612) (lf 163831125229612)) (node (lf 9003002018649834406084) (lf 1098989367538040870) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3490079) (lf 9150503889449974857772))) (node (node (node (lf 42333143965709) (lf 945844441561317384) (lf 42333143965709) (lf 42333143965709)) (node (lf 8254890043) (lf 945833992576483342) (lf 8254890043) (lf 8254890043)) (lf 8523603999) (lf 3211625)) (node (node (lf 14295474309) (lf 141301337702422) (lf 14295474309) (lf 14295474309)) (node (lf 112163609419908) (lf 134148203528214) (lf 112163609419908) (lf 112163609419908)) (lf 13724936103172250681428) (lf 9372026932528314974224)) (node (node (lf 122606218076303) (lf 141304022384710) (lf 122606218076303) (lf 122606218076303)) (node (lf 122609439694991) (lf 1125984577426210842) (lf 122609439694991) (lf 122609439694991)) (lf 17114816703) (lf 7527109338470707314718)) (node (node (lf 103365704188044) (lf 9002956938666584981512) (lf 103365704188044) (lf 103365704188044)) (node (lf 5973401685) (lf 1126007667170279492) (lf 5973401685) (lf 5973401685)) (lf 3195179) (lf 8855419035764380090414))) (node (node (node (lf 112711552966797) (lf 882794047046451212) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107381) (lf 738668412133474318) (lf 12685107381) (lf 12685107381)) (lf 2105567) (lf 3408249)) (node (node (lf 10330573028833030774806) (lf 945844442769276954) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 99135754527527676485861384) (lf 111057654333462) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 69826975260727) (lf 9371765728147973521432)) (node (node (lf 160531650773029) (lf 141304022384744) (lf 160531650773029) (lf 160531650773029)) (node (lf 16174948553) (lf 945846087204782116) (lf 16174948553) (lf 16174948553)) (lf 3416479) (lf 9372026940224896368670)) (node (node (lf 7583703081) (lf 882782497342144524) (lf 7583703081) (lf 7583703081)) (node (lf 1794139) (lf 9224317903835385970762) (lf 1794139) (lf 1794139)) (lf 3473729) (lf 9150666024534118629430))))) (node (node (node (node (node (lf 1138821) (lf 8855355991966666555450) (lf 1138821) (lf 1138821)) (node (lf 11879686313) (lf 1098955282677153804) (lf 11879686313) (lf 11879686313)) (node (lf 67626072694811) (lf 1098993765584797778) (lf 67626072694811) (lf 67626072694811)) (lf 3195205)) (node (node (lf 7527046286980775231620) (lf 945832896219463692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16980091061) (lf 945833992576614414) (lf 16980091061) (lf 16980091061)) (lf 1810593) (lf 3187075)) (node (node (lf 1269787) (lf 88521021767706) (lf 1269787) (lf 1269787)) (node (lf 114362699776136) (lf 1126034055449444374) (lf 114362699776136) (lf 114362699776136)) (lf 13798705064518622036022) (lf 6346391615862070296604)) (node (node (lf 810742502202318980) (lf 5682227753418909384712) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7718215763) (lf 7748542328248197529636) (lf 7718215763) (lf 7718215763)) (lf 3293449) (lf 8855256902879259574312))) (node (node (node (lf 40133852274697) (lf 9372026965513663807564) (lf 40133852274697) (lf 40133852274697)) (node (lf 1548469) (lf 9224110704167666089996) (lf 1548469) (lf 1548469)) (lf 120410684874907) (lf 3342667)) (node (node (lf 7600770206283894702214) (lf 88520216068110) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 499761) (lf 945833994992893966) (lf 499761) (lf 499761)) (lf 8389533773) (lf 5829873768000938803216)) (node (node (lf 120409073868939) (lf 17247551526) (lf 120409073868939) (lf 120409073868939)) (node (lf 1679437) (lf 1098962979258679322) (lf 1679437) (lf 1679437)) (lf 68727731871803) (lf 9371765730346996776988)) (node (node (lf 57727112224777) (lf 6051225685288554807304) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564368595) (lf 107759119400998) (lf 14564368595) (lf 14564368595)) (lf 3424537) (lf 8855220876281263800364))) (node (node (node (lf 7379454317793297612932) (lf 88521021857818) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416639157) (lf 945832895481266188) (lf 12416639157) (lf 12416639157)) (lf 16980353243) (lf 3473761)) (node (node (lf 114910844559501) (lf 141297579147286) (lf 114910844559501) (lf 114910844559501)) (node (lf 9445588753034933305504) (lf 909817289648668694) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 8255348851) (lf 7379472327789397770256)) (node (node (lf 14832345229) (lf 141300398358596) (lf 14832345229) (lf 14832345229)) (node (lf 990906280989769868) (lf 909811794104107034) (lf 990906280989769868) (lf 990906280989769868)) (lf 8389566525) (lf 6420241643651337650206)) (node (node (lf 3020201997) (lf 945830694041731080) (lf 3020201997) (lf 3020201997)) (node (lf 65427317907539) (lf 1126015363751493670) (lf 65427317907539) (lf 65427317907539)) (lf 3309861) (lf 9372080991117006307372))) (node (node (node (lf 86321394720907) (lf 141296371941384) (lf 86321394720907) (lf 86321394720907)) (node (lf 16845873339) (lf 7231817309306648477710) (lf 16845873339) (lf 16845873339)) (lf 14967038159) (lf 3342701)) (node (node (lf 116560313385092) (lf 17247944726) (lf 116560313385092) (lf 116560313385092)) (node (lf 179225630408775) (lf 945863679390810134) (lf 179225630408775) (lf 179225630408775)) (lf 138555110105300) (lf 7526974227183351070744)) (node (node (lf 1318945) (lf 1157562556744679498) (lf 1318945) (lf 1318945)) (node (lf 5436465225) (lf 90166933110820) (lf 5436465225) (lf 5436465225)) (lf 1056889) (lf 9297996769550045495326)) (node (node (lf 3154436111) (lf 9224470989938833129480) (lf 3154436111) (lf 3154436111)) (node (lf 8120901657) (lf 115455700910150) (lf 8120901657) (lf 8120901657)) (lf 3457327) (lf 9371765743541136310324)))) (node (node (node (node (lf 1122437) (lf 9371927876426256826426) (lf 1122437) (lf 1122437)) (node (lf 16174686353) (lf 7231817308207136849932) (lf 16174686353) (lf 16174686353)) (node (lf 104576584825608357357895706) (lf 1126015363751788626) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162439)) (node (node (lf 43432789811215) (lf 1157559254048997388) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523341879) (lf 1125977980355788814) (lf 8523341879) (lf 8523341879)) (lf 2105553) (lf 3375485)) (node (node (lf 3959660571) (lf 141298250334244) (lf 3959660571) (lf 3959660571)) (node (lf 1663051) (lf 738675005982015514) (lf 1663051) (lf 1663051)) (lf 66528440393817) (lf 7600770212876601507868)) (node (node (lf 98967590576260) (lf 639585915353808904) (lf 98967590576260) (lf 98967590576260)) (node (lf 12470512453668972429395) (lf 9224281854147646013476) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 3326221) (lf 9297996775047603634216))) (node (node (node (lf 84122371432583) (lf 9372081009808703979598) (lf 84122371432583) (lf 84122371432583)) (node (lf 134702591025317) (lf 76972793577484) (lf 134702591025317) (lf 134702591025317)) (lf 8191345281055680184474) (lf 3391829)) (node (node (lf 7600842271574514024582) (lf 945833992576573454) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564833) (lf 9224470993237368012814) (lf 1564833) (lf 1564833)) (lf 200119438671948) (lf 7526974222785304559632)) (node (node (lf 981886983818403978) (lf 141301337702438) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 6241755211) (lf 7453367395972985421850) (lf 6241755211) (lf 6241755211)) (lf 13946297033705831219258) (lf 7527172387765978988572)) (node (node (lf 101166882300068) (lf 7453178234893030866952) (lf 101166882300068) (lf 101166882300068)) (node (lf 134704470319301) (lf 115454224416806) (lf 134704470319301) (lf 134704470319301)) (lf 3391773) (lf 9371765739143089799212))) (node (node (node (lf 10403029131) (lf 88519813021704) (lf 10403029131) (lf 10403029131)) (node (lf 12416622761) (lf 9224470992137856385036) (lf 12416622761) (lf 12416622761)) (lf 14832738461) (lf 3162467)) (node (node (lf 221207) (lf 17247289366) (lf 221207) (lf 221207)) (node (lf 178125984563269) (lf 90167872618518) (lf 178125984563269) (lf 178125984563269)) (lf 8255332435) (lf 8043555114444149587984)) (node (node (lf 52228882915343) (lf 111061479538758) (lf 52228882915343) (lf 52228882915343)) (node (lf 44535523139655) (lf 9002956948562189631514) (lf 44535523139655) (lf 44535523139655)) (lf 9445872513900345000124) (lf 8043555122140730982430)) (node (node (lf 3020201997) (lf 909801896486158344) (lf 3020201997) (lf 3020201997)) (node (lf 65427317907527) (lf 1126034055449444390) (lf 65427317907527) (lf 65427317907527)) (lf 3227943) (lf 8855274920576303972398))) (node (node (node (lf 112711552835723) (lf 141296639590412) (lf 112711552835723) (lf 112711552835723)) (node (lf 1126004373065261210) (lf 738668406764765198) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14966972575) (lf 3506545)) (node (node (lf 30238650343447) (lf 88521021112346) (lf 30238650343447) (lf 30238650343447)) (node (lf 44535120453701) (lf 1126007667169984534) (lf 44535120453701) (lf 44535120453701)) (lf 138554908508340) (lf 7526983234382605828120)) (node (node (lf 270353) (lf 1098993768604794962) (lf 270353) (lf 270353)) (node (lf 5436416017) (lf 7453367401470543560740) (lf 5436416017) (lf 5436416017)) (lf 2105593) (lf 9371864810638310735902)) (node (node (lf 104465417232526) (lf 7231763265011608305676) (lf 104465417232526) (lf 104465417232526)) (node (lf 14564384921) (lf 137447141605446) (lf 14564384921) (lf 14564384921)) (lf 3473723) (lf 9150485880549023481910)))) (node (node (node (node (lf 11074117765) (lf 9150548940839411433544) (lf 11074117765) (lf 11074117765)) (node (lf 1523892) (lf 9002704739286475030540) (lf 1523892) (lf 1523892)) (lf 121510733373595) (lf 3293511)) (node (node (lf 1216014783430770703) (lf 88520215674894) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12819325103) (lf 9002893891570336563214) (lf 12819325103) (lf 12819325103)) (lf 66528037642313) (lf 3506557)) (node (node (lf 6107160603) (lf 141298250596388) (lf 6107160603) (lf 6107160603)) (node (lf 181425459019851) (lf 9002749782979330211866) (lf 181425459019851) (lf 181425459019851)) (lf 113643749955258445145505848) (lf 9371657643955939688476)) (node (node (lf 161631833538599) (lf 74769341005832) (lf 161631833538599) (lf 161631833538599)) (node (lf 14631485651) (lf 9224317882944665042980) (lf 14631485651) (lf 14631485651)) (lf 3375377) (lf 9371864816135868874792))) (node (node (node (lf 110512261111943) (lf 9372081014206750490710) (lf 110512261111943) (lf 110512261111943)) (node (lf 65424767508519) (lf 7748515293456293724172) (lf 65424767508519) (lf 65424767508519)) (lf 8389369947) (lf 3424599)) (node (node (lf 82209907429036952849072140) (lf 78072305164302) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548449) (lf 84667093172246) (lf 1548449) (lf 1548449)) (lf 2089167) (lf 7526983229984559317008)) (node (node (lf 10478020867438799962124) (lf 137449758998566) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 114912724082829) (lf 882790197279359002) (lf 114912724082829) (lf 114912724082829)) (lf 140204578660539) (lf 7896134290838605381660)) (node (node (lf 828759099802157192) (lf 7231862342004387381256) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16443449557) (lf 137447141326886) (lf 16443449557) (lf 16443449557)) (lf 3522845) (lf 7527172396562072010796))) (node (node (node (lf 13624369291) (lf 141296371548168) (lf 13624369291) (lf 13624369291)) (node (lf 16711622809) (lf 882783596853772302) (lf 16711622809) (lf 16711622809)) (lf 6376087583) (lf 3309923)) (node (node (lf 14295474329) (lf 111061479538710) (lf 14295474329) (lf 14295474329)) (node (lf 117111478853765) (lf 111055640772630) (lf 117111478853765) (lf 117111478853765)) (lf 64329148440629) (lf 7527172381168909221904)) (node (node (lf 86441664369572614550798358) (lf 17247830086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14027448523) (lf 1125984577426096154) (lf 14027448523) (lf 14027448523)) (lf 14093889002893577273406) (lf 8855220868584682405918)) (node (node (lf 103365905588388) (lf 1125974681821167624) (lf 103365905588388) (lf 103365905588388)) (node (lf 122060287959250) (lf 945863680867319876) (lf 122060287959250) (lf 122060287959250)) (lf 3457321) (lf 8855401021365870575662))) (node (node (node (lf 95118293049477) (lf 1157515273583230988) (lf 95118293049477) (lf 95118293049477)) (node (lf 8389107765) (lf 7748371179367729233934) (lf 8389107765) (lf 8389107765)) (lf 1827037) (lf 3211639)) (node (node (lf 1253401) (lf 88521021374490) (lf 1253401) (lf 1253401)) (node (lf 57730333745223) (lf 7919419414) (lf 57730333745223) (lf 57730333745223)) (lf 69827109511255) (lf 6862963498122637312024)) (node (node (lf 1319057) (lf 1157562557281550418) (lf 1319057) (lf 1319057)) (node (lf 14027432137) (lf 882795694837497892) (lf 14027432137) (lf 14027432137)) (lf 3252619) (lf 9298140884738121613342)) (node (node (lf 3288703017) (lf 693631310174011404) (lf 3288703017) (lf 3288703017)) (node (lf 16711885001) (lf 945866979402203210) (lf 16711885001) (lf 16711885001)) (lf 3375425) (lf 8855401025763917086774)))) (node (node (node (node (lf 13221798021) (lf 9372081006510169096264) (lf 13221798021) (lf 13221798021)) (node (lf 11363716799950966136868) (lf 7748371178268217606156) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 138003676356811) (lf 3162443)) (node (node (lf 113810124955787) (lf 738668406630522894) (lf 113810124955787) (lf 113810124955787)) (node (lf 17114325175) (lf 1098956382189174798) (lf 17114325175) (lf 17114325175)) (lf 1621361844068098120) (lf 5829855753602429288464)) (node (node (lf 102814874558603) (lf 141298250874916) (lf 102814874558603) (lf 102814874558603)) (node (lf 119860593524939) (lf 84667093270554) (lf 119860593524939) (lf 119860593524939)) (lf 69827377979507) (lf 6862972507520915324956)) (node (node (lf 22542605918217) (lf 945830694041600008) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672045637) (lf 1125990074984349732) (lf 64327672045637) (lf 64327672045637)) (lf 3490065) (lf 9372080988917983051816))) (node (node (node (lf 110512261243017) (lf 9372063014101892137072) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639465) (lf 76972793839628) (lf 3825639465) (lf 3825639465)) (lf 8389369933) (lf 3318163)) (node (node (lf 97316511015053) (lf 1157559254183215118) (lf 97316511015053) (lf 97316511015053)) (node (lf 2105529) (lf 1125984577425457174) (lf 2105529) (lf 2105529)) (lf 1974385) (lf 9297870661063897497616)) (node (node (lf 10537361549) (lf 141300398080068) (lf 10537361549) (lf 10537361549)) (node (lf 114912724033677) (lf 84669375234074) (lf 114912724033677) (lf 114912724033677)) (lf 139654822838458) (lf 9372026939125384740892)) (node (node (lf 19998818348) (lf 738665112659066888) (lf 19998818348) (lf 19998818348)) (node (lf 1761367) (lf 1126010965704917030) (lf 1761367) (lf 1761367)) (lf 3522847) (lf 9298077842039919706156))) (node (node (node (lf 42334217707533) (lf 1157540562082611208) (lf 42334217707533) (lf 42334217707533)) (node (lf 8254906427) (lf 78072305074190) (lf 8254906427) (lf 8254906427)) (lf 14967070935) (lf 3309929)) (node (node (lf 14295670941) (lf 17247830038) (lf 14295670941) (lf 14295670941)) (node (lf 116561655931012) (lf 7919157270) (lf 116561655931012) (lf 116561655931012)) (lf 13724936103172250681396) (lf 9372080975723843518480)) (node (node (lf 855771900802187406) (lf 1157540566511796298) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13893197967) (lf 882795691481808932) (lf 13893197967) (lf 13893197967)) (lf 1153061709118423230) (lf 7600896314765679738910)) (node (node (lf 846773498580074636) (lf 945830696458010632) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5973401625) (lf 1098986069137719364) (lf 5973401625) (lf 5973401625)) (lf 3244331) (lf 9298140893534214635566))) (node (node (node (lf 6346382602072256233604) (lf 909815644810723340) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12685107373) (lf 9224110705267177717774) (lf 12685107373) (lf 12685107373)) (lf 1826977) (lf 3424633)) (node (node (lf 84628054252200188107210760) (lf 1157540563290570778) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 114912455598217) (lf 111058593857558) (lf 114912455598217) (lf 114912455598217)) (lf 65428660084791) (lf 7896125281440327368728)) (node (node (lf 160532187643941) (lf 141303619698804) (lf 160532187643941) (lf 160532187643941)) (node (lf 1728595) (lf 90166933372964) (lf 1728595) (lf 1728595)) (lf 3449251) (lf 9298275992726942973982)) (node (node (lf 7583703057) (lf 76970511745036) (lf 7583703057) (lf 7583703057)) (node (lf 51133398278219) (lf 1126010965705162826) (lf 51133398278219) (lf 51133398278219)) (lf 3506497) (lf 9372026953419035902006))))) (node (node (node (node (node (lf 1138823) (lf 9298077849736501100602) (lf 1138823) (lf 1138823)) (node (lf 11879686289) (lf 76973732970508) (lf 11879686289) (lf 11879686289)) (node (lf 67626072629275) (lf 1126015363751673938) (lf 67626072629275) (lf 67626072629275)) (lf 3227973)) (node (node (lf 7527046286980976582788) (lf 76972793536524) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16980091037) (lf 78072305205262) (lf 16980091037) (lf 16980091037)) (lf 1777873) (lf 3219847)) (node (node (lf 2080612379) (lf 141297579900954) (lf 2080612379) (lf 2080612379)) (node (lf 118760746287240) (lf 137447141720086) (lf 118760746287240) (lf 118760746287240)) (lf 13798732086116386258998) (lf 6420178592157042720796)) (node (node (lf 98967590600869) (lf 6051162634893771505672) (lf 98967590600869) (lf 98967590600869)) (node (lf 6107619411) (lf 909817291662245924) (lf 6107619411) (lf 6107619411)) (lf 3178765) (lf 9150404808059149271080))) (node (node (node (lf 40134926016521) (lf 9372062994310682837068) (lf 40134926016521) (lf 40134926016521)) (node (lf 1482917) (lf 882782497342275596) (lf 1482917) (lf 1482917)) (lf 138003407855771) (lf 3457359)) (node (node (lf 7600842263877932630150) (lf 141296774201358) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 96718788214909369626001440) (lf 9224317870850037137422) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8389533741) (lf 6346382602065745772560)) (node (node (lf 837756402579759242) (lf 111061479538726) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 5436448843) (lf 84670314496026) (lf 5436448843) (lf 5436448843)) (lf 69827243696187) (lf 7600896313666168111132)) (node (node (lf 89464347826477860678565896) (lf 693629111956094984) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 121510330785989) (lf 107760058925094) (lf 121510330785989) (lf 121510330785989)) (lf 3473689) (lf 9297942734051098345516))) (node (node (node (lf 7379454317793767399558) (lf 17247830049) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416639145) (lf 9224317869750525509644) (lf 12416639145) (lf 12416639145)) (lf 14832853149) (lf 3490145)) (node (node (lf 7674638256168252850316) (lf 90170758299670) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1613893) (lf 945846087204503574) (lf 1613893) (lf 1613893)) (lf 7852679251) (lf 7527046280379342618640)) (node (node (lf 8117414157133615939724) (lf 1157559257807093828) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 990904631520952460) (lf 9002920919765170602010) (lf 990904631520952460) (lf 990904631520952460)) (lf 114852675792889672658288700) (lf 6862963501421172195358)) (node (node (lf 368677) (lf 74773770321928) (lf 368677) (lf 368677)) (node (lf 65426781003847) (lf 7919697958) (lf 65426781003847) (lf 65426781003847)) (lf 3326245) (lf 7896026214343152943150))) (node (node (node (lf 95117487743115) (lf 725157614727577612) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819325083) (lf 693632412638461966) (lf 12819325083) (lf 12819325083)) (lf 17114587351) (lf 3285391)) (node (node (lf 116560313417860) (lf 137449758998550) (lf 116560313417860) (lf 116560313417860)) (node (lf 179226167279687) (lf 107759119400982) (lf 179226167279687) (lf 179226167279687)) (lf 138555110105268) (lf 7600761203478323494936)) (node (node (lf 270367) (lf 115455700910113) (lf 270367) (lf 270367)) (node (lf 7583965261) (lf 1098968476816818212) (lf 7583965261) (lf 7583965261)) (lf 1056881) (lf 9371783745845017919518)) (node (node (lf 11142112670088899641358) (lf 1125974681821560840) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14564384981) (lf 115456640434246) (lf 14564384981) (lf 14564384981)) (lf 3391797) (lf 9371864822732938641460)))) (node (node (node (node (lf 11074084997) (lf 9372062984415078187066) (lf 11074084997) (lf 11074084997)) (node (lf 12550856885) (lf 693631313126834188) (lf 12550856885) (lf 12550856885)) (node (lf 121510733439179) (lf 1126034055449444456) (lf 121510733439179) (lf 121510733439179)) (lf 3211591)) (node (node (lf 43433863553039) (lf 141296640376844) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228243487) (lf 882783596988366862) (lf 4228243487) (lf 4228243487)) (lf 1712289) (lf 3391869)) (node (node (lf 6107144219) (lf 882795697723179044) (lf 6107144219) (lf 6107144219)) (node (lf 50033081294923) (lf 7453223280784909303834) (lf 50033081294923) (lf 50033081294923)) (lf 66528440295513) (lf 7895918118056491204636)) (node (node (lf 1324087980348211239) (lf 6051171642093026263048) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120410953392339) (lf 945846088681275428) (lf 120410953392339) (lf 120410953392339)) (lf 3211535) (lf 9371783751342576058408))) (node (node (node (lf 110510650499207) (lf 9372026969911710318676) (lf 110510650499207) (lf 110510650499207)) (node (lf 16443187381) (lf 1098955282677284876) (lf 16443187381) (lf 16443187381)) (lf 9224371956933029675162) (lf 3424597)) (node (node (lf 9346855575561) (lf 945844441963970574) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105535) (lf 738675003700232214) (lf 2105535) (lf 2105535)) (lf 200119438671916) (lf 7600761199080276983824)) (node (node (lf 981886983952621706) (lf 17247830054) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5167996941) (lf 7748515301152875118618) (lf 5167996941) (lf 5167996941)) (lf 13946306040905085960250) (lf 8043681221830785957916)) (node (node (lf 96768365985928) (lf 7748326140072920563720) (lf 96768365985928) (lf 96768365985928)) (node (lf 14295916741) (lf 6979895334) (lf 14295916741) (lf 14295916741)) (lf 3440925) (lf 7527109346167288709164))) (node (node (node (lf 13624254603) (lf 725164211529007112) (lf 13624254603) (lf 13624254603)) (node (lf 12416622745) (lf 693632409685639182) (lf 12416622745) (lf 12416622745)) (lf 16980353181) (lf 3195235)) (node (node (lf 679959) (lf 107762944606230) (lf 679959) (lf 679959)) (node (lf 178126521434181) (lf 1125990074983677974) (lf 178126521434181) (lf 178126521434181)) (lf 2007157) (lf 9297933711458680799248)) (node (node (lf 34636696838159) (lf 141300800766022) (lf 34636696838159) (lf 34636696838159)) (node (lf 52232104534087) (lf 945840592062660634) (lf 52232104534087) (lf 52232104534087)) (lf 1153060609606779068) (lf 9150359766565317345310)) (node (node (lf 97318390243469) (lf 945830694041993224) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426780905495) (lf 137447141720102) (lf 65426780905495) (lf 65426780905495)) (lf 3260711) (lf 9297996778346138517550))) (node (node (node (lf 95118293082253) (lf 725164211797442572) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124077) (lf 7231862345302922264590) (lf 4094124077) (lf 4094124077)) (lf 17114587295) (lf 3178869)) (node (node (lf 47830836387863) (lf 141297579245594) (lf 47830836387863) (lf 47830836387863)) (node (lf 48933166964805) (lf 111055641034774) (lf 48933166964805) (lf 48933166964805)) (lf 1135043461982617780) (lf 9297870665461944008728)) (node (node (lf 1319071) (lf 1157559258746617938) (lf 1319071) (lf 1319071)) (node (lf 7583965201) (lf 7748515306650433257508) (lf 7583965201) (lf 7583965201)) (lf 2105585) (lf 8043708244528061857822)) (node (node (lf 3288719401) (lf 639588117598289932) (lf 3288719401) (lf 3288719401)) (node (lf 14564368585) (lf 134148338384966) (lf 14564368585) (lf 14564368585)) (lf 3506491) (lf 9371846809433940754486)))) (node (node (node (node (lf 13221601413) (lf 9298239987019668127816) (lf 13221601413) (lf 13221601413)) (node (lf 1523894) (lf 738667307253137420) (lf 1523894) (lf 1523894)) (lf 138003542139035) (lf 3342663)) (node (node (lf 87420906365063) (lf 141296773808142) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819325087) (lf 9224254820455253835790) (lf 12819325087) (lf 12819325087)) (lf 66528037642281) (lf 3383707)) (node (node (lf 50031738740763) (lf 909817295487451172) (lf 50031738740763) (lf 50031738740763)) (node (lf 120410416455883) (lf 738675009203240986) (lf 120410416455883) (lf 120410416455883)) (lf 113643749955257345633878072) (lf 6420241642551826022428)) (node (node (lf 1384489) (lf 882780298318888968) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 1125990074984235044) (lf 1744981) (lf 1744981)) (lf 3408145) (lf 9298239969427482083368))) (node (node (node (lf 110512261111941) (lf 9372026973210245202010) (lf 110512261111941) (lf 110512261111941)) (node (lf 65425170161703) (lf 882782499758440460) (lf 65425170161703) (lf 65425170161703)) (lf 6241869853) (lf 3359067)) (node (node (lf 82209907429036952849072136) (lf 88520216346638) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105533) (lf 909811792090447894) (lf 2105533) (lf 2105533)) (lf 2089135) (lf 7895918111459421437968)) (node (node (lf 10478164998020239958042) (lf 141304022384678) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 121509793849541) (lf 9224254827052323602458) (lf 121509793849541) (lf 121509793849541)) (lf 139654890217690) (lf 8043708243428550230044)) (node (node (lf 3959808045) (lf 738665110377365512) (lf 3959808045) (lf 3959808045)) (node (lf 14832804037) (lf 945866977925742630) (lf 14832804037) (lf 14832804037)) (lf 3359007) (lf 7600977387255553949740))) (node (node (node (lf 1155085) (lf 909815644542287880) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 78070023372814) (lf 1531963) (lf 1531963)) (lf 6376054815) (lf 3342691)) (node (node (lf 14295670937) (lf 141300800765974) (lf 14295670937) (lf 14295670937)) (node (lf 116561924391109) (lf 115454224154646) (lf 116561924391109) (lf 116561924391109)) (lf 68727597867093) (lf 7600977371862391160848)) (node (node (lf 86441664369572614550798350) (lf 141303619682374) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14027448463) (lf 1098962979393536026) (lf 14027448463) (lf 14027448463)) (lf 14093889002893308837950) (lf 9371765731446508404766)) (node (node (lf 96768634421388) (lf 909801898499457032) (lf 96768634421388) (lf 96768634421388)) (node (lf 122060287959250) (lf 945863681806843972) (lf 122060287959250) (lf 122060287959250)) (lf 3522857) (lf 9150548926545760272430))) (node (node (node (lf 112710479093893) (lf 88520081588236) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389107757) (lf 738668411193950222) (lf 8389107757) (lf 8389107757)) (lf 1827033) (lf 3252619)) (node (node (lf 48929945346057) (lf 909815645750247450) (lf 48929945346057) (lf 48929945346057)) (node (lf 57729259986953) (lf 137447141326870) (lf 57729259986953) (lf 57729259986953)) (lf 69827109511223) (lf 7527046284777389129752)) (node (node (lf 1351717) (lf 141303619682408) (lf 1351717) (lf 1351717)) (node (lf 16174948557) (lf 9224254832549881741348) (lf 16174948557) (lf 16174948557)) (lf 3318163) (lf 9371927861033094037534)) (node (node (lf 3288702993) (lf 738667307118805004) (lf 3288702993) (lf 3288702993)) (node (lf 14564270233) (lf 9002956974950468698186) (lf 14564270233) (lf 14564270233)) (lf 3408193) (lf 9150548930943806783542)))) (node (node (node (node (lf 9597689991) (lf 9298086866831360507980) (lf 9597689991) (lf 9597689991)) (node (lf 12416622757) (lf 738667311682322444) (lf 12416622757) (lf 12416622757)) (lf 122610245001371) (lf 3195211)) (node (node (lf 113811198697611) (lf 738678859104550926) (lf 113811198697611) (lf 113811198697611)) (node (lf 12819226783) (lf 909805197034340366) (lf 12819226783) (lf 12819226783)) (lf 1621361844068098088) (lf 6346364587667236257808)) (node (node (lf 120409073885339) (lf 141298250989604) (lf 120409073885339) (lf 120409073885339)) (node (lf 113263389532298) (lf 909811792090546202) (lf 113263389532298) (lf 113263389532298)) (lf 69827377979483) (lf 7527055294175667142684)) (node (node (lf 57727112241189) (lf 74773770190856) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544308438262711230546) (lf 107756837699622) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3522833) (lf 6862972516317008347180))) (node (node (node (lf 6198790635083801870468) (lf 9372081028500401651824) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8120639541) (lf 1098955282677547020) (lf 8120639541) (lf 8120639541)) (lf 8389369885) (lf 3375457)) (node (node (lf 114908697059469) (lf 141296774594574) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450145) (lf 90162503909398) (lf 1450145) (lf 1450145)) (lf 13577380161131920359472) (lf 7379454313390888255504)) (node (node (lf 12684861595) (lf 909834887673495620) (lf 12684861595) (lf 12684861595)) (node (lf 990906280989769924) (lf 84670314758170) (lf 990906280989769924) (lf 990906280989769924)) (lf 2072701) (lf 9372080982320913285148)) (node (node (lf 19998916652) (lf 9002749773083725561864) (lf 19998916652) (lf 19998916652)) (node (lf 65426915254355) (lf 115455700910118) (lf 65426915254355) (lf 65426915254355)) (lf 3178789) (lf 9371864818334892130348))) (node (node (node (lf 42334217805837) (lf 141296371826696) (lf 42334217805837) (lf 42334217805837)) (node (lf 8254873627) (lf 1098956382188781582) (lf 8254873627) (lf 8254873627)) (lf 14967070927) (lf 3178861)) (node (node (lf 98966516727940) (lf 134151224066070) (lf 98966516727940) (lf 98966516727940)) (node (lf 116561924366468) (lf 137447141064726) (lf 116561924366468) (lf 116561924366468)) (lf 13724918087124272185396) (lf 5829873772398985314328)) (node (node (lf 999903581619609754) (lf 141300801011786) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14966972559) (lf 90164651409444) (lf 14966972559) (lf 14966972559)) (lf 2105473) (lf 8043618172535514284062)) (node (node (lf 1433647) (lf 9224317867551502254088) (lf 1433647) (lf 1433647)) (node (lf 5973385289) (lf 9224471022924181962820) (lf 5973385289) (lf 5973385289)) (lf 3260715) (lf 9298239972726016966702))) (node (node (node (lf 7526974222789667537028) (lf 1157536164304470028) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685107357) (lf 882783596853903374) (lf 12685107357) (lf 12685107357)) (lf 1810649) (lf 3449251)) (node (node (lf 10330573028833030774792) (lf 88521021653018) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 119310502109321) (lf 1126010965704917014) (lf 119310502109321) (lf 119310502109321)) (lf 69826975031351) (lf 9371864807339775852568)) (node (node (lf 160532187676709) (lf 1157562559563251828) (lf 160532187676709) (lf 160532187676709)) (node (lf 50033618231379) (lf 1098968476817080356) (lf 50033618231379) (lf 50033618231379)) (lf 3482023) (lf 9372080983420424912926)) (node (node (lf 11879702701) (lf 909804095509020684) (lf 11879702701) (lf 11879702701)) (node (lf 51133398212635) (lf 1098989367672602698) (lf 51133398212635) (lf 51133398212635)) (lf 3522881) (lf 9372062982216054931510))))) (node (node (node (node (node (lf 9262121092) (lf 8855419042361449857082) (lf 9262121092) (lf 9262121092)) (node (lf 16174686381) (lf 6051225687487578062860) (lf 16174686381) (lf 16174686381)) (node (lf 104575551798932480008470554) (lf 1098993765719113810) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3293509)) (node (node (lf 1171471) (lf 141296640262156) (lf 1171471) (lf 1171471)) (node (lf 4228341807) (lf 1098956382188912654) (lf 4228341807) (lf 4228341807)) (lf 2105561) (lf 3244411)) (node (node (lf 32437673631771) (lf 1125988427864424474) (lf 32437673631771) (lf 32437673631771)) (node (lf 118761216090248) (lf 738675003834531866) (lf 118761216090248) (lf 118761216090248)) (lf 2039929) (lf 6862900449926877265948)) (node (node (lf 94569275629700) (lf 630578717172793352) (lf 94569275629700) (lf 94569275629700)) (node (lf 7718232147) (lf 9002920925262728740900) (lf 7718232147) (lf 7718232147)) (lf 3244301) (lf 9371765736944066543656))) (node (node (node (lf 40134926082057) (lf 9372081008709192351820) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443154597) (lf 76970511876108) (lf 16443154597) (lf 16443154597)) (lf 138003407790235) (lf 3277139)) (node (node (lf 7600842271574581174410) (lf 909815644944941070) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1564857) (lf 1098956382189453326) (lf 1564857) (lf 1564857)) (lf 7583932461) (lf 6420169578360718196752)) (node (node (lf 981871590655615114) (lf 141300800765990) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5167996997) (lf 1125984577425555482) (lf 5167996997) (lf 5167996997)) (lf 69827243499579) (lf 8043618171436002656284)) (node (node (lf 97318121808009) (lf 7231817306008113594376) (lf 97318121808009) (lf 97318121808009)) (node (lf 134705007206611) (lf 1126007667169984550) (lf 134705007206611) (lf 134705007206611)) (lf 3490073) (lf 7527091331768779194412))) (node (node (node (lf 7379454317793767399556) (lf 725156514947497992) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416639129) (lf 1098955282677825548) (lf 12416639129) (lf 12416639129)) (lf 14832804045) (lf 3514795)) (node (node (lf 7674638256168252850312) (lf 141298250317846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 46734412161093) (lf 90166933094422) (lf 46734412161093) (lf 46734412161093)) (lf 8255365235) (lf 7600833256674315042832)) (node (node (lf 17044242358287) (lf 141300398473284) (lf 17044242358287) (lf 17044242358287)) (node (lf 990906280989720716) (lf 909811795043631130) (lf 990906280989720716) (lf 990906280989720716)) (lf 139105067245757) (lf 7527046288075924013086)) (node (node (lf 499757) (lf 1125974681820905480) (lf 499757) (lf 499757)) (node (lf 47834326425623) (lf 137447141605414) (lf 47834326425623) (lf 47834326425623)) (lf 3162407) (lf 9150404811357684154414))) (node (node (node (lf 95118293049483) (lf 1157503178955145228) (lf 95118293049483) (lf 95118293049483)) (node (lf 16845889723) (lf 7748326143371455447054) (lf 16845889723) (lf 16845889723)) (lf 14967038111) (lf 3457393)) (node (node (lf 2080579607) (lf 738678859909857306) (lf 2080579607) (lf 2080579607)) (node (lf 179226167328839) (lf 1098986069003108374) (lf 179226167328839) (lf 179226167328839)) (lf 1135043461982617780) (lf 7895909108658213191704)) (node (node (lf 270365) (lf 115457378811986) (lf 270365) (lf 270365)) (node (lf 5436448785) (lf 1125990074983694372) (lf 5436448785) (lf 5436448785)) (lf 2105599) (lf 7600977379558972555294)) (node (node (lf 11879702671) (lf 6051171644292049518604) (lf 11879702671) (lf 11879702671)) (node (lf 14564384969) (lf 1126015363751493702) (lf 14564384969) (lf 14564384969)) (lf 3424565) (lf 9372026952319524274228)))) (node (node (node (node (lf 13221568645) (lf 9371864833728054919240) (lf 13221568645) (lf 13221568645)) (node (lf 12483739828) (lf 7748326142271943819276) (lf 12483739828) (lf 12483739828)) (node (lf 138003542139091) (lf 1126034055449460852) (lf 138003542139091) (lf 138003542139091)) (lf 3227975)) (node (node (lf 43433863667727) (lf 1125988426924900364) (lf 43433863667727) (lf 43433863667727)) (node (lf 8523341855) (lf 7748515294555805351950) (lf 8523341855) (lf 8523341855)) (lf 9445732885817342951584) (lf 3416479)) (node (node (lf 50031738724379) (lf 1157532867380150308) (lf 50031738724379) (lf 50031738724379)) (node (lf 181424653697099) (lf 7748371185964799000602) (lf 181424653697099) (lf 181424653697099)) (lf 66528440295481) (lf 8043492070646436053020)) (node (node (lf 161631296618535) (lf 693629111150755848) (lf 161631296618535) (lf 161631296618535)) (node (lf 14363033811) (lf 9002956954059747770404) (lf 14363033811) (lf 14363033811)) (lf 3244303) (lf 8043681228427855724584))) (node (node (node (lf 92919001325703) (lf 9150666042126304673878) (lf 92919001325703) (lf 92919001325703)) (node (lf 16443154597) (lf 76973733101580) (lf 16443154597) (lf 16443154597)) (lf 9224371956933029609626) (lf 3490133)) (node (node (lf 44531361898509) (lf 945833995731091470) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548473) (lf 84664945688598) (lf 1548473) (lf 1548473)) (lf 200118633070636) (lf 6346391609265000529936)) (node (node (lf 1286173) (lf 141303619682342) (lf 1286173) (lf 1286173)) (node (lf 5167947789) (lf 882790196339834906) (lf 5167947789) (lf 5167947789)) (lf 140204713140443) (lf 7600977378459460927516)) (node (node (lf 101166412497032) (lf 693629116385280008) (lf 101166412497032) (lf 101166412497032)) (node (lf 16443416787) (lf 134148203790374) (lf 16443416787) (lf 16443416787)) (lf 3473693) (lf 8043618180232095678508))) (node (node (node (lf 10403045515) (lf 1157509775756574728) (lf 10403045515) (lf 10403045515)) (node (lf 16711622837) (lf 738668406630432782) (lf 16711622837) (lf 16711622837)) (lf 6376087639) (lf 3228003)) (node (node (lf 679963) (lf 10805100566) (lf 679963) (lf 679963)) (node (lf 178126521466949) (lf 107756703236118) (lf 178126521466949) (lf 178126521466949)) (lf 68727597867123) (lf 7527055287578597376016)) (node (node (lf 52231030431767) (lf 115459526115398) (lf 52231030431767) (lf 52231030431767)) (node (lf 43435743043599) (lf 9224317877447106904090) (lf 43435743043599) (lf 43435743043599)) (lf 1153060609204125884) (lf 6862972508620426952734)) (node (node (lf 103915460010125) (lf 74773770584072) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151126) (lf 945863679390826564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309863) (lf 9298077843139431333934))) (node (node (node (lf 112710479126669) (lf 1157509776025010188) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094124061) (lf 738668408912248846) (lf 4094124061) (lf 4094124061)) (lf 761937) (lf 3277173)) (node (node (lf 5838725143) (lf 882794047985975322) (lf 5838725143) (lf 5838725143)) (node (lf 57729259987013) (lf 115454224416790) (lf 57729259987013) (lf 57729259987013)) (lf 66528440377431) (lf 7379454317788934766616)) (node (node (lf 1319069) (lf 141301337997394) (lf 1319069) (lf 1319069)) (node (lf 14027448525) (lf 882795693897973796) (lf 14027448525) (lf 14027448525)) (lf 3187075) (lf 8855364983772758523934)) (node (node (lf 3288719377) (lf 7748272099076415275020) (lf 3288719377) (lf 3288719377)) (node (lf 16711885013) (lf 1126034055449444422) (lf 16711885013) (lf 16711885013)) (lf 3522875) (lf 9371864823832450269238)))) (node (node (node (node (lf 1351813) (lf 9372026963314640552008) (lf 1351813) (lf 1351813)) (node (lf 1482805) (lf 7231862344203410636812) (lf 1482805) (lf 1482805)) (lf 122610245066955) (lf 3457353)) (node (node (lf 96216999387271) (lf 725164211931660302) (lf 96216999387271) (lf 96216999387271)) (node (lf 17114325179) (lf 945833992576876558) (lf 17114325179) (lf 17114325179)) (lf 62129453998121) (lf 3506559)) (node (node (lf 6107389979) (lf 1157536165915082788) (lf 6107389979) (lf 6107389979)) (node (lf 113813212455051) (lf 9224110711864247484442) (lf 113813212455051) (lf 113813212455051)) (lf 140754200232120) (lf 7379472334386467536924)) (node (node (lf 26940786663461) (lf 74771488489480) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327135158341) (lf 1098968476951674916) (lf 64327135158341) (lf 64327135158341)) (lf 3440913) (lf 9372026945722454507560))) (node (node (node (lf 92919001391241) (lf 9372081016405773746266) (lf 92919001391241) (lf 92919001391241)) (node (lf 65424633159703) (lf 9002893890470824935436) (lf 65424633159703) (lf 65424633159703)) (lf 8389369941) (lf 3391835)) (node (node (lf 82209907429036952849055752) (lf 141296774479886) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515697) (lf 84669374873622) (lf 1515697) (lf 1515697)) (lf 1695919) (lf 8043492064049366286352)) (node (node (lf 85837127663781805736280076) (lf 107756837699617) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713566560397) (lf 909811792090808346) (lf 112713566560397) (lf 112713566560397)) (lf 139654890217658) (lf 9371873816738053865500)) (node (node (lf 163831125229612) (lf 7453223270889304653832) (lf 163831125229612) (lf 163831125229612)) (node (lf 16443416773) (lf 111057654333478) (lf 16443416773) (lf 16443416773)) (lf 3408159) (lf 8043699245025388494892))) (node (node (node (lf 24740957921293) (lf 1157536164036034568) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124059) (lf 909805195020648462) (lf 4094124059) (lf 4094124059)) (lf 6375989279) (lf 3178857)) (node (node (lf 12147990661) (lf 115459526115350) (lf 12147990661) (lf 12147990661)) (node (lf 954875284611965060) (lf 6979633174) (lf 954875284611965060) (lf 954875284611965060)) (lf 68727597867061) (lf 9371864802941729341456)) (node (node (lf 86441664369572614550765582) (lf 17247944774) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14966972619) (lf 9224470999834437779482) (lf 14966972619) (lf 14966972619)) (lf 17114816735) (lf 7379535385880762466334)) (node (node (lf 103365905588364) (lf 945830695518486536) (lf 103365905588364) (lf 103365905588364)) (node (lf 14899937495) (lf 9224317900536851087428) (lf 14899937495) (lf 14899937495)) (lf 3162411) (lf 9371909855430677545006))) (node (node (node (lf 112711552835717) (lf 141296639721484) (lf 112711552835717) (lf 112711552835717)) (node (lf 8389107741) (lf 9002749776382260445198) (lf 8389107741) (lf 8389107741)) (lf 1827025) (lf 3277175)) (node (node (lf 10330573015638421454856) (lf 1157536165243994138) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 57729259970569) (lf 945866977925742614) (lf 57729259970569) (lf 57729259970569)) (lf 66528440148023) (lf 8043555118842196099096)) (node (node (lf 1315079681447624741) (lf 17247944808) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14027432081) (lf 909817289648947236) (lf 14027432081) (lf 14027432081)) (lf 3350935) (lf 9298239963929923944478)) (node (node (lf 3288670225) (lf 76968364261388) (lf 3288670225) (lf 3288670225)) (node (lf 16711884953) (lf 945866980341727306) (lf 16711884953) (lf 16711884953)) (lf 3440961) (lf 9298122883533751631926)))) (node (node (node (node (lf 1122313) (lf 8855419052257054507084) (lf 1122313) (lf 1122313)) (node (lf 1515701) (lf 9002749775282748817420) (lf 1515701) (lf 1515701)) (lf 138003676356763) (lf 3244363)) (node (node (lf 113810124955783) (lf 738668412871671822) (lf 113810124955783) (lf 113810124955783)) (node (lf 17114325151) (lf 945833994053369870) (lf 17114325151) (lf 17114325151)) (lf 1621357445551554600) (lf 7526956208386795044880)) (node (node (lf 102815008776331) (lf 1125990077601628196) (lf 102815008776331) (lf 102815008776331)) (node (lf 119860459298954) (lf 945840589646381082) (lf 119860459298954) (lf 119860459298954)) (lf 69827377979451) (lf 7600842270470639566876)) (node (node (lf 57728185999399) (lf 1098953083653898248) (lf 57728185999399) (lf 57728185999399)) (node (lf 12544308438262711230532) (lf 909834881834975270) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3375385) (lf 7527055302971760164908))) (node (node (node (lf 7379382255801213173892) (lf 9372081032898448162936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8120639529) (lf 945832894541742092) (lf 8120639529) (lf 8120639529)) (lf 14832853205) (lf 3408225)) (node (node (lf 114908697059465) (lf 1157562552718147598) (lf 114908697059465) (lf 114908697059465)) (node (lf 2105521) (lf 882795691481792534) (lf 2105521) (lf 2105521)) (lf 140753663295664) (lf 6420241635954756255760)) (node (node (lf 121506572230797) (lf 1157536168062566468) (lf 121506572230797) (lf 121506572230797)) (node (lf 8117504253868195217548) (lf 1125984577425817626) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389615733) (lf 6862945487022662680606)) (node (node (lf 19998916654) (lf 738665113598590984) (lf 19998916654) (lf 19998916654)) (node (lf 65426915254343) (lf 1098993765584617510) (lf 65426915254343) (lf 65426915254343)) (lf 3195173) (lf 9298140892434703007788))) (node (node (node (lf 1207006484530069517) (lf 1098953083653988360) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11585104751533025091610) (lf 6051225688587089690638) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 17114587355) (lf 3244397)) (node (node (lf 116558702772356) (lf 141303619682326) (lf 116558702772356) (lf 116558702772356)) (node (lf 47834058006599) (lf 107756837699606) (lf 47834058006599) (lf 47834058006599)) (lf 13724936101522781667380) (lf 6346382606463792283672)) (node (node (lf 8191210140627843104910) (lf 1157559258209747018) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 999913480378728590) (lf 909817289648685092) (lf 999913480378728590) (lf 999913480378728590)) (lf 1056895) (lf 8855274911780210950174)) (node (node (lf 3288719399) (lf 1098953083654569992) (lf 3288719399) (lf 3288719399)) (node (lf 8120901717) (lf 1126007667170394180) (lf 8120901717) (lf 8120901717)) (lf 3309867) (lf 9372026949020989390894))) (node (node (node (lf 7527046280383705464964) (lf 945832893064945676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16980091067) (lf 78070023503886) (lf 16980091067) (lf 16980091067)) (lf 1810641) (lf 3473785)) (node (node (lf 12416393353) (lf 141297579786266) (lf 12416393353) (lf 12416393353)) (node (lf 118761216090308) (lf 115455700910102) (lf 118761216090308) (lf 118761216090308)) (lf 13798732086666477846614) (lf 9372026936926361485336)) (node (node (lf 1315079681447624741) (lf 141304022384758) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 63227757764691) (lf 90167872897060) (lf 63227757764691) (lf 63227757764691)) (lf 3514795) (lf 7379472340983537303592)) (node (node (lf 11879702697) (lf 945832893064855564) (lf 11879702697) (lf 11879702697)) (node (lf 67626072694859) (lf 9224471026222716846154) (lf 67626072694859) (lf 67626072694859)) (lf 3547567) (lf 9372080996614564446262))))))
set_option maxRecDepth 524288 in
private def p20291 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21742b3856b0ffa1fc41ef85690ffe13542ae85150cfe15f42e9867b0af6165c2b687fb09461fbc25287ab057e0ad46718cdb03b605d44ba81a509da06043c34cdb80aa01c4368816b19b533ae1728ce9859a339e620860a99cb08fc120878700761be2671c1f903f61e1c01c86d099c3121c15d8c9499bf159c2b687fb0ad21ffc1688cdd89461fba66dc36d016d336660d81bc99af122c16082bf00e20322669ccd3059d15be2b785bd02f933561648cd38c1217140be4cd1927e0642667c5c30c0f18ec3034ca38ace15ac3fe856d0ff6124c3f684950f0e00ec65180e2999b00cc01a8006999710f409c460189221804664c6830c95331e1348214998b131c2484cc384d20492660c04b000d31661948c58990315a42b38535084a15c22e8c5d119020b9265fc04f000d32be1b98cae8c7f18fc09c4cbd855a11e40af411b8236001a65dc5e5043532e61c7842a996707f40eb4caf85a20c0225fc37108ba32cc657848f062a0fb416e43798ada0de425f4cb788f211ec1614cb58ada12fa659c43f08820b72658c31506bd30662488c19037532be1b8835e995b014c1af4cab8b62097c2bf85ec9953012c03d46498b02192231fc4710b561a3c31f4ca782de112c03c81448c8b15fc3228470994b2e4c2008b8a87e70fcc28b487390e621c41614ca384060a04650c18103a1248648f89210585327e0b88c95090e0b0a64ec139043616b433e85e699370fc464a4c99844a037262bc30f18ae06f264bc17107ea040264ac1710201056e0b6829502b531a62488c69031d324e13b8c928b97024c2e5858f8cea163a2f4c6950bd115562af85549927158421e82a5027217d4648c68f0b55323e2b284bd054a199c33485f8991b0eb41c84c798cea1a1a613c4710c6a1a5431e4913844a08a450f48e98bae1976341865c9163315c188488d8bae15bc32e84b0909f08bc0c5482f857e0ad400d801503b5184e31d86128ae315a42b3853704aa20bc48288ff0ae206540d0819d109e23a40068c5d030e24040e08c310aeb193c2b9c573184d15c64178905122615a42b385350ada15d447b842111f60f1444685d90ae21724306818f19160b9a446c82f0ad2159c2ba88f70a6e09542b6886311320d6c25c81dd037d218e0f181be8aeb20bc48285690ace14dc12a853507f215b42ba81bf037a077425c83490626071430f88e90ae631743278c31120120be48985690ace14dc12a853507f215b441788b112c225dc4318575037e06f40ee81e3097222f41a483130392187444685710092183463c82e28aeb15b42b385d90bbe15c42ba85c90c42063c1898c8b83ba0d2425c4863832a06840ce8863123a00341128188921f007405148b18ad2159c29a848108f220bc21589130a6e09541fc856d0ad622c448784b903ba06fc2ec85db0ae215cc2e4860d0c9e064c0c78c8b191a125c41d84f90921323648985690ace14dc12a856d121e12e40ee81bf0bb215c430685c90326176c2b9864f05ca13ec2484c8b89ee12641724c3d831e05ec49fcc630b8d245e0248c66921f20bc23c848b06be0d242b485670a6a0fe429b82551226120421588b1057e0aec48785730bb6187c0de8313122e07040e4887d002601240c38007003a06c248bc1bd0626071448b490f8c1e193c17182e705de0eec1e6838f1862243c2ef85750c420c4c4af83ab127d243e0de8c3d18ba0eac0e2890e916315b42b3895d116206fc0de81dd09720d2418981c50c3e246c2b98c5d0c9e30c44ba48b18ad615a42ed85df0ae615d43278621062230c4193897518ca250a417c0cf116117862b6856b105d15de2bb85e0916315a42b38535084214dc12a856d12de322c0ee81e309720d6c4584c8b837e176c2b9864f18e230c44b649138ad2159c29b895312ae095429a83f9191606fc2ec85db0ae215cc2e4864f031e30c40ce895518ba244a645c9570ada159c0ee81e3097222941a4835b129a0c4c30f86210ae615d432785df186206f44aa8c5d038a244a644cc57037d321e62482e2990b15dc2e84c838ba20b9c640c5770c291636342858c98ff06540d0819d10c62474006818698fb0d3c62d4c7b831e184c31d85ce98f30bbc17a894718ee218a3fcc56d0ad6125c24c87f8905f125c24c882e98ef003c61b4c5b98b6124263ac6750c3d17162bb85c498e7005419b82dc98e315ac2b4822909c931be0be8c6d98c6175a314c63b0c51189e332862698d71244634c5c90d0a1932633c015000d31961d584e298c71a0c2de45858d061612627cc4f0621305e60b861e805b00b40634c618172007462fc04901491f8627e87e098bb15ac2b4822709c9316e32987a598aa0c4a3d1c56d0ad21e943d14c598622310c1654c578bbe315631d862098a7245c0ce895c98a30c9c1884c4f8c4212442ba8652989b0c4c625c2e7189330a430e4c47864e311618882cf1887186c620c6830c0130fe02480b901491f762e4823103251e962b68569094e12a43ee47a38f4a128c3d14c3d9862237a61dc5d90ae217240c74c39809230de00e8006986b01240034c33864e0b3a618c4c1092130be60981be985b12441738c2b8c9a30a6342860c984f176c0de4c25892230640df4c238cea176a610c573183f193c2484c1d83920cb43db4c1b892230662ed8c178cea193a60ac19318271764608c6850b91) (ReplayFast.packedGroup 6 0x159c2b6883d08f20ab402481610ef200dc032c73b00d2019c3688272806f059402480550ad2159c2b6883d0ad620ec2ae82bf055a10f413b81390b5615e42fa80650f8200dc3cb823f03e60a941468754806f159c2b6803b006e205c36c81f506d501962b485670ada20f421e816500aa04e42d585790b2a012400f82bf055a019403586d904e60d9c05b81ef0eab07ac3ef436b8ada159c1b581670b2a121c15d80b7003e008c37ecc950dfd1a0624584810b5604e402a83468b4f255446f856d0ace121c23c896d07a60f1c41845118482144407e86810c8e169a09cc27702710d962b6856706ca0d8441442f98dfa0be449d82f51285034e2b6856701a6124c3aa40d38ada159c06988168fcb120416082b519de037a3f1c39501bd15f62be85988f7b121c23c82c105760ab464a801d02c11eae34a85b48f27006416e46738d0a19ca391c04b19791bf617c82f70df91b5e2b685690ace1b5c391883c8ed70134003475589321e5a069c4950f2103462b5856901a60344273473180462172391c4a70f851b5e2b685670dad1bf617889528df315b42b5856710761bfc3cb88170932009c42e46d789461b4625487c08cf70b3c667817a8b3b16042ce427384e613b43aa42738ace15a4413856d104609cc33d44cf98561242139cc5d038215ac2b388250ada208c1398793092a15a441386d1099e14fc4bc85690ace14dc24882550ae91b462b58567104a15b441182730f2612544ba427382ea159c2b588250ad2209c2b688230aba1b4440783e1092612943de81810fca135c139823d0a2a1f8c33c46d18ace15a4413856d10461be42b386d100761bf401c86d70ad620942b4882709ae1eaa368c5670ad620942b488270ada208c3918619002601540ba856b0ace20942b4882709160b0415f86d10dae031c024876b0e62020c21e827703021f9411e816719391dae30c85670ad2209c2b6882300da19ea368c5670ad2209c2b688230da215b42b3882306da07ec0b5861900aa05d42b588250ad2209c2ae87e504e608f43d586fd043617942f385790af616542fa85ad01660a943b58ccb0e611dae043856b0ad2159c160813b01a632f4273876b029224023f1c57919751eae2b58567104a0f8c11e8569104e09cc2b6882306da07ec0b5861900aa05d42ae847905820ab410d85e50af216542d085f5016603e41528087029a05843b54787857e0aec01981b08eab159c2b688230ad219ec413472389ae1be63f286d1830219ee25287bc8c330ad415f85670ada208c2b48827094a075c3de46178922305c18745f98596333c0bc45d58b561a3c2d045d38afa199a276c2bf056a074a17cc85310a20bbc42e41ab8a2a0be433f86690c2d069615f82bb035606c40a7c00d186d01c62b685690ace1ffc3fd87ab0ace15b43fd85690ffe33742b3856b0ffa174c37c824102d213b43f683e10ada1fec1b48755034a015403c80710e461b440fd8cdb0b2a165c2cc85790af615f42d585a30bf2190c0a780fa834b1d542b3856b0ffa15a43ff867b09ae1f8c2e986f9048215b43fd84ed0fda124c1f083690916120415f82b5068e076c162817503020be43c3861903f206942c085d48cf7159c2b587fd0ba61be4120856d0ff613b43f6849307c20da42b487ff0aba122c2408515094619fc3f7857d0c2e1d5417c867b058a0d1a3aac5670ba61be427687ed003e008c66b86d08ba71d542b3856d0ff615ac3fe84ed0fda124c1f085690ffe157415f82b50fe220bc06a80d30fc61c8c139823d0a2a174c33c81db0af205d465d482f8eaa159c2b587fd0ad21ffc26b80d50fc51fc62b3856d0ff615a43d587fe8cf701542b3856d0ff615ac3fe84ed0fda124c1f083690aba090428a867b0af6174c0b485970e4601b436881fb016d174e02a85670ada1fec2b587fd09da1fb424983e10ad21ffc2e984a30da201c43f747558ace15b43fd84ed0ad21ffc3aa82db105e1eae25287aa8eab15a42b387ff0ad61ff43f8856d0ff613b43f684930916121c24082bb09461fbc19e8347009a015425287ab00e201dc03c86d10e461d5411f82410f0e1be4003802f1929328e00880068ba715a42b387ff04ee10f42b687fb06da07ec0b5856b0ffa157416085d28eab15a42b387ff04ee10f42b687fb06da07ec0b5856b0ffa157416084d507be174e28a86790cf615e42bd85ab0b2e190409b80b308e2040c0a58087197a1d52276c4ed003e122c243830689db159c2b587fd0ada1fec2b487ff0916121c15f82bb0ba612543c38ca3061206cc25284a30f561fbc0c082d10fc613b426b88609947159c2b687fb0ad21ffc66e85670ada1fec2b587fd0ba612543c380390da200ec37c803500663394671848b09020b0415a8cdf068e0d0c1688ced19461eac02b872319df0514029800699db15a42b387ff0ad61ff43f884d50ada1fec15f82b5111612942768ca10f55337e2b3856d0ff60db42b587fd07c605a402a80b70b2a165c2cc85790af615f42d585a30bf2190c07d814f0e4601a4003414f8ad2159c3ff855d08f20b04156843d04ee11c409b82a5029e040c0ae87548ba7159c2b687fb0ad21ffc2458481094a128c3d587ef19da174c66f834700aa01c403c86d10e4605ac0fd843d04ee336c2ca85790b5604e2676c5670ad61ff424382bb0482339464a86f88ba7)) (q (ReplayFast.packedGroup 6 0xdc0a48569107a15ac41d806b0fce135c01b82b518e2222c13982bf03b60cbc00b894505ba0eb42d34023806e15a42b3856d107a15ac41d848b05820afc15d82b5055a01940648c9f0db21bfc011827300b22124010879718e2222c26b87e70dae01ae15f82b51941008e2408023006e122c1a140658ace15b400f809f105a04e437f8569107a10f413b806b0ad620ec1f1806483eb23dc196886e827301ac01185690ace15b441e8277087a059c01b856b1076122c24082bf056a03543f381350b5a15ec2f3813902ea076c0fa406b804600dc2b685670916120423c82c1055a040c0ae8779021220d4215843b0dfe01ac63883ad111625144af833f065209ca04fc0230ad2159c2b6883d04ee10f42b5883b0aba120423c82c1055a13541ef809f020605743bc8109106a10bc215851906f6151407cc6910af618b41ce409f8ace15ac2b6883b07be15a441e84d5004609dc21e8167006e122c24081350b5a15ec316839f058a0cfc1398c71065e222a032c167048203f42ea81348047159c2b5856d1076019441683df0ad220f426a802306ce014c0818277087a059c097855d001604d400380df0b5600bc01885790f2e034c33c823f0a29019601183670ada159c04f88350846014c0328487090203e463883b881f315b42b3848708f20b04156800f000e00740b083d30ef220c407686ff00d60edc2d340238ada159c1b3810300460b4c41640238ace15ac2b6883b057e0ab415a82bb193e1bfc12083e309160b0401b80c90db215a441e8277087a059c24384d501f204d42bc85ad0b4215ec07e862d00460e7c40b82c506110b4e2b3856d057e0ab415a82bb00ca327c37f848b058200dc06486d906ce027c41a842300a60b4c003845508de00841b2446f8ace15b424582bf058200dc06486d9090e212402c8caf0c3111562b3856d057e0ab415a82bb193e1bfc24582c1006e032422a86d885a7159c2b682bf055a0ad415d8065193e1bfc24582c1006e032436c8367013e20d421182d308ab205c01180cd10b50b4e245848705a60c2204fc3f908f20ab4160836700a604bc0938161006e122c240831f06420d1c04f8019000d0d9e2b3856d06ce115437f806b18e2240222ac0650ace15b415684790582057407387788877159c2b682ad08f20194160815d0ef2121c0768831071a0f521b3c0cb00cb00dc43585670ada00dc15a82bf00ca076c3e081cb118d08f62458481057e0ad4029821b83ae07d61a1814880cb05d403285790bca15a42b3856d107a09dc2b5883b027208943f341b380a2001a09cc4d7047a086a07cc5670ada122c15f82c1006e032436c862b0b5615a441e843d02ce15ac41d848109aa0f7c09c839f00b20b141a3861880cb159c2b681670ad620ec2d080650dfe0f8c12080f880cb159c2b680650fce01ac11488de80db20c427b807080cb15a42b3856d107a15ac41d84d718e2237a031c3b7068d00de2b68567006e15a441e8063002201b40038065025e0372031c01100da159c2b5856d107600dc37f824107c605a402a8569107a089421d8007009206cc07e85a10b4615e42bd85ab0b2e04e439d806700c601a43e086d904e607d41b380b6836715b42b3848b05820afc15d801f0366031c3cb80210db110ee2b485670ada20f421e84370e76036c416436b8ad615a463242a38cfa168a13acca30582012439141498dae09ca03cc2bf055a07aa036c5670ad615b441d80370dfe09041f180550ad220f415a8079054609dc13a873b0f8204ec653806d04e61b641b3836a80f3159c2b5856d107600dc37f824107c601542b4883d029211bc21e843b0e7609cc03c806f0f821b640fa836b83e6008c010881706cb1e1c3cb41f382d203f405b85a30cfa165a0a4c0370292052e00e814a829b20b406d87e68297122c24382bf057606c418386f88293159c2b5856d107600dc37f83e302d201542ae848b090e120423c82c1055a05843bc814b02920534076883106be0f4c4148c7103e60e341d68835067a09cc1868365115218fc36b808b0e7601b436c41f3800200dc2b485670ada20f42b5883b105a037c26a813b1202051c45d414d8ace15ac2b6883b006e1bfc12083e302d201542b4883d0aba120423c88d501f207cc2d084cd0af216ac34681390a8a1cec28c813b085e230c20288348293159c2b68479055a0b040b087790ad620ec01b86ff04820f8c0b48569107a15740a6833706d620c4076889501f216842d185790af61a042fb873b027601e403788c30f821b640a481f505490dae23c848707ad07de2bf862e829b159c2b68479055a0b040b08779006e1bfc63881f301da20c4002814d063d07ce2b3856b0ada20ec01b86ff04820f8c0b480550ad220f446f80f909aa135c2d0882d0fce15e406d85ab02721cea0a6c5670ada11e415682c102c21de42b4883d0ad620ec24383d3071a108c41684d5120222ec0a388de8297159c2b68479055a0b040b087790ad220f42b5883b0916121c229845708aa20d4414883107a60d7c1c68423105a31c426a8901029622ea035c5690ace15b441e856b1076135426b882d01aa1f9a01bc2bf05760ad41568c9f001201542b685670ad220f42b5883b006e001c01780310f7a00ac00e879701a61de436c823f108a236c45b81f7029a051c64988ff02761cea01bc2c10ad2) (ReplayFast.packedGroup 6 0x129440241b5861607d420281f8827315b42b48138828f07cc245830b09020d0c2b481b5028e1f3c28f823c83e70c2c2408479085e15a40f981f503f2101410d41f38616120423c842f09160d0c11f823c828f0c2c0fa825d03f1026604c807900a2013c47b856d0ace0ad415684b9124e07742b8826b12c609740df85d90d0a1f7410a411f85de0b2a04cc14703e6013c024856d0ad2159c25c81dd0132047c2b885370a6a21dc12a83f9065a09ce45881be823f0c2c24082b500ce122c1a1856908f20ab4135842f023e08f411f82730a3a149c40242738ada15a440f84a5104108fe3d685270f6d08f6185848108f210bc24583431122242460e81c90f5a04543a3411f8616120423c842f0ada15a40fc811f03ea09742028139900e1294404411f8616120423c842f0ad206ec2ed86750c9e086c186811f080a04e210dc7af0a3e1efa0fcc32d112107ce185804683b722c40de414786160afc15a80470092075a09cc909120a0ffc61888fb06d62402099c6cf0daa023c359411f880a21bc2b4848b09020cfc478832904e6147440e4119892230ac1714047891611e41af8078808b011c000804482031f1c3f087d481ff03fc07140fd8606121418240fb850a153206cc36f1961035e1b98441091d01d62b284bc80e711cc23b834280d3002c2418473052a05740b0811f186d00d61d78390806708940c5402d806600b42b485670916121c034801d006901a60348011186a00b2034c2bf056a01a40eb814880d3122c01980d680cf122c24082bf056a086a01dc5d1032100ce2b485670ad620fc011848b090e00cc01d8493092a206c3cd8ccd060d00ee0198019000e00b42b485670582122c24382bf0576007442e83070362040440d879b004e1c0201cc007003a0c1a019c02d010e15a42b3856b107e008c160848b090e120415a8049009e051439e816700ce124c24a881b0f360c1c01c801f006600ec36d870106da09041f180b50b3219a42d280fc80cf15a42b38481005a012415a82c1009e051400182bf110e01a41d680e5044a019c48d4069805a01444ae804f11fe15a42b3848108f225a4215830880cf07440e187c2805f0044071402d891600bc2438307005a159c2b4848b057e0b0401780c70db615ac41f80231036124c45b885d015a221a01ac30105f2206a016c02d0ad2159c01a82750ef900d601680110ed615a42b380350e7a0154011848b057e0b0401780c70db60db40fd848108f20d7c415808b0266040c0848837085e15c44504065866e013403e4035805a15a42b38035000e01d403982d2806b159c2b4802300ce01a411e87c2805f15a42b3856b107e008c00f802f0926125440d879b006600ec01c87010db609041f1836d03e6159c2b480230ad620fc0178493103612543cd80390db600ec01a848b090e0bfc01680fb00aa15a42b380650e7a036402c87c3104e060416880e280cb0b0424082b500c903ee02a80230ace15a42b5883f005e124c40d84950f3600e436d836d00761c041f1824102d200d4245848705fe00cc00f802d0582120423c82b501fa168c33e8597016a03ec00380df0fca05141af8119027220aa07dc0550ad2159c15f82b505a2076c413805b0f8500ce01185690ace07e40fd879b00721b6a017c00b0ad2159c23c82ad058205843be802d091622dc4a988db028e23fc0038053006500b62b485670ad620fc011855d0582121c23c82ad005a206c1b4849307c203ec0b0877d12a6236c1b38701005600bc36d879b03f608fc25e86670cd219fc1b2851286cf15a42b3848708f20d9a1b2c3cd06c903ee01185690ace15ac41f802d1036124c160848b090e0afc15d80c70db604043988700806725741af834f105500b62458487060e008c2b38569005a1b6c1b681fb02d615ac41f855d0582121c23c82ad003e00cc01881610f361c043be8495047e0f8c25e86670cd216941b380fa80f3159c2b6807909710e7e33586470b3500b6160848b057e00b2059c1fb06da02ca1b3c0ed06cb0f5c41942d385a61f0a184c401106d06ae1b4849307c206aa169c5690ace008c11ec4a7104d053600580068297007c0f9413382d6022c22b80b30b26166434a86690b6a16bc0aa82a1026504e6045877c81b3008c2b48567094a015c39e40d789020d1a068c6470b6101ae03587390e520454389406b80d61d94084880a818b0b441a3409f8b0216ea036c0230ad6159c40684950f1901ae08781070ee9018e15f82b503ad00de12e81bc8047159c2b5856d1076008c39d806b006e034437f816900c6007c2ae83e30a22121c23c82bb055a08e41eb806c806f018c03580370582159c2b6848b08f20afc156809f003a031445d81610db21de40448754813f0ad401b84810582159c2b680230e76018c0058065828a08f4003406380d600dc031809f1115018e0328037090215a42b5848b01ae018c27340d78ada159c01b848100461cec06d80d700ca122c2438347060e0b6a06bc56b0ad2035c06c84e6813f01942b3856d09160afc160803701921b64035848110c202b445d809f00320d1a04fc5670ada0b0401b8481056a008c39d8145009e33840a5800680cb159c2b6848b057e0b0401b80c90db201ac24382bb18e22184032879700421bf2035c5670ada008c39d8569107a15ac41d84d509ae0532032c5670ada))) (q (q (ReplayFast.packedGroup 6 0xb9a292c13b002203920d5c3f906d505ae2b181aa82cf013c65640ff801603fa09bc167026d04d60b3813482d3157c2a940b782d602da07bc16901ed146e2b085448a2f17fc2f745158bfe16ca289c6470b7114462f8858a89fb18ec2c444f98c76160a27ac6690c4913ce33485e289db19f431944e78d1e18da26bc6950c691356332866e897b19d432f44a98cea161a24bc6850cb11246341866c89171a0c32b44878ca61242238c64308e112063208470854b18f423841658bf60a920a8c16502a1054e0b2815282ab05940aa40b582d602d20abc16502ad036622e80d887e715ac1f940fb8ad203ea032c01500c911e600d82da88df09ec65940b382d602ca064c1730191031e0b980c6828b05bc0a2416182da05820aec16d02b9115e2b4854e88ab15ac28b415f82da057a21dc5670ab50f862b4854c87bf15a42a543d18ad215221b5c53d0a710da615284710c9217f21b3c3c915790d960ce8317838a0b4a184c2a504be17a42f94305833a0642181c32705950be661485be85a705fc0bc42c18c96124215fcce705c90aee6248312856b33a417142ad99ce0b2a11fc009198106d617782c8813b172c0c940478c761642016c3cd05cd008e0da8023010e00b42438479013a011a0dac023010e011c11f81b4850b142428142758342064211fc02d0ad2159c2108534813b0f5c04e421b8cca19da0fcc6650d1101e60d0803a80c70654634402d890e11e41e88063005a255a033cc1b10c500b6011893103c60afc156808703d601e44bb8349005a15b42b587d30faa0b9c24a8c7a80c7121c23c83d105760ab411c821500c609541088225057e0ab4011808703d6019c03c83490ada15a4276821b004607e411f82e71852176211fc1e3121608f60e281bc84371ea43f984a50fed07e610d892283e70c9c62741a582fa05fe2488cc90b7904e660886028203180416740d38a5a026e610868680db06740bf402d805a01b2031c02d12a20f24468402d878a0f3446c4023805a026c2b385690a6a14dc134857111da24c40118421019e24aa011c5670ad214dc1348571125a14d41fc825500c615ac4938139034a008c0698c31125e1394106849109f20402069c56d0ace194c327863b0cea18842ed8313191606fa036c96f078e238a011c56b0ace008c069806d092e206204ec423072500b601680630ada159c04d835b09720c840ee81b50846027412a81f31256033446541f58ca212420f9c48708f20f4409c8063034a07cc0fc895703ea086e11b88d083f307d42b6856b03f208dc46c83c5185e063c2f08811092a204a0fcc8e3019a25ba0fac2bb055a08e4080c56d0ad604043fc87e9092a1faa0f9c977185e064c11b88da836b0aec15a82ad04d601aa04dc2bb055a08e4450809b116d04062b6856b0f061e1424987808137229445e856d0ad6121c23c889507ae08dc1e687f50fe61254249803a80e331ac0c8406d8ad6159c069879880cf15ac2b3810100ce13d427987c480cf159c2b5810100e213dc3eb40399906064a016c047005a077401c8963124e2584263806718d100e601681dd013600e40df85db0cea193c24884c700da25da04dc2bf05760ad41568979126a25fc04e8255037e17642ed86850cea1724327818f1862067404d897c829331ac0c941478caa1242016c0470ada159c25c8349005a258c4b0894d098e051c0a48c2c829f1934248414987760f141c9895a828f258c4b084c7124e0fe401c80670922131c326864f0d0a19d430685c90d0e0b9c0c884fd0a59019e4ae806318a606840a7885680730aec156825500d500b62b6856709720d240238063007200b40d2806700da194c327863b0cea18842ed830f037a04e42b6856b0ad212a425388390f2a126440a413980c6122c24382ff18ee0c1a036c56b0ad2124426384cb0986255c4bd896f09c6139462e836b072a085c48e8947038a0c9c1778cd480cf04e42ba8066805b095401683130c3e188433a863b0c9e177c036402d8a4e148c016409d85760ab4035406d80c6069404e81bd038204e4248806d0ad2131c28d893118fe1e2a09cc1c103920714443891b0026061a04ec4910a4a14840164067998a25da01cc0630916121c033830f064607e41938949002a00e416c406792b225e430e861f0d0a19d4306864f05c6019c1778948813731744904099802a0b62035c2390429019e4bf895918620b9c4be83c506d625ca031c063010e15b42b48567057e0ad4156804700f212dc0268053062e0c6429a81d704d60524033806b03c602643e584a50f9902660318087008e01342b48079062e12dc02983190ace14d415f82b503ae0ab4135814900ce01ac0f18349042a08c40c985cf0c7616440498099022a149c48440998ada15a43ec84a50fb501ae0e4887680cf019c0f187a30f3d019e2b48935013a23b2031c5690ace0b042408479056a0ab404c8067028e012402780510136051443e88f7124e15c4135842f12c6018c09c806a80c7051c0248062828f026403385690ace0afc15a82ad1152013402983170632219c44c853503ae22fc13581490273072404ec25d043614743d840678616011c024804f013602742b4856700c6019c2b885370a6a21dc12a83f9065a07240ed40678616120415a806709160d0c2b6856908f20ab4135842f03e6051c09c81b51006) (ReplayFast.packedGroup 6 0x1a1c23c82d9072a0c8c019838a8d0f0ba434186868d130f14343c917141916ce60f8c2318ea12f42dd8043090e033c309801b0d0e0b64191831100670fe42d981c100651a1e00d82e90d0627b46608a648d0b08dc2824683878a0b92270c01b069212cc187831306460fe416e853b0a6a095413f8449037a115c0e084e103151a0600d8cbe8cff0bdc18145958316084c0e085948cfb089c108437980360de41048207030d19e609780608cef072402f45ff8bfe188a016c02d15c519d651f8917153d19be54b8917147119b622484568cd72c2c334c0cb158102160658abe8103021400180808ccf032c52946578a7614d413f84568b730a0c22b458f862615ce1fc83908ab70eb41c743a7874e0e42289c2f10605140e177830289372c3c24cc0cb15890b5e1a7811485ab15cc2e04177801e0c8c16b41158ab60b8a021c115183e31d4021832706220fe424386070cad04560d2817700862de419384870c0e047c5c640438a06053c60884870c26069408a804316d2194c53682d5003a2afc4d98237032206845b742d5983e308c63a84bd0b76285c24386130ca629b405fc0491945010e28181a50086053c33984971822121c3098c1f18ea0b5432980bf046e293c00e8ac713220bd40d082e509ee128205fc6130322126c00e80bf034212644c840bf8c262b1c1e682e505d20eb405f449b94ea293c24cc3cd09320b9216acb7b05aa08dc56042d58322064c0d081e3136a007453740438a060b04248814f092e30442438613183e12f463a8c23034a16ec2898c810616194c24d858f13ce287402181910462084410b80bf072a0eac2d38a1e817f0e4416a83f900e70c8c188404390e206540d08985001e010c02082d905b60fc405f844700e6123a2c7c015122e026416d889d14ea0cec223839507420eac247864d14ee155c28485350a7a136224dc2e90b1e0b9448b83bb14ea0e3c1c9839507560fe453b849b0621163e17482e507760e3c1c9839507560fe450f831109362872289c503183e308c63a84bd0b76053c60881a514322dec2898015158208dc0c88193032a06840f189b50b7229ba289c91119022b0411b8191032606840ee81e3136a29bc17e82fb187e19341ae83d707250456281814f1822121c3098c1f097a31d461181a502ee2db45bc85bb14360454333851313720bd45c64513803a144a08ac1a50a0605dc5bc8c1f1846163c2b88917161e29cc0f1834f18fa218c08a80928ccf0b94332c3cd1589140e0d2817716c22d742818b5b064e197e60f848718ea181c32cc31107f2195a281c17716c2121c28186130ca629ac00e8abd13620f3417282f516c5140e0bb8b61183e121c6118c75097a184c2dd8a15122e194c53544998932140a32bc391072a0b3a289ca730a262b120fbc39d03ee19aa32ac1bd04aa084a329c34f18fa18ec173465187760e3a327c3130c770eec31d46498c9214da326c40f0832123a325c3e7071d192629e84b9097612b2323c3ab09d5190e207864187520e42107c217041d18fe22483908c7b0eac1c7463b87f20e4a28bc6390a2e097a2e4cc1f090e31d430385c88c6f0e041674635817601ea319c0cd155918be13485528c5b0334527462b819a2b02312c0cd15bd188612a85528c3f049c0b7813f091d186602385de8c2f12bc25581c70a35183628886088bff15dc0dd45fd833605e22fdc0cd15a117b60668abe8a27078c11b81928293307c6118149037d13d612f81530a2617b211ac1e3032508ce11a823306d10d461a884f508e117de26782e48beb0c9c30b45f38c020c0a2f8c0cd157917be1fc85b28b2f165c109457998860c3a0bbc3670af2053c60f82c11822308c6318177019e03342f78231198e2ab22f7c581029e19cc6088c290322140c24c82e5158115e660f82c11846318c2bc85e7838a15122f2cc1f03c6178e61181ba8bc30bbc17241498292176e12a85d5846208520bbc19d038a0c140bb81bd0462085c2e8c255041d172e19385c9859e0e041884415998e157413482310a0a154429d8537082a0a0c11484568b7b28ec48b8a988b77072419685b30ad30fe4188455f83c606ea145c50309fe157c145856902d116e605c80408b6b0bd417245b3837a12c412a836a8b63006c0e084a70b5b06540c344a78646129c16c82e9093d16ae00d832305ba0b641ca82e90935169e28484dc8b4b0d3c625830e84c7098c10945a197a22cec1938401189d15ee1e28bd10b42121c3038c550af5168e1bb80c68b430cb41938a3b0ae22f422cdc3f701c516660668ab68b2f15dc2cac2550379164614c81608b1702b402f4589838a15fa2c3c21709d1160e114855c8b030f141e48ac08aff068c0bc457b8a9e0b3a2bcc0cd158d15d663681788ae3012c63345678a12053c339850286cf0d9c2b3856d819e15ae0668aae8ad3191434b4567844a15722b2c0cd15b1158629e84bb0955153e1be83108947072419684b08937142426c84a309350d9e2a7814f0ce606941b380cf160d0d9e663855d04620d9c281850904522d922a7c1a50a9d1576134821285c30b842adc30f05d20c8c16c454f96c6089410982690a9d154e025813b0255153e0678b208a8b06f412a8544834b071460f8c23037a06942a4c2550a91153612182388a97033456b4549842e084a2a2c2130a5b085c0be4527869e)) (q (ReplayFast.packedGroup 6 0x2e8c1938c1f184631d425e81bf062216ec12a83f9022a12d429d4033805a010c0c38017043a078c60f8c75090e181c0ee8209183e31d461184bd0b76053c339849700c6010c1458033000e08ac0248a370a12092c128422b8086307c63a8c23029e19cc24b8a93151a1424115825184a20fe4207831308ae0d2429b84b904aa12ec0de849d038216b2128c5350cda0e42125c55109fe14041dd8231072614cc10a422b8aa20efc529421d983e31d461184bd0b76121c303806300860874009800d144a19fc4c3421d983e31d461184bd0b76053c33984870c0e077403180430456077c19385f506220d241fc821d0aa20e4c1c883bb072a13fc164850905de2eba0efc4870c26077c0038a25009229f2119c0cb159d08ae60f8c230065077e3298b9c830f00b40ef8186843b12e42b0853483bf010c00b806303c6307c6118c75097a16ec243860703be0826193865883bf28d461a8a90830f07740168063030d0456243860717462eb451585f5069e0d2408a8a84838f120c19e418797462eb42fa834f183e121c1a48a85184631d425e86070b7628ac08acc3f0a262712031c187022a018a0c3c1150086006c0b58c1f05ae308c25a81bb037e070412a8375031505ae11383ab08f2006c0c484e904a20fca08ac1dd0086008c00d82c5183e121c0a782c1184631d425e86131822125c33984910b76138416b81e303be08740e081c7030e062c0ca8209042e12e42a88559045604542d8830f06220fe42288393077613fc28285630a1e1434284824b05ca0d2c17a816b095610cc119885f117230fc44441158b7a0ef41b38533022a06441c8834b069a0e5426e84df0ac6142c2a082331166245c442421d83ba0b5c0218c1f18ea308c27084bd029e30440de82550c92156410e81950779092e1e1824b045628f454d8c3f18be02ec0d843c38036062c10183c303ae28f42a386468787006c0c58203039e245c54d88a307560b0c12884e8877b17540c8421d8aa2010c60f8c2303c631d425e85bb029e19cc011801b02ea0624115821d077a244c1e183bf122e2972055c15d01550f0e48b8a9a843b16f41df821d14010efe1e68684843b006c0c381cd03120a0448b88b5043a0b0a1b3ca47122e2a9a16bc043183e31d461184e1097a16ec1608491029e125c243861300360efc0e08187031606541048217097208ac1b382d70a120b84252849c877f010c60f8c751846138425e85bb090e184c00d81bd04aa19241b383bd05ae0eac11584eb0a5e0e4216bcbaf145a0b5c48b8a86877b0b04248814f092e307c25e8c23008616ac2f78c4e84570eac115847907220fcc29784e286cf2eb451582d7122e2a121a8c28103fa0b0a016c351005a0d9c2438607177a2e84193811f17550dd629d8537088616e2016c04300360d9c0168375038207240c3818b032a092c60f8487029e308c63a8613092e06fc12a8bab05ae008c2708bbd125228a454184a700920c441fc85390a760a0c25a8559014a02ec161437991f623e41614375805a30621b4c50909410d9e1b38351805a0522179c013109d0b8628484da8413006c1bc820905b20dd465a406380c6010c00d81870382306216fc32d064e2892145c22104c5067e60f848718ea184c16b4033844e1652016c1dd008600cc0cf8c1f090e308c63a84bd0c26181c2dd828b05e60b7c0f1802d06920b841a883031466004c61a402d8bea00b2179cbd305e617d41a78a9e8517121c30381dd17c628e45e785f506920a2a1a8c2ef05ea28cc61f89c885e7121c3038bd3147e0bcc2fa8349187d0c96613840885e72f4c28989d685c32a7c2818a8e85bf121c3038ba10a062ef2145cbab03c62a5c61f867f1399067e1928043003600cc28c8c1f090e308c63a84bd0c2616ec1a882d7033e0b841a6834b05ca0ba416c832305be19d41798917183e31d4188814f0ce612f4507887f11060a2a16fcc1f18ea0c440a78673097a2a7c53388af11560bcc145c3fd0516191428484930d26185a0cfc0430036307c63a84870c260b5c1df83cb077a07840ef811506960b7c33a8369058212440a78497183e31d46118043122e0f0c43f8883042e089c0cf8a4086d30b04248814f092e307c63a8c23008622bc45583c3042e089c550819f8a1216ac25084db0622067c2a1843306d10f0e00d8594877b28a448b8a8286a3307c6118c75097a16ec5d581e30cdd0c96019832486570d3c18743258086307c6118c75097a16ec00d832503c632fc66089ee864b3304514403380660d9c0f181dd183e121c6118c75097a184c2dd85b3082a0c94067832b05ca0b9c1a4835105de0bd45058c3f134d0d465088b2f187e0bc44d7432b890e181c2d08a0d165217d41a48c3f0cfe26a2192cc1f18ea0f141de83c30b42153c200831106260cac1938325126e24e41a8454f890e181c60f8c75141a2ca42fa854f05ee0d2461f89a8882b307c6118c75097a16ec2bd814f0ce610522e5c3f90c4115ee1e283c90af62b7c2438607183e31d42fa854f06920bdc4cb8c3f13f5153e193854f059116ce2438613183e31d4019836703c616cc2e583c505ca033c53482ef14c5172e5328a8d080231422d9cc1f18ea053c33984870c0e00cc1b3841503c60f142e58a8c80670d9c021801b03c6307c2438c2318ea12f43098629019e16ec2d986810d12) (q (ReplayFast.packedGroup 6 0xc84053804d112e075c0f18742805b05b40b78129021a13b434280d104b60314137851d09060acc22b8241005a19fc0b2402d89060acc22b88f51206090415c82bd05560bcc0e98013060e0c8c193865311de001416e802d075613241bc430791e605cc0b684b5096623ac0538897069e078c1e142f380aa120c159845711ea090424482b902e605b40b7874b0d5e020421a850f064623f422a874d09260ab44794241838207140e488e705e621b20c0c1dd014105960b682b3091a120c15e834303ae1d1a0a5c34d026903160688539029605b434284ed021a05bc094848905720acc241845711fa11543b08493092a1d5c39f8165018a21b20b2c48902e605bc246806505fd03160b681730d62015c0628745030213a20a5c25b0d0a05b40b986b106da12ec34381710dd21d740b78129021a122415c848d090623d447e84550ec209041f184930eae05943ac834300aa052a0b2c16d061a05920a5c16d02e61ac40b886e9091212340a583068a3b14e4068425b8a7603460b6816f0252043448380d104b6147c3ae874f0a3a12d43b2451f82da148c28f8751096a1dd212dc16d02de04a4086890701a205cc12d85230a3e1adc3ba868109661db212dc16d02de04a4086890701a205cc3ae86b10a3a1a043b2816589661d6a068c16d02de04a4086890709060acc1f0868509da210c3b98763086a09bc344825b02da05cc35d81fb02c603440b2468982e205b437682410d121dea340c1dd02e605b41a486808d0b0af4246816d09060acc34283e1021a05bc0948907196a1d7c3b885230eed1a1629d868d02da1a14259876e8d1b04340b6816f025214ec24682bd196a0d240b9816d0d7212d43a98681814e1a02276c16f02e605b4351810d02520acc24184ed0e220f8429d84b509661c14053870b0d03023444b44ed82da05bc38787070252043429e85230a72241a086c10d022e13b2062c16d02e61ac40b78707091a120c02a8059018a1d62086c4ed02da05bc340810d0e0d1a0608984ed89da1a020b4c45902d11a2624482b908a913b608584ec83030acc15e818089db05b40b781110e1d0f3e24084ed079d1a1e0b9816d0d6207ec3af4685891a0af465a468182da1d740b781050e4d19fe47a832d10d919d613082128bef0bbc2fb4673888a0512337c3f10771150618f836f064109ee040807b08821502121c39501c9062e109824304290626148818b04f606222eac36f0b420e4c2ea83908cdb002461c4659839605e2329c17302de004c03e464d82e605b448746478c8e253a324c35b014d191e21188f28c8b24fc0bc45c785e2066c2fc446d91e60bc442642b1802201f2054c2f10151077e425819b118906a629f84c3031b077c25840a9802202a2075c2770a3502a600c8879057205cc0b682b3057a0aac0b8887501d60114423801710e6066c35e87410dde06a415880a903190ac60b781710b9e171c3038c63059a05ec1ca821701c106a6000800302e605b40ee808901422192075c2b9057a005c00581a8815303ac43440a7814e001405441d9842209e410a41d583aa0ac40ec41ff856e0abc12181d70305073e0fd836d00e906c612281ff0361057e236816082b7057c0ad821482bf0a6430b815f08c20e4a04cc337013107360e681cf058518861ad831c8877110c1f0440788be14cc21d42a5854a135c20340d788b6035a2bcc3290af20b3a23fc2f705950d161c9839107ca0f5a1a0c34508fe0d0230fc2f1059518662ee84a087cf10841c940d787ce035a13dc24504f5185e14c846702c1180614a816084f7080c13d82c28bff005c0b78171193117d600c80de8bdf05bc0b880de8bbb184c32d45d587ca118e231848e8b7b108418f45bb864e0c3a2dcc29508c204840ae45b3982230a417284f703210fa61f484548b6309ec10945af8b5e016402e86c28b5f1c5c02d86a88b5b004406e45ab88420e422d0c441088e0e42063c08300fa0814063459588fa050c1d4835181ca037c1268c948047008c1a8457b8046187a2bac0230c99035e01180d6897f008c25f448f8046123a161c023058515ce28681368ac70c8c1a4831c8ac30b540be454f842e15ba2a3c34905c5150600a833c8a0b0d2428245378392315a29ac08b01120f0a297c0b9007d144e34980d181a204d2287c137016614362be85ae8a1706840c7450583ba0f0a281c3cd046e00ea280c4c7090d13fe025813b0105138661482e289bb0bbc08c44db897a12ba255c01d197d129e0df861901251296026833706390ab61a782ac893b0c8c15644798a7e1eea0b4c28f02d1105600e8916830306040e94401876e0b6a1fec19d031d0fce0be83cb8462085c10843c38bfe0c3a1dfc61305c50ef60fc85dc850b130414243678aea06f21a6c5d30b5d0c5630082cc85af0c5421442d399a205e2164c14f092e1282156cc87061d0a2e0e182d284970bbc125425199ce0b8a125c2ad05c509261248454845711f423a83f107d632e210ec27d0289077e25e8c1e830f08040644149872a15ca087c311021e018208ac2250425018e1dd8033872a0e3a016c02d002e010a016c033005a045460f8c23037e052412a8c1f18ea308c25e85bb029e19cc243860700c6077c193831107f214ec29c85510a7a12ac1c9839107760e5427f84930591045608a803302910456019802d00c6) (ReplayFast.packedGroup 6 0x3cc1ca80e2880b066c61e440388062c5c58783ff1619100e652840508062e0a204c31f0811172610a854d042516f629f8b128b6f32d425c446b824a0a6614c8214889b028423580a4828b11340a245b38312084a2d4c38f00021672204c3e50811169e21f83e508b6123a2cec59d05b5166e2cd84e88b470ca4188452987fe14a22cec2dd01ae0e422cac0db0105139e02984e68083002405c801d0081164e09d81248b0f0674169457d85de067401d457b8652070c0ed452b8a7a14aa256c65d095915560a280e08a0f141c2c344e38aaa055c04fc09f0d310fa65fc84c717ed093e27584e3049e0fa22b9cb91098e2e4a2b4c1c91441151e23b833c8a8307140dd45158a2a18c2297c4db059d147e05c807c8a3b312418842bb869e0aec293416188ea058228bc54718c1143e0e481bc8a1b1834030446b88d60572282c19d0cb10ff60ce864507f913b627682c08137026c22444ff865e047a276cc41023d139e213832084a30bc4128861e89c30bdc0d185f889b7136c30244df83ba318214ec29d02b9135e1618cb709120f4a25ac13b01bd12ce03d85a301050a0614081d2892b0934249c3eb192911c60b7817300f502de29f80b688db0ddc19e446382fa12c425e85c0889314fc29541438286020a199c48507ad0a8619982a0886b0bc4172443385e217ca205c405189d1026190854108c5101e0b8816f01b910060678a5e87c7293c11b828487c3032c52743dd85e20b321eac24515050c7e21f8447063d0a961ca82a48787032c52a4379809a0d4c199831c86e310842de85d506410dae01983271866181463a856907250d3606780cd14990c3609c82cc860f0c9c2e442ff819a296a179c32702010b86177831485b307142b042a582e205bc07042a18672123a11ec1470aee08f214fc0cb14b109c606e8c9b01c909160668a508483012c2bd41ff802216520ebc4c105c106e626085a6835f09140ff40eb887a03aa0d6c019080105960d782b70359057e00884fe82ab07240dd4151853e057a09bc297080d03ee22680fa821b16cc25040f585ee0b32078c44907c103b61e682e481a307c403a40c586620b641b8831c816f0b0424884de8167013418f40b186b60c8203bc2bd055607aa032c3ab0721004e0b6816f025204340328013007f0acc15e8076804317a412f401381620154010810d02da05bc0948013091211ec0b981710d3a1b0436586a50512114c01f843504de04dc28c85a90f56135c0a9840901da0dec1ea86c881630084086816d02de04a40b982b3091a120c15e886d03ae072405883430cfe1b12058c16d02de04a40868021057a0acc0eb886d039205cc36086cb007e1464352826f086a004c22982890616145c205403f82e60acc24183e1120e148c3664021821a05b40b78129002605cc0b88021016223d405b8003000a013402880b310da225c42681c90112022c01f81bb05d2176427088f2816f0c8c18f40b3809a014443680ad112d02c6191817302de0acc15e830b0cfe020403bc5ff03a500860b6816f025204340108065838a00962ff88e6804304340b6816f0252004c0b9848d0906031401088f5068614d402a889700920094426801d0c9a1414050402580ca0c4430e8623185230442bb81bb0d02230447988eb05c60b9c01280f10321019603b85351086114c25884af0866019203bc6610cc631542bb830f0d0206ea032c16302de05c41b680b30b2615f43d5847102a2055407a82a10512143c370402182da05bc094810d0026210c0b9816305660af4185802103ae015403288ef016e213403b845301a2225c04480b10376177c2eb86070cba0b3c1658637096210dc1ee82a481a30c2c04382f311e6187c3028c23097a06e425884af048202cc2ce863880ef04340b6816f025202dc4268173057a0acc01081d700ca23bc062805500ee004c244848d01a223cc23683010c3e1cb430284bd096212bc21e850f04de2002068c16f02e202240dd85df0c0e1f8c16740b782da05bc094810d057a0acc01081d7018a015403b80130556007c47582ff112e07ac044855f0bae197425884af03f60db405b80d10e421f24138843d0ae503460b6816f0252043415e82b30042075c47580c500ee0bfc44b855f0bae1974258801f00aa004c068816485ff05bc0b98065091212340b8801d05fe14ba0b2c8eb02de0af4155889703d60224431871b0bae10d432e84b1095e09dc0fd836d026e143405b402182da05bc094810d00260af4155830702ca008444b808903d61e72010c1bd0bb230440b886f305e60082183c30705e606ec2ec8c1102e21bdc010c30d109a00840c788ea861b01441ad864c860f0af41558897011207ac3d041658026114c144830b02da05bc094810d02ca225c0aa85b709ce0904179888d03750bce0b9816d04b7077432442418866148c2054165821a004c04481bb0bae197425880d18a4605b40b7812906d6241a062c10d02da05bc094801305660af406281d70e321edc3d6843508a60a2413780d102ca146420586390a2a04d20b2c2b309060f8448385230f75034629a81550b6e324409a40c582e605bc15982bd0102074c3298049009a225c29a88f4805b0ffc6274013821a05b40b7812904b600b40b9816f018a07040e281c911ce21b4026801300f503160b9816d05660af425a84b311d6))))) (q (q (q (ReplayFast.packedGroup 6 0x32c10b886d112e0094054c2b3057a05d40e181d102fa02242e081dd0bc501de0b6816f04aa049423d8483002610bc18e816d02de095409280770bfe02a4109848308f6004c217808b042e0d6c06c886d112e070c637855e81b3032c00240a9923e0974473407791d60974499403d802611ec0b6816f090610b43448428800b001403b88d3007a0c9c466407780ee001600288dd076e00f4191879280ef00f403b82a310d1022e0b9816f009a0ac201ec03d10d2001446e817302da17cc46281c30452084c203808b04aa000c000800b0c0a212c2548c230b1606dc0c08892811705bc0b8840701c200641ca82cf119900f601e88d300ef0134008868c807b022c185803f091211ec15c848d00ee02a42388049112600f4187861d1852304446488cf06be238422a82e703c608d427b87d08153015400a80a9119d01de01f8077096e05cc0b6804901460004238408b81160c2c01f817302da05bc06c80f7020a1d1c38c8107014e07740dd85df18aa0c441fc8109002609a4460410781b20c2c01f80f7020a05bc38c816d0e8e0d2462b8255020e1ac44604105891a120c1a140f781b2224c01f817302da0af415588c903d6078c35f85350e85036607b886881170c2c01f800511ba05b40b7863f0116090443481270006054c185863f0116004c324889304aa00f462b408b861618fc01f847b02da05bc24183f90622186c31185850aee022c09286b1000616cc4498869020a070c0dd805f0a6a02343a380d90e910416002810511b9022e31f803f04aa048c04581bc82a7070c082c84f1189022e0b9816f091a072413d8868807b0d3c467400584a2022c4348011042e05cc0b781710d1a001402588c1007e020419180df072a033c46b85f5119a17fc462867b032a00f40ef88c8815f09542b0408b8d4e022c4498251042e02bc46080cf11ae17d408280510116224c1288217015e230406788d70bea04141ad817302da1934053884b03ba101446441338e12015c3a34105919a23040ba805502da05bc159848d09060af4469833f06520414099870900ae07443a3413391a6230408881130af504160b9816d02de0412057c04f0265022e02a8251042e05cc0b682b3057a022c05785ff118a07440e1817d0d5e170404785e2820b1aac08286b2815f17fc1288217118a02bc09980530386234c2f4817c815f02bc04588c504a2085c0be85c309fa017c0b188c102a60a8e19788cc82c7022c128821702c623142f78003054604cc1e088c0826705b40b7812504aa04ca1e0c8c5039605cc0b6816f0d5e041435242a380aa0acc15e81d082c705bc0b8801701bd022e0b78171015a212c005808b01bd03de2ff80af83962312045c08b010e01540b782b3057a0aac46485ff118a07440f581c303c61c52045c08b015a05b40b7805700b203dc4608053024e109c05740f781ee23340a9c3ad0c6103de425800b0c721a9a057c1a911c9022e12880ad015e021c10b847b05720acc24682bd0556234c04583ad119e0d7c26b834f0d52040c07b805700b20c3c30d8c630bfe05f446240f791ae234c420847b02da058c0b7848302e21c2c372873307820f6c07b859f05461eac240815307f60a3c14487350e6e1c9429984288d53235c06788c08117234c056884b0016021c02a847b02da05bc2468483119a0cfc19486a70c72015c384808b06be1cba353c5ff11890a960b6816f0d59094635488cd04a21a9c197886884a3094444982a50d5223343538869080e0b3c00580170c0a212c46284a90386162a128c6a90d7223340b9816d080e000c000800b0146212c1a4825106520d6c469425184a2233a35cc6a710d102a643488cd001202a442546b182da05bc35846b7807e32a2358c04f02491ab62118053024d1aa600c84068d4f00442034699819a032c47c4697819623ba34ac5ff12311a4e0cd817a8d0b173c0c8464982da05bc34246118c22086c14246458c92218a099c1c30ac102260b9816d02de191409980890f3e015c38e4089811202343b346918c3a188c608868f8aee176e11a85db10c502a6244848d01511a3601f847081530c0405445af82e605bc2d7872b0da6015c3d9468b807e02022fac16f02e20eb42fa468980a60492343c1c9035119160b9816d0c8a1a1c344805d0d5e023c35f468982e605b40b786a7011e1a8a343c16d02de016c04580590e05191634380590c891a1e0b9816f0d8e01743564685809e049a340c32303b519fe13484250025194e2af8649982608d2322c16d02de1c7c044870a8c7f11ec1598483055609ac2178012885711ec241842b04d210a22f4c5c30b82315461185e906250ff60f183fc8c7305bc0b8840701be085c1ca8cd2838f12340e34631819e235a30bc0cd1101183606688ac8be7005c2f945f983c6063a2f9c22f080d0906009848908f605b4159848d055609022f4c1bd07f209540094241848209aa1dac3b1076a123a0d9c01d03650a5e14b826a88af0edc274429985de33aa14ac29505310f461e88457081e18fa2eac24d04210fae1f583f1071d16ce025804d085d16062c08aca804300843454227852208e20a6c01d0299080610084b88253089c2d940db841a0e4c1c880db025204ac02786168927091c24944f9848e32520a1c04d08e2123c150814281e7068417a8502805313e43038029059a) (ReplayFast.packedGroup 6 0xe7e1d2803e86fb00641b8c22500b7016c10841438a62050a1b7c17309d10d7e1d5801501b900ce17780330bc10c0e3018302868700740058cbe867f0eec2ad431d869e05ba18cc22904210c3e11482130422095411886448603116c21742d5809218d2164c2c31812131c60342c389961324607427d8196033c577414584fa04740a240f981f2146a15ec45d06de00fa15cc04d01510ace26080428563130424342ad865e07242584253869e0b8a04dc4c30135046e27484eb003206b4071821301ca094c13f81450062046a155c4c10a120b22152cb37009a2832080c32f02010a8e2108c8c854333440bd427b865e072c2314279824e1804095425b890e184c30382e500670eec01982cc84a30c9c2764241864e0ab2105c6130c0e0b8c2b182ca840302f403e41fb882219020f5c2ef057e047a0efc2ef057e13fa0e8c02f0aa9035e1c980d70721073619681a8811f116404784e2816b073c1cf80b4800b001433e41c7875e0e3a0c7c20b040106260e281c9140d06061be844f079d05ce12983f7192900c60188c96816b0db405a417184f20a4c01e402d899600b20b7c4cb07fe316a0b6c49501bd059e0e484a30a4606f20b1c4c9099e1a0a0a9c193182606ea058c3ab0161050e1c684ea82672b4456d83c515a904a61f6864a816b07ec05a412380320eb406e4109884a331c06d855c820f1184233839281ef0eac06e40e9802e016a06ec0dd071d039e641818e800b001409440dd800a167206cc0050769035e0028408816300142d440ad800a169a054c00506e1028600282a0812300140e64089800a035a02dc0050311008e002802280b300142ba4057800a12fa01fc005091d00f600282c2804f0dd4109401380a202c2002c16f02e6004c02d8005002a1ada002c05b000a014c241803d091a0d0a002c027007a0c8c02d8013000a05b40b78171019a330c01f869512e2006406e81cb042e08a4231853f12d500fe02d803d091a120c1528342804f009c002403d802602b401e85f50121009e0138616807b004c2fa8057015a016c244847b02e605b40b7803f054a0f4c044803d01521da438680590d6900f60b9816d02de05c401e408982e605c404480a10d4205bc0b886e700b21bea044c0e7000900fe23d848d057a0aac01f835f03d60222056c05b02da05bc0278127011602b4013842a815b1ac402d40a981d20012050c0ef0009024630680048103003c0d9405d8986112202dc05b004f17d4009c027002600fc244847b091a120c1a380110285009e0e38012804b0ebc11484ea80270014012869700260094002867f004d016e34c8004804b05cc0b780d9004a016c345886c80b70094009803f0cfe05cc0b7808100af185c0024025800a00fc012832f01ce015a012c05b0049015e0b781710dc605cc0b886f500ae1a7a02dc17302da05bc02d870900ae1aca02dc17302da05bc02e805b0d45022e0288620807b1bac34d80590db9004e0b9816f002600f43458878807b004c01f800502e605c42ff890d03860094073808b0d39009e0668940804b05cc0b6816f0e8e1c0c02c86ae802700940b9816d007a004c01f863f004e0244453804f015232fc05081dd037e175c631800b10aa17fc48a81c30bfa2492054c489091a00744a58301020e2152048c63f007e0ca405680f7012202a207bc17302da0d2407b8649014e0fe40ee8c890b4503de0e18162815b00140b681710dea039c3a340a982e605bc36a87b500ae1cba048c3490a6d009e009803f007a009423d848d010e009c0ee835f0111009e01f805502e605bc0b881bf0122177c2eb83490c0e318c07b85ff122a070c0548659042e101c070800b072a215416680ad004e1a7207bc16d02de0ca40914091800a05bc0b881bf094e1764073858d0122022c02d8152811705bc0b886df00b21bd2009c03d00aa009400282bd055605c4009813301160d2408484a7019603dc07380cd0bfe059c1528695038607ac378408b837e175c6318005019617fc18e8053011504ce08481e30265059e47381c305aa022a099c005019a032c49482a511d5042600980050196033444b82a51159041e17885ae81ef0acc15e80f6802700f4012817302da096c00940f78bfe0742009c0f7000a03340658647002503de0df85d718c6177c303800502de05c406680cb0bfe022c1528695038605f410b840701c2002c1ca83dd10b1022e15982ab04d6239c10981c30a59004e15982ab00261924135403d804a0ae40b9816f05660af4155803d0aee00fc04085ff037a07144394077869e0efa01ec03d0116001406680cb11020a94436403d8c4605cc0b7803f0102223c43d8c5110f6182431183ff04122202012c47b0906095400980770b6603dc01285ff10e1009612a803d004a0a9435880f7020e00fc08483290266058e2ff889c826705b40b78123824604cc091800502de05c4073853502a7015c3714123800a05cc0b681710d66039c34f41098bfe2452083c5ff121903de12a801307f200f403b847b090616cc01282a50d62084c07b8879127a070c083832d0621041e10b81058ade186a07bc2a508f6120c2d98003042e0fe40b7817101ee21ec06f8395188d03de15283f9038605f42e18c550b46229c23d84830b6612340b380a8804b0954009807708f6120c2d9842f00a20c6412a8213000a)) (q (ReplayFast.packedGroup 6 0x2cec2638250834709040ef8005061a068c1d5812305c50eae09180431665068e21d84a108aa2c641d5863d0776068a22acb1901622692228c2c118c6162221dc123165d094e177848705c2184c1ca8253071e0eec2da8496861b11440ef424983860ca4218424183be2c6c2508b3a83bf2c1c0028b0b16222c5421d830d01ea268c0588b11000a2c2c58a843b01ea268c58482ef064e090450381d503120d040ef87b309f613bc09487a704921ee221dc2c1090e053c0a38c410c26043423d89a314be19b450383bd02462c221dec329036909fe0128035085a09fc21d43b78cda283a171c2e316650e7e2448b5509862d6217cc3b7035a1e4c174849c85e70be42bf42e389822cc215ac39505e501760de83bd00b9090e17182b50c1e0e5463a858e816302c4121839e845b08c411643998c76149a195c4cb098a2d5a128c327090e120c128860718aa284430f832b073226ba228c48100090e663368a6886c72d3c2618b4a864b0e0c166417d864e05f43038c5518660b2c2dd831107320e6c1b1845106490a3e2b58b1e83db0d242a884b881ff00641db817303da08a414780ff08a90c06066898e827b0eb409e8c8c830f0eac31e8065030e0c021e7c231079d129e2c380af846202ba250c19d093f07141e8c3d1015d0aae17a82aa858f0f14280862902c60e2c163802c892f2694530866d0906282224ac19d1421123e1ca8391027b04f41c7448d864e0caa245ca4d13e619b44c744898982131c5ab43cf842e0f3a241c3290cbd120619381c502da10c40a48310823f0c9c0ce8405023d02be1088215042e02ba23fc25505b1114e2648042845b085c116440985ea058a1bec37d02290da61e282f50b6a17741b441cb82fe072a0b9c01903da08a41db8172800b00140668ab486e3066c0a782c11822318c0c8c19107961a4a002cb47163a2cdc55a83cd168608dc00242f7802e0dc2142c3f9013506e610882270425068e0d1850702f501e61ca8cea800b2d0459b8453161a01e40028b4508120a1459586710922037402d8395042e06e203cc00d003626ac59582f700f1114e5a08b37033a15f4182803b1656173417a821b13560a1400780f71689110e1e2828c881f03d44d143a78776071a17ec40f074d02ae17e80aa87b7093c584800f01ba2c22120c66d0572297c1208b0c849f18cc58740f5962a2c2c2648b0f061a131c58b82f507b6182c620865d088603d45848243075602c400380a9049e0054586853d0946281a07ac0f505960e542d583271619110e1c7863d072a03d458443db85ea03b455643678c2a3214305848b034209d427884a0861b2c542608b1282f30644177830c82e705cc071410f865a07240bc85c306ce13f462a810e87a7270c4eb819d13710d4e13f829104d50af618d8353057903c613f80f0810700540414295814e0a540ae43a187420a821cfc00f000d0bee1f2839e853b07240e28a1a830f093c22180648193071414e408985ba022416d40ab85f600fa051c0a30192061c15480aa866b0cd41ed42898a2a04d2136c62307a5054e0f18153046a191404e826d0b9e0a2462a831308a613d223dcc850d1d11c626580cd15d511ae0668ab088b30cbc26d82ca88af032c58f4139827211fa150c4170541113e28682ca889b068424f40b58392071450b405f8bbe175c27e865d00be02d4257411b85de082a017c11b076e07b4114866d02e600ba224c1c5064e118c22282170b2e198a222c327096110c61678cd30c0a085c6118654885b08a4109442b878a149a212c4c1059105c611c81710429102630885e085af0b5c18243fb8582051c6318c8507f505ee0bd82f985f216d20d1c1a305ea18642da4407819627da1ecc4c305810f4611882d2850706741ec840500671854019426387a20a0c131411b8452046a1f7c2230ce90aee1dd83f90575036e10a80db04250fb60e1854487b332142e283fa87a7182410443c9805613e214bc533052d0d6612385d4863f012c2c9407b80f601f40e0868086130c7c1f68359007d0b0e19b808a857b0d5c01f411d823a0392150c40d007d0a4e27284eb07de0922086c2f50342125c086422d83360a8202dc05b042503fe11680fe836b0bbc0da806305c905ee0d1817a83030f640c0428f8766166a146c4c10acd087613b821c82370edc08d423b84ca11aa117c4cb0a51055e147815683770a340dd40a58022029210cc4c5058503a611780e883db08a422b41bb88820af20bec1c50b86177c0bc817d037a06ec11d81ed04320a1c18440ad87a602b20e5c1cb0bf901be0378346830707140c1415788b2055a0c0c431030109861ad84e6843b03ac21e8512826704cc10e8bb1078e2f0210ec3c9079a2eaa011c293004503e621b80f882db188c2bb861b18c6179a09ec45b07ae11f42174125827a0984092411d82da0e3a070c2290426071c1d7803501c200bc08e84450439069e210831a830707244f34091807a02440d381828173007402480b90899101630485c50c0630441fdc19105af0f2c0bd429d83c630ec2af40a5827632a2051c0a3053a0292121c00301ed04be2c28c4100c20b3c0978242851b11d423e82d6811f0a3404743f781da184c28043d388ee12141e943db866200fa1b8c37102290f3e0ce82a08783088c13143bf827616b208ec38d023a03821dac0510151) (ReplayFast.packedGroup 6 0x78c0018261033a2b8417780850c26181c17282cd06fe0c5a130c00315f108d64fd866d132d078e11a81e2849f013c63b42498386129a120cc1f0582308c63183ec846b114c57941e380062bec57c84c906c90366194815301b2181c31b41a780062bb20c8c0cd132905ee005804f0276147a0bbc04f083e05640934169829e316c614838505cd055e1c18389188904ae0e18269065203640a983f909fa19e4095411783360f4202fc32d00be0c4408b81bc82a7177c2e183ec8293042c03041438336127a098c12f0bad044e124814901b103be09880f881cf110419e40d98b46186c3118c630aee0fb2055c0cf02f1027e20f8590813b10ac26484ce80730d3c0f18153007203bc04e40478006011c0bc82690aba10b41ba85590aba15346634047808e094406c80ab003e059404f80cb14a6296c1d686510075027e0cd801f02060b1417880fd013e056c3a0409f8196146408881130f121e3c299879102d2027c0ab40ab8006011c12880d901ce190c0a180cb14b6262c5298085075a323462a83f9083202ac188414381960a0c52d412d806a071c21682290285039e0658a5681b309441e140af89820dc2055c0ab02ed02a619385a507760daa049c7a50165011e0678047053d02160ce80d8808f09f400180cf010a0d3c0f180b3008e31540498113062502160658af680af066c1e94003810a015c210800307260e4405483e500a602bc1278b08815f015c054805300062c2c2108391072a0e4c1dd82990006015c05480531621021602b82a3015e000c04280570842000c1c9839107760e5414c80df81962b1a057c0030cd1015e057800300ae037c1308b0e815f000c02b80df025a2c3a001c0af04c202bc1da80af0006015c0738b2d02f60b0c507417b8386129c5a440e78006015c0578051010e039c59c81910481039e02881c316720a3c0a689ac815f039c15c800300ae04b40e280ae81cf04b402b8003046a0a5c21080e714c60e4c1c883a500ca0f9415e40e788420c2c0f1817b14160e4c1c880a900ca0eec15281a706921254073417b884205ec1c9839107ca2cbc127c3a500ca0af211ac12d0006015c1318297084208d41c9839107760e5414c8a68846b07142108391072a0e4c1dd81e3049e0d240d3832319a60b3c10b8603042230441188234852f283c0e180ae84c72994506817b167502be0578a6680af015c0bfc2610259015e131863302fe0a5c00a8056852f05fc131829705ae11ac043804d00aa03340c8848a85af098c0668ab2852f09441a6417f852e09840bf4297825a05fe0bf82630c65062623d814682ff0a5c130829700a20b5c131814d005e06241718983142617f4262817e85c703344c782fb15710b5e14b826105ad08b62ae822d198d0b5e14b805104c60b5c5058a0d029a06444c142d7852e098c16b8051029a0b8c4d38b2f00760f1459942fb898a072a171c19106010b5e14b8263038601440a689a91676022c19184e116510a5e0968297019a098c4f94297825a070c057834c825b139c029842704d204b4234853a825b331c13485910259098e1bd80de849b0bc410540df8006031606784988167173c2ef85da8007031402680a9018a02cc06780030196037c1618ae281bf19b4065804d0322266a06cc5c30b9e0b5a059c0cf018a032c15c81c501650316062826300a2040c00c83c1029a022c0098331083619cc06c80df01ca093464b82da84c7031413180cf00060ed451983b500a206440a68988851f0bc42fe820b0b85098e062805100060ed4067814d04c627245e985050b7e04345ea42638322275c282811b0b85094e0e183d08323066c178820b0b86173c0c840c5818a094412989eb019e0a8c4f742538386033c33384a705462a7a128c1c5015d01961988447084201941f382fb08ca195a0dbc1c50bc9031600180cf018a10841c9839101960eec1ca82991402296c01a81c3036d093e01c82e70462182c2a78210818b032c52c8aff053a0ff2059ca59015f02bc3294003819e000a04cc0110ed5015e0628099002a0cdc252805701650316026809918e61294062830881ef0a5c25c4003849e10841c9839107ca035c00182b904a20bf407b82bd07ae11dc1a3425188420e4c1c883e507ae11cc2ab8656849f032c57741b783c6098c29c8255036e17642eb8c1118c60fcc11a4187833a03220bdc1c307f900ee0ce82f502f60f2c01d4179827a00140c38251049e132458a8b25098a13245a88b55033a03fc18c8b33046215f41bf8178849f2c3c5a684c1049e2d2a128cb3909922cf2127c0ff165a0c6411482930a7a11220c3c24f000a04f40c38b21183e053c1608c231852318c1f68b25163e2c6c504842b08a2298433689a4849f061c58341df827a0a3a0c3c13d03be0d940c34241935a0edc53341df827a093a0c3c599169104f60d18187027a2c942638b26827b061c0ef800504822c640d1813c8483094c58d41878246068c1288187166a131c599418783be061c0ce81a304822cf41778405091e0b32120c1df030e06740d184c704822cfa128c1df06ca061a120c2ef0a062aea0c3cb071616068c58b8b15098e00140ef82411612061c58985090582053c248810d13460f6c1ca85bd09b1090626384dd0a02053c1a786130c0e043452f83bd134619b450341df887600140d18b5316a2))) (q (q (ReplayFast.packedGroup 6 0xd3c0b441ad951e033452941898c4a2f3a0c1c2ef048500ce3048032829313f40a4418193c20bc45ec416587f209e2039c395070201cc16e415b888e0cf2097c329025d01e61c98079072104e65c882b3171d017e264805e8257033457a4129819a2bf2088c9dd098e276a07ec4250592130c60540f79486131c52240d981b226e207ac4c3137903ce2618b86812711ec0498615073101e61dd807881bf0ffc09540d98cda286a04fccc70c5e027c66140ad815a0f5c233812681af13145c340d387b214fc25640b3898a132c5cc40b183420da2051c0cd1599019e1f583a3043e0742000c00116ee019c044c62b16f1019e134866a800300040338087970603345614067970a021c5b582ef00ce2e2426384c1171604b45c3408797122d7c0438b85059a26dc0588b87075a0e3c1dd828d046e2b0a043cb85171213045c380b10c7a26dc1dd82f506ce16d2000c0870be20002043c0010146021c2438089016629d45b78051029a09344dd40b3810e121c0698a6d00a2053405940d385de082c02980510801028e04480870582318c24386130006028c1e2816305ce0ba41a481ad094a035c0458081019a0c8c06982a481af07d410d8a7507c629da069cacd0d0e2b22051c0cd159502260c480878006013626484cb173500060008b8d04d2037a000c00116c209a413e400181e60004026808701e6126a043c0870146023c04440a3810e0622047c2ef00cd022614f8a6c810f000c04380d9010e131c0658aca810f2c5c2638b14809b00040798165009a26e404382cd1721021e0018572809b03f4001804d010e0224047808b0646028c059c9b3059a2dca051c4870c26181c0da408f94da056c44f889b14f6263417785f709ba13b418a80cb04ba0684166836103023094069808f0e81022652f8b0901160c8c2764087809a0622033c2d70bed0136026840f01fa000c1f080510026022c1ad832300ce0bd40448b750272082c1188087042902260d082f5081e130c263825d0f122e5c0438613074e0b92043c5cf0cb609d4285844d0462077425d81d901ed019e4e084c7137d0136043815b081e03f4001804d1382130c18789bc809b0bd40d082fb02221d02000c0f3016600040268b0f01ea000c0338b92809b000c0408c1f028e308c23d8a5f14f600dc12e8089009a060a044c081016229dc14280d6800302cc079849b031204a4028801301160d6c161841706620e841c780a300020222094c98d059a29e207ac08114e502ce07980030ae602cc058828309860a5c58940b38006059407a89c105ea06840598a7b0026022c1618417066a0754511812903921dfa059c0b30c260cfc2da40f5898e26fc17a81a101ea097417d8a790026022c1618417066a075409485690efd0bee4318c130bf103ce029826901e62db417782fb000609a42b940f3800609a45c982fd01e626e4040818914e503ce1348ac501e62e4217ec4c71721046617a811885f7082c24342e389862df216bc06306290b36086814e81bf037c58842c7819a2b4a0e1c1c3037900e601c803b17190af60658ad4854b28044c0858913e9059e25e8166853f01440a64299898e2f7214bc0cb15910a3e0e28036827304e413a4261898e0982129c0cb000907ae08481eb04a50a0e06c8b1684fb2af40658b0684d3108c02980d684c313045ff4253958600ec56940479502011c5384249825a09fa11ac25d0135019e12e8066845b057c23680a4835f2f6c2618bde822b089408a801704220a4411c82af06b209ac1df81ae83c7130c0c441a783c613040d341eb819604f20f1cb0509862c020d3c4c7160505f60658ad8822f045c5934175964a032c56d414382862f242638bca8287130c2608bcc827f085c02d412b89920b1a02bc17500ad047e195836280df112c03740ad871a02b201dc1750075045e0658adc81b3032c566408581962b5a03bc04b08e604fc208827880bf13145cb403980762de401c8b6d05de017c53980770165017e01d803916da2de40018b9100be26e40428ac5079a032c0f5826102f1021601d803916da2de450d83290cca07aa02fc03b17222de401c8b6d05de0434181403980762de45c88ac5007603cc4dc800f046e00ec0018519019605e4255803914e500ee01d8003010a017a057ca3f17a610544eb405f81b2011c0018117015e28fc024811f17a631dc4eb822d00bd047e06c80af12ca259c0018bf30a32032c0bc855d045205f4601411781b2011c00180af17e6045c5e9801904a6015c065801d197e05e208bc0cb02f2013c09540af8006032c0f140858212017e06581788077047c0d38047000604240bc805f04920214057812d075a0e3c1dd803b022e267c15989a0822f19b450182b3140902be14189f90cda04b44ca8ae7015e2ba2042c9fd0cda266401d80850776181c1c78395075a0f74570405f95f2017c500866d0286267202fc0870386054c08b8c5500bd047e0d380d9008e000c57b8aff033a094c4ff8049023e2b8c63b81431335069e0d38269000604240bc804715e206740878143046909a606c8aee84c30c8c0bd40d9819a036413080470006033c0bc804f18ee08b44ce42638c060c940a740d981b2098c130c00304c1098e02380031402033c0bc822d0cda267206cc00301b2098606781e382f215741e78cc681b3078c06c8ae483c7) (ReplayFast.packedGroup 6 0xca40ab404d8076013202fcaa5098e2a8a02bc243099613144f1404d890203f2020c2f700da013402b824900020bdc0238147060e10cc2bb89b9063210b411882550082143c50d4057809a0bdc0368057010e0bdc18384331372017c0218b9080bf121c62a85bb06920c9c0f98047080602cc26f829e80af013403682f7090e315430382090001013602b805f05ee01342c180c502f10136026857280ef02e4630817b0a4a0d540ad4071982a06fa02fc2f700e2017c04d407181ae2e0a02fc05f0271015e036824905ee015c0f5807080af0bdc02b8109027a032c56584c11591015e17b804700ae01dc1a1813d01962b342618ac880ef03d44e0407181e62e2a036c071000a0bdc0238251035a0bdc023803b049201b40d2407180ee001408580710311043e0e982810b6101c6038811f0262093410a82310082043a098c03b08e1047e01d8471019a09044fc410f86e20642038c10f00e200ec5eb8bd5098e2b8c11b804080e300ec5eb8bd5098e0dc44e44041829e01c46148c11032a064c02081dd05d2145a087ca3317aa2b8c0658b2d009e043c0a689c8821f00ec5eb84c70395042e17b800500ee2db417b85ec816b132426589e481672e3c5c9829d0351026e10c80b3172501de124807702460bdc001809b034a0bdc0018b7116ea004c134810a80ef001403b803b034a026e0d7809b053101de17b8b7316d62dc415980770cda02d203bc2f716e62dc45b489b300ee2dba048c09117de131c5f6410d875e08a4070814d06dd042e1fc8235161102d617b8b6b16e22dd450b80b5039902ae10b80aa81b30d3c30a86230c9e149a031c0630af102ae1ca80aa81a7304413140c9898a2aaa01cc32d007102de1aa80a28137133404d40b18a2215dc057c0610216143a055c4c3016d028e0f3818f014d026e26081ae804f099c10a829b004d024626084c317e10206132821480ef0684155406d952a130c5494057864e187c3018605185231d421a863b0621005e112821104260a4400b813b07de0efc1ac809104e100e660f8c4f1846059a016c32f039204c428740058246001401d802d00720df45bc84c501fe2df201cc00500760df40168b79000a00ec5bd8003028e3214055803b008e331c127823104ea26d2016c02d000a00ec1be800101fe00e401d8003019a033c0bc824f158e2b2c56480b1132100de0a385770a1e095460f84bd065a313c0d584a2805f012419d8200805b001401d81e2803f0b8c5c040058246001401780ff003e020401680370146061c0394037836e0fec0ce8a9e805b020407f802d099613146068187155500b604081b707f6067417f401f80ae071407f801f099613145f78c0d13c60bcc1e38b02803f07140a385c50bfa0fec0ce8076800b01b401780ff005a0014051819d019201cc336824f01b2047a002c1c501fe007c1628147036e15dc1fd819d180a300c54f8005039a02ba016c02d099613145ff8c0d033a0324555866d049e292c087832a805b07140a381b70aee0fec0ce81970332026c0028541047a0784016400597f62a7401b824f000900b60e2810d006e05bc12c802d06960cb4069866d049e2842069caa71166323c069410d9552093c0678b5281372fa45f08beb153207343368a3a80db00bc036805780ae127a036c173013601b426584c513c6086c606406d838a0b040a38c63190a17f408689d5049a01b2086c1c50582318c2fe81f503f2051c2bb8c850a8208f40ee825500da277c4f080d30a7e05bc25d81ed045d01b6182806d0462083a04dc09b099613145f7409b838a0b0463185fd139e274c4e589d1033a026c03640d9821a03640878a4109862912086c23d0516097452240d997f2130c5fa409b87fe085c04d40a39806130c60240739542130c552402f86fa011c01780730146011c5c78b930586022c50d83230d0d028e039804701460b0c0458323019a2b2434389f480e701cc017804680e7011c07e814f183e12f4116807317222e3c5c68b8316f2043429f80d880e7000400c83ff00e508b65c98b8117362e545cc8443046e2b3206cc4a301b101ce0fa8627183e31d403980cd0b020e2a10cc4c309962e3a04dc071013608c42e841e386fa011a033c2af00cd068e13082828307000c0d140fd843203f2049c011096901be1bb806e80ef03344ce40478126060c539807714de078c53a8a6b0006011c0918035038e29b41fc83bb064e14742f041e3812629ac03b8003008e29dc1598a7880ef024c03b818304fe29ca03bc09314f60004049818314e629dc1ec865d0a7e130c18584a313ce078c5368327088a102c0e08a5f00ee08b20f1c0930306048c53941838c5a024e049818303c62de214fc1f30b96309214bc24704e1027e025813b013d09b60aa88e90559078e31581838126078c1368b6100020c2c0c1834f05f109b613685f0851b0fe41c5426d861e078a0c1c6910305078e0f1809304da2d840018039170509b6000805f02d1078e04981e30166051c23d85f083c72d845c781e31725060e5b6848d1705024e091809316ba2da45bf847b028e131c5c0800304da2dda049c001069e024c5ad818316c5024e1a78092850b0c2c000428397fa130c600427d858a015419781d506821eea126c2550479090e4ee84c313b1086e0e28451070e0bca0e8c4c9034906d610c81a482d3)) (q (ReplayFast.packedGroup 6 0x474027866d008500a6111821f009604ec014823b007a013c191801101260ea41d68109072a000c1148039042e0c2c00b833d01860dcc65481c1040601140178b6716b6130c020402f99a62e9c29f84628053024c111821f0616005c09d804b002200bc014866d047e027c026826500be00f403880c105a232a41018044805f088c00b844700e6057a014c093061600a40388223043e04ec02580110ae20ec4017803f02ee0564026812704ca117401e80bb05aa07f405340718452088c10f813b00960ee411d8485007a0cf40274029812608a401483b900e215c203bc08300e7013c0e94071802e011c1858217013e11fc02640298006024c09d804b002212141d880c7064600a40498475072a04ec0258165188901b606a813b002208342a9831f0882118419e8591090a014e3368350809f04ec025801100fa08140af404d8276012c0088553063e1184214847d087e1104049807d00560d42021c007008e0c8c0e08105062100ee1d1813b0096108c0568392800f012c052802b000d00e601c82f716c900e60d28071177e050c084817d164500261638bb504922ee456980cd176a094c0848bbb098600240918b9f17520bbc5db400982462e7c12d8ba8800f0024003401b827614941df83f1077211cc2098278802b0f5401d8a7f15162a24263801514fa121c3098a51079a17845424015802a011c01d8a8b003605ac06e805b01562a1a00aca8900762a2c26381470aee00541478a60802b09a401d8a8b1512131c00a8047047a152401c4015808629f40268015027e00e601d8a8b1512131c01c8a8703ea135429f81d7150901364f4804314fa2a2401d8a8b098e0df412080468073010c5408a8900762a2c2638a7d06be00e44f4404395022a2401d8a8b098e010c1fc82b50721010e5408a8900762a2c26381f2807700ec53f8a89150a04b4543803b0982023c53e84c100760a8c1be8043150100ee17b803b008d00b656880cb163500a60278ba0803b00745e1401f80522f0a00ec0cd15b900660168073003200740e88bb080330064039801f009a00740678b2501fe05fc0da4019803e013400e84c9078a15b4029848702c6184c31482e900320b9c16d8349072a0a341904029819a00a2026c01d058e007402685fb00da2a24067801d02d201c418e8bcd0b062c92036c09d0489013600e85fb003a01b400e854b003a0134067801f081201dc127817880ef03344c94073809a17c400e4071899213145e4406d819a2b6a02bc35700a61074190404d86fa007a00ec02d003e00741be8b60803b00b45de8bc11756007c0268bb500ae2a0c56a806d05ea270c007801d197e115a036c3f701da032c5e18613163e0ac42ae8229177d015e5e08057098203fc5df4057869e067c08c800f13850136016801f01fe069402b8142805b001400fc003009a00b400f80cf00da2ec458d8ba90992160c1148319085a307c5d9829304aa31e41ff852a80db033c0368ba3178a2c845db858301be2f1a036c0cd159e0bbc066816315b5007e02680cd159e01340668ad1009a033456b804d019a007c014c02915b901365d58ba1177a0bbc5e0804d17860fdc56a404d805a160c15e8b1e805b000c0168ba1177e2eac5de8bc10982013202bcad5019605fc58f404d826617da016c003005a0134027c0cd159d01362b2854b098a0e5c170402d800617ea014c0cf02fe2aba00fc4cb0a320bbc0a383150aee0e541cb8ad9085a08a418c825501d20a4455e801f038627da00fc0110a4a00b40724003803e069400182f700520222016c14104d500a617b80030052000c00f806d05ee2e040238ac101962c2c027810d03f60fbc1ef826905ee011c56080cb1616013c0868b7d029a2ddc0168a19002204ec020c2b5023900b617b81c90a7e09f200fc003003e00b401d804102562f9a020c4c709962f92016c2f70111007e001801f049200ec048401f80060bdc023801f005a0124086402d800600d400fc2f7003e00a608486690305002e144839c800701040d2804105ee00a4001806d001600b418c842d052209ac1578319044e10b2016c0870017026c029804d063208a4216826500e6002c1df82470471002e2168255063208c4114830f05ee000c02b800b00e2082c177802d13e101ce18c82310452014c0a68057002204ec14b83be80af0bdc001805700e3173c0a9830500e1015e17b800300ae046c03b40578c0e184c17b819b086a0f74169837f05390136029809b05ee000c128804d00e6132c064404d85ee000c0a6804d00ad026e17b800304d2026c18c842d06a6009204dc269010f0bdc00181a701960e7a01ac319006a03840e3800b092501de162820b13ae132c0c04071947e132c524404d81160c8c0e285c680830bdc1428029808200a4026405f827600440af807d0182043a026c1a5007601342658128809b00ec026824907d1013601d81a2806b10b41148025075e00d40a280e4805301b402081a5009a09242168255061e00ec01481c5064e076c1c4805e8053013418c8231045200ec03884cb010e01dc5248011005219b405a407785de034c1824071809a092418c8231085a095403881dd045200ec162809b002200a4088842d06320a4411480768053066c17880290d09026e01d82f7053a06f416985d703360444005812f01ed013602681a4810f) (q (ReplayFast.packedGroup 6 0x600381c50002005400581a5001a185406c8009000a10842d582b907ce0eec173834906361684032802b068d001600284c702462e92006c0070b8a15dc2a2400b8016001c0d28007090200240e28011144e003c01a843100721344269827a8017002c0008015000e0034054800904d2004c177803300f215dc2108005098e0a3c59240139456004600882b9002d0036005808f010a006a003c00105ee011a000c0030246000400681d500420724003801f02da004c18582df06220d0412483f900720e4401181df0212036c00280f108f1004e0008007001209a4011801c800f000401081c9001a002c00380310052004c028826907f2007412e805d021a00e2010c001001a289450a8481001209a4203801d94122c640058b1a801b089400e800d00b500760918001003a0024009808b06b60ed420b840d08460d1c1bb8001052a00b40f481e7007a08840ec8213036211bc0c2401d849200e4000801d144a07245d284c1039a00dc002401d849200e400e8bb1144e1304241401d801628bc260801c8003048c017802108ee041c1ae800107261194051803b002202fc024807f012e16da000c35d020e0004008804908b6117c20c838f014600b408a81b9021e1652010c66d03fe0004008802104920d141fc842f004e0f040ae85c9026e00fc1c783bb07ae08ac01280e3007a08940518349000600246268006807f0d1401082490cda07fc000842f004e172409b815d002200bc02483a300b202f405b807f00770bdc087402f80420c8c2d0833d08ee0d5405e834500020a541fc81dd03d2172412a800304e60022010c66d0026022c1ad83790586105c21182a100220e8c012811d037201bc14a81e903ce05c2005c0030392002c197802f035200ec01082cf0a5e18142548c23097a19dc03081550a1e0ab40f78277050e097c2f584f30ba607941b6808d04960342010c1c9065e13441cd826d055a198433184fd0aee0184287826f004100ee0e4832f001606a4017814719b204040c685110aee0e6c2a1806102aa008609a82871955002e197837b03920084005844f00c20bb417582ef09fa177c3308155055a12bc21b81f103ee01d2005c021065e00bc1bd803b055a198433186070aee0b2c28782ed04de002a01dc21d04ee072419780410cee00ec01f8458808309dc19784a90c0a010201dc277065e00ec020c2cb007f0bb4005c439001500ee13b8439065e1814611803b0a1d00860e4832f005e0b3c29786050952308c25e867700c2055428782ad04ee10f4143802100771484276814b039d008613b802101d500be0e4832f005e0b3c30284a9184602ba017c03b065e00bc1bd8395071e0eec01f82bf059500fe01f832f03920bb40208663055a010c27e85df0a1e095c07c404381de0182020c1c9016100fe19781c909820ac40a48cd88077040c0018174805f097400180550a1e175c32e82ad0a7e00d401c402d854e0abc135818a805711dc199402980120ed40024023800608ca00fc00316b5001e5ae8007173a044c513401d944a10cc4c3401b945600045904017802e050a007c32f144d00160028ba7003e002400d8a310652008c0078b67001a00745d98117095600541a780630b49003e007801b1461003e00f8009003a00140898ba6800b008c0078bb3003e002400280150956045a011c01d003e00245d989c70046048c5d3401f803e09a408b402588fa019a011c01b14620bc462c83f900f10016002801c8037000408b4017825a0ebc012822901f60392003c001005900161d68c8d05760e3a000c02900620004211803b0721000600083ef0009000601480310006005c09d804b00020c7c0938255083a001c02380230036085c16c4023813204ec02580110452149401f83b3014201f2003c04b0276049c209817f002206cc01183bf04e2001c123831880470c7c132804b0276049c0928011043e00f402782d5017606ec01180a6800f149433783be8003026409d804b0022000429283bf07e2001c00d83b9012a0ce403e4007813204ec008842d007e04840158ca88003026410f82230452001c0498001014a057c04a8339077211d42c8802f010200f2017c0990002029404a8007012608a40af833900820ee2000c00701260e5411480390446085c0bf8029002e07040e9804f064600bc0004007802e088c10f8099000e074c01582a90b7201aa003c13b009600440528007012a12cc64a80418552058201fc525077e08441f883c88063000c004402b8026154c00b81c104aa012c09d8127008e00ac10b85608057084402b8590800b00a400b813b00960014004833700ed00a60158029077e04ec025821107de08ec123803c8057012c651802904260954108804f06460adc29283bf07e204ec0258011079232a413881c103fa081c03d8c5707f20d24093866d02a212e2014c13b0096087c111823b007a013c01480d506160044015847d090a0fd416d833c805700a406a813b0022014c10f802901aa0c2c0158031009604ec093855300220d4413c80690a8d00c6008857100620b6a015c30b008200a409d804b00220fe401f8461063e09540218571008a00ac03d40458052035409d801106a1010e1858029008200fc23b80e6807f110401f8429067601b4663404180520354111821f042e005c09d804b00220e4411d83f9007a) (ReplayFast.packedGroup 0 0x190006002c00081231739))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20291 : (runProg 6 (evenMask 217) (s20291,get4 s20291 0) p20291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h74 h75 h85 h89 h115 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s20291 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1235 96),(R (R Z6926 u75 75) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2313,(R Z7817 u123 123),Z2313,Z2313⟩,Z3632⟩,⟨⟨Z297,Z6074,Z297,Z297⟩,⟨(R u96 Z1556 96),(R Z7099 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2479 112),Z3863⟩,⟨⟨(R Z616 u75 75),Z6340,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R Z1866 u99 99),(R (R Z7395 u75 75) u123 123),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R Z3021 u51 51),Z5056⟩,⟨⟨Z920,(R Z6715 u75 75),Z920,Z920⟩,⟨(R u9 Z2090 9),(R Z7538 u99 99),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3339,Z5353⟩⟩,⟨⟨⟨Z158,Z5809,Z158,Z158⟩,⟨(R u89 Z1338 89),(R Z6957 u123 123),(R u89 Z1338 89),(R u89 Z1338 89)⟩,Z2338,Z3668⟩,⟨⟨Z347,(R Z6120 u83 83),Z347,Z347⟩,⟨(R u32 Z1627 32),Z7155,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R (R Z2652 u50 50) u51 51),Z4745⟩,⟨⟨Z660,Z6400,Z660,Z660⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7417 u83 83) u116 116),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3112,Z5110⟩,⟨⟨Z999,(R (R Z6777 u75 75) u123 123),Z999,Z999⟩,⟨Z2164,(R Z7590 u83 83),Z2164,Z2164⟩,Z3433,Z5426⟩⟩,⟨⟨⟨Z190,(R Z5891 u75 75),Z190,Z190⟩,⟨(R u32 Z1432 32),Z7019,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2376 112),Z3760⟩,⟨⟨Z391,(R Z6234 u75 75),Z391,Z391⟩,⟨(R u96 Z1657 96),(R (R Z7311 u75 75) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u49 Z2895 49),Z4802⟩,⟨⟨(R u74 Z714 74),Z6542,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1973 u118 118),Z7461,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u54 Z3175 54),Z5198⟩,⟨⟨Z1095,Z6805,Z1095,Z1095⟩,⟨Z2200,(R (R Z7616 u83 83) u123 123),Z2200,Z2200⟩,Z3491,Z5505⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6020,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1498 89),(R Z7069 u83 83),(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u112 Z2431 112),Z3816⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z6286 u75 75) u123 123),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7354 u75 75),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2991,Z4910⟩,⟨⟨(R Z775 u75 75),(R Z6624 u123 123),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u48 Z2032 48),(R Z7494 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5265⟩,⟨⟨(R u21 Z1159 21),(R Z6873 u116 116),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2259 48),(R (R Z7770 u99 99) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3525,Z5585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5745,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1245 96),(R Z6933 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2318,Z7831,Z2318,Z2318⟩,Z3641⟩,⟨⟨Z308,Z6089,Z308,Z308⟩,⟨(R u32 Z1575 32),(R (R Z7105 u83 83) u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2483 112),Z3870⟩,⟨⟨Z622,Z6348,Z622,Z622⟩,⟨(R Z1870 u116 116),Z7401,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3054,Z5064⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6724,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u9 Z2102 9),(R Z7544 u123 123),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3378,Z5363⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5834,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u89 (R u74 Z1343 74) 89),(R Z6964 u83 83),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,Z2342,Z3704⟩,⟨⟨Z351,Z6140,Z351,Z351⟩,⟨(R u96 Z1645 96),(R Z7162 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u54 Z2754 54),Z4758⟩,⟨⟨(R Z667 u73 73),(R Z6422 u83 83),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1931,(R Z7444 u99 99),Z1931,Z1931⟩,(R Z3126 u53 53),Z5147⟩,⟨⟨(R Z1036 u83 83),(R Z6784 u99 99),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u74 Z2169 74),(R (R Z7597 u83 83) u99 99),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3451,Z5448⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5956,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1446 96),(R Z7026 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2386 112),Z3764⟩,⟨⟨Z405,(R (R Z6242 u75 75) u83 83),Z405,Z405⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7317 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u49 Z2907 49),Z4807⟩,⟨⟨Z738,Z6568,Z738,Z738⟩,⟨Z1977,(R Z7468 u116 116),Z1977,Z1977⟩,(R Z3206 u118 118),Z5214⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z6841,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z2205,(R (R Z7630 u83 83) u123 123),Z2205,Z2205⟩,Z3500,Z5537⟩⟩,⟨⟨⟨Z282,(R Z6038 u75 75),Z282,Z282⟩,⟨(R u89 Z1511 89),(R Z7076 u116 116),(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u112 Z2435 112),Z3830⟩,⟨⟨(R u9 Z516 9),Z6296,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1818,(R (R Z7360 u75 75) u123 123),Z1818,Z1818⟩,(R (R Z2996 u114 114) u121 121),Z4926⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6632 u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2047 48),(R Z7522 u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5279⟩,⟨⟨(R u119 Z1194 119),(R Z6888 u83 83),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2274 112),(R (R Z7784 u99 99) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3589,Z5668⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5775,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6940 u116 116),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,Z2328,Z3647⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z6100,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1599 96),(R Z7131 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3876⟩,⟨⟨(R u9 Z630 9),(R Z6366 u99 99),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7405 u116 116),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3075,Z5071⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6765 u75 75),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7550 u123 123),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3388,Z5381⟩⟩,⟨⟨⟨Z176,Z5859,Z176,Z176⟩,⟨Z1360,(R Z6970 u83 83),Z1360,Z1360⟩,(R u48 Z2349 48),Z3715⟩,⟨⟨Z360,Z6144,Z360,Z360⟩,⟨(R u96 Z1649 96),(R Z7297 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z4773⟩,⟨⟨Z679,(R (R Z6444 u83 83) u123 123),Z679,Z679⟩,⟨Z1951,Z7450,Z1951,Z1951⟩,Z3141,Z5164⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z6793 u83 83),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u74 Z2177 74),(R (R (R Z7603 u83 83) u99 99) u123 123),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3456,Z5462⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5992,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1457 96),(R (R Z7055 u75 75) u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2403 48),Z3771⟩,⟨⟨(R u74 Z497 74),(R (R Z6260 u75 75) u99 99),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1749,(R (R (R Z7323 u75 75) u83 83) u99 99),Z1749,Z1749⟩,Z2952,Z4848⟩,⟨⟨Z746,(R Z6576 u99 99),Z746,Z746⟩,⟨(R Z2002 u55 55),(R (R Z7477 u116 116) u123 123),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3211,Z5230⟩,⟨⟨(R Z1142 u85 85),(R Z6853 u99 99),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2236 u99 99) u123 123),(R (R Z7735 u99 99) u116 116),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,Z3506,Z5563⟩⟩,⟨⟨⟨Z289,Z6046,Z289,Z289⟩,⟨(R u32 Z1523 32),Z7087,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2471 48),Z3850⟩,⟨⟨Z531,Z6312,Z531,Z531⟩,⟨Z1822,(R (R (R Z7364 u75 75) u99 99) u116 116),Z1822,Z1822⟩,Z3003,Z4952⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6650,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2061 112),Z7528,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3320,Z5303⟩,⟨⟨(R u32 Z1210 32),(R Z6895 u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2281 112),(R (R Z7796 u99 99) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3613,Z5692⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5787,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1325,(R Z6950 u99 99),Z1325,Z1325⟩,Z2333,Z3660⟩,⟨⟨Z340,Z6112,Z340,Z340⟩,⟨(R u96 Z1604 96),(R (R Z7139 u99 99) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2648,Z3886⟩,⟨⟨Z646,Z6374,Z646,Z646⟩,⟨Z1912,(R Z7413 u83 83),Z1912,Z1912⟩,Z3105,Z5093⟩,⟨⟨Z991,(R Z6771 u75 75),Z991,Z991⟩,⟨Z2150,Z7565,Z2150,Z2150⟩,Z3395,Z5416⟩⟩,⟨⟨⟨Z186,Z5869,Z186,Z186⟩,⟨(R (R (R Z1411 u75 75) u83 83) u123 123),(R Z7002 u99 99),(R (R (R Z1411 u75 75) u83 83) u123 123),(R (R (R Z1411 u75 75) u83 83) u123 123)⟩,(R u48 Z2361 48),Z3741⟩,⟨⟨Z380,Z6157,Z380,Z380⟩,⟨(R u96 Z1653 96),(R Z7304 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u119 (R Z2837 u117 117) 119),Z4780⟩,⟨⟨(R Z697 u10 10),(R Z6535 u99 99),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1959,(R Z7454 u99 99),Z1959,Z1959⟩,(R (R Z3156 u117 117) u121 121),Z5186⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6799,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2183,(R Z7609 u83 83),Z2183,Z2183⟩,Z3465,Z5478⟩⟩,⟨⟨⟨Z262,Z6002,Z262,Z262⟩,⟨(R u21 Z1475 21),(R Z7061 u75 75),(R u21 Z1475 21),(R u21 Z1475 21)⟩,(R u48 Z2411 48),Z3794⟩,⟨⟨(R u74 Z503 74),(R Z6268 u75 75),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z7329 u75 75) u83 83),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R Z2967 u50 50),Z4900⟩,⟨⟨Z765,(R Z6600 u99 99),Z765,Z765⟩,⟨Z2018,(R Z7488 u123 123),Z2018,Z2018⟩,(R u119 Z3252 119),Z5259⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z6866,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2243 48),(R Z7758 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3519,Z5577⟩⟩,⟨⟨⟨Z293,Z6062,Z293,Z293⟩,⟨(R u96 Z1546 96),(R Z7093 u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2475 112),Z3859⟩,⟨⟨(R Z588 u10 10),Z6322,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1844,(R (R Z7371 u75 75) u116 116),Z1844,Z1844⟩,Z3012,Z5001⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6672 u116 116),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2073 112),(R Z7532 u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3331,Z5309⟩,⟨⟨(R u32 Z1219 32),(R Z6922 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2295,Z7802,Z2295,Z2295⟩,Z3617,Z5702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5721,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1238 96),(R Z6929 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2314,(R Z7820 u116 116),Z2314,Z2314⟩,Z3633⟩,⟨⟨Z298,Z6075,Z298,Z298⟩,⟨(R u96 Z1558 96),(R Z7100 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2480 112),Z3866⟩,⟨⟨Z618,(R Z6342 u123 123),Z618,Z618⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z7396 u75 75),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,(R Z3023 u51 51),Z5058⟩,⟨⟨(R Z930 u81 81),Z6716,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u9 Z2093 9),Z7539,(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3357,Z5359⟩⟩,⟨⟨⟨Z159,Z5813,Z159,Z159⟩,⟨(R u89 (R u74 Z1339 74) 89),Z6958,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,Z2339,Z3670⟩,⟨⟨Z348,(R Z6134 u99 99),Z348,Z348⟩,⟨(R u32 Z1633 32),(R Z7156 u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u54 Z2748 54),Z4751⟩,⟨⟨Z664,(R (R Z6416 u83 83) u99 99),Z664,Z664⟩,⟨Z1924,(R Z7420 u83 83),Z1924,Z1924⟩,Z3115,Z5137⟩,⟨⟨Z1005,Z6779,Z1005,Z1005⟩,⟨(R u74 Z2166 74),(R (R Z7591 u83 83) u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3434,Z5427⟩⟩,⟨⟨⟨Z191,Z5895,Z191,Z191⟩,⟨(R u96 Z1440 96),(R Z7020 u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2377 112),Z3761⟩,⟨⟨Z395,(R Z6236 u75 75),Z395,Z395⟩,⟨(R u96 Z1658 96),(R Z7312 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u49 Z2898 49),Z4803⟩,⟨⟨(R u74 Z715 74),(R Z6548 u116 116),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1974 u118 118),(R Z7462 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u54 Z3176 54),Z5208⟩,⟨⟨(R u21 Z1101 21),(R Z6811 u83 83),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2201,(R Z7617 u83 83),Z2201,Z2201⟩,Z3495,Z5508⟩⟩,⟨⟨⟨Z275,(R Z6024 u123 123),Z275,Z275⟩,⟨(R u89 Z1499 89),Z7072,(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2432 112),Z3817⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R (R Z6288 u75 75) u123 123),(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7355 u75 75),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z2993 u114 114) u121 121),Z4912⟩,⟨⟨Z777,Z6628,Z777,Z777⟩,⟨(R u48 Z2035 48),(R (R Z7495 u83 83) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5266⟩,⟨⟨(R u21 Z1160 21),Z6882,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2261 48),(R (R Z7776 u99 99) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3540,Z5597⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5746,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u96 Z1247 96),Z6936,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2319,(R Z7832 u123 123),Z2319,Z2319⟩,Z3642⟩,⟨⟨Z309,Z6092,Z309,Z309⟩,⟨(R u32 Z1579 32),(R Z7106 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2484 112),Z3873⟩,⟨⟨(R u9 Z624 9),(R Z6352 u83 83),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1871,(R Z7402 u99 99),Z1871,Z1871⟩,Z3055,Z5065⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6732 u75 75),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R Z2104 u33 33),Z7545,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3380,Z5371⟩⟩,⟨⟨⟨Z172,Z5837,Z172,Z172⟩,⟨Z1348,(R (R Z6965 u83 83) u116 116),Z1348,Z1348⟩,Z2343,Z3708⟩,⟨⟨Z352,Z6141,Z352,Z352⟩,⟨(R u96 Z1646 96),Z7171,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z4759⟩,⟨⟨(R Z669 u73 73),(R Z6424 u83 83),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u54 Z1932 54),Z7445,(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R Z3130 u53 53),Z5148⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z6785,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z2170,(R (R Z7598 u83 83) u99 99),Z2170,Z2170⟩,Z3452,Z5453⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5966 u75 75),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1450 96),Z7035,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2389 112),Z3765⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R (R Z6244 u75 75) u83 83),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7318 u75 75) u123 123),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u49 Z2910 49),Z4808⟩,⟨⟨Z739,(R Z6570 u99 99),Z739,Z739⟩,⟨Z1978,Z7471,Z1978,Z1978⟩,Z3207,Z5217⟩,⟨⟨(R u54 Z1114 54),(R Z6848 u99 99),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2206,(R Z7631 u83 83),Z2206,Z2206⟩,Z3501,Z5538⟩⟩,⟨⟨⟨Z283,(R Z6040 u75 75),Z283,Z283⟩,⟨(R Z1516 u85 85),(R Z7082 u83 83),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2436 112),Z3831⟩,⟨⟨Z518,(R Z6298 u83 83),Z518,Z518⟩,⟨Z1819,(R Z7361 u75 75),Z1819,Z1819⟩,(R (R Z2997 u114 114) u121 121),Z4928⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6642,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2048 48),Z7523,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5284⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6891,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2275 112),(R (R Z7786 u99 99) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3594,Z5669⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6943,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,Z2330,Z3649⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z6106 u75 75),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1600 96),Z7134,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2645,Z3878⟩,⟨⟨(R u9 Z631 9),(R Z6368 u99 99),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7408,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3077,Z5072⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6766 u75 75) u83 83),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7551,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3392,Z5389⟩⟩,⟨⟨⟨Z177,Z5862,Z177,Z177⟩,⟨Z1369,Z6994,Z1369,Z1369⟩,(R u48 Z2351 48),Z3719⟩,⟨⟨Z377,(R Z6145 u116 116),Z377,Z377⟩,⟨(R u96 Z1650 96),(R (R Z7298 u75 75) u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u119 (R u115 Z2830 115) 119),Z4775⟩,⟨⟨(R Z692 u10 10),(R Z6446 u83 83),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1954,(R Z7451 u123 123),Z1954,Z1954⟩,Z3147,Z5166⟩,⟨⟨(R Z1041 u116 116),Z6796,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u74 Z2178 74),(R (R Z7604 u83 83) u99 99),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3458,Z5464⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5996 u99 99),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1458 96),(R Z7058 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2405 48),Z3773⟩,⟨⟨(R u74 Z498 74),(R Z6262 u75 75),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1753,(R (R Z7324 u75 75) u83 83),Z1753,Z1753⟩,Z2956,Z4859⟩,⟨⟨Z747,(R (R Z6580 u99 99) u116 116),Z747,Z747⟩,⟨(R u119 Z2006 119),(R Z7478 u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R Z3235 u55 55),Z5231⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z6855 u99 99),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z7748 u116 116),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,Z3512,Z5573⟩⟩,⟨⟨⟨Z290,Z6048,Z290,Z290⟩,⟨(R u32 Z1532 32),Z7088,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2472 112),Z3852⟩,⟨⟨Z565,(R Z6314 u99 99),Z565,Z565⟩,⟨Z1826,(R (R (R Z7368 u75 75) u99 99) u123 123),Z1826,Z1826⟩,Z3005,Z4955⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6652,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2067 112),(R Z7529 u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3322,Z5305⟩,⟨⟨(R u32 Z1212 32),(R Z6917 u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2285 112),(R Z7797 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3614,Z5694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5788,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1333 u10 10),Z6952,(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2335,Z3661⟩,⟨⟨Z341,Z6113,Z341,Z341⟩,⟨(R u96 Z1605 96),(R Z7142 u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2649 u50 50) u51 51),Z4734⟩,⟨⟨Z652,(R Z6380 u116 116),Z652,Z652⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7414 u83 83) u99 99),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z3106,Z5104⟩,⟨⟨Z992,(R Z6772 u75 75),Z992,Z992⟩,⟨Z2153,(R Z7566 u123 123),Z2153,Z2153⟩,Z3397,Z5417⟩⟩,⟨⟨⟨Z187,Z5870,Z187,Z187⟩,⟨(R u32 Z1424 32),(R (R Z7003 u99 99) u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2362 48),Z3756⟩,⟨⟨Z382,Z6160,Z382,Z382⟩,⟨(R u96 Z1654 96),(R Z7306 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2840,Z4782⟩,⟨⟨(R u74 Z702 74),(R Z6536 u99 99),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1963,(R (R Z7455 u99 99) u116 116),Z1963,Z1963⟩,(R (R Z3157 u117 117) u121 121),Z5189⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z6800 u116 116),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2189,(R Z7611 u83 83),Z2189,Z2189⟩,Z3467,Z5479⟩⟩,⟨⟨⟨Z263,Z6004,Z263,Z263⟩,⟨(R u21 Z1481 21),(R (R Z7062 u75 75) u116 116),(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R u112 Z2428 112),Z3799⟩,⟨⟨(R u74 Z504 74),(R (R Z6272 u75 75) u116 116),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R (R Z7330 u75 75) u83 83) u123 123),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R Z2968 u50 50),Z4903⟩,⟨⟨(R Z771 u75 75),Z6604,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u119 Z2019 119),(R Z7491 u83 83),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3260 u123 123),Z5260⟩,⟨⟨(R Z1147 u118 118),(R Z6867 u123 123),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2249 48),(R Z7766 u123 123),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3521,Z5579⟩⟩,⟨⟨⟨Z294,Z6070,Z294,Z294⟩,⟨(R u96 Z1547 96),Z7094,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2476 112),Z3860⟩,⟨⟨Z590,Z6324,Z590,Z590⟩,⟨Z1857,(R (R Z7375 u75 75) u123 123),Z1857,Z1857⟩,Z3015,Z5023⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6704 u123 123),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2083,(R (R Z7533 u99 99) u116 116),Z2083,Z2083⟩,Z3333,Z5310⟩,⟨⟨(R u32 Z1221 32),(R (R Z6923 u75 75) u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2300,(R Z7807 u116 116),Z2300,Z2300⟩,Z3618,Z5704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5723,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1241 96),(R (R Z6930 u75 75) u123 123),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2315,(R Z7822 u116 116),Z2315,Z2315⟩,Z3635⟩,⟨⟨Z299,(R Z6077 u116 116),Z299,Z299⟩,⟨(R u96 Z1561 96),(R (R Z7101 u83 83) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2481 112),Z3868⟩,⟨⟨(R u9 Z619 9),(R Z6344 u123 123),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z7397 u75 75) u123 123),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R Z3025 u51 51),Z5059⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6717,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u9 Z2096 9),(R Z7540 u116 116),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3372,Z5360⟩⟩,⟨⟨⟨Z160,Z5815,Z160,Z160⟩,⟨(R u89 (R u74 Z1341 74) 89),(R Z6961 u83 83),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,Z2340,Z3684⟩,⟨⟨Z349,(R Z6136 u99 99),Z349,Z349⟩,⟨(R u32 Z1642 32),Z7157,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u54 Z2749 54),Z4753⟩,⟨⟨(R Z665 u73 73),(R Z6418 u83 83),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u54 Z1927 54),(R (R Z7421 u83 83) u123 123),(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z3118,Z5140⟩,⟨⟨Z1015,(R Z6780 u83 83),Z1015,Z1015⟩,⟨Z2167,(R (R Z7595 u83 83) u123 123),Z2167,Z2167⟩,Z3436,Z5429⟩⟩,⟨⟨⟨Z192,(R Z5930 u116 116),Z192,Z192⟩,⟨(R u96 Z1444 96),Z7021,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2378 112),Z3762⟩,⟨⟨Z403,(R Z6238 u75 75),Z403,Z403⟩,⟨Z1712,(R Z7313 u75 75),Z1712,Z1712⟩,(R u49 Z2901 49),Z4804⟩,⟨⟨Z721,Z6560,Z721,Z721⟩,⟨(R Z1975 u118 118),Z7465,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3181,Z5211⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),(R (R Z6812 u83 83) u116 116),(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z2203,(R (R (R Z7621 u83 83) u116 116) u123 123),Z2203,Z2203⟩,Z3496,Z5526⟩⟩,⟨⟨⟨Z276,Z6030,Z276,Z276⟩,⟨(R u89 Z1504 89),(R Z7073 u99 99),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2433 112),Z3823⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R Z6290 u75 75),(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7356 u75 75) u116 116),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z2994 u114 114) u121 121),Z4913⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6629 u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2044 48),(R Z7498 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5267⟩,⟨⟨(R Z1173 u55 55),(R Z6883 u123 123),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2269 112),(R (R Z7780 u99 99) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3564,Z5624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5751,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u89 Z1281 89),(R Z6937 u99 99),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2326,(R Z7841 u116 116),Z2326,Z2326⟩,Z3644⟩,⟨⟨Z310,(R Z6096 u123 123),Z310,Z310⟩,⟨(R u32 Z1580 32),(R Z7128 u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2485 112),Z3874⟩,⟨⟨(R u9 Z625 9),Z6362,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1873,Z7403,Z1873,Z1873⟩,Z3060,Z5067⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6734,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z2110,(R Z7546 u116 116),Z2110,Z2110⟩,Z3384,Z5372⟩⟩,⟨⟨⟨Z174,Z5849,Z174,Z174⟩,⟨(R u74 Z1349 74),(R Z6968 u83 83),(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2344,Z3710⟩,⟨⟨Z354,Z6142,Z354,Z354⟩,⟨(R u96 Z1647 96),(R Z7293 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u54 (R (R Z2756 u50 50) u53 53) 54),Z4760⟩,⟨⟨(R Z670 u73 73),(R (R Z6428 u83 83) u116 116),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u54 Z1934 54),Z7446,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R Z3131 u53 53),Z5152⟩,⟨⟨(R (R Z1038 u83 83) u116 116),Z6786,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R u74 Z2171 74),(R (R (R Z7599 u83 83) u99 99) u116 116),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3454,Z5455⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5970,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1451 96),(R Z7053 u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2390 112),Z3767⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R Z6254 u75 75),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7319 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2946,Z4811⟩,⟨⟨Z741,(R Z6572 u99 99),Z741,Z741⟩,⟨Z1988,(R Z7472 u123 123),Z1988,Z1988⟩,(R Z3208 u118 118),Z5219⟩,⟨⟨Z1133,(R Z6849 u99 99),Z1133,Z1133⟩,⟨Z2209,(R (R Z7632 u83 83) u123 123),Z2209,Z2209⟩,Z3503,Z5540⟩⟩,⟨⟨⟨Z287,Z6042,Z287,Z287⟩,⟨(R u32 Z1521 32),Z7085,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2437 112),Z3842⟩,⟨⟨Z519,(R Z6300 u83 83),Z519,Z519⟩,⟨Z1820,(R (R Z7362 u75 75) u99 99),Z1820,Z1820⟩,(R Z2998 u114 114),Z4935⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6644,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2050 48),Z7524,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5287⟩,⟨⟨(R u32 Z1206 32),(R Z6892 u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2279 112),(R (R Z7794 u99 99) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3595,Z5671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6946 u83 83),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,Z2331,Z3651⟩,⟨⟨Z331,(R Z6108 u75 75),Z331,Z331⟩,⟨(R u96 Z1601 96),Z7136,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2646,Z3881⟩,⟨⟨Z634,Z6370,Z634,Z634⟩,⟨Z1899,(R Z7409 u123 123),Z1899,Z1899⟩,Z3078,Z5088⟩,⟨⟨Z989,(R Z6769 u75 75),Z989,Z989⟩,⟨Z2136,(R Z7556 u116 116),Z2136,Z2136⟩,Z3393,Z5413⟩⟩,⟨⟨⟨Z183,Z5865,Z183,Z183⟩,⟨Z1378,(R Z6995 u116 116),Z1378,Z1378⟩,(R u48 Z2352 48),Z3733⟩,⟨⟨Z378,(R Z6146 u116 116),Z378,Z378⟩,⟨(R u96 Z1651 96),(R Z7299 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u119 (R u115 Z2831 115) 119),Z4778⟩,⟨⟨(R Z694 u10 10),(R Z6448 u83 83),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1955,Z7452,Z1955,Z1955⟩,(R (R Z3152 u117 117) u121 121),Z5167⟩,⟨⟨(R u21 Z1044 21),(R Z6797 u99 99),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u74 Z2180 74),(R Z7605 u83 83),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3460,Z5473⟩⟩,⟨⟨⟨Z247,Z5998,Z247,Z247⟩,⟨Z1466,(R (R Z7059 u75 75) u99 99),Z1466,Z1466⟩,(R u48 Z2408 48),Z3774⟩,⟨⟨(R u74 Z501 74),(R Z6264 u75 75),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7325 u75 75) u83 83),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2958,Z4868⟩,⟨⟨Z748,(R Z6592 u99 99),Z748,Z748⟩,⟨(R u119 Z2013 119),(R Z7486 u123 123),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R Z3236 u55 55),Z5257⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z6857 u116 116),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R Z2238 u75 75) u123 123),(R Z7752 u123 123),(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,Z3515,Z5574⟩⟩,⟨⟨⟨Z291,(R Z6050 u83 83),Z291,Z291⟩,⟨(R u32 Z1534 32),(R Z7089 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2473 112),Z3854⟩,⟨⟨Z574,Z6318,Z574,Z574⟩,⟨Z1828,(R (R Z7369 u75 75) u99 99),Z1828,Z1828⟩,Z3006,Z4957⟩,⟨⟨Z883,(R Z6664 u116 116),Z883,Z883⟩,⟨(R u112 Z2070 112),Z7530,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3326,Z5306⟩,⟨⟨(R u32 Z1215 32),(R Z6918 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2286 112),Z7800,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3615,Z5695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u89 Z1335 89),(R Z6953 u116 116),(R u89 Z1335 89),(R u89 Z1335 89)⟩,Z2336,Z3663⟩,⟨⟨Z342,Z6114,Z342,Z342⟩,⟨(R u96 Z1606 96),(R Z7146 u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2650 u50 50) u51 51),Z4736⟩,⟨⟨Z654,(R Z6396 u123 123),Z654,Z654⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7415 u83 83),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3108,Z5106⟩,⟨⟨Z993,(R (R Z6773 u75 75) u116 116),Z993,Z993⟩,⟨(R Z2159 u10 10),(R (R Z7588 u83 83) u99 99),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3399,Z5420⟩⟩,⟨⟨⟨Z188,Z5871,Z188,Z188⟩,⟨(R u32 Z1426 32),(R Z7006 u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2364 48),Z3758⟩,⟨⟨Z383,(R Z6164 u123 123),Z383,Z383⟩,⟨(R u96 Z1655 96),(R (R Z7307 u75 75) u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2865 u55 55),Z4789⟩,⟨⟨(R u74 Z703 74),Z6538,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1971 u118 118),(R (R Z7459 u99 99) u123 123),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3158,Z5192⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z6803,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2192,(R (R Z7612 u83 83) u116 116),Z2192,Z2192⟩,Z3488,Z5480⟩⟩,⟨⟨⟨Z267,(R Z6008 u116 116),Z267,Z267⟩,⟨(R u21 Z1486 21),(R Z7065 u75 75),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2429 112),Z3810⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R Z6282 u75 75),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z7331 u75 75) u83 83),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R Z2970 u50 50),Z4904⟩,⟨⟨(R Z773 u75 75),(R Z6608 u116 116),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u119 Z2023 119),(R (R Z7492 u83 83) u99 99),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3264,Z5263⟩,⟨⟨Z1148,Z6868,Z1148,Z1148⟩,⟨(R u48 Z2253 48),Z7767,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3522,Z5582⟩⟩,⟨⟨⟨Z295,Z6072,Z295,Z295⟩,⟨(R u96 Z1548 96),(R Z7097 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2477 112),Z3861⟩,⟨⟨(R Z591 u10 10),(R Z6326 u116 116),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1859,(R Z7376 u75 75),Z1859,Z1859⟩,Z3018,Z5028⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6708,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2084,(R Z7536 u99 99),Z2084,Z2084⟩,Z3335,Z5312⟩,⟨⟨(R u96 Z1229 96),(R Z6924 u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2304,(R Z7815 u123 123),Z2304,Z2304⟩,Z3619,Z5706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z5743,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u96 Z1242 96),Z6932,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2317,(R Z7830 u123 123),Z2317,Z2317⟩,Z3639⟩,⟨⟨Z300,(R Z6080 u116 116),Z300,Z300⟩,⟨(R u32 Z1574 32),(R Z7104 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2482 112),Z3869⟩,⟨⟨Z621,Z6346,Z621,Z621⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z7398 u83 83),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,Z3052,Z5062⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6718 u83 83),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u9 Z2099 9),Z7543,(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3375,Z5362⟩⟩,⟨⟨⟨Z161,Z5816,Z161,Z161⟩,⟨(R u89 Z1342 89),(R (R Z6962 u83 83) u99 99),(R u89 Z1342 89),(R u89 Z1342 89)⟩,Z2341,Z3703⟩,⟨⟨Z350,Z6138,Z350,Z350⟩,⟨(R u96 Z1644 96),(R Z7160 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u54 Z2750 54),Z4754⟩,⟨⟨(R Z666 u73 73),(R Z6420 u83 83),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u54 Z1930 54),(R Z7422 u83 83),(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z3121,Z5143⟩,⟨⟨Z1027,Z6783,Z1027,Z1027⟩,⟨Z2168,(R Z7596 u83 83),Z2168,Z2168⟩,Z3437,Z5445⟩⟩,⟨⟨⟨Z193,Z5954,Z193,Z193⟩,⟨(R u96 Z1445 96),(R Z7024 u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2385 112),Z3763⟩,⟨⟨Z404,(R Z6240 u75 75),Z404,Z404⟩,⟨Z1723,(R (R Z7314 u75 75) u116 116),Z1723,Z1723⟩,(R u49 Z2904 49),Z4805⟩,⟨⟨Z735,(R Z6564 u123 123),Z735,Z735⟩,⟨(R Z1976 u118 118),(R Z7466 u123 123),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3191,Z5213⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),(R Z6817 u83 83),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z2204,(R (R Z7622 u83 83) u116 116),Z2204,Z2204⟩,Z3498,Z5529⟩⟩,⟨⟨⟨Z281,Z6032,Z281,Z281⟩,⟨(R u89 Z1505 89),Z7075,(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2434 112),Z3829⟩,⟨⟨(R u9 Z513 9),Z6294,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7359 u75 75),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2995 u121 121),Z4915⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6631 u116 116),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2045 48),(R Z7500 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5277⟩,⟨⟨(R u119 Z1184 119),Z6887,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2273 112),(R Z7781 u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3566,Z5649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6939,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2327,(R Z7852 u123 123),Z2327,Z2327⟩,Z3645⟩,⟨⟨Z320,Z6098,Z320,Z320⟩,⟨(R u32 Z1582 32),Z7130,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2487 112),Z3875⟩,⟨⟨Z628,Z6364,Z628,Z628⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7404,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3061,Z5068⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6764 u75 75),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7549,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3385,Z5377⟩⟩,⟨⟨⟨Z175,Z5857,Z175,Z175⟩,⟨(R u74 Z1353 74),(R (R Z6969 u83 83) u123 123),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2345,Z3713⟩,⟨⟨Z357,Z6143,Z357,Z357⟩,⟨(R u96 Z1648 96),(R (R Z7294 u75 75) u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z4769⟩,⟨⟨Z671,(R Z6440 u83 83),Z671,Z671⟩,⟨(R u54 Z1943 54),(R Z7447 u116 116),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3134,Z5157⟩,⟨⟨(R (R Z1039 u83 83) u116 116),(R Z6787 u116 116),(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R u74 Z2172 74),(R (R Z7602 u83 83) u99 99),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3455,Z5459⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5972,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1452 96),(R Z7054 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2402 48),Z3769⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z6258 u75 75) u99 99),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7322 u75 75) u83 83),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2947,Z4817⟩,⟨⟨Z743,(R Z6574 u99 99),Z743,Z743⟩,⟨Z1990,Z7473,Z1990,Z1990⟩,(R Z3210 u118 118),Z5224⟩,⟨⟨Z1138,(R (R Z6850 u99 99) u116 116),Z1138,Z1138⟩,⟨Z2212,(R Z7734 u99 99),Z2212,Z2212⟩,Z3505,Z5557⟩⟩,⟨⟨⟨Z288,Z6044,Z288,Z288⟩,⟨(R u32 Z1522 32),(R Z7086 u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2462 48),Z3847⟩,⟨⟨(R u9 Z525 9),Z6310,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1821,(R (R Z7363 u75 75) u99 99),Z1821,Z1821⟩,Z3002,Z4942⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6648 u123 123),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2058 112),(R Z7525 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3318,Z5288⟩,⟨⟨(R u32 Z1209 32),Z6894,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2280 112),(R Z7795 u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3596,Z5679⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5785,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1307,Z6949,Z1307,Z1307⟩,Z2332,Z3656⟩,⟨⟨Z332,Z6110,Z332,Z332⟩,⟨(R u96 Z1602 96),(R Z7138 u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2647,Z3885⟩,⟨⟨(R u9 Z637 9),Z6372,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1901,Z7410,Z1901,Z1901⟩,(R (R Z3103 u116 116) u123 123),Z5092⟩,⟨⟨Z990,(R (R Z6770 u75 75) u99 99),Z990,Z990⟩,⟨Z2144,(R Z7564 u123 123),Z2144,Z2144⟩,Z3394,Z5414⟩⟩,⟨⟨⟨Z184,Z5868,Z184,Z184⟩,⟨Z1380,Z6998,Z1380,Z1380⟩,(R u48 Z2360 48),Z3735⟩,⟨⟨Z379,(R Z6148 u116 116),Z379,Z379⟩,⟨(R u96 Z1652 96),(R (R Z7301 u75 75) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u119 (R u115 Z2832 115) 119),Z4779⟩,⟨⟨Z695,(R Z6533 u99 99),Z695,Z695⟩,⟨Z1957,(R Z7453 u99 99),Z1957,Z1957⟩,(R (R Z3153 u117 117) u121 121),Z5171⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z6798,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u74 Z2182 74),(R (R Z7606 u83 83) u116 116),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3462,Z5476⟩⟩,⟨⟨⟨Z261,Z6000,Z261,Z261⟩,⟨(R u21 Z1474 21),(R Z7060 u75 75),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u48 Z2410 48),Z3793⟩,⟨⟨(R u74 Z502 74),(R Z6266 u75 75),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1760 u97 97),(R (R (R Z7326 u75 75) u83 83) u116 116),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2959,Z4875⟩,⟨⟨Z749,(R (R Z6596 u99 99) u123 123),Z749,Z749⟩,⟨(R u119 Z2017 119),Z7487,(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u119 Z3251 119),Z5258⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6863 u116 116),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R (R Z2240 u75 75) u99 99) u123 123),Z7753,(R (R (R Z2240 u75 75) u99 99) u123 123),(R (R (R Z2240 u75 75) u99 99) u123 123)⟩,Z3517,Z5576⟩⟩,⟨⟨⟨Z292,(R Z6052 u83 83),Z292,Z292⟩,⟨(R u32 Z1535 32),Z7092,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2474 112),Z3855⟩,⟨⟨(R Z587 u10 10),Z6320,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1834,(R Z7370 u75 75),Z1834,Z1834⟩,Z3009,Z4961⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6668 u116 116) u123 123),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u112 Z2071 112),(R Z7531 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3328,Z5308⟩,⟨⟨(R u32 Z1218 32),(R (R Z6919 u75 75) u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2287 112),(R Z7801 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3616,Z5696⟩⟩⟩,⟨⟨⟨⟨Z141,Z5807,Z141,Z141⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6956,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,Z2337,Z3665⟩,⟨⟨Z344,Z6115,Z344,Z344⟩,⟨(R u96 Z1608 96),(R Z7152 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2651 u50 50) u51 51),Z4742⟩,⟨⟨Z658,Z6398,Z658,Z658⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7416 u83 83),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3109,Z5107⟩,⟨⟨Z998,(R Z6776 u75 75),Z998,Z998⟩,⟨(R Z2162 u10 10),(R Z7589 u83 83),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3432,Z5422⟩⟩,⟨⟨⟨Z189,Z5872,Z189,Z189⟩,⟨(R u32 Z1431 32),(R Z7016 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2375 112),Z3759⟩,⟨⟨Z386,Z6168,Z386,Z386⟩,⟨(R u96 Z1656 96),(R Z7310 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2892 u116 116) u118 118),Z4799⟩,⟨⟨Z706,Z6540,Z706,Z706⟩,⟨Z1972,(R Z7460 u99 99),Z1972,Z1972⟩,(R u54 Z3163 54),Z5197⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z6804 u123 123),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2197,(R Z7615 u83 83),Z2197,Z2197⟩,Z3489,Z5501⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6017,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1489 u25 25),Z7068,(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u112 Z2430 112),Z3813⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R Z6284 u75 75),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1770,(R (R Z7353 u75 75) u99 99),Z1770,Z1770⟩,(R Z2971 u50 50),Z4906⟩,⟨⟨Z774,Z6620,Z774,Z774⟩,⟨(R Z2025 u99 99),(R Z7493 u83 83),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u48 (R u32 Z3274 32) 48),Z5264⟩,⟨⟨(R u21 Z1149 21),(R Z6871 u116 116),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2254 48),(R Z7768 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3524,Z5583⟩⟩,⟨⟨⟨Z296,Z6073,Z296,Z296⟩,⟨(R u96 Z1549 96),(R (R Z7098 u83 83) u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2478 112),Z3862⟩,⟨⟨(R u74 Z605 74),(R Z6328 u116 116),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z7377 u75 75) u116 116),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R Z3020 u51 51),Z5053⟩,⟨⟨(R (R Z909 u2 2) u50 50),(R Z6712 u123 123),(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z2086,(R (R Z7537 u99 99) u123 123),Z2086,Z2086⟩,Z3337,Z5317⟩,⟨⟨(R u96 Z1232 96),(R Z6925 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2312,Z7816,Z2312,Z2312⟩,Z3620,Z5707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20291 ok20291)
