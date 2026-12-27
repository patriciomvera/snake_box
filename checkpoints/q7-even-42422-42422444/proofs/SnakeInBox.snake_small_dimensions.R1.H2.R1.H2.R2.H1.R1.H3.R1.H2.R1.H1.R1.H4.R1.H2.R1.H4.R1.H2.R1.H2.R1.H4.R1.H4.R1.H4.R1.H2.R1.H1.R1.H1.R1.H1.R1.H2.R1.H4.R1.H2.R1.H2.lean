import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s19104 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 9150566947541339553850) (lf 286731) (lf 286731)) (node (lf 16577388711) (lf 78070828711950) (lf 16577388711) (lf 16577388711)) (lf 1826911) (lf 3260747)) (node (node (lf 46732801155093) (lf 141296371859464) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325175) (lf 134148203429910) (lf 17114325175) (lf 17114325175)) (lf 69826438094895) (lf 3473789)) (node (node (lf 303139) (lf 10805428246) (lf 303139) (lf 303139)) (node (lf 6107553869) (lf 8188166170) (lf 6107553869) (lf 6107553869)) (lf 68727732084845) (lf 8043492068447412797464)) (node (node (lf 12684992677) (lf 1157559260223012968) (lf 12684992677) (lf 12684992677)) (lf 134705007206597) (lf 3326231) (lf 9371927861033094037534))) (node (node (node (lf 109962438312073) (lf 9372062994310682837068) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416622761) (lf 134148203397140) (lf 12416622761) (lf 12416622761)) (lf 729169) (lf 3375457)) (node (node (lf 101165808427144) (lf 1157552656979132428) (lf 101165808427144) (lf 101165808427144)) (node (lf 1515697) (lf 1107994367903711254) (lf 1515697) (lf 1515697)) (lf 66528305913909) (lf 711654505380560924)) (node (node (lf 100617059377319) (lf 134151224066074) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724033677) (lf 1044925280483426340) (lf 114912724033677) (lf 114912724033677)) (lf 69826975227999) (lf 8043492070646436053020)) (node (node (lf 12819226767) (lf 74768535683080) (lf 12819226767) (lf 12819226767)) (lf 135804653068487) (lf 3326245) (lf 8043744281021662281772))) (node (node (node (lf 112160656195725) (lf 8855419057754612645974) (lf 112160656195725) (lf 112160656195725)) (node (lf 4094124061) (lf 90167201529876) (lf 4094124061) (lf 4094124061)) (lf 2105553) (lf 3178861)) (node (node (lf 85837127663781805736230924) (lf 88520216166414) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14228717765) (lf 891803990382395418) (lf 14228717765) (lf 14228717765)) (lf 1684415537923154006) (lf 1080966172666970147)) (node (node (lf 101716168335525) (lf 141298385125414) (lf 101716168335525) (lf 101716168335525)) (node (lf 999913480378695822) (lf 91267653271590) (lf 999913480378695822) (lf 999913480378695822)) (lf 2105593) (lf 9371783744745506291740)) (node (node (lf 16174686383) (lf 747672310437429256) (lf 16174686383) (lf 16174686383)) (lf 14564384969) (lf 3440943) (lf 9371927869829187059758))) (node (node (node (lf 113261375897743) (lf 17247862817) (lf 113261375897743) (lf 113261375897743)) (node (lf 16980091053) (lf 127550328815636) (lf 16980091053) (lf 16980091053)) (lf 136904835670185) (lf 3211639)) (node (node (lf 86441664369572614550798350) (lf 141303619682324) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729796874311) (lf 108857154650138) (lf 57729796874311) (lf 57729796874311)) (lf 113643749955258445145505848) (lf 5829873768000938803216)) (node (node (lf 8560118009301034123400) (lf 141300532609094) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 16174948553) (lf 3514795) (lf 8043600158137004769310)) (node (node (lf 93091568025198314593222676) (lf 1107962482066145292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14899970267) (lf 3506497) (lf 9371927874227233570870)))) (node (node (node (node (lf 40133852274697) (lf 9372026963314640552008) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825655833) (lf 78073513066510) (lf 3825655833) (lf 3825655833)) (lf 8523604047) (lf 3457357)) (node (node (lf 30238650343447) (lf 141296371974152) (lf 30238650343447) (lf 30238650343447)) (node (lf 9371806279240076607646) (lf 90165456699414) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1974385) (lf 3383707)) (node (node (lf 1315079681179164706) (lf 141303753916438) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 181425459019852) (lf 1108019656671526938) (lf 181425459019852) (lf 181425459019852)) (lf 68727329366077) (lf 8043618169236979400728)) (node (node (lf 103915460010125) (lf 17247879276) (lf 103915460010125) (lf 103915460010125)) (lf 134154915848388) (lf 3490073) (lf 8043618178033072422952))) (node (node (node (lf 122891) (lf 9298122896727891165262) (lf 122891) (lf 122891)) (node (lf 16711622825) (lf 107756703137812) (lf 16711622825) (lf 16711622825)) (lf 1827037) (lf 3490145)) (node (node (lf 972878685320454280) (lf 88520215658510) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105521) (lf 135247849963542) (lf 2105521) (lf 2105521)) (lf 139104933028021) (lf 981871586225446942)) (node (node (lf 12215238823) (lf 747687700647411745) (lf 12215238823) (lf 12215238823)) (node (lf 120960037978252) (lf 1107975676206366756) (lf 120960037978252) (lf 120960037978252)) (lf 115457138711701987074490430) (lf 9371657643955939688476)) (node (node (lf 3288719401) (lf 1107960283042856968) (lf 3288719401) (lf 3288719401)) (lf 135254427492550) (lf 3326247) (lf 9372026947921477763116))) (node (node (node (lf 1171471) (lf 9372026971011221946454) (lf 1171471) (lf 1171471)) (node (lf 8389107765) (lf 882796790993436692) (lf 8389107765) (lf 8389107765)) (lf 1908841) (lf 3244399)) (node (node (lf 990895282853224588) (lf 10804707348) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1468220762757857351) (lf 91266847391770) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 140204444672183) (lf 1135019264605519907)) (node (node (lf 101716168335497) (lf 141298385240102) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965261) (lf 108859839103046) (lf 7583965261) (lf 7583965261)) (lf 3195139) (lf 8043735265026314502172)) (node (node (lf 11879653521) (lf 1098953083654389768) (lf 11879653521) (lf 11879653521)) (lf 16711885013) (lf 3424565) (lf 9371765743541136310324))) (node (node (node (lf 82209907356971112272592904) (lf 1157502079175065608) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228341791) (lf 134148204101652) (lf 4228341791) (lf 4228341791)) (lf 136355079848104) (lf 3424633)) (node (node (lf 122058542678175) (lf 90168610816022) (lf 122058542678175) (lf 122058542678175)) (node (lf 99135754527527676485861384) (lf 1107994367903711258) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9445854497302812360888) (lf 8043564121643404345360)) (node (node (lf 1532077) (lf 141300532723782) (lf 1532077) (lf 1532077)) (lf 185823237144659) (lf 3293449) (lf 9297996769550045495326)) (node (node (lf 16443220149) (lf 882782498282045452) (lf 16443220149) (lf 16443220149)) (lf 8389369947) (lf 3227973) (lf 8043681238323460374586)))) (node (node (node (node (lf 1188989886728962057) (lf 9371900864724097204300) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8120639541) (lf 9076536752677232869390) (lf 8120639541) (lf 8120639541)) (lf 17114587351) (lf 3162451)) (node (node (lf 1252047979033067543) (lf 88520081457164) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564857) (lf 891803990382395414) (lf 1564857) (lf 1564857)) (lf 111225898279995991730552880) (lf 3539327)) (node (node (lf 11544101029) (lf 90168610816026) (lf 11544101029) (lf 11544101029)) (node (lf 1679437) (lf 747687703600218148) (lf 1679437) (lf 1679437)) (lf 140754468896956) (lf 6346391615862070296604)) (node (node (lf 61027123585063) (lf 17247977580) (lf 61027123585063) (lf 61027123585063)) (lf 48934106587159) (lf 3440925) (lf 8855419032465845207080))) (node (node (node (lf 42333143965709) (lf 9298140911126400680014) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624193450011) (lf 7247970324) (lf 67624193450011) (lf 67624193450011)) (lf 1826977) (lf 3195235)) (node (node (lf 50031738724379) (lf 88520215707662) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 90165456699418) (lf 46734412161093) (lf 46734412161093)) (lf 136355885252788) (lf 981879282806915107)) (node (node (lf 57727649128487) (lf 141298250907684) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302181903) (lf 891803992932794406) (lf 5302181903) (lf 5302181903)) (lf 140754602934462) (lf 8043591149838238384156)) (node (node (lf 3288702993) (lf 891787497707880456) (lf 3288702993) (lf 3288702993)) (lf 8120901719) (lf 3506473) (lf 8043699246124900122670))) (node (node (node (lf 43433863667727) (lf 9298239996915272777818) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107381) (lf 91266847391764) (lf 12685107381) (lf 12685107381)) (lf 66527500509225) (lf 3441009)) (node (node (lf 52228882915351) (lf 91270269943828) (lf 52228882915351) (lf 52228882915351)) (node (lf 118211393167559) (lf 891820483057057818) (lf 118211393167559) (lf 118211393167559)) (lf 139654621749430) (lf 981902372551442467)) (node (node (lf 128104984289445) (lf 141300398391364) (lf 128104984289445) (lf 128104984289445)) (node (lf 7583965201) (lf 1108013059601662034) (lf 7583965201) (lf 7583965201)) (lf 3260675) (lf 9371927859933582409756)) (node (node (lf 1499317) (lf 76973061865484) (lf 1499317) (lf 1499317)) (lf 16711884953) (lf 3473719) (lf 9372080995515052818484))) (node (node (node (lf 79724190736521) (lf 141296371138568) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341879) (lf 135248118464532) (lf 8523341879) (lf 8523341879)) (lf 62129722466349) (lf 3539321)) (node (node (lf 270367) (lf 141300398063638) (lf 270367) (lf 270367)) (node (lf 110514274869385) (lf 7382646810) (lf 110514274869385) (lf 110514274869385)) (lf 69827377979483) (lf 8043708236831480463376)) (node (node (lf 59926403915789) (lf 10805428306) (lf 59926403915789) (lf 59926403915789)) (lf 64327135158341) (lf 3440913) (lf 9298077834343338311710)) (node (node (lf 65424633159703) (lf 78072573493262) (lf 65424633159703) (lf 65424633159703)) (lf 6241755165) (lf 3211591) (lf 8043708259921224646714)))) (node (node (node (node (lf 110512261243017) (lf 9371927886321861476428) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639157) (lf 91262015422484) (lf 12416639157) (lf 12416639157)) (lf 17114587295) (lf 3293523)) (node (node (lf 31337759301641) (lf 1157515273583230988) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548473) (lf 91267652698134) (lf 1548473) (lf 1548473)) (lf 1153054011328954544) (lf 981863889644052496)) (node (node (lf 10846928735012546469922) (lf 141302814277658) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5167947789) (lf 9076545771971115532324) (lf 5167947789) (lf 5167947789)) (lf 2089087) (lf 7379409283991684235292)) (node (node (lf 11879702695) (lf 17247977582) (lf 11879702695) (lf 11879702695)) (lf 65426781003799) (lf 3178789) (lf 8043618180232095678508))) (node (node (node (lf 112710479126669) (lf 8855419056655101018196) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564859) (lf 8187494420) (lf 1564859) (lf 1564859)) (lf 1810593) (lf 3342691)) (node (node (lf 1286173) (lf 1157515273717448718) (lf 1286173) (lf 1286173)) (node (lf 178126521466949) (lf 1098968476816801818) (lf 178126521466949) (lf 178126521466949)) (lf 69827109511255) (lf 1116988373152940067)) (node (node (lf 89464347826477860678582308) (lf 141298251022372) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 100949364644900102929432590) (lf 91266847752230) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1056889) (lf 8043618171436002656284)) (node (node (lf 7583703057) (lf 1107960283042889736) (lf 7583703057) (lf 7583703057)) (lf 8120901705) (lf 3457325) (lf 8043708253324154880046))) (node (node (node (lf 113811198828687) (lf 9372063014101892137072) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058221) (lf 107759522054164) (lf 12685058221) (lf 12685058221)) (lf 1621361843598065704) (lf 3539313)) (node (node (lf 34636696838159) (lf 141302814277652) (lf 34636696838159) (lf 34636696838159)) (node (lf 14362984647) (lf 107759522054170) (lf 14362984647) (lf 14362984647)) (lf 2039929) (lf 1144034160575987747)) (node (node (lf 6789194545579406164104) (lf 141300398506052) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16174948559) (lf 3350935) (lf 6862963501421172195358)) (node (node (lf 1482805) (lf 747674506507796492) (lf 1482805) (lf 1482805)) (lf 67626072694811) (lf 3375425) (lf 9371864823832450269238))) (node (node (node (lf 7674638256168252850312) (lf 738678858701897736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325103) (lf 108856348983318) (lf 12819325103) (lf 12819325103)) (lf 1639378441399271468) (lf 3277179)) (node (node (lf 1319071) (lf 127554154201110) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443769540) (lf 1099005860212703258) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1702429936701104218) (lf 6198808653873847435288)) (node (node (lf 11068532865974057410572) (lf 10805526610) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 64327672045589) (lf 3178773) (lf 8043744273325080887326)) (node (node (lf 16577405111) (lf 738668406630465550) (lf 16577405111) (lf 16577405111)) (lf 14832803997) (lf 3539273) (lf 8043744288718243676218))))) (node (node (node (node (node (lf 17314365450) (lf 9298140900131284402234) (lf 17314365450) (lf 17314365450)) (node (lf 1515577) (lf 78072573542414) (lf 1515577) (lf 1515577)) (lf 8523604059) (lf 3293515)) (node (node (lf 46732801187861) (lf 141296371875848) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226783) (lf 135247849275414) (lf 12819226783) (lf 12819226783)) (lf 1648386740367253550) (lf 3506557)) (node (node (lf 319523) (lf 17247879190) (lf 319523) (lf 319523)) (node (lf 5302231051) (lf 134148204118042) (lf 5302231051) (lf 5302231051)) (lf 68727732019293) (lf 8043537104443686584344)) (node (node (lf 11611185293) (lf 1157560359734657128) (lf 11611185293) (lf 11611185293)) (lf 1098999269854716100) (lf 3408153) (lf 9372026940224896368670))) (node (node (node (lf 1812045835) (lf 9372081008709192351820) (lf 1812045835) (lf 1812045835)) (node (lf 12416622745) (lf 135247849242644) (lf 12416622745) (lf 12416622745)) (lf 1056857) (lf 3408225)) (node (node (lf 118757994471560) (lf 141296640294924) (lf 118757994471560) (lf 118757994471560)) (node (lf 1515681) (lf 127550328815638) (lf 1515681) (lf 1515681)) (lf 1675407239156768852) (lf 963856087935901724)) (node (node (lf 100067236446375) (lf 141303619682330) (lf 100067236446375) (lf 100067236446375)) (node (lf 120960239378628) (lf 90167336124452) (lf 120960239378628) (lf 120960239378628)) (lf 115457138711704186634747966) (lf 8855148809891132719132)) (node (node (lf 855780697969049742) (lf 1098953083653881864) (lf 855780697969049742) (lf 855780697969049742)) (lf 1108007568621101254) (lf 3211559) (lf 8855419034664868462636))) (node (node (node (lf 112161729937549) (lf 9150566962934502342742) (lf 112161729937549) (lf 112161729937549)) (node (lf 8389107771) (lf 90167335747604) (lf 8389107771) (lf 8389107771)) (lf 1712289) (lf 3244397)) (node (node (lf 103364831715468) (lf 1157552657113350158) (lf 103364831715468) (lf 103364831715468)) (node (lf 14228750533) (lf 91264968343578) (lf 14228750533) (lf 14228750533)) (lf 1684412239320891446) (lf 981894675969933347)) (node (node (lf 92919941079177) (lf 141298385141798) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 107759387951172) (lf 1712209) (lf 1712209)) (lf 2105585) (lf 8043681221830785957916)) (node (node (lf 11879686313) (lf 1044909887320637448) (lf 11879686313) (lf 11879686313)) (lf 16711885015) (lf 3457327) (lf 9372026949020989390894))) (node (node (node (lf 1187857) (lf 141303619682337) (lf 1187857) (lf 1187857)) (node (lf 16980091037) (lf 7382646804) (lf 16980091037) (lf 16980091037)) (lf 136355549880520) (lf 3252619)) (node (node (lf 86441664369572614550765582) (lf 141303753916436) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259986953) (lf 1044943972181000218) (lf 57729259986953) (lf 57729259986953)) (lf 113643749955257345633878072) (lf 6862891436130552741904)) (node (node (lf 8560118009301034107016) (lf 141300532625478) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14027399313) (lf 3547567) (lf 9371765731446508404766)) (node (node (lf 12416622757) (lf 6125057699778824273932) (lf 12416622757) (lf 12416622757)) (lf 14899970267) (lf 3522881) (lf 9372026953419035902006)))) (node (node (node (node (lf 40134926016521) (lf 9372081006510169096264) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639543) (lf 6125057700878335901710) (lf 8120639543) (lf 8120639543)) (lf 6375989279) (lf 3490125)) (node (node (lf 47830836387863) (lf 725157614727577612) (lf 47830836387863) (lf 47830836387863)) (node (lf 516153) (lf 90167335747606) (lf 516153) (lf 516153)) (lf 62129856946281) (lf 3408255)) (node (node (lf 1315079681447600162) (lf 10805526550) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 181424653697034) (lf 134148606820378) (lf 181424653697034) (lf 181424653697034)) (lf 114852675792889672658288700) (lf 9371864807339775852568)) (node (node (lf 846773498580074636) (lf 141303619682412) (lf 846773498580074636) (lf 846773498580074636)) (lf 134155184283844) (lf 3277083) (lf 9371846801737359360040))) (node (node (node (lf 221195) (lf 9371909873022863589454) (lf 221195) (lf 221195)) (node (lf 16711622809) (lf 108856348983316) (lf 16711622809) (lf 16711622809)) (lf 1827033) (lf 3514795)) (node (node (lf 32437673631771) (lf 141296773791758) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105505) (lf 747687700647411738) (lf 2105505) (lf 2105505)) (lf 136905641074869) (lf 981877083783626787)) (node (node (lf 1384489) (lf 747687708901818404) (lf 1384489) (lf 1384489)) (node (lf 990906280989720716) (lf 90168141660196) (lf 990906280989720716) (lf 990906280989720716)) (lf 140754603131102) (lf 6862945485923151052828)) (node (node (lf 3288719377) (lf 738665108095582216) (lf 3288719377) (lf 3288719377)) (lf 1108007568621101254) (lf 3375401) (lf 9372080991117006307372))) (node (node (node (lf 25840603766799) (lf 9298276023513268551766) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094009373) (lf 891803990382395412) (lf 4094009373) (lf 4094009373)) (lf 66528037642313) (lf 3285391)) (node (node (lf 1302559) (lf 17247158292) (lf 1302559) (lf 1302559)) (node (lf 179225630408775) (lf 1098969576328445978) (lf 179225630408775) (lf 179225630408775)) (lf 136905775308983) (lf 1144026463994478627)) (node (node (lf 128105521160359) (lf 1157533969039278148) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436448785) (lf 1107994367904022598) (lf 5436448785) (lf 5436448785)) (lf 3219847) (lf 8855419025868775440412)) (node (node (lf 16174686377) (lf 74774978641928) (lf 16174686377) (lf 16174686377)) (lf 14564368537) (lf 3359031) (lf 8043618184630142189620))) (node (node (node (lf 82209907429036952849072140) (lf 725157614459142152) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341883) (lf 135247849947156) (lf 8523341883) (lf 8523341883)) (lf 1117024664621220008) (lf 3449251)) (node (node (lf 999903581619609742) (lf 141298250317846) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114912455614661) (lf 108859839004698) (lf 114912455614661) (lf 114912455614661)) (lf 9445854497302812229816) (lf 9371765723749927010320)) (node (node (lf 1532079) (lf 127554154201170) (lf 1532079) (lf 1532079)) (lf 185823505580115) (lf 3211535) (lf 9371783745845017919518)) (node (node (lf 16443154597) (lf 891789697536802828) (lf 16443154597) (lf 16443154597)) (lf 8389369941) (lf 3260741) (lf 8043699252721969889338)))) (node (node (node (node (lf 92919001391241) (lf 9298122895628379537484) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825541145) (lf 747675611656667150) (lf 3825541145) (lf 3825541145)) (lf 14967038111) (lf 3195219)) (node (node (lf 1252047979033116695) (lf 88520081489932) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1564849) (lf 91264968343574) (lf 1564849) (lf 1564849)) (lf 111225898279994892218925104) (lf 684626310546522128)) (node (node (lf 12080971941) (lf 91270269943834) (lf 12080971941) (lf 12080971941)) (node (lf 5436448837) (lf 747687705345048612) (lf 5436448837) (lf 5436448837)) (lf 1153060609204125884) (lf 6641539521041959993372)) (node (node (lf 61026049777679) (lf 141303619682414) (lf 61026049777679) (lf 61026049777679)) (lf 52232641470487) (lf 3490077) (lf 9372026945722454507560))) (node (node (node (lf 42334217707533) (lf 9371927887421373104206) (lf 42334217707533) (lf 42334217707533)) (node (lf 1414164371881811994) (lf 7382188052) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1810649) (lf 3228003)) (node (node (lf 50031738740763) (lf 738668406630522894) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459212463857270853) (lf 1044925280483049498) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 138554908508340) (lf 1080958476085461027)) (node (node (lf 57727112241161) (lf 141298250924068) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449862223) (lf 891803993067012134) (lf 7449862223) (lf 7449862223)) (lf 2105473) (lf 8043600157037493141532)) (node (node (lf 7583703085) (lf 74772293828616) (lf 7583703085) (lf 7583703085)) (lf 5973401625) (lf 3522857) (lf 9298077843139431333934))) (node (node (node (lf 9961593105864873598986) (lf 9372026973210245202010) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685107373) (lf 1098969576328445972) (lf 12685107373) (lf 12685107373)) (lf 1621361844068098120) (lf 3457393)) (node (node (lf 34636696870927) (lf 141300398063636) (lf 34636696870927) (lf 34636696870927)) (node (lf 117661570236615) (lf 107757643005978) (lf 117661570236615) (lf 117661570236615)) (lf 1144050661371592886) (lf 1080983764853276707)) (node (node (lf 101716168319113) (lf 141300398407748) (lf 101716168319113) (lf 101716168319113)) (node (lf 101553901283135817486237712) (lf 127551536955474) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293443) (lf 9372026939125384740892)) (node (node (lf 1532085) (lf 1098955282677137420) (lf 1532085) (lf 1532085)) (lf 8255152219) (lf 3359035) (lf 8043618185729653817398))) (node (node (node (lf 114908697059465) (lf 88519813021704) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228243487) (lf 90162369609750) (lf 4228243487) (lf 4228243487)) (lf 68726792233005) (lf 3187075)) (node (node (lf 270365) (lf 141300532297750) (lf 270365) (lf 270365)) (node (lf 128106595147913) (lf 134148203888666) (lf 128106595147913) (lf 128106595147913)) (lf 69827377979451) (lf 9372026932528314974224)) (node (node (lf 59927477723149) (lf 17247879250) (lf 59927477723149) (lf 59927477723149)) (lf 46734814781461) (lf 3457297) (lf 9371864810638310735902)) (node (node (lf 11437260579666835849238) (lf 1098956382188765198) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8389369885) (lf 3293511) (lf 9298086856935755857978)))) (node (node (node (node (lf 92369178460297) (lf 9298239989218691383372) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416639145) (lf 108856348950548) (lf 12416639145) (lf 12416639145)) (lf 778329) (lf 3342675)) (node (node (lf 84628054252200188107210772) (lf 747686058225090572) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548465) (lf 891820483057057814) (lf 1548465) (lf 1548465)) (lf 2007157) (lf 702645107102547992)) (node (node (lf 1324083581899038754) (lf 10805411866) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 7315496973) (lf 747687706284572708) (lf 7315496973) (lf 7315496973)) (lf 69827243729007) (lf 7526983236581629083676)) (node (node (lf 11879702671) (lf 135250735743094) (lf 11879702671) (lf 11879702671)) (lf 65427317907479) (lf 3227941) (lf 8043699245025388494892))) (node (node (node (lf 112711552868493) (lf 9298140914424935563348) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548349) (lf 747687700647411732) (lf 1548349) (lf 1548349)) (lf 1777873) (lf 3178857)) (node (node (lf 15944730714125) (lf 747686058359308302) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 1107975676205760538) (lf 117111747322053) (lf 117111747322053)) (lf 69827109511223) (lf 981883680853491747)) (node (node (lf 89464347826477860678582280) (lf 1157533967026012198) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912858267791) (lf 1107976775717765158) (lf 114912858267791) (lf 114912858267791)) (lf 1056881) (lf 8855274910680699322396)) (node (node (lf 11879702701) (lf 74774978183176) (lf 11879702701) (lf 11879702701)) (lf 5973286937) (lf 3506477) (lf 8043744282121173909550))) (node (node (node (lf 95668115996815) (lf 9372081028500401651824) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685058205) (lf 107760327360532) (lf 12685058205) (lf 12685058205)) (lf 136905372803273) (lf 3178869)) (node (node (lf 52228882882575) (lf 10805411860) (lf 52228882882575) (lf 52228882882575)) (node (lf 1646665) (lf 1098986069003108378) (lf 1646665) (lf 1646665)) (lf 66528440393833) (lf 1135039055815114787)) (node (node (lf 8560118009301034123428) (lf 141300532396102) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14027448465) (lf 3416479) (lf 8043555122140730982430)) (node (node (lf 64324987297813) (lf 891789696731136012) (lf 64324987297813) (lf 64324987297813)) (lf 8255135771) (lf 3408193) (lf 9371873831031705026614))) (node (node (node (lf 7674638256168252833928) (lf 747686057956655112) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325179) (lf 5503139862) (lf 17114325179) (lf 17114325179)) (lf 69826572574799) (lf 3309947)) (node (node (lf 1319069) (lf 141302814277654) (lf 1319069) (lf 1319069)) (node (lf 7969930299079227113608) (lf 1108013059601661978) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1702428837122097210) (lf 6862891440528599253016)) (node (node (lf 11068532865973856010252) (lf 17247977554) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 64327135043605) (lf 3277077) (lf 8855419026968287068190)) (node (node (lf 135802102669479) (lf 747675606019424270) (lf 135802102669479) (lf 135802102669479)) (lf 16980353229) (lf 3162443) (lf 9298122885732774887482))))) (node (node (node (node (node (lf 1122313) (lf 9371927876426256826426) (lf 1122313) (lf 1122313)) (node (lf 3825655861) (lf 78072707760142) (lf 3825655861) (lf 3825655861)) (lf 6376087583) (lf 3342667)) (node (node (lf 1243039680132481045) (lf 1157559253780561928) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 17114325167) (lf 8187494422) (lf 17114325167) (lf 17114325167)) (lf 1648379043718479918) (lf 3539325)) (node (node (lf 1351717) (lf 134151224066070) (lf 1351717) (lf 1351717)) (node (lf 6107537419) (lf 135247849963546) (lf 6107537419) (lf 6107537419)) (lf 68727732019261) (lf 8855193843688383250456)) (node (node (lf 12684992653) (lf 127554154348648) (lf 12684992653) (lf 12684992653)) (lf 120960776315076) (lf 3424537) (lf 9372080983420424912926))) (node (node (node (lf 106507) (lf 8043744299713359953998) (lf 106507) (lf 106507)) (node (lf 16711622837) (lf 90162369609748) (lf 16711622837) (lf 16711622837)) (lf 729121) (lf 3440993)) (node (node (lf 118759605141657) (lf 1157559254048997388) (lf 118759605141657) (lf 118759605141657)) (node (lf 2105529) (lf 134148203888662) (lf 2105529) (lf 2105529)) (lf 1675407238955171892) (lf 981870486713819164)) (node (node (lf 11678318759) (lf 10805526554) (lf 11678318759) (lf 11678318759)) (node (lf 114362968211596) (lf 90168141430820) (lf 114362968211596) (lf 114362968211596)) (lf 115457138711704186634616894) (lf 9150296715071022415900)) (node (node (lf 1450033) (lf 74774978134024) (lf 1450033) (lf 1450033)) (lf 122060287959238) (lf 3227943) (lf 9150566939844758159404))) (node (node (node (lf 112161730035853) (lf 9298140915524447191126) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094074925) (lf 1098968476816801812) (lf 4094074925) (lf 4094074925)) (lf 9445732885817342951584) (lf 3342701)) (node (node (lf 120958896832669) (lf 141296774529038) (lf 120958896832669) (lf 120958896832669)) (node (lf 1630279) (lf 1044926379994693658) (lf 1630279) (lf 1630279)) (lf 1684415537855774774) (lf 981896874993221667)) (node (node (lf 128104447402149) (lf 1157559255793827878) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965263) (lf 1098986069003223108) (lf 7583965263) (lf 7583965263)) (lf 3162371) (lf 8043699236229295472668)) (node (node (lf 11879686289) (lf 74774039117832) (lf 11879686289) (lf 11879686289)) (lf 14564384921) (lf 3506479) (lf 9372062977818008420398))) (node (node (node (lf 9346855575561) (lf 10805583994) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341815) (lf 1099005860212703252) (lf 4228341815) (lf 4228341815)) (lf 136355549880488) (lf 3277175)) (node (node (lf 104464343359630) (lf 10804740118) (lf 104464343359630) (lf 104464343359630)) (node (lf 57729259970569) (lf 108858899480602) (lf 57729259970569) (lf 57729259970569)) (lf 136905775554793) (lf 8043483056850111528976)) (node (node (lf 12550791341) (lf 1157559257941311558) (lf 12550791341) (lf 12550791341)) (lf 16174948497) (lf 3178761) (lf 8043618172535514284062)) (node (node (lf 16443187381) (lf 738667312890281996) (lf 16443187381) (lf 16443187381)) (lf 1802459) (lf 3547567) (lf 9372062982216054931510)))) (node (node (node (node (lf 40134926082057) (lf 9298086866831360507980) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639465) (lf 738668409717555214) (lf 3825639465) (lf 3825639465)) (lf 8523603999) (lf 3490127)) (node (node (lf 47832447000599) (lf 88520081440780) (lf 47832447000599) (lf 47832447000599)) (node (lf 499761) (lf 90168141053974) (lf 499761) (lf 499761)) (lf 62129856946257) (lf 3473791)) (node (node (lf 99517413531813) (lf 17247977494) (lf 99517413531813) (lf 99517413531813)) (node (lf 181425459003402) (lf 135248118464538) (lf 181425459003402) (lf 181425459003402)) (lf 114852675792889672121417788) (lf 9372026936926361485336)) (node (node (lf 1433647) (lf 141303753916524) (lf 1433647) (lf 1433647)) (lf 1098999269854716100) (lf 3293467) (lf 9371864816135868874792))) (node (node (node (lf 1155085) (lf 8855419053356566134862) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 5503139860) (lf 1531963) (lf 1531963)) (lf 1827025) (lf 3539297)) (node (node (lf 50029859676187) (lf 88520215674894) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 882795691481792538) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 138555110105300) (lf 1116985074618007587)) (node (node (lf 22542605918217) (lf 747687706754334756) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 882796794617561126) (lf 1695823) (lf 1695823)) (lf 140754603131070) (lf 8043537106642709839900)) (node (node (lf 7583703087) (lf 747672307484540936) (lf 7583703087) (lf 7583703087)) (lf 135254830145734) (lf 3424553) (lf 7896026214343152943150))) (node (node (node (lf 43432789811215) (lf 9372081014206750490710) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107757) (lf 91264968343572) (lf 8389107757) (lf 8389107757)) (lf 66528037642281) (lf 3375473)) (node (node (lf 17044242358287) (lf 10804740116) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167279687) (lf 1107976775717404698) (lf 179226167279687) (lf 179226167279687)) (lf 140204310192311) (lf 981897974504865827)) (node (node (lf 128104447402121) (lf 141300398178372) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965257) (lf 127550597431378) (lf 7583965257) (lf 7583965257)) (lf 3227907) (lf 9150566931048665137180)) (node (node (lf 16174686353) (lf 639588114645499916) (lf 16174686353) (lf 16174686353)) (lf 16711885001) (lf 3408183) (lf 9371864822732938641460))) (node (node (node (lf 82209907429036952849072136) (lf 1157503178686709768) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228309039) (lf 8188166164) (lf 4228309039) (lf 4228309039)) (lf 68727060930637) (lf 3473785)) (node (node (lf 999903581619609742) (lf 91270269943830) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502125765) (lf 127550328815642) (lf 119310502125765) (lf 119310502125765)) (lf 9445854497302006923448) (lf 8043618164838932889616)) (node (node (lf 12483674284) (lf 141302814277714) (lf 12483674284) (lf 12483674284)) (lf 185823505596499) (lf 3244303) (lf 8043681222930297585694)) (node (node (lf 1098981675520925860) (lf 1044912086343893004) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6241820701) (lf 3293509) (lf 9298077849736501100602)))) (node (node (node (node (lf 110511187435657) (lf 8855419052257054507084) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639529) (lf 1745010708) (lf 8120639529) (lf 8120639529)) (lf 17114587343) (lf 3227987)) (node (node (lf 1253401) (lf 141296639623180) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 91266713174038) (lf 1564833) (lf 1564833)) (lf 140753663492304) (lf 702640709056036880)) (node (node (lf 12081004709) (lf 10805198874) (lf 12081004709) (lf 12081004709)) (node (lf 7315529805) (lf 747687705479266340) (lf 7315529805) (lf 7315529805)) (lf 140754468700348) (lf 6715326497336932417564)) (node (node (lf 11142112670088899641358) (lf 141303753916526) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 65426781003847) (lf 3359007) (lf 9372080988917983051816))) (node (node (node (lf 42334217805837) (lf 9298239990318203011150) (lf 42334217805837) (lf 42334217805837)) (node (lf 1414197357364871227) (lf 134148203429908) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 1810641) (lf 3260771)) (node (node (lf 10404369013426366930954) (lf 738678859104550926) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 178125984563269) (lf 90167201529882) (lf 178125984563269) (lf 178125984563269)) (lf 1135043461982617780) (lf 1135001672419213347)) (node (node (lf 57727112224777) (lf 1157559255659610148) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731087) (lf 9076689888258703278118) (lf 7449731087) (lf 7449731087)) (lf 1056895) (lf 9371765730346996776988)) (node (node (lf 3288670225) (lf 1044909887320178696) (lf 3288670225) (lf 3288670225)) (lf 8120901717) (lf 3375405) (lf 9371864819434403758126))) (node (node (node (lf 96217938927759) (lf 9298276025712291807322) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107357) (lf 91267652698132) (lf 12685107357) (lf 12685107357)) (lf 1621361844068098088) (lf 3482023)) (node (node (lf 52228882915343) (lf 141300532297748) (lf 52228882915343) (lf 52228882915343)) (node (lf 13826064583) (lf 1044942872669356058) (lf 13826064583) (lf 13826064583)) (lf 136356019486902) (lf 1117012562409111587)) (node (node (lf 128105521160357) (lf 1157559257807093828) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448525) (lf 135247849947218) (lf 14027448525) (lf 14027448525)) (lf 3318163) (lf 9372080982320913285148)) (node (node (lf 1532087) (lf 747674506507763724) (lf 1532087) (lf 1532087)) (lf 8255135827) (lf 3391803) (lf 9371846809433940754486))) (node (node (node (lf 6493974569610265067656) (lf 141296371154952) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8523341871) (lf 91262015455254) (lf 8523341871) (lf 8523341871)) (lf 1639378441600868428) (lf 3219847)) (node (node (lf 270361) (lf 10805198870) (lf 270361) (lf 270361)) (node (lf 128107132035269) (lf 135247849734170) (lf 128107132035269) (lf 128107132035269)) (lf 68727731871803) (lf 9372080975723843518480)) (node (node (lf 11068316686594672459788) (lf 141303619682386) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 64327135158293) (lf 3490065) (lf 8043708244528061857822)) (node (node (lf 11437512784544570728486) (lf 78067070582798) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 14832804045) (lf 3342663) (lf 9371873833230728282170)))) (node (node (node (node (lf 109961364504713) (lf 9372026965513663807564) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416639129) (lf 7247937556) (lf 12416639129) (lf 12416639129)) (lf 761945) (lf 3391829)) (node (node (lf 84628054252200188107210760) (lf 882794047046451212) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548449) (lf 107759522054166) (lf 1548449) (lf 1548449)) (lf 68727597867093) (lf 711652306357305368)) (node (node (lf 1324087979945549858) (lf 17247862810) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 59928551661581) (lf 891802891676336164) (lf 59928551661581) (lf 59928551661581)) (lf 69827243663455) (lf 7822131141761518780444)) (node (node (lf 12819226791) (lf 141303753949302) (lf 12819226791) (lf 12819226791)) (lf 65426780905495) (lf 3260709) (lf 9371864818334892130348))) (node (node (node (lf 112711552966797) (lf 9372026969911710318676) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124085) (lf 891802890870751252) (lf 4094124085) (lf 4094124085)) (lf 2105561) (lf 3211625)) (node (node (lf 85837127663781805736280084) (lf 891801246435426318) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 116561924391109) (lf 90168141053978) (lf 116561924391109) (lf 116561924391109)) (lf 66528440148023) (lf 981884780365135907)) (node (node (lf 89464347826477860678565896) (lf 141298384912422) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 122059751022790) (lf 91267653058598) (lf 122059751022790) (lf 122059751022790)) (lf 2105599) (lf 9150422815860589019164)) (node (node (lf 11879702697) (lf 6125057697579801018376) (lf 11879702697) (lf 11879702697)) (lf 8120901657) (lf 3359023) (lf 9150548926545760272430))) (node (node (node (lf 113260302041231) (lf 9372081032898448162936) (lf 113260302041231) (lf 113260302041231)) (node (lf 16980091061) (lf 108858899480596) (lf 16980091061) (lf 16980091061)) (lf 136905372803241) (lf 3277173)) (node (node (lf 52231030431767) (lf 17247862804) (lf 52231030431767) (lf 52231030431767)) (node (lf 57729259987013) (lf 1107993268392067098) (lf 57729259987013) (lf 57729259987013)) (lf 113643749955258445950943288) (lf 1144046255204073507)) (node (node (lf 8560081976655523119240) (lf 1157552660871446598) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 16174948557) (lf 3449251) (lf 8043564129339985739806)) (node (node (lf 11363464596172608667668) (lf 76971317084172) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14899970267) (lf 3440961) (lf 9371900852629469298742))) (node (node (node (lf 29139004497941) (lf 1157533965012746248) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292335) (lf 127550328356886) (lf 12819292335) (lf 12819292335)) (lf 69826572574767) (lf 3391869)) (node (node (lf 1319065) (lf 10805411862) (lf 1319065) (lf 1319065)) (node (lf 8560262142083443769480) (lf 127551536955418) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1702429936633724986) (lf 8043483061248158040088)) (node (node (lf 90673421238059478307602444) (lf 141302814310504) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 102762974726248130400518164) (lf 3211543) (lf 9150566932148176764958)) (node (node (lf 12819292327) (lf 882783596853805070) (lf 12819292327) (lf 12819292327)) (lf 14832738461) (lf 3195211) (lf 9371909862027747311674))))) (node (node (node (node (node (lf 22541666230281) (lf 9371864833728054919240) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655849) (lf 1107963581577773070) (lf 3825655849) (lf 3825655849)) (lf 8523604055) (lf 3391821)) (node (node (lf 1243039680132513813) (lf 88519813840904) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 17114325151) (lf 747687700647411734) (lf 17114325151) (lf 17114325151)) (lf 1648386740299874350) (lf 3359103)) (node (node (lf 1315075283132653602) (lf 135250735710230) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 6107553803) (lf 8188182554) (lf 6107553803) (lf 6107553803)) (lf 68727329366109) (lf 9371765728147973521432)) (node (node (lf 97318390243469) (lf 141302814425192) (lf 97318390243469) (lf 97318390243469)) (lf 134155184308437) (lf 3473689) (lf 9371765736944066543656))) (node (node (node (lf 1812062219) (lf 8855401038958056620110) (lf 1812062219) (lf 1812062219)) (node (lf 12416524441) (lf 91262015455252) (lf 12416524441) (lf 12416524441)) (lf 106390194915959185433296928) (lf 3473761)) (node (node (lf 972878685320454280) (lf 141296640409612) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1450145) (lf 1108013059601661974) (lf 1450145) (lf 1450145)) (lf 139104933028053) (lf 954849988058570782)) (node (node (lf 12215189671) (lf 17247977498) (lf 12215189671) (lf 12215189671)) (node (lf 120960239378572) (lf 90167336337444) (lf 120960239378572) (lf 120960239378572)) (lf 115457138711704186097745982) (lf 9297870667660967264284)) (node (node (lf 3288719405) (lf 74768535699464) (lf 3288719405) (lf 3288719405)) (lf 135254830153943) (lf 3309863) (lf 9298140892434703007788))) (node (node (node (lf 918828892453732493) (lf 9371927891819419615318) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094074909) (lf 90168141053972) (lf 4094074909) (lf 4094074909)) (lf 2900002) (lf 3211631)) (node (node (lf 990895282853224588) (lf 1157559254183215118) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 47834058006599) (lf 91266713174042) (lf 47834058006599) (lf 47834058006599)) (lf 140204444672215) (lf 1080976068271767587)) (node (node (lf 128104984289447) (lf 1157560355305472038) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465169) (lf 107760327475268) (lf 5436465169) (lf 5436465169)) (lf 3187075) (lf 9371864809538799108124)) (node (node (lf 16174686381) (lf 74774173335560) (lf 16174686381) (lf 16174686381)) (lf 14564368585) (lf 3391797) (lf 9372080992216517935150))) (node (node (node (lf 82208726765350394861289480) (lf 725156514947497992) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228341807) (lf 7382859796) (lf 4228341807) (lf 4228341807)) (lf 131957033337000) (lf 3408249)) (node (node (lf 122056529404046) (lf 90170758299670) (lf 122056529404046) (lf 122056529404046)) (node (lf 99135754527527676485877768) (lf 1098987168514752538) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136905775456473) (lf 8043492064049366286352)) (node (node (lf 1433773) (lf 1157560357452955718) (lf 1433773) (lf 1433773)) (lf 1522266157846528083) (lf 3211529) (lf 9150422816960100646942)) (node (node (lf 12685058213) (lf 747674512145039372) (lf 12685058213) (lf 12685058213)) (lf 1818843) (lf 3178821) (lf 9372080996614564446262)))) (node (node (node (node (lf 1188989886728896521) (lf 8043735291414593568844) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3825639449) (lf 738668411462385678) (lf 3825639449) (lf 3825639449)) (lf 14967038159) (lf 3293521)) (node (node (lf 47832447049751) (lf 141296639574028) (lf 47832447049751) (lf 47832447049751)) (node (lf 96718788214909369626001440) (lf 882796790993436694) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 111225898279995991998988336) (lf 3506559)) (node (node (lf 98967590600869) (lf 90170758299674) (lf 98967590600869) (lf 98967590600869)) (node (lf 181425459019786) (lf 7231871364596804927524) (lf 181425459019786) (lf 181425459019786)) (lf 114852675792886373586534460) (lf 9372080980121890029592)) (node (node (lf 61026184060967) (lf 10805526636) (lf 61026184060967) (lf 61026184060967)) (lf 1761367) (lf 3391773) (lf 8043744278822639026216))) (node (node (node (lf 24740957921293) (lf 9150566958536455831630) (lf 24740957921293) (lf 24740957921293)) (node (lf 67624059232283) (lf 127550328356884) (lf 67624059232283) (lf 67624059232283)) (lf 2105567) (lf 3162467)) (node (node (lf 50029725442059) (lf 141296773808142) (lf 50029725442059) (lf 50029725442059)) (node (lf 1613893) (lf 891802890870751258) (lf 1613893) (lf 1613893)) (lf 138555110105268) (lf 918828887084204067)) (node (node (lf 57727112241189) (lf 1157552658589745188) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731143) (lf 891803991187963942) (lf 7449731143) (lf 7449731143)) (lf 1153061708849987774) (lf 8043555121041219354652)) (node (node (lf 3288703017) (lf 882780298318921736) (lf 3288703017) (lf 3288703017)) (lf 5973401685) (lf 3457321) (lf 9150404811357684154414))) (node (node (node (lf 43433863553039) (lf 9150666044325327929434) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107741) (lf 91266713174036) (lf 8389107741) (lf 8389107741)) (lf 62129453998121) (lf 3408241)) (node (node (lf 34636696870935) (lf 90170758299668) (lf 34636696870935) (lf 34636696870935)) (node (lf 179226167328839) (lf 91267652698138) (lf 179226167328839) (lf 179226167328839)) (lf 139654621749462) (lf 981901273039798307)) (node (node (lf 97318121808009) (lf 1157552660737228868) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436416017) (lf 1099005860212703314) (lf 5436416017) (lf 5436416017)) (lf 3252619) (lf 9298140883638609985564)) (node (node (lf 12550856885) (lf 747674506507747340) (lf 12550856885) (lf 12550856885)) (lf 14564270233) (lf 3424567) (lf 9372026952319524274228))) (node (node (node (lf 82209907429036952849055752) (lf 88519813005320) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309023) (lf 135247849963540) (lf 4228309023) (lf 4228309023)) (lf 68727060930605) (lf 3506553)) (node (node (lf 1318945) (lf 141298384551958) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 7248429082) (lf 128106595147973) (lf 128106595147973)) (lf 9445854496202495295672) (lf 9371864802941729341456)) (node (node (lf 1417261) (lf 17247862866) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 3408145) (lf 8043699237328807100446)) (node (node (lf 1499191) (lf 738668406630416398) (lf 1499191) (lf 1499191)) (lf 8389369933) (lf 3162439) (lf 9371864826031473524794)))) (node (node (node (node (lf 110512261177481) (lf 9298140910026889052236) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639513) (lf 90162369576980) (lf 8120639513) (lf 8120639513)) (lf 14966972575) (lf 3277139)) (node (node (lf 13745439023113) (lf 738678858970333196) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105535) (lf 1107976775717404694) (lf 2105535) (lf 2105535)) (lf 140753663295664) (lf 711647908310794256)) (node (node (lf 1368103) (lf 17247649818) (lf 1368103) (lf 1368103)) (node (lf 7315497029) (lf 9002758795676143108132) (lf 7315497029) (lf 7315497029)) (lf 1153060609204125884) (lf 6862900449926877265948)) (node (node (lf 11142328850567662002214) (lf 10805526638) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 47834326425623) (lf 3522847) (lf 9371765739143089799212))) (node (node (node (lf 95118293082253) (lf 9372081009808703979598) (lf 95118293082253) (lf 95118293082253)) (node (lf 1548475) (lf 135247849275412) (lf 1548475) (lf 1548475)) (lf 2105565) (lf 3309923)) (node (node (lf 10404369013426501148682) (lf 738668412871671822) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 178126521434181) (lf 90167335747610) (lf 178126521434181) (lf 178126521434181)) (lf 2023543) (lf 981880382318559267)) (node (node (lf 89462576903014139050622984) (lf 1157560355171254308) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 61028197523471) (lf 1044926379995054118) (lf 61028197523471) (lf 61028197523471)) (lf 1056893) (lf 7379535384781250838556)) (node (node (lf 7583703081) (lf 1098953083653931016) (lf 7583703081) (lf 7583703081)) (lf 5973385241) (lf 3391789) (lf 7896134300734210031662))) (node (node (node (lf 113811198713999) (lf 9372063002007264231514) (lf 113811198713999) (lf 113811198713999)) (node (lf 16980091067) (lf 891820483057057812) (lf 16980091067) (lf 16980091067)) (lf 1621357445551554600) (lf 3506545)) (node (node (lf 52231030431771) (lf 17247649812) (lf 52231030431771) (lf 52231030431771)) (node (lf 14362935495) (lf 107759387836442) (lf 14362935495) (lf 14362935495)) (lf 139654554370230) (lf 1135026961187029027)) (node (node (lf 128104447385737) (lf 1157560357318737988) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448521) (lf 135247849963602) (lf 14027448521) (lf 14027448521)) (lf 3326211) (lf 8043537107742221467678)) (node (node (lf 12483739828) (lf 1107962482066112524) (lf 12483739828) (lf 12483739828)) (lf 6107586587) (lf 3350935) (lf 7896125297933001785398))) (node (node (node (lf 7674638256168252850316) (lf 88519813054472) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341855) (lf 107756703137814) (lf 8523341855) (lf 8523341855)) (lf 1639371844329504812) (lf 3244411)) (node (node (lf 270353) (lf 17247649814) (lf 270353) (lf 270353)) (node (lf 128106595131529) (lf 8187953178) (lf 128106595131529) (lf 128106595131529)) (lf 69827243499579) (lf 5829873772398985314328)) (node (node (lf 11068532865974057410596) (lf 141303753916498) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 51132995510293) (lf 3522833) (lf 8043735266125826129950)) (node (node (lf 12416639143) (lf 738668406630432782) (lf 12416639143) (lf 12416639143)) (lf 16980353237) (lf 3457353) (lf 8043735281518988918842)))) (node (node (node (node (lf 109962438246537) (lf 9298276018015710412876) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622839) (lf 7382155284) (lf 16711622839) (lf 16711622839)) (lf 761937) (lf 3318163)) (node (node (lf 84628054252200188107194376) (lf 1157532865769537548) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105533) (lf 108858899480598) (lf 2105533) (lf 2105533)) (lf 68727597867061) (lf 981868287690563608)) (node (node (lf 1324087980348203042) (lf 17247879194) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 100344827939109294114897932) (lf 891802893421166628) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69827243663423) (lf 7895918118056491204636)) (node (node (lf 11745419407) (lf 630578720125583368) (lf 11745419407) (lf 11745419407)) (lf 135804250415303) (lf 3309861) (lf 8043735273822407524396))) (node (node (node (lf 94568470151309) (lf 9372081013107238862932) (lf 94568470151309) (lf 94568470151309)) (node (lf 4094124077) (lf 90165456699412) (lf 4094124077) (lf 4094124077)) (lf 1777825) (lf 3342697)) (node (node (lf 85837127663781805736280076) (lf 1157533965415399438) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13691846853) (lf 882796790993436698) (lf 13691846853) (lf 13691846853)) (lf 69826975031351) (lf 981886979388424227)) (node (node (lf 97318121824421) (lf 1157552658723962918) (lf 97318121824421) (lf 97318121824421)) (node (lf 122059751022734) (lf 91266847965222) (lf 122059751022734) (lf 122059751022734)) (lf 2105597) (lf 9297996768450533867548)) (node (node (lf 11879702673) (lf 738665111182671880) (lf 11879702673) (lf 11879702673)) (lf 14564384981) (lf 3408175) (lf 9371909855430677545006))) (node (node (node (lf 113261375783055) (lf 141302814277665) (lf 113261375783055) (lf 113261375783055)) (node (lf 12684992669) (lf 1107994367903711252) (lf 12684992669) (lf 12684992669)) (lf 132506789159081) (lf 3309941)) (node (node (lf 86441664369572614550798358) (lf 17247879188) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 40136939708425) (lf 107760327360538) (lf 40136939708425) (lf 40136939708425)) (lf 113643749955258445950812216) (lf 1144050653250650147)) (node (node (lf 8560118005452542083208) (lf 108862456561734) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14027432081) (lf 3482023) (lf 8043591150937750011934)) (node (node (lf 11363716799950966136868) (lf 76973061914636) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 14899970267) (lf 3473729) (lf 9371909859828724056118))) (node (node (node (lf 46731190542357) (lf 1157552656710696968) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292319) (lf 7382188054) (lf 12819292319) (lf 12819292319)) (lf 62129856700463) (lf 3416479)) (node (node (lf 1319057) (lf 17247862806) (lf 1319057) (lf 1319057)) (node (lf 8560262142083443753096) (lf 135247849947162) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2072701) (lf 6862900447727854010392)) (node (node (lf 11879686309) (lf 141302814326888) (lf 11879686309) (lf 11879686309)) (lf 134704738771141) (lf 3277079) (lf 9298140884738121613342)) (node (node (lf 16577454263) (lf 891790796242763790) (lf 16577454263) (lf 16577454263)) (lf 16980353181) (lf 3244363) (lf 8855419042361449857082))))))
set_option maxRecDepth 524288 in
private def p19104 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126c24e87dd05f30aec1c6403d81ba001429e85430fc614fc3f38441087a10dc2378bf30f2e2f7c37582f906560bfc016803d08921cd426987dd0ca22fd4199465181ba001429e85410fca10f415582a5077a2f82199c53f0a7a1f9c12783f30a861f8c1a881b901ee15043f2853305560cca269c53f0a7a1f9c12783f30a861f8c1a881b901ee15043f28533055612741da833389c6199c334855b0aba163c2b88625017e01ac21380d500922f243b142f98a7a150c3f1853f0fce11bc3cb8bf301ba00142a087e50a6610f421b82ab054a0a7c15782bb0fba12741da83eb05f2112427186670ab618741be80a90e0e01fc5f342f98a7e14f43f382bb0fba15043f2849d0a861f8c06e800508de1e5c15482a502c6043425a89810916264a06ec53d0a821f942a187e30a7e1f9c220843d05520a943288449089a1e1c06e888105fe058c237846d0f2e1f6408682bb0f9212d424f888481bb14f42a187e30a821f94328844d0f0e112429f87e70a662fc45fc8019002e1c1c37580f5077a0d4406e87d907de11b40bc802d00de15bc2b885730aea156c2ae855f0ac2181c2c286270cae0c7c04e8427091e0abc19987db05f21f7c269839b131905e629e85430fc614fc3f3846d114600c45f540dd8a7a150c3f185410fca19442268787002e1bac00c870717f22fc4220843701ba0cac15d817912461e5c0178beb97a61cd2491c53d0a861f8c2a087e5089a1e1c29f82a9053e062c491810d096905e629f853d0fce15043f287dd093a150c3f182a9053e228c452846f096a1e5c086818a81bb14f42a187e306a215043f283bd01ea14fc3f3802d00de15bc2b885730ab615742af85b70b0a177c313809d01ba1cd401e879708de09340bc40dd8a7e14f43f38533085e0aac14b83f3049e109c14780dd01d21d8a328c53d0a861f8c29f87e7088210dc328846d0fb22fcc5f58bef06452fce29e85410fca10f415582a5042e2fe45f04beb8a7a15043f287dd0a7e1f9c24e8beb095a22125f5c53d0a821f943ee83b50a7e1f9c24e853309c619b42af85af0cd215742b885430fc6194423687d908de1e5c220843705520a7c5f88beb0656062c17b8105130204f425a810d0f0d2fae016803b0dd603dc5f546518a7a15043f285430fc614fc3f38533110225f417982f717e22fcc328855d0cd22fe45fb87dd093a0ed42714bf78a7a15043f2888117f225f417982f712a2258416d836f17ee0ec416682b716e217ba5fcc215042e1e1c00c870697ef22044be82f305ee14f42a187e317e22fcc328855d0cd215043f28533087a10dc2718bf589360e325f9c53d0a861f8c2998441086e10bc2498349068a0d443ec87db0dd60cac038834097e306dc0dc8787002e1baa5f7c53d0a861f8c29f87e705761f64236888105ee25f25f6c1b917d70d440374be985760e125f3c735007a03225f2c67f0cf92f8e5ef86eb000e2f86054870697bf110415582a9007601ea5eec59f0bdb187c2f64bdb97b61f22491c53f0a7a1f9c2a087e50fba12744914bdb821a07b23f0c9870a7a10dc21783dd12da0f543f048e391c6136c46c440b8fb6102c3b14bd9856a2f5e22385e717ab19cc3174923914a14f45e989230e692f4e21b82ab053e0322491c923017623825e8c02906152f3e09787928c2f25a419789988aa3000c30b864b0aa115963398564979b076c0854bbf838604345df4bcb876214e4105826d097a0a3c2708bb90bb92f2614b842f01d52f1e07d80c4913f109c29286870c4112662a183610931227644e889f05592f162a184989787176c1474bc1891612125dfc12902b12ece5d9828e977b04340b14bbb8ac618b25dcc55d0cd12ede14781750bb62ed633f85b68c53158431484268c170fbc239817d063e16ec315860a97671764343c6890d0d15f633a857c97630f5c5924baf8cfe171a5d6c3cd09d9226623084ee912f070c12c810d0cf7226444b82ac8b9303f42e9843d0559164606081e10b2219ac2e4451784b2070c15640a181fa0282072c0f901c90f3e1fd8516814f03f41e780a68ba703f4053456b8ad619d42fe458d8bfe18521c9c4fb0b1a187c33d439187260e4421345298d12174a204c535081214a25d5c5350a512ea633f864e974f198c33b4ba5830600fa320c6730c812e8e5c6811a974318c4223457f8c9615fa3dac5430a7e14f43e387c308da1ed22d4c61f0be515662ac85a8973f152c2f882ce973b040c2a1854108c6119416d812b0596046c2f9861f0b4d2e6e2a8800297330e545cbc2cf06da17c433a86128bff198c2ff45458bce151c2a280028b4315642d04b9596e218422bcc6730af1186630f86188c6b18d42234b93888e0dac31ac6351723192c30b4b8f85de118a08cc119171b111c2d186750c612e2e097811c971302044704b878c6a111a5c2c6730b312e0e5ae85fe8a9b198c2a64b8180e2017a3e2c4bf0f892dfe2a0853f03d612ba5bbcb77061d180e30f860296fb0c5c1864b7b861a17fc2a78b798a9a000a5bbcb670bfd2dd65b585fc96e717ec5b8c6730bcd2dbe22386370aa715542a980028a9315240014b6d8c622dae33a85f096d3247c1eb897296cf153c5b2c633088d2d8e419847d10592d861d284ce96bf11c4239885096bb198c3194b5b8cea168a08fc103023d2d6610084d085f3110421e82d105f1) (ReplayFast.packedGroup 6 0x5b23cec87511de150c29e82a9054a0564475812d0f251e5e07a809f00de161433585708f1b0f6c42945cb8d12172a365c62b0b11113e22786ca8dd72574197897e8183093c06044518a8614f4375844b08a11bae2a1853d0dd620223c5c2a9054a2ef22a3c44d0a8d1dce2c2866b0c49157e2af85728b2b1a242ca4763813e194406046618cea19823a3c5410a7a13422f3c96112de0e544c640d98a8614fc29e80d90bce216a228c4510f251c2e18b89568dd711343c546cb801621fa318c4bd109118262a0853f0a7a217425e884c8bcf11c43d540d98a8614f406c400d8a861504235853d10b21c343c9880908a2003443f40d988da11cc3d440b98172150c2a0846501b214f42a1881d0a7e208c2f3846f0f3a02e4304829f0552176c2a08441087a10dc15582a5095e12b406281d1070a010415f82f700f205640cf8bbe8c13036429e853f10461504410843d086e0a9414f81ed02f20e1c3e6870b1022127c5c445e781b224c405c853d0d96150429f85e70dd6262c25784ad03b20dbc304812b0c622544377c2f7057d18c615c8bdd0211182605c85e701b21bac4c585410a7e12b42a1843d086e11ac17b83848bcf220429e82a9054a0a7c14b88ff0b921c2c04b88dc8bb714f45e987470a86207429f8823053e0aa406c818b0f3a11bc2c8c8a311ba02ec48e456f8ac615da2a3c00710fd02e62a0853d1042150c40e85470f1a113406c80b9053e0aa40c58437085e0aac14b817911b2031448c88fb01d21c2c02080970ee615bc43f454781b202e414f82a9031614f42a088210a86207421782ab054a0a5c0b18547100e112c48c817911f603a400e87730adf01c406688c28a8f0a7c15480d9031610dc1558017018a010205cc0d90a7a1504410853f1046150c40e82a9054a1e74237897d08961134403878d02c6005c37780b90e8e010c5e940d981b204440c1854685930b245b6844681b3151c01681050a7a1504410853f1046150c40e853301b2201c1a6844b02fa1e7408687cd093e092423189808493150429f84ae82fb06cc237824d02fa124c5d485b681b3151c01681050a7a14fc4118543103a092400280170dde03dc0dc835100de15bc2ad85b701b21f34086879d08de09340be40d98a7a092400c870b002e1bbc2a088210a7e208c24f80d88493151c29e8541104214fc411843705560a7c124849f0f9a043406280448493151c01681050a8214f4410853f104610f415582a503c21d1c02283f3049e04343e68211049201f4304424981e616420f0c2ab086e0a7c06240d98a7a10dc155829f01b201f4062874681b3150429e8821077a084429f88230492150c40e8351037203dc2a3802d020a14cc21782ab052e07842e3855b0ade160c2ed806b01360a3c02480d901da1dca2a3c1050a8214f4410853f1046150c40e843d086e0aac152829f0a8e112c22688070f1a17c4377863101ee179c08687cd049203243a3876301521c2c03e88df091623723b1c211000a006438583bd00fa027c0f08baf0b05179e29e85411042150c40e85470896201c226878d0be21bbc29f8823086e0aac14f879d08de228c01785e68c6314f42a088210a8620742a3844b100e11343c685f10dde14fc411843705560a7c24f87cd021a1e7405c85e68be3110415582a9002e01ea2f3c0c90e8d168e2a0854308c9151e3b1853d0a82150c21b82ab053e03243a384650a7a151c3e687630a7e208c2a1881d08820aac154810d02ae1e7403d80b90ddd152e2a18541028a11922a3c5410a7e0764257853d0d96111c318854b0be2168c31785470bce150429e88210a7e208c24f886304921d8c3658543103a110415582a908ca118c0958157028a0b6c03d89450dde046c08e81b9056a2f2c4aa82cd05de25923b1c76311411e1e31784468ec714f42a1881d0a7e208c4be846f0f3a1b2c0b387b512fe11fc0128707888e2e0c18546eb8a8214f4410853f10460a9414f849b093e07b43e646518b1e19fc2c1464f8abe194a304c0a90e15181e3f784f51031102e152829f03d902e605c816f08de00bc02388a287df150c2a084650032118a199c5430a82260449a815708d50c7e27182e90cda19542fb428d820a07b206ec43d086e0e1a01ec5430a8200f423180dc82f310f415582a50149037629e85430fc615043f2803d0faa112c3f04057888210dc193403d8a7a15043f285430fc614fc3f3803d0fb211b402b87dd093a12b44c5405788820374002843d00ae0bf42248333055e14f42a187e3007a1f641a4853f0fce11b41f785410fca14cc152829f02f200b418f86070c12156c2af864f0d02124c14681b3036e143c3cb87870936127c5ed405786660abc29e85430fc614fc3f3803d0fb211b4430834907de037400285410fca14cc15482a505de25f4226878702c605840948179005a0c7c32886070ab6188c21380570306010a02bc53d08820aac154807900ae015420541798a7a00f43ec80dd000a110415582a900f605e43754333887a10dc1c2403d81ba00142a18541088210f401e83330576119417f43338a7a150c3f1803d0f0e0374002853f0fce10f415582a5066611bc5f18796866714fc29e87e70a821f943ee849d0e6a262a01ec03d0666262c38387358a8214fc2564707888210dc269c2bb06450cce29e85410fca14fc3f3843d086e)) (q (ReplayFast.packedGroup 6 0x114629f853d087a10bc25b8395089f0e8c426431f869a112c1dc831e86fb150429f81d9095d0d2e46c894f06e625b2124c44f101502f605e80b882f70bc415f40d991460c644a840c18a7e14f430480c11099031e178802081830234484405780ae1d443a080b30e51015e02b876b015a201205fc069086e0a7c15580c70a7a110419380b9017e036448e859113220f6c3a840bf853e0aa41244069886e10bc1f140678ac6165a02bc0b101561e02006c5430a7a10dc155829f00ce00340648752801b019c29e854308820aac15482a5053e0a5c006806900f61724379870d00ae02e40188869012e223a05ec0d9114501a60338441086e05ec03480f30a7e14f42a1885b07e6093c05e80c1017e019c154829f006a1ea4124cb7f031508460cf812480d314f42a1800500d2037441e40c18a7a150c0028069107a10f421b834b0b261584341853d0a8614fc42d83f3049e14cc2878067017a10dc220832701720c6c44a40bd8a8614f421b842f05560a5c05e40698a7a150c21b842f05560a5c03480bd81d21e0c056845080d314f42a0854310b214fc42d824f07e610f415582a500d20ed4079821700fe027c32880bc80d30294386400d801a015e0338056801b003403385430a7a0aa414f80b903161ea406c8035114500360338441086e0c9c034855b001a0844060843d086e09241a5c49b070d0926034855b017219f429f853d0a86216c12783f30a66143c18d806716fe2292060c0b90cfa14fc29e854310b6093c1f9854110b214cc41e849d076a143c06082c30491030630e858f07e603cc060831d06f9092603385430a7a0aa4152829f052e01fc38680150de600c418b889c842301a42ad867d0a7e14f42a1885b049e0fcc033854110b214cc22084371012084441e849d0a1e0b0419580b9056203644aa84b5021a0d2a108c10500d2156c2e3853f0a7a150c42d824f0a8221641a582490f9e127c10881de88a30f8c429434b8a8614f42a0885908a211ac47d424980d2156c33e853f0a7a150c42d824f07e6019c2998441086e043406e849b0a1e03640bdc3270bb500362a1853d00d2156c124883d0b1e0d2c0bd853d0a860aac152843d01521c3403e87cf08820aa4033807b0de62024006855d021a00bc3d4434b8a7a150c22082a90556019c03d86f30a7e216c1f980f3086e030401885db06560aec404853d0a86110415482ab00ce01ec379843d054a02a443880090e19092629e854308820aa4155806700f61bcc30e858f0a7e216c1f980f30a82216421b849d076a0d2c060837d00620abc124434b8a8614f421e82ab054a01fc1a5455d8a7a150c22082a90556019c03d86f3087a0a944348009069702a4386417b8a7a150c22082a90556019c03d86f300d2156c2c7853f10b6093c1f980f3086e10bc0bd82bb017200c405f88a707c61e32124c32b0bb505ee21e843716fe0e32034c53f0a7a150c42d824f01e6019c2a088590a66110421e843705560aa42c1866700d21f3c0bc870d077a085c04e809b000a01fc03d883d0de6001c004879310120924082810d0f5200bc1a582ff02f60e321a5c1b1055e0aec05c834b0c15092629982a9054a0a7c0f6816302f7126c22484e280d314f42a1854110b2160c03481790e1901a610880f3077a01f404d40678a7e14f42a1885b0a82216401681790e1a03d41de821700d21f3c03381e102f5019e2a1853d02f21c340c7878301162124033843d085e153c1d340698a7a150c0bc870d00ce153c0e88069049200f22aac8e311c1153e2a0853d16b1120e32a85ae85c303d43b142498a7a15042a18859087a10bc48483a70c6106463358584831f10bc155829701d105ee3a983f300fa0304328809a8263177414740678a7a150c0bc870d00ce14fc42d854110b210dc155829f00d21f3c24f813111c201f40628752826305e4033853d0a861c3412480698a8614f421782ab052e074401e80e901121e0a033c2a9052e05ec0d180690a7a15042a1885902f21c3410b83bd01ea00b415482a5009204c40028071013a1bcc00d801d0b0a0bcc2ae815b0ae2060c03381b10f5104c6034879d0306150c2a082a9054a04440988b8f02c105ee477853d0a82150c42c81790e1a085c07a802d0a7e216c29987c31206064c0c8818f115e1f243ce810503061ea41268bb6826323fc220843711e20c8c18b80b880d314f42a0854310b205e43868217077a03d429f885b0a6610f421b8483000a02742c485610cde01a422484e3093612741c3883c80d314f42a0854310b205e43868217077a03d42418005013a16142ae86250b06156c2db858f085e0a5c155806901da1e0c45788f311de0aa415288fb0262056c5e788ea826314f42a0854310b205e438683bd01ea00b429f885b0a6604140c187a9049a05d40bd81b10262036437987930172005c01c88090ea60b841f980bf01aa109a241c29700d20aa40d187b480d323bc47985430a7a1b743e6818d00d21e740c18111120604ac08d85a50a9e19242414069809214f42a0854310b205e43868217077a03d401686dd000a01c404e86f3003600742c2812b05b6157408d85710b4e01a42aa83470be60b2a3e6c53d0a861f0c3da87c9809214f42a0854310b205e43868217077a03d4016800500e202743798585035615742b880668f6b1e740c1811503a6) (ReplayFast.packedGroup 6 0xabc174880b05f6001c3ca831d01d90bee00a886d10fa0fbc44142e9877a0d440dc80f70896002403782e90aee17942fc42e18a7a14fc15582a5087a02a438780bf088210dc17d838d101620fc004807f10e103b645588d507de237a00ac53f0a7a150442e800d055610f42178297000a0054225844d10161e542358019002e1c3c37a80f5042e0ef41a882e100de15cc32a8587013a03b43c2808b0a1d0c7605f853f0a7a0a9414f875500fe01f441f87d1057607b4086804685c314f429f800d0a82217400a844b101611343ca80170dea0b840a1834c85c300b4006853d0a7e150442e80150896202c226879500321c3c22482a9054a056c06d813b817e14fc29e854110ba153c2aa40db817e14fc29e82ab086e0a9414f80c903da1d5403e87d0802b14fc29e854110ba036c1cd80db08d60d1417b83790a7a14fc00a86f501ee0014170862b0aea01b4037831d0cb217942d986530caa19b42a0885d0a6604ec3ca801902ae1c3c1de831f09c50c76016800d0a7e14f42998441086e124424983ef063a252a09dc13b022e0d32170c53d0a7e005437a80db068a11ac002854110ba16c41a68117029a1e5410a813a802b036c1a282f708d6001405f853f0a7a150442e82ab08820aa403b8017002a00b43ca870f042a03d41de841f084220fc22787ab006e1d5403f82e1013e091c2c487d10c56102c2d881050279113e29e853f104602fc0068471131625441d588dc884302fc21e84370719107e29f853d0a8221741de802d017e10f421b803b00721eac3aa824b09ba0b8603f83ed05c10de600280bf0a7e14f42a0885d001a0aac220843d086e0aa4210841f06a20d2437a882300ee005c00a803b007200b43ca870f0f561d5410a824b05c201fc26e434581b611ac006853f0a7a14cc220842f118625741f7844f09220d141bc444f81b602fc4c0846b000a14fc29e854110ba0a9414f86530cb219542f285b3089e1c3c00c8795042a04f4082854791b207b40ed87d0889f161c336885f12ba14fc29e854110ba14cc21e842f042e0ef4270809d096e0e74227446b801a14fc29e81b703721e5400b86f487df14fc29e8441085e0cdc1bc43ab817e14fc29e843d086e0abc1bd84dc869b110421782a9052e0fba18fc0bf0a7e14f42a0885d087a10dc152829f03da0e343e884a1107d036e29f853d1016001405f82ab085e0a5c076878502f21c3c18f89811186036c47d431f8a7a14fc0bc870f101600142a1854108d6055c1d5853f0a7a150442e8217017e0034299843d086e0a9414f81ed0fa20d3418f88e1055e020426e43ab8a7a14fc0bc870f085e0a5c15580ed0f0a202c00280bf066623ac06d88b8869b14fc29e842f052e0aac076878503b6232c45580db81b60d321bcc341106d0d36078853f0a7a150442e83b9001a112c1a680bf0a6610f421b842f042e022c42683ab096e1384334866d0cde19ac32a862b0c4a17dc2c4842705d2027c1bc82af09bb0e3441f43ef8682068c29f853d106e00343e3847f0a7e14f441b87c7009e23121c2c62b0ae90df60dc835100d5030607680db0f0902fe05f8449093614fc29e854110ba150c29982ab086e0a7c060837d09ba03243aa83ef0e1e085c1de84e30cd219ac2b883850be211921c2c0f3000a003429f853d05520a7c37a801b03720d440ab838487df02fc1f780c089bb02fc060853f0a7a13741f7870e89bb00b40608005017e112424d853f0a7a150442e800d0a6603d410b83bd09c619a4335857109ba2fb437a44dd8a82030405f837d0a86005c232432b8a820caa1c2c06f005e062c3d540c1817e03041be82ef0a7e10f42a08437070a12b2060c53f0a7a150415582a5087a02a4387842f074a12bc1f880c103a21f9a1f8c5410a7a133a1bec541017e0cae2a18462817f0aac21b829f018a02fa17fc5470f2902fe29e853f0a8221740068441087a0df405f82ff1016112c1f840bf86fa14f429f87550a822174006843d086e001426e8217077a0cac225844d10161e5400b80bf0dea00b40dc83510f2e01fc1c2883e86570df41f8431d863a0cac41144dd8a7e14f4228c2ab087a0a9422843f18a7e14f421e8437070a0d2c41f437d8a7a14fc24d854110ba003429982ab087a0a94157837d10160fc4002831f042e1146052870e87e3003429f853d0a82217422588d9055610f415280a910fe0e46228870e86fb14f429f837d0fa21d542a0885d001a0aac21e82a5072202a438780bf07e201143c58795089a236443f8451812e23ea1f8c5410a7e0aec25643918a7e14f42a0885d07220e6e10a82170f2a0064387439185e2001424d853f0a7a150442e800d0a6610f421784dd0e1e0ef41c8844d0f2a005c37a81b906a2156c26f84b7074621341cd8823057620fc03f88d708a223521cdc0f307e200c403785770ae6179432a862d0b0e109c1cd809c8ab700341a881b90a7e14f42a0885d077a03cc334866f0cd618ac2b8858900de027c018807f10460aec41f43918a7e14f42a0885d09ba1c3c1de82f1000a03cc24d800d0a6610f421788d912da138c03f86690cde20fc335862b057618942c48823013a0d241f883910a1f0e9442644dd85e20014079849b0a7e14f42a0885d001a14cc00a80190dea1e540dc8351089a25b44ae845109ba19a4256866b057615c4411803100dd))) (q (q (ReplayFast.packedGroup 6 0x122c2f3403d86f2113c220842f067a10dc1ee843d0746040c2a0853f045a05ac1bb803d039e12bc06e83950bce0fbc4ba40dd81ba1eec12484fc807b150429f803d03a612ba01ec42f086e0f8421e83a30a82110419e8379089e0ddc01e84930dd60924235899309b6210a2a6c39d059d04ee013813a8a8f258c24589608987136c261450f8c961992085c10102151436325867889fb150429f899512fe264c4c484db109614044cc44f588d62652249c42f086e0f8421e83a30a86150429e818d01ba121c227882f105a20cc25c847d1329037606e84931331121e4b4848713391246248894689bb25744c1839512d9128619a833112c5124e21b842f07c20eaa248c93b072a24f2243c39512f50d06217844100920d044cc896308d60cc41d5446b92c60e544b94451888e2f542cc444f87aa0f6c48b44218a8214f428d84bd10ad107e2a1853f001a214427987fe8817150c29f800d09e220d21f7c501088e13ec5d386328773250c4b9891f16d2040c1b6802b0aa10eae29f853d105220ac278882485ff14fc29e82ff05f61ff427887fa8737198c324439187ae20921c6c6730b32041a1bbc5430a7a26544bb832f07aa0dda1bcc617133a25ec49383d717310dde5b187b885ff14fc29e82ff0ff10d3627e8b670ced0d161a2837712cd0d161a6834481bb150c29e80dd0f6d0dde4ad839911e50d361ca839d11ed0d164bb839712110cce31a836c86572e3408e431f8a36121a01ec5410a7a00f206ec82b08fa209a01ec0dd007a12ec25c87ac807b14f42a080dd007a12f43df431d8cea191a17fc84509e6211a17ec639088d0bee27b84f500290ba6173883309e620c2173c53f0a7a1fc43fa84f10fe50b8629f80b90fda13c43f542bb8f3213cc3d342ab914e0c6c4c84249890211fc006405182062e8a026c04d0dce0144374404d809a013c3ae41ed801a11fc3e04179902e2054237879a8277033402980030a9a15b2076c0f300fe084c04f40dd8f5e1f143de40db86ca073403c40c984c61452062c53b0921030629f8225095213aa05fc0fb019102f6127850c815310a42168326813b0f0420783570889006610b83bd084e1dcc04d40158a7e14f40f08755002a02fc29f853d087a10dc1c6883f003201fc22840198a7e14f405f843d002a10dc1c680bd107d005600c8015017e14fc29e854110ba0aac21e82a5013a238417b80a90e1e036c41f84a10fa207440c787e7119602243c24019802a14fc29e82ab087a0a9404e82f701521c3c06d883f00fe07843aa4015802a012429f853d0a82217400682ab088210f421b829f0182036c41f83b501ba112c226880b0f2a0bf400b8019000a11ac37a870f01ee0d4403682170ae619542c3809f00fe03143aa40dd91b214f429f80db107e02fc4c0837512d9036e05f80dc8183030404ec0bf087a10dc04e40c18a7a14fc2a0885d001a0304226879505e202fc155843d086e0a7c0bc838701da0314387883f00fe1d52060c2f110fe14fc29e82ab087a0a9446c80a9072100c62a18541171d0056018801501b6030417982ef017e14fc29e82ab087a10dc152829f03da02a418f838d0fa21c3c12488e08183036c0188015017e14fc29e854110ba003421e843705520a9414f81ed01821f44226879502c6056c178801902760e343878249810220fa06dc0310a7e14f42a0885d001a202c225832b018302fc4c0892f0a7e14f4152829f0a8d018e10a813c8063041400a80bf0a7e14f42a0885d001a0aac220843d086e0aa401886f500f2018c405844b0666036c04ec3870581018e05f853f0a7a150442e800d05e20bcc00b80db0f2a11344c04031802a02fc29f853d0a82217400682ab087a10dc14f8031013a03243aa806305e20bcc1c680db107e260447088a50106113401787d10f2a04343d54063855600c4031843d054a029400e409d800a00341a881b901ee0054162853f0a7a150442e802d00de15dc2b985e50caa18b42fc8587013a202c22583b905cd02760028015017e14fc29e854110ba003429982ab087a10dc217829705e20bcc1c6883f076a02f406d88c71302255422683770f2a109c00c870f042e030404e40db8a7e14f405f843d086e0e3441f80bd06ea0eac4a640bd91c209244694031802a02fc29f853d055610f421b82a501521c3c018802d017a202c06d887111c2001c3ca80ed05de0e34469883f04930dc446b40ed817e14fc29e854110ba0aa415285550a9e058206dc53f0a7a00b405e880b05560a9421e80a90e1e018c00a80bf0a822174006843703c21d5403f883f071a0bbc18e82fe817b14f429f82ab054a10f4054870f017e150442e800d00120ba444283ab10e100c629e853f05560a9421e80a90e1e041405f800d086e0a7c06482e10eaa01fc03e883f0fa20e3405e802f00621eac411810d05761e542d18248817b0abc29f853d0a82217400682a5052e21a4174800710161e5415d88970179005629f853d0556110421e82a9054a005403c86f501da02a438782e101b60d1417d82fc868b03b429e853f08820aa4155801500f21bd42a0885d001a202c2258345118621fc03288a0868b14f429f844105520aac00a80790dea0bee2a5834c85c3223c4388065115503b629f853d03c21d54016844105520aac00a80790dea150442e800d087a0a94054870f05c2) (ReplayFast.packedGroup 6 0x19dc2a1853f086e10bc1ee844f10a1019e03384268d7319dc2a1853f0d7201a442886df87aa25ba35cc677001a150c2a0853d086e10bc27889890a3626344b783dd0da62e1c5c884cf0cff0e3c1b6467785b6112c33f86b9091611bc21b842f07ba150429e897307aa1e9442b81690ced1ae601e8441085e262416a833f05ae0e3c35c8b87172219ac4b744c18a36130235cc1030d72067c4a046b98a8214f435c847d0dbd19fe22585410a7e10dc217867f09160f7442a868987aa25ca33fc44b0a8214fc21b842f12de0f741ea88548c1f183c23c467d8286044233cc1db021119de2a0853f10aa13cc400467582de041a339c193023519b631282b689db2f94276466b87aa0db2334c9770a3625ea333c9870a36260a332cb5b0239198e5d0851308b119760a181248cb70e5c2bd460d859618342f7465585ba2f6210fc21f0921194e1bf82ed05811946030805d0c9706fc03d46498a162f945e1446782ae0bcc233811105aa071c304464783e20472321c0e900c118f612c81bb055918ee48b8915055918e626d84588c6f071c24b45e38732178a31ac395059918ce1fa83268c630d6416a462f828a0492293cbb30a4d18b617285728c5717fc1864627844205822d1c5a30ad1119e0ab82f308cd189616d838f05ad188e26c84ac8c430bdc160454596f215142ff85848c3f087c243461d8266047230bc2ef057d161616d85848c1f19043c3460d96e20ad22c9c3690c2a18442ff8b710616164c15945458a8a0ad2305c5a9059d18261ac84968bf30c3c2fbc58d06d517ce2d482cc8be3122c22b45e795b60dd451445e586ea0da22ccc3d70b31178e0f880928bc30b6416b832d05b6163a2efc2f10581177617582d48bb704b408345d9865e0b3a08fc1f1023d175e188836f0585175618b87068b9f2f5c2b945c985b6171e1b782c08b07160c22345c389fe11e22dec141022516e61af80788b6f0ffc13180be8b6704fc09245858b0a0b522d7c31706e60ae22d6c135020d168e1c7832d05b1167e1eb82d505ae0cb41c78599861e16342b445978c32167a2c9c2db0b230cb416a457b86e615ea2c7c30b16e60ad22c5c6290d1d122627f848908e9162618b82b88b0b0cb418545838c320da22c0c58d061915ee1b48b95057115de18d830a8aeb0c2c5b982b28ae70c5c15a456d83b2042a2b4c3d706d9159e19882ce803303d400c417d8a6e05f2076c3b701d902f629b80bc8a2f088428b45638a822262271c53909c5138629c84e08a4b14d429245278a6a149a291c5350a45137e29c84de820f0404083410982020422037c0f700dd01ae07b806a813f03d404f409b81ea026a285c5370a15123e29d848e8ac318ac30640038bae000a2aec5d70b010d4e30f83528ab7187c2b445578caa170a2aac6550b71151e33585ce8a6319fc2ea452f8c961972296c64b0b1514ae325857a8a2b198c32145138cea18f2288c6750acd13f6339865a89eb19cc31d44478c6e111a213c62d084d13be313842689db188c21344eb8c42109a1a9c60f06a50a3e2f0828e89d3177c14740038aae000a06fc0f101bd038607880e080db03dc036411d8206047208dc1030235038e07880e289bb15045d640c98a7e03221bec0f706f912860808bcc879f14fc1e7407b81fe01ea03ac0ff00e901e607f807880ef03fc03b40c381f6030a074c0f901d1125e2a18496892b150c24a40a381fa028a052c0fd0149124e2a084ee8923150427644878a8213aa235c54109d1039e07c80e681d703e407544218a7a14c2205c53d0a5d0f8629e852c87bf14f429543b98a7e14521d1c53f0a250e4629f851081b703fc06d438d851e17741a6c66b0b590d1614784271776178a1a0c447071a18ba17fc5d9051d0ba614785e50bc50b9e0818b8a84930e541a641ed888e2d74324411980560c5c5bd40dd8d1216f201ec3e1007a03744b4896312ce146c4ad853d088210dc217833d07ba0f7c1ea88bf1066067c0f6403d81ba24ec081896912c6259c28d843d085e0e8c4ad853d088210dc19e83dd07aa211c4198421049200f40958118807b168c01e40dd87c20b9c21785410a7a10f45b08441085e0cf406e818f072103762178441067a0ba417f83b9065e0372173c2e7068a0bfa173c437085e0f7421e83a3132a0d0446240dd888210bc19e803d09262e7201ec2e7007a24ec2a780dc87bf25a44ad853d086e10bc1ee84a107aa20ca173c03d088210bc173833d0a8610dc217854f128624fc4a4894109160cbc20583e310590e460cf806086ef0cbc1a6c3d5172d0bfe220842f067a185c1a642e785ce0bfc220842f067a0cbc1a6c42f086e0f7c21e83a312f6121c1c8892685ff2664173c441087a10dc21783a305fe0cf41ee834d09ba179c173848b02d6003428d837687df2dd4187434d888210bc19e834c877310dc21783dd087a0e8c248834c85ff10dc21783dd087a0e8c2a1853f12e613d44c482ff07aa05a4420884508de1e821d5c19f02510d1621e842f0746110419e8345086e10bc1ee834d865e0eaa17dc51b06990ba627a83b885cf10dc21783dd08820cf419782e705f60ba201ec03d07c310f42a0853d099e10bc1d242e98a7e14f4174437989161e4201ec03d01bb258c4b3895d12d2151c28d800c807b10dc21783dd087a0e8c1bc844f007a0bfc20f84f509ba)) (q (ReplayFast.packedGroup 6 0x94408a453387aa17e2276c4ed0a1514761ea836a84a3094428e451f8002163a28ec1bd031d145e1fe80be8a0b045411081108a07054c08844cd82a6044a25ec1830de6088408a445182861142246c5ef09ea17c2232c3f503c11146088825902250ca60a28126864b0ca421a8324889f113c36386af08de1b22227c44f08e211b435a444f8d6611cc36d4445882a108212ac255007d110616f82b4887b025c008430f87aa0c3a21bc1010206001c109838d871a04da217c14d024910961b281cd092d0c3e18783f18b1a0db21f1c6d30dba13dc360405380020cd4187856b00a5094e0e18253031d022e21f843101fe03e407d80fd0202040c1f1891311a224ac4768ba5113602ec34d86a1012e022c066887b0d4622ec00e83a505a201721f1c43f054603fc07c80fb053a10e4153829501fa04041f88425085e0f8c467890f116a21e4066801d0d421a7405d807f0cf61a9c5f48040885f239c20f8872884b0fc407f80fb0202109447388e5119222b45d2842f112110961f880f901fa04041f188cf121e109445a441f81fe03f420f43e381f603fc5d280fd07e2107c1f1442f8176019434a43e381fe03f41f188cd10ee22c4449809700ca1a4a1f1c0fb01fa0f8c445886b115202ec04b869a87c703e407d80cd0d420f8c43380bb10dd0f8e07c80fd019a1a741f180971119109606680970d39107e0a1801a87e303fc07c83d287c703fc07c80cd00ca1a5a1e9c19f00b50ec607f80f900b50d861b084948707104c073435387b60c3a1a5cb5b16d60b3425e811c865707ac0eb4323883a108c21284f304d61922189c2290ac50b86132820517850ab62088281099a102a155c26107710aa61e8822b0ba50a960f481d6853f0f44052400d801a18f204ec00d01390a5e006851683c30034222418f801a0ab20bec25b178d038635c877e80d302b439f4015894a0dac30c865e801b003400a890c80b3103413b889e807b0cac15c40319742144c2f8401580b203840f0800d12f60034493802b07ae005433f83f0802b00f40348015001a185430885ff170a0c3418882e10dd601141a580311112060c4c385ad1271016601e800d087a10bc1d382d9065a249c4bd899d00560162070c1e1088210dc193818f001a0aac034892701c21ba40bcc7450ede02ac3f540e1801a249c034801512f60f5c0b4835281b31c443ad80b10eb102e6038801c80cf0e642c140598732166200ac991001b10dc21783e300b21b7c01e800d006201644a885430a82118c18982db08ca04ac033854b12621d043a885410a7e14f428d84470f0e005442b85ed170a114415b81090b22262a033c03d001a150c2a0846305e6119415482a502b201645bf817c80b3110421b803d001a00c419185430a82118c17982a9054a1194217829f02b2016406c83dd0e520f540c1835280b30c4c2208437007a00340188323085e01641ee817880b30a7c1898441086e00f40068031064602e428f851d0a861504231853f0a660aa414b83d307b613c440d881f08fa123423d87b3101a068c02c82d100921dc440980f101c20ec4033429f8626110421b803d001a00c419180b90a36152c14f854f126d02e633b80b886a7150c29f834b0f361e9c23687a2853f0d4c0068313088210dc01e8031064601a40bc854f0e1505e62a180b902f20a7c40a816508fa1ec21a9c101007a003401885430a82118c16d83d50b9e25321a5c16f0a8614fc5af81788627003401e803112a600344c485410a86118c18982db126615cc195c10117ad0c4e4c4803d001a00c42a1854108c60b6c2a589531286040c2e7430b82060caa0bec10512de0f5421b842f07ba00f4006803112a211041918543089214fc21e898b07060dc4407883b10720c6418980d902fa060c3cf400d807a14f421b842f07ba00344be896d07aa0c2c1a5854f0cce19dc36c8314869700344b683d5127e040c4b6803d062a2e4c188836f05860d2a185c97f001b00344c4800d06150c565b285ff170e2e443878308861710dc21783dd0d1225cc29f830b02021b5c499850116fe264a185c03d170e2d945c98b910bfe0dbc1b6838f05b20cb41848311062e0b0c4a9400d889e10dc21783dd061625bc245800d083e19a40ea874686170c2c21b842f07ba00f42a185410a7e14cc39a848b001a213c42886d30a36147428f85050a02140c5d08b87088e2e4c2898b91076a115c0f0821506da1d2c26f838f01e619bc33882d90c520ba41968315036a0d4a39ac437085e0f7439a87518a7a040c36c89410a361d062a7898c8e6b2e4c1b7873513160dd446e472992de0c5c4a6470f865a19fc16c46b9900602ac3a742e18d72264214fc53f0172205c27982e082f3150c29f817881b30aa4152829f052e036418d889d062e03621a0c16f06811146080849f08a20422386c3d706d51ab6015830e83db07b418f46638d5a198a33bc00d08da00522c8c1d906de12d2199c39906650b2625c82c8861700f416d859105b60b5c33b82db0e1a0c2c3008b9112f60e3c2b489268e1b264418882bf0d711bd622380290aa51bce0c1811086170c2c01589268dd70c440bd86b88dd30f5c4bd46b9862e256233bc2db0cee003437484f10d72150c03486d3088e180c184832d05aa00f235cc6e90d7211cc33b800d09e2150c21b842f07c6107c0b487a28dd3) (q (ReplayFast.packedGroup 6 0x38607c876501f609dc137805709921f4a04dc0fb00c61ce407c8765053a10e4123824f0f960eb435c407f81fa1c2407d873901fe1bb407c8765087e03bc1478bc30d962f9406c87e9062603143fb83ed076e01fc1a280d101350366365838507760d3a062c49b094e1ae41f9850a813f03fc37681b503721e2427787fe80c7026407f80f901de03ec06281790156090437380630836108c20e83b707660eec1de87770ef21db43be809f0182015c06c80e105d206d40dc875708be1dea070c43f01f2084c10787570ebe12ac18940d9887e0a8c07c86910d0a149425b84870936129c26f40c188620a54263840a813f03e407d826504d61d84264805680c703e40bc80ab01fe1b9c12080c5054603bc07d829d01821d5c00381b50426038402b82f90ef614ec1a8819104ca1d84264877d089a027c3cb806f00fa15c43af8bb9069a138c031849b0519027e10981b5000e03e407d829d054e00b401780bb01b2027c0c58587020a120c0314191842606d4003828f03220e1422540e1818a084c07f80f901561b9c0da8007048203bc22182a70a6a09ac0c8828f01760e1403783510769030607c8179015603fc37380c5013203bc07d829d08720fac25c828b0412085c10787610efa1d7c277877b06a2132402b80c1096e132c3bc84070a4a1a3c31480e1075b12a41d140c181f203ec05584c900ae03fc3738351048210fc15180ef0182124430f80e10efe112424d899b0a161a04341864f0c5214841d644c988620a54264840a897303e407d84b904d6148e02b850788620a5421044e1853a10e41dc44b982f202ac07f80f90dce110c15384b903720ed226fc50b0efd12e60bc80ab01de0fac12082ff0a5205e412080990469117e22182a708be2f121a7c009069e027c225c0bb00dd0fae07c853b0a721dec277877c876b125c3bd4191800e06d40c8809e82f310e414e80fb02f20ee43a7417981f203ec3908269018a090c1f5874d042e0ef429b80fb01fe1b9407c8721013210c40778443054e0a544c781790816015c20683b508922f143a581b90916149a1dac0f901f61c84206853701fe1b9407782f90e9606e41a882e9068a19c428384e285f3110c153849682f314dc07d80ff0dca03bc22184b702f21124270867105d206c40dc872f0c6e1d2a0bcc4b70132263c29b80fb01fe1b9421f80f901de110c21c82a7178a26143a581b9089611b4174874302f219c426f83b509360be43a443eb848614dc07c80fb0e4209a407f86e5018a026421f82a301de110c15384b900ae263c2af8bc50922124c4c2874b096e126c24581b90a461a2c3488be505d2142c10783eb0e6212ac3a4455f813203ec07f86e50036221c00480070e861184396401b81fe03f42af84610035157e07f80fd003912e62188295081603e407d8721018a026426487330112242a04cc431052a108404c43af81f203ec3b380ad0e7901a607c80fb00d10b2607c80fb01fa1bec05686fe85770df405d809a81c302ac1f9877e818b03e407d80fd0e0202ac37e409988720a741dc80ff01f203ec221805701c21abc3768099018a06c40dc82bb0c6e1ffa062c0fb0e7210e414e83b910060fcc12780f90eca103413b80fd0e1203fc376853501de110c15380c5051e0ba43488671175612dc1d787ff178a1124164880108b61fa41a783bb06890b2607d873908720a741dc880307e603e43b2840d01fa1c2407f86ed0a6a022c07784b9077a1fe431484e3069e0d1c28087e905921fc4168895e875f03bc174865901fa1c2407f86ed087e0a8c1a883ad068a11241de84911001031607c8765081a09dc07e870901fe1bb429a843f054603bc1098209042e083c3c487d310021f2c27787ff06a20314248869d096e132c3fb8bab0ff20ebc2c540c58892118406287e90cae0eec31444ef88860a9c22e8bc4813310e414e83b901f203ec02b80e10d5e1ce440183f3049e1d94206827701fa1c2407f86ed0a6a10c40778443054e125c3ff81b906a211ec3f8833d067e012435984ef09d60d142af859500da026407146b387660eec3fc82d10fd1038607c80fb09ee13cc07046af81f203ec278806980d21da2020c0ff01f60a74153804103151a9e449831b12351a8e1ca85e48beb1a5c2fa82ca8b230534093802108d2087414f42b785aa0b6416d838f056d15462c88a16893b15441b543b5876a127426f46a1882603a234ec2250956124a34dc1c500f50e06013800286ff0dfc1c081e08d2f040c001459980561662349c0290d251a5617882d68d270cd45bb46898bd62e442ce467f8832102a33dc1eb096519de0d0819b031d0d4e015832f0bb22dd41a9459d86e60daa295c52b0b3919a65cf86128ccf07ac089465f805600a445846498a02183a0c8c191026118f6218843907b918c65dc85708c1b020408445f1884213422a1c2210a85173e17982d48b2327bc0668a24875b06e41a880c487530eb421583a886d3085c26f418989ae13441cf8492830f061c0c4818e856f0da45ca82b6813b0b4404e82bf07ea0b0224cc4990c622f122c7c39706d115ce1ff8bc68ad70d6424a4563824e09f410c800c8a9f059c08743fb87f60ee22a5c287083203aa16fc2df0c19150e10c81268a8306740c7453f89e613dc36b453d879a0f24160409d813a103c16083bf03c109460c186f3097a) (ReplayFast.packedGroup 6 0x754578848b07c50d1627f8622817302e437a8a0081731e1c5b880b90f0e2dc418b8b6f056a00941a289dc81730c5c5b782b5004a02e44ee43e595620ed61da8b2312e211140818b3901c20f140e881f703fa0f9408a43b58892122c22283170116040c157809b076a0f6c59e8b2501c20f1424c81d103ee07f43638115030e0c921dac6c5076a1b4a1e2c08b07d10e7e0c184bd022a074c0f3867702d90b9618b802b0bc102e616d82e505aa0b5c20783a7078a02e44d9434585b60b9416b839f068a26ca243c38b163911e61eb802b062e0ae223bc373056e0cb421f445f882e0cfa22dc36d172a0ad222ac2d701a21352225c31705f1111618b802b0a890be62f686030b0a0ad20dcc5ed0c3206e215cc2f9057110fe1eb86ad0b1a16720a4c199033a0522159c2b30c4a0d9a21bc3ed13e5109e0b785c282330f5c08c40b78a5a02da211c593071e0b5c16c82db065a15d220ec3d70629106e0148544880f1e1c2c18b710cd90ac61b787870c8213d45c2848b0062115408482b109b2076423a84ff0969101626a8403850211121fbc39f05ad0fce01583d716f90a7e015829e87e30dd41b543ed862e0fb21f7c33107de159a183c397088e16a430c82cf06da0c1c5b7413b866204ea12ac25500850fb601583d70b020dc43864305860a017a1f5c41701d10fa605980bc87cf0dcc1b88a2087cb06040c7409586e602521e6c37306e2274a1dec3750b1d0eee2808b1a82170dec0ed810a876f136422c43b586ba125204ac37114c9021604a808487670494094821b02c50ebe0978678875b1234165427984f211da1b4c1db06ea0da21c5c3d700560c5c17c85ae8713165c33c4369810a14ac33c4251872e09421a7c3c501450d16038834486970f5c015849c868b02e4058c0b1003d0c9e097813513810c8e10083aa8627080426a42cf872e0b3a186c3970cd2163a182c05d050603a217cc62b0bd10b361cb82cc85d308e40c74043807e010c1fe8bc6808b00fc2dc804485c3089424942c9862e196a15dc50109f509e628a859a84af095c2b941fb84f204a20a4c18f03f6052409342a7940a0cbc4ff40a5843a0292151c28508410a7e1eb830c853b2f5c2d74021829a008214ac22909250a3e0158b6e851b07c402c428b872a160a135c44705fa17b45c982b9060a000a128c24f0c3615a2127c02b0005085e17982d6841f0f5c0158b7a83730ae4182836a83470e2c2198388807b0c5c01e410b82022e1c17e803d0a5e168425284730215064634b82fc82f3040c0afc3d517250576015859e827f03dc21b413d847a0b8207ec27904a103be0808b86815b0d5405640ed833a0492070c1990b6503660af82a102b9035e1de836881ab09fc35040d3850e19fa068c3cd06250326115829e818b0ffc06440c18696116205ec1270252050409f8540816708dc0f381d68163089c05240af84c20fdc1dc40ad86ae0afa04fc2370ced026e1f3842907c902661ba8b9280ff04840d1406981fe03e43ba86f100961ee202cc51b0989006e1a8806c80130024492800900b2006c218829d08720a541dc807f084201a440b84f7104501fe21882950fda1084034c60709e213cc3f5406389ca118a02cc009124a10e414e83b90886016407d832701fe00fc0b78009174a243c04584470f0e18645c2856d05460a74153829509660dbc28e863a80b303ec2218439064e03fc01f816f0012246c5d2890f00362484492850108f219142d084a11199015e1f8830c803703fc07d83110d4e011c5d280408033063402d4009803603ec00c8009016603fc07c80b10dc20be43918351037214ec07e86f701320a74221843900b20e8c39383e90486141c02b826b131e11b438d8063076e0eec38e84d30e31018e07c80fd01f61bdc21f80ef09d60d143438209042e149438a8725096e187a02cc01b01f6006400480b301fe03e405886e105f21c8c1a881b90a7603f437b809901de126c270872707d2090c28586830c520edc1d983bd0e3a1c7c39284ab01821c4c02b820f0645006e00c80fb01f210c414a84030842015a004c01901f203ec0048717015e022c5b7400988720a741dc80ff01f6006405686e305f21cec1a881b901f2141c02b853500b21014164809901de01a41f4898f132e122c4c28009075e085c1de83450c52142433784e2801303fc07d86e30036221c00480070e6e1184395405981f603e413b85228033018c22182a70032125c3ff401981fa018c38480591002027c07d873901fe1bb407c876501de0a7421c801907721ae200cc1b9077a085c127801901ae0354068828f070a1b2c15d4019849e0fcc1a881b9077a085c1a2842701a6033c2b7837d0176006202cc09f00c603f438480fb0e7203fc37680f90eca026421f82a301de0a7421c809b00fe084c104820f0f121f4c3e584ef09921ffc02b8351081a02f41d1848706261ae425b87e907e60eec02c40bd81fa1c2407d873901f21d94077849b095612a43fb86b907da0edc276409f8132219203fc06301c2026c04f80fd0e1203ec39c80ff0dda03e43b28099087e0a8c077829d08720a9c1478bc302620e1436580d917ca0d343f4807f0f12001c07687f7018a0e8c24986b90892116c1f980bd027a1ffc082835108de01bc3cc802d031501fe03180e10136027c07f86ed013213bc03f83510ffd))))) (q (q (q (ReplayFast.packedGroup 6 0xbc0ba85b5176a16545e180df040e02ac35e8345839e1afa19cc24d0496084e36b85730d4901be0808103000e084c09f8137048a08fc2d586bb0d7e172c0e781f30d7900fe21481bf0d3207043698351037a06ec14d806f178e00fa037c42b08521ac435582a10536069408080bf0d4a00bc12581750b760e140378005000e174c34f406b88520a6c5e3404f868e06940808103009e09d424081970b8a155c1c285610d1a01ac19c8409005e0e54358817f14190d0611c840a861b0f5427c429f8ad2163414f430185820afc1df8464836b00a41f7413f836a04fa00fc071003d0b261b98a2a85730534093415782ae044a15bc10302022a1a0aec48b02ba114a0d1c35d03450abe23481a38396125a0ccc0bb148d046627284ac8127024c1578119142a28e45158a3302770e5c1bb411982320abc09d828f0206294450c835314a904ee15b8119055e026c1008323034604a41b8818d02d606640ce800903ae150c0c780b303d229141f38a69086e040409d4119855e0adc0498a5d0232040c0808a4b061a28f2157c2b7055e0ae41b983010206000408082c9061a2b3c564832f0a650c3610083c485932ad41648a7286030c1c1a042af856e0dcc15c81a3087e11e41a5832f02062cfa0d1c09b055e0804191812902d606640ce800903ae03942a1818f03d2096c0d183d70eee1fdc055874885730dcc049830115d62b941ea8317053a000415c430186e6024c180834b020611e4598430186e6026c15b80930402049c094812b02d606640ce800903ae07642a1818f01660c040808487163d0c0617e8b930b420f640848bb0856f024c1d482b707da0dec04d809307e6101458642b781260ea415b83730136024c1d4834507160e7c1cc857b0b060c3418086d0868b0dcc04d809307520e041ca834486f7297c1bd8a36880b2ba418383d5072e1b421f9c37307e60e5c1a243f386e6024c23c8b4a87db024c5508a2315062aa4197843e856f0adc51c83e39456092451942b781360f8c1cc82b707ae1b421f1ca1b143e0e541978598873f0e6404d8aeb07aa1b44033438b950a29e453f8249865e09221c0c37307020e641a2438186e6024c23c8a9e86f729c45378353872e0d4a1a2c3d70da20d2a1a0c15f150909e608181011555024e0498477016d024e13c803d14da28745358a3107b20e641b686130c2a186c2be85ff0126290408082b681270e6401e8a31068227c406683810bc6024c52781ef07890d0601e8a3111b60e7c4e88319053d09e605b8477016e00f450e8a6714da0f6401582d104f21a5c527427984020eac09489f1031a03340298380816f00f4518891b16020dcc1ea836b0c222e1413c8029004a280c4ef839f156a0e2c05b8ac6862b07fc1954279807a28c413c8b0085e7072403c42e588220f7a168c3d70c3618142d186ac856f0f5c1994091812e0242159c3d70bee0a7a158c12b0de50a361b88b9284f30dcc15b83d5065a17e2083c279020d05761a28474828b104421040b7875608440cf81d50256025633a816c807b02540ae82b105a2051404a8101062e2bc41598ac3007a111c5c3837b0bda143c57982b5016e0b6c16a82d7071e2bdc57680b9051a2bd2159c2b10566280404a8101033e0eac108812b03aa0d040b642d194f60ac61728145856228b40a28a3885670c5c04a810108350ac604a815d820211120a2c3d5028902de080812f0561009e01380cd016e2e6a0a2c317028a0cb418485fb0c022dc45c882b50c4a0db20a2c2d505b20b6c1c7845a817302e427282d1080a133a05cc4e500c611a40e5860880b32e1c2878058812b02e41f1815d05ca107c07082f3028a126404d8095147228bc1ea8a3309161b4c18a4095862e0f5c1f683f30bf618045b8864117220acc1b7841d134618b404a4315862e111c18a85ed07aa18b44d2441f862e289c01583ed07e6108c52985fb06de190420e4403804a2762179c41f08050b961b982e482bb0bcc0ae8a4285e7057417942e5862e16bc2f684230002111a0aec15d144a057405c8abd0b5e0f54344415d85ca02e421389ef062e0fcc0ae83350c060b6c28f8446884f0b941f180b914760c5c01583ed02ba08441d58423148a074410081f706de12c423084dc856f0dcc15b43e381720f8c1c58317020628e41ea831487c7040c1f180b8883b07ac33d842702290e2e081838a880f060c08a43e989ca133a1f1c31708390e2e1b9840685e702e42d785eb172216741ea8b2a85cb0e2c05cc2e5145a0bcc17280b907c62984222808b07d229321f1c2e5147d0bce1f18a2d05cb0b9405c82f315122a8c0a28a9285e70b94081844514f50b9617980b905c905160a282ac88cf1394228c115015f12c405784ae85cb0b94228810315da24541f48ac288a30b9418b8545005200944ee8a01122a0e7a172c4450206022c172848d08ce0fa44e0809708a22cf2246c10301162cdc2468403055a025c0a08b53013602841ed869e891b25ac59b840313850bce55880b916420f8c58882f3137e025c1728445164a114604d83db069e1a7a179c2f30b21100e228865d028619f40938113037609f42a1818e87d318bc0a281130ac604421f2c4d5099e100c16c43e3820611121dac3db17610ab608981d1024d02e61da83e5089202e40818001062e2b0c2f080e109320f141568af70136) (ReplayFast.packedGroup 6 0x6a40d681ab0d561b4c34c815506ca2f12016c23904e209bc36c86a90027106421040078472040c07581f30d52023407484130da10006003802d016600b435e800700260004019808b020600bc35f8265006e078c0c78283050a1aa436c80f10a6a01ac34f82090112014c0f9406b8a6a03c435e86bf04ca040c06486d5041612ec0fa80538b9a172c29882ff00d6090c1094037805a075c017c007000200cc045823902ca063c0f1810f0282089c34f8033011608e40c78007000205940f1810f02a61aec358810301fa01d434c80c30d4a00bc03e89ce805b00cc000827d0116001c016818f006b078c10d854e805b09f40f3807f0a9d001e03b8101000e27dc003810113f21aa445b8103141622cc01b8013000200cc04580cf005a063c10181f70d7a022434f822b0446089c36a86bb0d5600d411e82450d7e059435840358202040c2748bc30262120c5d785470272077c26d81f4805b001c08089f90d52040c50582370d7e02ac352825f04c61ac436b8a0d005a0a7c04783990d7a0804508402d820211cc5074007806e00040c6803301160404003802d03ee08040c782370d7e00d412e83e10db214fc5958a8d00a6033455e4035806600dc0458007005a07dc0c7800102421aac10080130d76083407282370d7e08ec08086a901e209a401a8bc30a6201ac11a86a504c60f8429f86d8806b244406688e8805b00dc00980010066022c08086bd00ee1aa4078826f006a08dc0b2818f0d62080c07585d10b9a172c2418555175e01bc35d824505fe05d40ee8911005a02ec06f406f840609bc080810304460894110869f0daa1aac0448539026e04e40378005089a1a6406d86d2806b001c03b8037002600cc04580bf031e00d409340bf8d7e1aa435e8101017e1b640eb825b0d4a1084055841114e6023c36840bf84761afc354826f01e2040c29a80bf0d76081409e81310a62151c11980cd03e502fe35f86a90202096c12e86a50a7e02ac55e4077806e0392027c1991579012e080810303f22a1c1cc8b18807f0ffc1d140378002040408182390506067414286bf0d5209e436c80ab0d4a031429f8b1a806b04041488299044e088434f86bb01ca1aa42a8807d01021a9436783f9178d004e009869903621ac40b3800080270004019808b020600d436981b3036e1ac43558037030204340c186bb00ee01d421a842d0026054c0a1869f01ce063c05f86a904fa1a9435e807d0112286201bc00102ca022c0038121033a0a5c0eb40078202040c5058001150e09e406686a905060392000c6b7000206b40d586d3006a1a62000c6b7006e00cc04581010206000434c803f0d52012c0ca85c1069a151c02782370472063c10180eb0d7a086c10e86ab0d3e001c09b40eb8406040c0f981f5011e022425b86d10d3e08ac36a84bb0db210441a0404f8d6e040c01b80010d3200fc354804b032a16fc29880dd01ee00cc04586bf00d61a9407180c50dae14dc12182ff0406013c0c740e384be05b2027c6b7006e00fc354810300021a6402581950b7e14c435f806b0d4a037407b804f0d7a1afc06286d70a6e090c05ac2ff0416082436a80c90d3d013e35f86b7006e000434c803f0d52012c081828103fa1b644fd8a130156038c29f403f8d6e00dc081854b0db200fc0cb847d09021b4c366835908bd00fe01f827f01c900fe2ab868d0a961b6435e80e70706105c36886cd097e1204204403784ea09cc36c854b0d51000601b86b7020600040cb4035806600d201bc033006e1ada000c6b70066000401bc04f0da600d61b284968003037432685bf176a00cc000803500ee00ec01b81850d8a1a9421286d301ba19342df8531011614ec1a4848f08da1b5c1c883b90852039c354803f05d21afc035c0ab048208ca01fc0f30406079417f82470d7500d621a834306be0d9436286d3091e11b415586d6800300cc04581010d6205b411682370472063c000807700ea10d41af83650a060ee42278b2680030404000802d097a05d455b8b2b049a092c1c980b480670a4c0d2829b007e00cc34c81cd038a0724355806b006a039435440358d621adc080810301e209cc0cb85bf006a2ed40168175049a092c36b80e3818a1a92035c0330d320734369803f0d6e013e23e847f0db21b341ad8415067d00d6369853b0d6204042df80dd176a013c352824b05fe05d40bb820d042a00d423786bb0daa1b1436b84a9079d013e3588101017e0ff41ff86d7089e09340bb4033807e1adc14d81a5020601ac35581c303961ac4369804f0d52012c13981950b8a0e141be802d005e00cc35285170d8901ae14980e5025600fc35b810102061aa4025806b024a282a005c00700161a7a035c12b02fe0442032c20d05fd013e01f86b70526152c07586d90802105c209806b0d9a1b4402786a4807f0a4c01f806508421b6206fc0c30d490196149803f037606fc34c81bd0d560704369853b01d61aa413b86b100ca037c34f8089027e1af4122823f068a1aea06fc1bb037e1a640de86ab03821b4c29d80f70d620a8414d81a50672002c053821501921b52053c10102060e32005c0050016029c3614065881a09dc34c80f70d620a6c0d2810102060ce406f86bb041a0bfc274859509061554071813700ca05d206fc29b0d62069434c833901be1a9402180c281bf103413b80f70202)) (q (ReplayFast.packedGroup 6 0x21a034c4c30a1e029a026c0ff01f20134034400180020a2a087c00104d501660008058820700040c841018002057a07ec001051d019e000806681ef000414640f580020cca079c001060d03c6000865481d7000410740e780020d2a072c001049d038e000825081bf000414e40998002026206ec0010c91036e000860e81ab00045b740d380021a4a067c001172503360008b768063000401840c38002160a05fc00103d902f600082fa8177000438340b580021752059c0010a9102ae00082fc814f00045c340a580021e1a04fc00116c9022e0008446811300045d040038002000a043c00116f501fe07f80f900b9009e000802680fb00042a940778386058203ac53d01a20bbc170811280df0bc4177816080db0f2c051406b87ea0e1a032c40f074d015629e849080a7080409381bd0251013e1e580a4800b134400283c305c1012e0e4807a809301245a483db15c101261eb83d515d500fe0c1816c806f05fc01ac14f022100b601683d707b62d1a016cadf07aa2b4a000c101000200b4017c3b5157a0f54558402d805e00b4019c1e30b7900be00d802d011603840c781fd017900b600081030017002c59e83db1585002e1ea83d7159d001e0f5810e800b080426b40018136001c00280010016078c10d811280030004002801b000e022c01a8676803706040f381148017002c35f8001000a001c04581030d6e05b40bf81810306063c13f828103fa1aa436c80610186182435286d3015611f456440158392004e02d83eb00bd002e0ea8006800b001c000808b0202040c01780050472002c04f801503f22c62005c007000a073c35d8239046e00bc000804901160404081801b03f2063c0d2802d0d62091458980130da607340e5800b0d55004e23784710dae0fec362400b8d321adc35d8101020624b4494820d0016029c13a805b00261b62016c1a5011604040818253038a071c35586990da608340058351026e01b41c285b08037001411c802f0202040c00a8b18800b00bc003810102062c54002828103fe00ca002c001005e001c08081030036066c13c8b1101262c3c002821b02b2056c37782f705820c441b782b2800b040c017810100022c440498b0f14760adc13c801b000e022c3558005005a19dc0fc821d00961a7c36880970752031c4de402d805e0404081825f006d001601686bb041a0404017810314760adc13c86bf047a24b449480070d6206bc58d801504622c6405381f9000a025c050869e805b006c01780070002022c0808103043219dc0f4802c80371afc0008101020600bc4968929000e012404586b702da099c00a8b1903f200fc35581a9032a171406e8385009e1aec12c818f038a071c34c86d30016006a027c23d00c900fe003802f0206040400a8b1903f205b404581c3031e09e451d80e3006f061435280bb13c500be00380010116040419181fd03ee067c1f086d9005e1afc0b682110386063c0718261030a1a9429f89e50202013a017c001033e001c0fb81fd0646022c0808237031e00bc5458b29006e035402d81c9042100de08086d107322c8a017c00703fa07dc0458237031e0004191819f07c21b6435b848108fa1b3436981cd07d60f4a003c001075600bc00381d7047200dc00ac4b70206040458d8b1507c2005201bc6bd006e1adc13680070d7608140008049020607d42e88557032a069c0b486b0806f001c0b581d680672c6458d80158a361b62003c02f0d7a000408081030066067c494892d000e1afc1328b11006e088400a86aa806f1af4019802f02060404000819f125224b4003808b0cee0a94016c25d162e2c4c1dd86d6802b04040818001033e24b40ec822303ca1a7c58b8a3b06ea00541b582430c2204fc2bc8699010e015435480ab04f1001e000808b046e00b404f81650406088c0f282210d621a7c3558007035e172c17f824d04961b5c01f86a4806700041d58001005e00cc11086b7006e06940d381ab02b21ac434c825900e2062a01bc101005e040c4968929000200cc11086bd0d6e09b402481950b8a03741c280b5005e0004024808b0202040c11d80370472094c0c786b10396072458986d30d3205cc1be4037820604040178b1b0d7e08bc55540338d7a1adc13680490202040c35581a9040e06542e0834d0a8e04dc0f98123006e088c0194037800a040408180a1006728ec04b869e805f1af4000804901160404081802f03ce078c0f586770d6e09b401981950b8216fc1a68547176a00dc3558207026e04e40f981f5000a112425b80a108d61a7c36a808900a500de000808b03ce078c33b86b7006607ac080810d0d6205b411c818f0722072c36b86d3049a11bc0bb40338352069c355810d0d6100be35e80010092022c05981d7047200b4019869f006e170401786b70cee0594113810e805f022c0818195005e06940c7403780661a7c35e81d7005a1aec10281030a8e07d425b8037045603ac36a80538d5212ec06986d8806f075c019869f047202cc045818f02fe043c0a780a080671af40eb802d04721aec10280b300020124045810301ea00cc33b818f0d6e06940bf81950d62043c06e824503960bfc29d86d280671af40eb802d0d76081400080490202001c2e885cd0aae2ebc01786b702ca1ac40878245045207740ef86d500fa127c35282570dad00be1508103032a) (ReplayFast.packedGroup 6 0x3c4101801f018e009c05581f50b4207c40d84027807208141ea80a71722009c0448b5b15c604bc3238a78807302245ad817b01b200e44da812f0c8e269a01cc0ab0b4202245ad812d03ea176c3238109142a07bc0b78a8503b204040eb836f03b6020c04084b10586095401c82a90df1009e1ca80270349080e00f80c701e2053c0538b9104060814080866b06de0e5431089b0840b04dc575420381122d6c0968647026e29e20d9caed15e602ac09781b2838b26d44db83af134106c653e8a81075e2852063c01f01e206c40a78ae101122dac57880c714f506ce2d08679145903c600f8abd1562026c07883d503662acc0bd89ab01b204cc55a81c506f22ada0d9caaf04922ada0c7cab901322892078cabd156e09240a78aae816f02ac2d08679146d007e00f8add15be2ab455f80b701e22b540538b910366029409780a7172213d408f82db08ae2b642458ad681e32b7c56e80ab014e15645c8818f135e03c40d9c14915a1063e096864714ed02de569801f803e02dc101415b8016029c5c8859d144d02de00f80b702b6036a0b8c36f0201056e1ea80a7172216741f14149872a19aa05bc0b7003d047e06f82d681e3085c06fc38f0cd5036e58080df1471021e1ca81b2803f007c57a404b85ba056c078401f9586047c0f78ab115ee063c0fa89b30116180c0528b7101121984055855902922b8408e812b15de0c5c02082b514020b6c00f89dd0096021c0b882c701b613c4262411f823e2ac40d8caed025e02ac2ac864714f5047e57b80ab01120294045855916d62dc4301814915c22bbc18b8441008226cc5008ae114f60ea41ce81f10a9a047c3eb832d031a2e041924149814a2dc45778317056a0b6c044866101160b5416b844b071e00a4500833b15e205240d8418f831e2bb2087c371021d042e579810b1459080e0878373146d07ee55a80df1449063e097830a82c3058415f416382c6150c114818f03ad062e268818b054604a209bc395026d07e60c7816c83ef0e5c06141ab85ae06ac1d0800882b313940ac84690522086c0c585f083eb04b418541f382a6135a0f6ca25005e026205ac335016900761e583c7003902c6058801c83d310541ef41e58662281a0f0c42908560e1a0efc43508760e1c17582bd06aa17720eecb5516ae122c5a8407b860a01ec32582930c85076e1b781d90106020425884b3055216dc37c41378186172409b41b5872e06d20eac13308ad01ae160806b057d05ce0e18172839f0b342e4858e839b00ac01489cc83970f041d2401585260052063c32f0a99021634a838f06ea076c2f281cb0c2204ac2bc8085018d072e33c85970bc9071e17683f6809f013c05541c586c215ac16a41c187120fc20dfc31b01d506ee1ba80c2836f039416841b387aa04e20d1c4690346118a0d8c2af08c5069e18b8589056a0dbc16d81a681830b8c0998513018106be13f80e882f71a5417881ab02f60b520d5c0ad0bb900161008004835308840d4418b89aa1044268413180ae03fc0a8811080c70afc098806309ca10b4157405d80c201740c581ab0c95062e0c58650835b024c52c413982720db20d5c35f057d057e0af81ab166a0e5c59d41ab87320e7459741a983862ef20d3c1190912018a0d2c5f30115066e0f281e900ad02ee0bd82d680630b6c018404b804a0c6405d403b8076012c1b182be83270cdc33981930b4a0e6c242414f85de053a0ccc3d1045612420cbc42d08760e92043c025010d065601280d483230cec17582d282b313940318469039605620c7c4d509a209ec0a2418b86ae0d8c02e41318582018c1ae813082cb022c19b860a829f0b5c16a814f02f5019616b806505a900360068285006610840a283e1085608041898329092607ac08a400d850a00cc0b2800d03ae08041f04187805201f20bdc40f0011038e10b862102f6173c1df83f5081e053c071402185ee00843104177814e143415d416185aa0b5c1aa809c80b7016c0b0806082eb0c5c07840dd863603720b9c22900ad059e01480cc80770d7c01d40f983f603e2083c1710636122c0834137826e18d20b0c35b0095057e5488a97072a2a4a0adc08916d6040c18182ca8143088c050415388320a1c210414f86aa0bd415f414989b213020a1c3d5019900260048300828300240a4413180120dfa07fc009030d03ee0048676813b002404e40f98012094a006c0090019038e00481e080af00240c7404f8052000a026c3d500ad008615c804f004100ee01d869a80830cc45e840278b920d9a004c0410862110c004822d02d60ec432f833f009a009c46080e3117a000c168404d924a245402688b0817304dc16740278082009c05c8978804f01041eb802681730f6c013407f873204c2004c63d00110136218843907aa0f740264047872e04c2020c07f062203fc07d804711fa010418d8140808f01fc18880ff01f6011c448831b11f901fe03f814f121501fe03f88ad0862110c19f843108720f74004816b009901fe47e8143120a03fc07c890b029e01fc02e805b12020cb40c683090bfa0c7418f8bc1120e02e447c414f87b623920a1c8f511920dd407388e482832e94448413f804a15da09ec13d023501fe2188443067a01fa09ec07d0b4d04e65c880a6826f2dac044413182460db2059c6650165049617782c08247000c30d41218636))) (q (q (ReplayFast.packedGroup 6 0x482029c201024e04a4029819d02d6075c2a1819b0312051422a40118256004202cc32f027d013e216843b074e0642025c1230779009e17b86ef004e068c273806a8047008c09982e30d2e17d409e863f08fe0752020c19513d1003e015800e807b0b940f482d88073044c03b8114802b06f400a4031804a0732017c0fd000100a607585d701cd009e17b806280430634028401f87ae00ac19780cc803b00ac081401785c60752008c2db0c71003e01289e08003003c00880010402005c0948127031606740a0816b054a075c14a80050856108200bc20100a6058c09340018002003c0088201031600742738201024e034403540118042007c000800f002208441d5819f03fa005400983b3002e01c403982bf0c660b02010c01f001e00040108029009e009a014cb0d160a2bd40178a06804f28244fa803114010086108819f02f600541d9401f8002053c00f8011804e00445038b0515062bd41cb8164802302245b58021160e2bc453f80111409008619780210bb1009e574804915c227fc014807f14f100862a6839514f5007e0078001004208441d5814b028e067c0fe8057002608dc0b6818500750076272818a8003003c000803d005a0c8c56c80d313f9000600e801f00022b741ca802d027100060078001161a0f5401c8aff02ea009c57d4039940e07940b34001872a022c000861906e6021a00fc01d003e00e45688aeb0592040201cc01d001e00f456e802d15be010401489fd033e084456c812b007101060a1808b065a186406f82d8807b024c00e4039817a02941168b85012900c61ea80f4805f0f54069401f803a07ec556401d803a2b4c007832315e2280400f8aee803b00745698aed15de05d401e8ae0803f00a405a401d801e007457a8ad315c22bdc04585ed0c062bbc18b84410082007c4d94027862e067c582842f065e0b7c4dc401f829a10bc108818d054e02fc502401d801e2bd45698af715de0c5c578808b0bda0be415a802905b6280416b83ab071e07bc02c400f803e003c5678027003a00bc01c8031159d00e656283d5158e2b2405280cf09ea19041b782c105860b6c188815c805f2b3c017803195960f54040402f959e02dc5554027801e00740ad8abe803b003c561401187aa06d2007c00f0062007c00e8027002200e40978089014e0c2c2898b9103de00bc080866b06de0e3c160804b09a900be5758a85011e2c1a008cae301e629f2007c03102f6007c00e802700620364017800f00da00440528b85038a029c5c880a5170a04bc0fa80b9036219ac079808d14560da45734011802226c407989a68023004416d82e3058205c4575406d95c626d40968a2f01362bf41ea8a7d072e025c3c7834f0e05003e25b8ab3155e26ac0f6813305c6003a017c02f00da04bc04d8083011202945ad8513170a07142d681ab02de0b6c1db8084810704bc0d581c705b6028c00889bb13420f5405281010e062e143064011893604bc25b800f8112022c06a85110a26061c0128011001e115c22c80d70c620df2036c9b5025a026c57e83d500da2be404c8a2e80db26d453e806d145d00be55989ab0266026c017818f135629cc512806d812e1c0c15480a100da12c200ec02700622ac40418aed15c204bc57780c715e22b84097848b020e03140c989dd05b6280403882c1003a02c2063c9b305c62bc4062c32f0759020e0188027156206cc0bd8aed01b20c9c5788a7b02f626cc516809715da2bbc245810713ba194c051870506c2125419082be804f009c0188083014e2e440a780b907aa19ac062839715ce026451540c59502026450a40b995d628e454283bd1615021e3358a388107007c0188027010600e405c80a701e62e442868087150902e657580b781de2e442868086811f0cbc05c403980722aba041c0e305de0562013c01f0062053c0418af715c22bcc04480a516d613f4577850115e20cbc16582db05820afc1b780270345020e5588ae1145a29ec578832f00c60b6c17b82cb136617bc09685650879012e16d83b68063012c018809b003e020c556802d15be2b540538b9101122d6c53b82e70cd607bc046808f071e135c26a815301921c02041c0930061012e018801f009600b405b808315b502de05b8ade81070264514404b8062007c062804b07aa022c30c859d0105031606d80b78116027c30c8ba7010f0404335836f071e04641f484ff0a320c32042c11b023a06340f781f8810703dc51a404b821e2c2a01ccabd156e04ec539403195a600e45768aef007a00c201cc01f15622bbc04580a50bda19040d3810a8063012c570402789b2128a00fc01f004e00e45618031159d020604c8a2680632b340538b9100620524560403195562b140538b91034a26b409a8ac7158a2b2408080310b8d00e60138acd003e2b0c5678039010e2b0201cc2ef014e2e4408f4027804e2c3455d801f00722c240408afb025e02da040caf5010a0f5409681c1146d00e65868af501360f5401c8afb146e04bc08080ab06de168408481d90106020425884b30332031437e4085937218841b781788073053c57480f31505009e06380f1003e080c01380390156029c2d08559172202140978647036102165178ae30d462be201cc0f10406007c06380270072021405580a70b422e440d281c4810b26ec585808514710696178811e8073) (ReplayFast.packedGroup 5 0x1c203801b0cce021c095805704720cac0f7827f04fa02cc02d80308013000c00481eb006e023408a8181015e015c0478239062a1242004c117000607ac08a8113007208a4057400380060024046800e8007000c04980188013000c00b8019011603540ca83cd0371000e001808d0012003e379801b025600d411c8021007d00260018009005a022c055801501ca2b4a004c07f011a006c07d817b010a004c00480610196022c30c80890afa006400780d4803302ac06a802501ca2772004c009002601840d781f2802f006c0c18407097a1bcc02181c900ae08e401f81a1008a01e421a817c8007005c001802d0116005603e80cf0056179a001c1170006060c3798407097a006c050806b00ed000e0018111022a141409581e7002a054402b8021047205b200ac003022a044408b8014802702b419e400382fe0604001808700ae0064001806b0d3601bc042833d01aa017c0184003822e000c0098112800706040bf81e300ae000c00cc1a100fd000e0e88085030205fc0f180570472025400c80ab0116157430c80030062016401e82890196003e01480830bc6003a00cc085012a002400c80490052018a00cc06d026e13540114017802e2d145a18b47008200640c682b100a1006601f822d005a05da00bc0170032021c035808100de017200cc117003202842034019822e02140278113022a00e4095803b052203a403f801900a101c60b481d6809f045c0278111002b189c00a807e80bb01cc06a404f82de01c404b8133035202540428017015602942ac84f50c3a07bc06a803100b201cc027807b01760b6c0ea866303ba136c0f88aa480b3134426a8153001201740ef809c802f005c043806b00b2020620386f30306079c03bc1310472010c01f81a105e5016600b805900d710ec17a806a80b30214162833d00f6020200bc117002e101c0898115002700e4095803b052201440c680d5002600c200bc2c5022e02540508085013e029404485ff09ea074c0e8805900ee189c088816f0012135400b8097812e27b200bc0c103ba005a004c19703960022050c1e70de6060c31381c9008501664cf89c700b2271204bcb4f16a603745a640958a7a0b82032c46708c20192047c43307920ee433d408d83c61332043c1e302aa044a037c1df024a18cc30b40558452053c03781ab00a9020e5408a1501062a12042c1e101520b0a003c17f02a2001a031c9db00c62b9201ac05701fe00d2041c3d507e10206018810280ff02ac018800280ef05fc08881bd02d9008e54189d715522a9c01189a880e700944f54071938a267c4e480dd139501b604480a717222dac0e74063804a)) (q (ReplayFast.packedGroup 4 0x199c08a84070016026c0388007015e023c0b9801303fe0a0410f806508ba0ea40af804710820c3c423847b1665001e002800d03d6101c0048acf13ce06fc5a04005800a024c00380fd15b5001e049800f000a296c5148007027606dc52b400f801e000c1ba80e70001003e0068011000a024c5248abf01320f64596400580520012006c02f01c200cc00d8057047207f40ce80ed03ae04340b64005800a1124006800f002e01b4573401780a6004400ac0030001003e002800d146a2c241cc806d014e022c0618ae70afe156c1b782c10bbe0b6c4db843d012204ac09981ef024e0042006c00500da00340078ae9002a28aa007c00f06ea0264061839907aa2c32007ca37003202240f88513144e003c017400d814e005c5c88a2b001a037c51c401786ea0264061838f009200360d583e500ea0002002c021000a28bc1ba810115f90016010800d029e001451b8ae906ea07da002c14f0002009c0018005002e289c56080130095008657c814f16062b9c09d8b0a801b003457c814f026e2b9a006c399037628bc0a78137145500160068201000900661cc8068802b0dd403340138056100a008c0fd159500360198201024e075c07c8114800b0ca40f58005001a04a2007c16100220ab2004c003005d001e0d68a628007000c0f5800902ae) (q (ReplayFast.packedGroup 2 0x2003c007000a007453d4007800a00345498093151e00a453a4003805e000c002800d152a001c0498a8f143229d400d83d70056026400881eb0cce114408a840703862a640b989d500aa0c6c038804d03fe057a003c005001a2a4c0018a88800b03f4002800d002a2b0a002c02f00120014006801b03d6) (ReplayFast.packedGroup 1 0x280070126000c0008a771536007c54e4001800e00a40004003800e06dc000c003020a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19104 : (runProg 6 (evenMask 217) (s19104,get4 s19104 0) p19104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h67 h73 h74 h85 h89 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s19104 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z5744,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u89 Z1401 89),(R (R Z7075 u77 77) u105 105),(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2401,Z3666⟩,⟨⟨Z475,(R Z6012 u118 118),Z475,Z475⟩,⟨(R u96 Z1605 96),(R (R Z7304 u75 75) u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2807,Z3877⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6278 u75 75) u119 119),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u37 Z1873 37),(R (R (R Z7482 u77 77) u118 118) u125 125),(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z3163,Z4932⟩,⟨⟨(R u85 Z1126 85),Z6664,(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2179,Z3430,Z5306⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5815,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),(R (R Z7185 u74 74) u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2465 48),Z3758⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z6080,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1652 96),(R Z7368 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2962,Z4121⟩,⟨⟨Z967,(R Z6338 u77 77),Z967,Z967⟩,⟨Z1963,(R Z7546 u105 105),Z1963,Z1963⟩,Z3228,Z5068⟩,⟨⟨(R u85 Z1188 85),(R (R Z6749 u74 74) u77 77),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2232,Z3496,Z5494⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5853,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1522 32),(R (R Z7210 u74 74) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2484 112),Z3810⟩,⟨⟨Z697,(R Z6142 u105 105),Z697,Z697⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7414 u77 77),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R (R Z3020 u51 51) u57 57),Z4537⟩,⟨⟨Z1017,(R Z6432 u118 118),Z1017,Z1017⟩,⟨(R Z2028 u119 119),(R (R Z7626 u118 118) u125 125),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u112 (R u96 Z3309 96) 112),Z5147⟩,⟨⟨(R u96 Z1236 96),(R Z6811 u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2273 112),Z3539,Z5580⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z5934 u118 118),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1560 96),(R (R Z7272 u74 74) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2674,Z3852⟩,⟨⟨Z748,(R Z6224 u74 74),Z748,Z748⟩,⟨Z1824,(R (R Z7454 u77 77) u105 105),Z1824,Z1824⟩,Z3077,Z4751⟩,⟨⟨Z1040,(R Z6584 u118 118),Z1040,Z1040⟩,(R u112 Z2073 112),Z3337,Z5253⟩,⟨⟨Z1333,(R Z6944 u77 77),Z1333,Z1333⟩,(R (R (R Z2344 u77 77) u105 105) u125 125),Z3618,Z5701⟩⟩⟩,⟨⟨⟨⟨Z159,Z5785,Z159,Z159⟩,⟨(R u32 Z1419 32),(R (R Z7081 u77 77) u125 125),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2409 48),Z3675⟩,⟨⟨Z518,(R Z6028 u125 125),Z518,Z518⟩,⟨Z1624,(R (R Z7313 u75 75) u105 105),Z1624,Z1624⟩,Z2840,Z3881⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z6288 u75 75),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R Z7486 u77 77),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,Z3176,Z5007⟩,⟨⟨Z1138,(R (R Z6676 u118 118) u119 119),Z1138,Z1138⟩,(R (R Z2186 u74 74) u105 105),Z3437,Z5368⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5826,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u96 Z1457 96),(R (R Z7192 u74 74) u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2472 112),Z3762⟩,⟨⟨(R Z617 u74 74),(R Z6102 u74 74),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1656 96),(R (R Z7393 u75 75) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2985,Z4233⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6349,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1975 u101 101) u118 118),(R Z7562 u119 119),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,Z3236,Z5072⟩,⟨⟨(R u32 Z1206 32),(R Z6777 u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R (R Z2239 u75 75) u105 105),Z3506,Z5505⟩⟩,⟨⟨⟨Z300,Z5859,Z300,Z300⟩,⟨(R u32 Z1532 32),(R Z7217 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2628,Z3821⟩,⟨⟨(R Z723 u74 74),(R (R Z6170 u74 74) u75 75),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7419 u77 77) u119 119),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z3032,Z4613⟩,⟨⟨Z1023,(R Z6448 u125 125),Z1023,Z1023⟩,⟨(R u48 Z2044 48),(R (R Z7781 u105 105) u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3319,Z5173⟩,⟨⟨(R u96 Z1244 96),(R Z6866 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2280 112),Z3566,Z5597⟩⟩,⟨⟨⟨Z375,Z5956,Z375,Z375⟩,⟨(R u32 Z1575 32),(R (R Z7284 u74 74) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2678 u114 114) u115 115),Z3860⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z6239 u75 75),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1844,(R Z7459 u77 77),Z1844,Z1844⟩,Z3100,Z4821⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R Z6600 u125 125),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3357,Z5266⟩,⟨⟨(R u89 Z1340 89),(R Z6994 u105 105),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u48 Z2351 48),Z3635,Z5712⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5801,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1426 32),Z7093,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2433 112),Z3697⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6038 u75 75),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1644 96),(R Z7323 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2865,Z3886⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6295 u77 77),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1924,(R Z7494 u105 105),Z1924,Z1924⟩,(R (R Z3206 u118 118) u125 125),Z5058⟩,⟨⟨Z1166,(R (R Z6688 u118 118) u125 125),Z1166,Z1166⟩,Z2193,Z3454,Z5408⟩⟩,⟨⟨⟨Z262,Z5830,Z262,Z262⟩,⟨Z1482,(R (R (R Z7197 u74 74) u77 77) u118 118),Z1482,Z1482⟩,(R u112 Z2476 112),Z3767⟩,⟨⟨Z628,(R Z6110 u77 77),Z628,Z628⟩,⟨Z1723,(R (R Z7404 u77 77) u105 105),Z1723,Z1723⟩,(R (R Z2996 u114 114) u121 121),Z4349⟩,⟨⟨Z996,(R Z6384 u118 118),Z996,Z996⟩,⟨(R u37 Z1990 37),(R Z7600 u118 118),(R u37 Z1990 37),(R u37 Z1990 37)⟩,(R (R Z3261 u119 119) u125 125),Z5122⟩,⟨⟨(R u32 Z1215 32),(R Z6784 u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2248 48),Z3514,Z5554⟩⟩,⟨⟨⟨Z320,Z5864,Z320,Z320⟩,⟨(R u96 Z1546 96),(R (R Z7223 u74 74) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2648,Z3828⟩,⟨⟨Z737,(R Z6182 u74 74),Z737,Z737⟩,⟨Z1796,(R Z7444 u77 77),Z1796,Z1796⟩,(R (R Z3047 u115 115) u121 121),Z4673⟩,⟨⟨Z1028,(R Z6552 u118 118),Z1028,Z1028⟩,⟨(R u48 Z2050 48),(R Z7821 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3323,Z5186⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R (R Z6912 u74 74) u118 118),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,(R u112 Z2287 112),Z3577,Z5652⟩⟩,⟨⟨⟨Z380,(R Z5964 u74 74),Z380,Z380⟩,⟨(R u32 Z1579 32),(R (R Z7292 u74 74) u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2750,Z3864⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6256 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1848,(R (R (R Z7470 u77 77) u105 105) u119 119),Z1848,Z1848⟩,Z3108,Z4878⟩,⟨⟨Z1114,(R (R Z6638 u105 105) u119 119),Z1114,Z1114⟩,Z2144,Z3394,Z5283⟩,⟨⟨Z1380,(R (R Z7048 u74 74) u118 118),Z1380,Z1380⟩,(R u48 Z2363 48),Z3644,Z5727⟩⟩⟩,⟨⟨⟨⟨Z187,Z5810,Z187,Z187⟩,⟨(R u96 Z1440 96),(R (R Z7175 u74 74) u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2437 112),Z3704⟩,⟨⟨Z573,Z6048,Z573,Z573⟩,⟨(R u96 Z1648 96),(R (R Z7331 u75 75) u125 125),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2892 u118 118),Z4029⟩,⟨⟨(R Z958 u51 51),(R Z6328 u77 77),(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u37 Z1931 37),Z7499,(R u37 Z1931 37),(R u37 Z1931 37)⟩,Z3211,Z5063⟩,⟨⟨(R u85 Z1175 85),(R (R Z6700 u119 119) u125 125),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2205,Z3488,Z5459⟩⟩,⟨⟨⟨Z288,Z5843,Z288,Z288⟩,⟨(R u89 (R u85 Z1503 85) 89),(R (R (R Z7201 u74 74) u77 77) u125 125),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,(R u112 Z2480 112),Z3774⟩,⟨⟨Z671,Z6116,Z671,Z671⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7408 u77 77),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z3005,Z4409⟩,⟨⟨Z1011,(R Z6400 u125 125),Z1011,Z1011⟩,⟨Z2002,(R (R Z7614 u105 105) u119 119),Z2002,Z2002⟩,(R u48 (R u32 Z3283 32) 48),Z5143⟩,⟨⟨(R u32 Z1221 32),(R Z6791 u77 77),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2259 48),Z3531,Z5561⟩⟩,⟨⟨⟨Z346,Z5870,Z346,Z346⟩,⟨(R u96 Z1556 96),(R (R Z7253 u74 74) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2652 u50 50) u51 51),Z3832⟩,⟨⟨Z741,(R Z6212 u74 74),Z741,Z741⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7449 u77 77) u119 119),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3052,Z4705⟩,⟨⟨Z1036,(R Z6568 u125 125),Z1036,Z1036⟩,(R u112 Z2064 112),Z3328,Z5211⟩,⟨⟨Z1307,(R Z6933 u77 77),Z1307,Z1307⟩,Z2314,Z3614,Z5679⟩⟩,⟨⟨⟨Z404,Z5974,Z404,Z404⟩,⟨(R u96 Z1600 96),(R (R Z7298 u75 75) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2759 u50 50) u53 53),Z3870⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6270 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1865,(R Z7476 u77 77),Z1865,Z1865⟩,(R (R Z3126 u53 53) u57 57),Z4905⟩,⟨⟨(R Z1119 u21 21),(R (R Z6650 u105 105) u125 125),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2155,Z3412,Z5298⟩,⟨⟨(R u89 Z1390 89),(R Z7068 u77 77),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u112 Z2387 112),Z3660,Z5738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z5745,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1413,(R (R Z7077 u77 77) u118 118),Z1413,Z1413⟩,(R u48 Z2404 48),Z3668⟩,⟨⟨Z478,(R Z6016 u119 119),Z478,Z478⟩,⟨(R u96 Z1606 96),(R (R Z7305 u75 75) u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2809 u51 51) u53 53),Z3878⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6280 u75 75) u119 119),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u37 Z1875 37),(R (R Z7483 u77 77) u119 119),(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z3166,Z4947⟩,⟨⟨(R u85 Z1127 85),Z6668,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z2183 u105 105),Z3433,Z5309⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5816,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1451 96),(R (R Z7186 u74 74) u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2466 48),Z3759⟩,⟨⟨(R (R Z613 u74 74) u75 75),(R Z6084 u118 118),(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1653 96),(R (R Z7377 u75 75) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2967 u50 50) u57 57),Z4165⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6340 u77 77),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1971 u101 101) u118 118),(R (R Z7548 u105 105) u119 119),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z3233,Z5069⟩,⟨⟨(R Z1199 u119 119),(R Z6761 u74 74),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R Z2236 u105 105),Z3500,Z5499⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5854,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1523 32),(R (R Z7211 u74 74) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2485 112),Z3813⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z6148,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7416 u77 77) u105 105),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R (R Z3023 u51 51) u57 57),Z4569⟩,⟨⟨Z1018,(R Z6436 u119 119),Z1018,Z1018⟩,⟨Z2030,(R (R Z7749 u105 105) u118 118),Z2030,Z2030⟩,(R u112 (R u96 Z3310 96) 112),Z5152⟩,⟨⟨(R u96 Z1238 96),(R Z6863 u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2274 112),Z3540,Z5583⟩⟩,⟨⟨⟨Z353,Z5942,Z353,Z353⟩,⟨(R u96 Z1561 96),(R (R (R Z7274 u74 74) u105 105) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2675 u114 114) u115 115),Z3854⟩,⟨⟨Z749,(R Z6228 u74 74),Z749,Z749⟩,⟨Z1828,(R Z7455 u77 77),Z1828,Z1828⟩,Z3078,Z4757⟩,⟨⟨Z1041,(R Z6588 u119 119),Z1041,Z1041⟩,(R u112 Z2074 112),Z3339,Z5257⟩,⟨⟨(R u89 Z1335 89),Z6946,(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R (R (R Z2345 u77 77) u101 101) u125 125),Z3619,Z5704⟩⟩⟩,⟨⟨⟨⟨Z160,Z5788,Z160,Z160⟩,⟨(R u32 Z1420 32),Z7082,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2410 48),Z3677⟩,⟨⟨Z519,Z6030,Z519,Z519⟩,⟨(R u32 Z1628 32),(R (R Z7316 u75 75) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2841,Z3882⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R (R Z6290 u75 75) u125 125),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R Z7487 u77 77) u125 125),(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,Z3181,Z5028⟩,⟨⟨(R Z1147 u118 118),(R Z6680 u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R (R Z2187 u74 74) u105 105),Z3446,Z5381⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5827,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u96 Z1458 96),(R (R Z7193 u74 74) u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2473 112),Z3763⟩,⟨⟨Z621,(R Z6104 u74 74),Z621,Z621⟩,⟨(R u96 Z1657 96),(R Z7398 u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2988,Z4293⟩,⟨⟨Z989,Z6350,Z989,Z989⟩,⟨(R Z1976 u118 118),(R (R Z7563 u119 119) u125 125),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R Z3258 u119 119) u125 125),Z5077⟩,⟨⟨(R u32 Z1209 32),(R Z6779 u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2240 u75 75),Z3508,Z5508⟩⟩,⟨⟨⟨Z308,Z5860,Z308,Z308⟩,⟨(R u32 Z1533 32),(R Z7218 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2645,Z3823⟩,⟨⟨Z724,(R (R Z6172 u74 74) u75 75),Z724,Z724⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7420 u77 77),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3035,Z4617⟩,⟨⟨Z1024,Z6536,Z1024,Z1024⟩,⟨(R u48 Z2045 48),(R Z7789 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3320,Z5183⟩,⟨⟨(R u96 Z1245 96),(R (R Z6868 u105 105) u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2281 112),Z3572,Z5603⟩⟩,⟨⟨⟨Z377,Z5958,Z377,Z377⟩,⟨(R u32 Z1576 32),(R (R Z7285 u74 74) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2680 u114 114),Z3861⟩,⟨⟨(R Z774 u77 77),(R Z6240 u75 75),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1845,(R (R Z7460 u77 77) u125 125),Z1845,Z1845⟩,Z3101,Z4848⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),(R Z6630 u105 105),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3384,Z5267⟩,⟨⟨(R u89 Z1342 89),(R Z7002 u105 105),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u48 Z2360 48),Z3637,Z5720⟩⟩⟩,⟨⟨⟨⟨Z184,Z5805,Z184,Z184⟩,⟨(R u32 Z1430 32),(R Z7106 u125 125),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2434 112),Z3699⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6042 u77 77),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1645 96),(R (R Z7325 u75 75) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2866,Z3973⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6298 u77 77),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u37 Z1925 37),(R Z7496 u118 118),(R u37 Z1925 37),(R u37 Z1925 37)⟩,(R Z3207 u125 125),Z5060⟩,⟨⟨Z1167,(R Z6692 u119 119),Z1167,Z1167⟩,Z2202,Z3456,Z5414⟩⟩,⟨⟨⟨Z263,Z5831,Z263,Z263⟩,⟨(R (R Z1487 u21 21) u25 25),(R (R (R Z7198 u74 74) u77 77) u119 119),(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,(R u112 Z2477 112),Z3769⟩,⟨⟨Z634,Z6113,Z634,Z634⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7405 u77 77),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R (R Z2997 u114 114) u121 121),Z4353⟩,⟨⟨Z999,(R Z6388 u119 119),Z999,Z999⟩,⟨(R u37 Z1991 37),(R Z7601 u119 119),(R u37 Z1991 37),(R u37 Z1991 37)⟩,Z3264,Z5133⟩,⟨⟨(R u32 Z1216 32),(R (R Z6786 u77 77) u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2249 48),Z3515,Z5557⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5865,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1547 96),(R Z7224 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2649 u50 50) u51 51),Z3829⟩,⟨⟨Z738,(R Z6196 u74 74),Z738,Z738⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7446 u77 77) u105 105),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R Z3048 u121 121),Z4693⟩,⟨⟨Z1029,(R Z6556 u119 119),Z1029,Z1029⟩,⟨Z2053,(R (R Z7822 u105 105) u125 125),Z2053,Z2053⟩,Z3325,Z5189⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),(R Z6914 u74 74),(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,(R u37 Z2303 37),Z3589,Z5658⟩⟩,⟨⟨⟨Z386,(R Z5966 u75 75),Z386,Z386⟩,⟨(R u32 Z1580 32),(R (R Z7293 u75 75) u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2754,Z3866⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6260 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1854,(R (R Z7471 u77 77) u105 105),Z1854,Z1854⟩,Z3109,Z4900⟩,⟨⟨Z1115,(R (R Z6640 u105 105) u119 119),Z1115,Z1115⟩,Z2145,Z3395,Z5284⟩,⟨⟨(R Z1381 u25 25),(R Z7050 u74 74),(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u48 Z2364 48),Z3649,Z5730⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5812,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R (R Z7179 u74 74) u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2457 48),Z3706⟩,⟨⟨Z588,Z6050,Z588,Z588⟩,⟨(R u96 Z1649 96),(R Z7353 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2946,Z4049⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z6330 u77 77) u118 118),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u37 Z1934 37),(R Z7500 u125 125),(R u37 Z1934 37),(R u37 Z1934 37)⟩,Z3222,Z5064⟩,⟨⟨(R u85 Z1177 85),(R Z6710 u125 125),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2208,Z3491,Z5476⟩⟩,⟨⟨⟨Z289,Z5845,Z289,Z289⟩,⟨Z1519,(R Z7202 u74 74),Z1519,Z1519⟩,(R u112 Z2481 112),Z3793⟩,⟨⟨Z676,Z6118,Z676,Z676⟩,⟨Z1749,(R Z7409 u77 77),Z1749,Z1749⟩,Z3006,Z4449⟩,⟨⟨Z1014,Z6416,Z1014,Z1014⟩,⟨Z2010,(R Z7616 u105 105),Z2010,Z2010⟩,(R u48 (R u32 Z3284 32) 48),Z5144⟩,⟨⟨(R u96 Z1229 96),(R (R Z6792 u77 77) u125 125),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2260 48),Z3533,Z5572⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5871,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1557 96),(R (R Z7256 u74 74) u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2671,Z3842⟩,⟨⟨Z742,(R (R Z6214 u74 74) u118 118),Z742,Z742⟩,⟨Z1818,(R Z7450 u77 77),Z1818,Z1818⟩,Z3054,Z4713⟩,⟨⟨Z1037,(R Z6576 u105 105),Z1037,Z1037⟩,(R u112 Z2065 112),Z3331,Z5217⟩,⟨⟨Z1327,(R Z6937 u77 77),Z1327,Z1327⟩,(R u37 Z2315 37),Z3615,Z5686⟩⟩,⟨⟨⟨Z405,Z5978,Z405,Z405⟩,⟨(R u96 Z1602 96),(R (R (R Z7300 u75 75) u77 77) u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2795,Z3871⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6272 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1866,(R Z7477 u77 77),Z1866,Z1866⟩,(R (R Z3130 u53 53) u57 57),Z4910⟩,⟨⟨(R Z1120 u21 21),(R (R Z6652 u105 105) u125 125),(R Z1120 u21 21),(R Z1120 u21 21)⟩,Z2156,Z3417,Z5303⟩,⟨⟨Z1395,(R Z7069 u77 77),Z1395,Z1395⟩,(R u112 Z2388 112),Z3661,Z5741⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5746,Z141,Z141⟩,⟨(R u32 Z1414 32),(R (R Z7078 u77 77) u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2405 48),Z3670⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6020,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1607 96),(R (R (R Z7306 u75 75) u77 77) u125 125),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2810 u51 51) u53 53),Z3879⟩,⟨⟨Z883,(R Z6282 u75 75),Z883,Z883⟩,⟨(R u37 Z1880 37),(R (R Z7484 u77 77) u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3167,Z4948⟩,⟨⟨(R u85 Z1129 85),(R Z6670 u125 125),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R (R Z2184 u74 74) u105 105),Z3434,Z5312⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5823,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u96 Z1452 96),(R (R Z7188 u74 74) u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2467 48),Z3760⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z6092,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1654 96),(R (R Z7380 u75 75) u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2971 u50 50) u57 57),Z4169⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6346 u77 77) u125 125),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1973 u101 101) u118 118),(R (R Z7551 u105 105) u125 125),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,Z3234,Z5070⟩,⟨⟨Z1201,(R (R Z6763 u74 74) u125 125),Z1201,Z1201⟩,(R (R Z2237 u75 75) u105 105),Z3501,Z5500⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5855,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1530 32),(R Z7212 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2487 112),Z3817⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z6156 u119 119),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1765,(R Z7417 u77 77),Z1765,Z1765⟩,(R (R Z3025 u51 51) u57 57),Z4601⟩,⟨⟨Z1019,Z6440,Z1019,Z1019⟩,⟨(R u48 Z2038 48),(R Z7751 u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3317,Z5160⟩,⟨⟨(R u96 Z1241 96),(R (R Z6864 u105 105) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2275 112),Z3542,Z5585⟩⟩,⟨⟨⟨Z354,(R Z5951 u125 125),Z354,Z354⟩,⟨(R u32 Z1573 32),(R Z7280 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2676 u114 114) u115 115),Z3855⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R (R Z6234 u75 75) u77 77),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1834,(R (R Z7456 u77 77) u118 118),Z1834,Z1834⟩,Z3080,Z4763⟩,⟨⟨(R u85 Z1070 85),Z6592,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u112 Z2076 112),Z3351,Z5263⟩,⟨⟨(R u89 Z1337 89),(R Z6958 u125 125),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R (R (R (R Z2346 u77 77) u101 101) u105 105) u125 125),Z3620,Z5706⟩⟩⟩,⟨⟨⟨⟨Z161,Z5794,Z161,Z161⟩,⟨(R u32 Z1424 32),(R Z7088 u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2411 48),Z3686⟩,⟨⟨Z522,(R Z6034 u74 74),Z522,Z522⟩,⟨(R u32 Z1633 32),(R (R Z7319 u75 75) u125 125),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2843,Z3884⟩,⟨⟨Z920,(R (R Z6292 u75 75) u125 125),Z920,Z920⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R Z7488 u77 77) u125 125),(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,Z3182,Z5053⟩,⟨⟨Z1148,(R Z6684 u118 118),Z1148,Z1148⟩,(R Z2188 u74 74),Z3447,Z5389⟩⟩,⟨⟨⟨Z247,Z5828,Z247,Z247⟩,⟨Z1466,(R (R (R Z7195 u74 74) u77 77) u105 105),Z1466,Z1466⟩,(R u112 Z2474 112),Z3764⟩,⟨⟨Z622,(R Z6106 u75 75),Z622,Z622⟩,⟨(R u96 Z1658 96),(R Z7401 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2993 u114 114) u121 121),Z4301⟩,⟨⟨Z992,Z6351,Z992,Z992⟩,⟨Z1977,(R Z7596 u125 125),Z1977,Z1977⟩,(R (R Z3259 u119 119) u125 125),Z5083⟩,⟨⟨(R u32 Z1210 32),(R Z6780 u77 77),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R (R Z2241 u75 75) u105 105),Z3510,Z5526⟩⟩,⟨⟨⟨Z309,Z5862,Z309,Z309⟩,⟨(R u32 Z1534 32),(R (R Z7220 u74 74) u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2646,Z3826⟩,⟨⟨Z735,(R (R Z6174 u74 74) u77 77),Z735,Z735⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7421 u77 77),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3044,Z4629⟩,⟨⟨Z1025,(R Z6544 u105 105),Z1025,Z1025⟩,⟨(R u48 Z2047 48),(R (R Z7818 u105 105) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3321,Z5184⟩,⟨⟨(R u96 Z1247 96),(R Z6886 u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2285 112),Z3574,Z5624⟩⟩,⟨⟨⟨Z378,Z5960,Z378,Z378⟩,⟨(R u32 Z1577 32),(R (R (R Z7286 u74 74) u118 118) u125 125),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2748,Z3862⟩,⟨⟨(R Z775 u75 75),(R Z6242 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1846,(R (R Z7468 u77 77) u105 105),Z1846,Z1846⟩,Z3103,Z4854⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6632 u105 105),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3385,Z5272⟩,⟨⟨(R Z1359 u74 74),(R Z7016 u105 105),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u48 Z2361 48),Z3639,Z5723⟩⟩⟩,⟨⟨⟨⟨Z185,Z5807,Z185,Z185⟩,⟨(R u32 Z1431 32),(R (R (R Z7173 u74 74) u75 75) u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2435 112),Z3701⟩,⟨⟨Z565,(R Z6044 u77 77),Z565,Z565⟩,⟨(R u96 Z1646 96),(R (R Z7327 u75 75) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2887 u118 118) u119 119),Z3977⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6322 u77 77) u105 105),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u37 Z1927 37),(R Z7497 u119 119),(R u37 Z1927 37),(R u37 Z1927 37)⟩,(R (R Z3208 u118 118) u125 125),Z5061⟩,⟨⟨(R Z1169 u21 21),(R Z6696 u119 119),(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2203,Z3460,Z5417⟩⟩,⟨⟨⟨Z267,Z5833,Z267,Z267⟩,⟨(R (R Z1488 u21 21) u25 25),(R (R Z7199 u74 74) u77 77),(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,(R u112 Z2478 112),Z3771⟩,⟨⟨(R Z643 u9 9),Z6114,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7406 u77 77) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R Z2998 u114 114),Z4361⟩,⟨⟨Z1005,Z6392,Z1005,Z1005⟩,⟨(R u37 Z1993 37),Z7603,(R u37 Z1993 37),(R u37 Z1993 37)⟩,(R u48 (R u32 Z3274 32) 48),Z5137⟩,⟨⟨(R u32 Z1218 32),(R Z6787 u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2254 48),Z3527,Z5558⟩⟩,⟨⟨⟨Z334,Z5866,Z334,Z334⟩,⟨(R u96 Z1548 96),(R (R Z7226 u74 74) u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R Z2650 u50 50) u51 51),Z3830⟩,⟨⟨Z739,(R Z6200 u74 74),Z739,Z739⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7447 u77 77),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R (R Z3049 u115 115) u121 121),Z4697⟩,⟨⟨Z1030,Z6560,Z1030,Z1030⟩,⟨(R u112 Z2058 112),(R (R Z7825 u105 105) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3326,Z5192⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R Z6919 u75 75),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,(R u37 Z2312 37),Z3591,Z5671⟩⟩,⟨⟨⟨Z400,(R Z5968 u75 75),Z400,Z400⟩,⟨(R u32 Z1581 32),(R (R Z7294 u75 75) u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2755 u50 50) u53 53),Z3868⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6266 u75 75) u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1856,(R (R Z7472 u77 77) u105 105),Z1856,Z1856⟩,Z3115,Z4903⟩,⟨⟨(R Z1116 u21 21),(R Z6644 u105 105),(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2146,Z3397,Z5287⟩,⟨⟨(R Z1382 u25 25),(R (R Z7053 u75 75) u77 77),(R Z1382 u25 25),(R Z1382 u25 25)⟩,(R u112 Z2385 112),Z3651,Z5731⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5813,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1445 96),(R (R (R Z7183 u74 74) u75 75) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2461 48),Z3708⟩,⟨⟨Z590,Z6062,Z590,Z590⟩,⟨(R u96 Z1650 96),(R (R Z7358 u75 75) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2958,Z4053⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6332 u77 77) u118 118),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1943,(R Z7532 u105 105),Z1943,Z1943⟩,Z3225,Z5066⟩,⟨⟨(R u85 Z1185 85),(R Z6712 u125 125),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2209,Z3493,Z5480⟩⟩,⟨⟨⟨Z293,Z5849,Z293,Z293⟩,⟨(R u32 Z1520 32),(R Z7206 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2482 112),Z3794⟩,⟨⟨Z694,Z6134,Z694,Z694⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7410 u77 77) u125 125),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z3009,Z4493⟩,⟨⟨Z1015,(R Z6424 u105 105),Z1015,Z1015⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z7617 u105 105) u125 125),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,(R u112 (R u96 Z3300 96) 112),Z5145⟩,⟨⟨(R u96 Z1232 96),Z6793,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2261 48),Z3536,Z5574⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5872,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),(R (R Z7260 u74 74) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2672,Z3847⟩,⟨⟨Z743,(R (R Z6216 u74 74) u118 118),Z743,Z743⟩,⟨Z1821,(R Z7451 u77 77),Z1821,Z1821⟩,Z3074,Z4717⟩,⟨⟨Z1038,Z6580,Z1038,Z1038⟩,(R u112 Z2070 112),Z3333,Z5230⟩,⟨⟨(R Z1328 u25 25),(R (R Z6939 u77 77) u105 105),(R Z1328 u25 25),(R Z1328 u25 25)⟩,(R (R (R Z2342 u101 101) u105 105) u125 125),Z3616,Z5692⟩⟩,⟨⟨⟨Z471,Z5996,Z471,Z471⟩,⟨(R u96 Z1603 96),(R (R Z7301 u75 75) u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2796,Z3874⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6274 u75 75) u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1869,(R (R Z7478 u77 77) u125 125),Z1869,Z1869⟩,(R (R Z3131 u53 53) u57 57),Z4916⟩,⟨⟨Z1121,(R Z6656 u118 118),Z1121,Z1121⟩,Z2162,Z3424,Z5304⟩,⟨⟨(R u89 Z1397 89),(R Z7072 u77 77),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2389 112),Z3663,Z5742⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5760,Z158,Z158⟩,⟨(R u32 Z1418 32),(R Z7080 u77 77),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2407 48),Z3672⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6026 u125 125),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1608 96),(R Z7307 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2813 u51 51) u53 53),Z3880⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z6286 u75 75),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u37 Z1886 37),(R (R (R Z7485 u77 77) u119 119) u125 125),(R u37 Z1886 37),(R u37 Z1886 37)⟩,Z3175,Z5001⟩,⟨⟨Z1133,(R Z6672 u125 125),Z1133,Z1133⟩,(R (R Z2185 u74 74) u105 105),Z3436,Z5362⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5824,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1456 96),(R (R Z7189 u74 74) u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2471 48),Z3761⟩,⟨⟨(R Z616 u75 75),(R Z6100 u125 125),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1655 96),(R Z7386 u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2984,Z4225⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6348 u77 77) u125 125),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z7557 u118 118) u119 119),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z3235,Z5071⟩,⟨⟨(R u32 Z1203 32),(R (R Z6764 u75 75) u77 77),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R (R Z2238 u75 75) u105 105),Z3505,Z5501⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5856,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1531 32),(R (R Z7214 u74 74) u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z3820⟩,⟨⟨(R Z721 u77 77),Z6160,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1770,(R (R Z7418 u77 77) u118 118),Z1770,Z1770⟩,Z3031,Z4605⟩,⟨⟨Z1022,Z6444,Z1022,Z1022⟩,⟨(R u48 Z2039 48),(R (R Z7753 u105 105) u125 125),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3318,Z5164⟩,⟨⟨(R u96 Z1242 96),(R (R Z6865 u105 105) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2279 112),Z3564,Z5586⟩⟩,⟨⟨⟨Z374,Z5954,Z374,Z374⟩,⟨(R u32 Z1574 32),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2677 u114 114) u115 115),Z3859⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R Z6238 u75 75),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1843,(R Z7458 u77 77),Z1843,Z1843⟩,Z3086,Z4779⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),Z6596,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,(R (R Z2105 u9 9) u33 33),Z3352,Z5265⟩,⟨⟨(R u89 Z1338 89),(R Z6970 u125 125),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R (R (R (R Z2347 u77 77) u101 101) u105 105) u125 125),Z3632,Z5707⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5797,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1425 32),(R Z7090 u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2432 112),Z3694⟩,⟨⟨Z531,(R Z6036 u74 74),Z531,Z531⟩,⟨(R u32 Z1642 32),(R Z7322 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2864,Z3885⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6294 u77 77),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z7491,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,Z3184,Z5056⟩,⟨⟨Z1155,(R (R Z6686 u118 118) u125 125),Z1155,Z1155⟩,Z2189,Z3452,Z5403⟩⟩,⟨⟨⟨Z261,Z5829,Z261,Z261⟩,⟨Z1476,(R (R Z7196 u74 74) u77 77),Z1476,Z1476⟩,(R u112 Z2475 112),Z3765⟩,⟨⟨Z627,(R Z6108 u75 75),Z627,Z627⟩,⟨Z1712,(R Z7402 u77 77),Z1712,Z1712⟩,(R (R Z2994 u114 114) u121 121),Z4333⟩,⟨⟨Z993,Z6380,Z993,Z993⟩,⟨(R u37 Z1989 37),(R Z7598 u105 105),(R u37 Z1989 37),(R u37 Z1989 37)⟩,(R Z3260 u125 125),Z5097⟩,⟨⟨(R u32 Z1212 32),(R Z6783 u77 77),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2243 48),Z3512,Z5529⟩⟩,⟨⟨⟨Z310,Z5863,Z310,Z310⟩,⟨(R u32 Z1535 32),(R (R Z7222 u74 74) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2647,Z3827⟩,⟨⟨Z736,(R Z6178 u74 74),Z736,Z736⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7422 u77 77) u125 125),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z3046 u115 115) u121 121),Z4653⟩,⟨⟨Z1027,Z6548,Z1027,Z1027⟩,⟨(R u48 Z2048 48),(R Z7820 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3322,Z5185⟩,⟨⟨(R u89 Z1281 89),(R Z6904 u74 74),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2286 112),Z3575,Z5649⟩⟩,⟨⟨⟨Z379,(R Z5962 u74 74),Z379,Z379⟩,⟨(R u32 Z1578 32),(R (R Z7288 u74 74) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2749,Z3863⟩,⟨⟨Z777,(R Z6244 u75 75),Z777,Z777⟩,⟨Z1847,(R (R (R Z7469 u77 77) u105 105) u118 118),Z1847,Z1847⟩,Z3104,Z4875⟩,⟨⟨Z1095,(R (R Z6636 u105 105) u118 118),Z1095,Z1095⟩,Z2136,Z3393,Z5280⟩,⟨⟨Z1360,(R Z7039 u74 74),Z1360,Z1360⟩,(R u48 Z2362 48),Z3642,Z5724⟩⟩⟩,⟨⟨⟨⟨Z186,Z5809,Z186,Z186⟩,⟨(R u32 Z1432 32),(R (R Z7174 u74 74) u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2436 112),Z3703⟩,⟨⟨Z567,Z6046,Z567,Z567⟩,⟨(R u96 Z1647 96),(R Z7330 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2890 u118 118) u119 119),Z3981⟩,⟨⟨Z936,(R (R Z6324 u77 77) u105 105),Z936,Z936⟩,⟨(R u37 Z1930 37),Z7498,(R u37 Z1930 37),(R u37 Z1930 37)⟩,(R Z3210 u118 118),Z5062⟩,⟨⟨(R Z1170 u21 21),(R (R Z6698 u119 119) u125 125),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2204,Z3467,Z5453⟩⟩,⟨⟨⟨Z287,Z5837,Z287,Z287⟩,⟨(R u89 (R u85 Z1497 85) 89),(R (R Z7200 u74 74) u77 77),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,(R u112 Z2479 112),Z3773⟩,⟨⟨(R Z644 u9 9),Z6115,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7407 u77 77) u119 119),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2999,Z4401⟩,⟨⟨Z1010,Z6396,Z1010,Z1010⟩,⟨Z1996,(R Z7612 u105 105),Z1996,Z1996⟩,(R u48 (R u32 Z3280 32) 48),Z5138⟩,⟨⟨(R u32 Z1219 32),(R Z6790 u77 77),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2255 48),Z3528,Z5560⟩⟩,⟨⟨⟨Z336,Z5867,Z336,Z336⟩,⟨(R u96 Z1549 96),(R Z7248 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R Z2651 u50 50) u51 51),Z3831⟩,⟨⟨Z740,(R (R Z6208 u74 74) u105 105),Z740,Z740⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7448 u77 77) u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R (R Z3051 u115 115) u121 121),Z4701⟩,⟨⟨Z1031,Z6564,Z1031,Z1031⟩,⟨(R u112 Z2061 112),(R (R Z7828 u105 105) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3327,Z5203⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z6930 u75 75),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,(R u37 Z2313 37),Z3613,Z5674⟩⟩,⟨⟨⟨Z403,(R Z5970 u77 77),Z403,Z403⟩,⟨(R u32 Z1582 32),(R (R Z7297 u75 75) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2757 u50 50) u53 53),Z3869⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6268 u75 75) u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1860,(R (R (R Z7473 u77 77) u105 105) u125 125),Z1860,Z1860⟩,Z3121,Z4904⟩,⟨⟨(R Z1117 u21 21),(R Z6648 u105 105),(R Z1117 u21 21),(R Z1117 u21 21)⟩,Z2154,Z3399,Z5293⟩,⟨⟨(R u89 Z1388 89),(R Z7054 u75 75),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2386 112),Z3656,Z5733⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5814,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1446 96),(R (R (R Z7184 u74 74) u75 75) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2462 48),Z3756⟩,⟨⟨Z591,Z6064,Z591,Z591⟩,⟨(R u96 Z1651 96),(R (R Z7365 u75 75) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2959,Z4101⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z6336 u77 77) u119 119),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1950,(R Z7534 u118 118),Z1950,Z1950⟩,Z3226,Z5067⟩,⟨⟨(R u85 Z1186 85),(R Z6724 u105 105),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2223,Z3495,Z5489⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5852,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1521 32),(R (R Z7208 u74 74) u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2483 112),Z3800⟩,⟨⟨Z695,Z6136,Z695,Z695⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7413 u77 77),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z3018,Z4533⟩,⟨⟨Z1016,Z6428,Z1016,Z1016⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R Z7623 u118 118) u119 119),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,(R u112 (R u96 Z3306 96) 112),Z5146⟩,⟨⟨(R u96 Z1235 96),(R Z6799 u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2269 112),Z3538,Z5576⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5930,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1559 96),(R Z7263 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2673,Z3848⟩,⟨⟨Z747,(R (R Z6220 u74 74) u119 119),Z747,Z747⟩,⟨Z1822,(R (R Z7452 u77 77) u125 125),Z1822,Z1822⟩,Z3075,Z4725⟩,⟨⟨Z1039,(R Z6582 u118 118),Z1039,Z1039⟩,(R u112 Z2071 112),Z3335,Z5242⟩,⟨⟨(R Z1329 u25 25),(R (R Z6941 u77 77) u118 118),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R (R (R Z2343 u77 77) u101 101) u105 105),Z3617,Z5697⟩⟩,⟨⟨⟨Z472,Z6008,Z472,Z472⟩,⟨(R u96 Z1604 96),(R (R (R Z7303 u75 75) u77 77) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2797,Z3875⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6276 u75 75) u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1870,(R (R Z7481 u77 77) u118 118),Z1870,Z1870⟩,Z3158,Z4926⟩,⟨⟨(R u85 Z1122 85),(R Z6660 u119 119),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2176,Z3427,Z5305⟩,⟨⟨(R u89 Z1399 89),(R Z7073 u77 77),(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u112 Z2390 112),Z3665,Z5743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19104 ok19104)
