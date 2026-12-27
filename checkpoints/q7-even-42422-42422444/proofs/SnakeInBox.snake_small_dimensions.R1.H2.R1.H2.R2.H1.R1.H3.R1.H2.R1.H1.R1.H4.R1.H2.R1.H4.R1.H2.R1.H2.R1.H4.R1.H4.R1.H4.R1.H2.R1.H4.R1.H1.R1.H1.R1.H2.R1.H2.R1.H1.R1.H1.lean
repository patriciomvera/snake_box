import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s36886 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3514795) (lf 891797395863027738) (lf 2113540)) (node (lf 96218878664843) (lf 8043735265026314502172) (lf 96218878664843) (lf 96218878664843)) (node (lf 129206509478091) (lf 1157516373094875148) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930637) (lf 9002956938666584981512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918820095555379338) (lf 7895918111459421437968) (lf 9002902914162754109482) (lf 918820095555379338)) (node (lf 11879702701) (lf 7379508369780556333096) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 17248993398) (lf 1728595) (lf 1728595)) (node (lf 140204310323415) (lf 1125976880844734476) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 972878685320454280) (lf 6346436649659320827928) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622825) (lf 8043744282121173909550) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 945847192018108454) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 93468823470106) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270367) (lf 9371864807339775852568) (lf 270367) (lf 270367)) (node (lf 499769) (lf 8855401038958056620110) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 135250735710318) (lf 14967070935) (lf 14967070935)) (node (lf 3260711) (lf 891797393312530454) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13745036271621) (lf 3211639) (lf 9076545771971115532324) (lf 13745036271621)) (node (lf 59926403964965) (lf 8043537107742221467678) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285802504204) (lf 88520215674894) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1974385) (lf 93467883945996) (lf 1974385) (lf 1974385))) (node (node (lf 113810124972175) (lf 7600842263873569800208) (lf 1098971775352291370) (lf 113810124972175)) (node (lf 16308986003) (lf 7600842279266732589100) (lf 16308986003) (lf 16308986003)) (node (lf 12544308438262711230546) (lf 17247879190) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16712130745) (lf 78072573509646) (lf 16712130745) (lf 16712130745))) (node (node (lf 102814874558603) (lf 7379472332187444281368) (lf 102814874558603) (lf 102814874558603)) (node (lf 16845856923) (lf 9371909858729212428340) (lf 16845856923) (lf 16845856923)) (node (lf 121510733373595) (lf 141298653560874) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 134151425392676) (lf 3252619) (lf 3252619))) (node (node (lf 98967590600869) (lf 6346391615862070296604) (lf 98967590600869) (lf 98967590600869)) (node (lf 1450145) (lf 9150566962934502342742) (lf 1450145) (lf 1450145)) (node (lf 729121) (lf 6272532570977943535624) (lf 729121) (lf 729121)) (node (lf 3522863) (lf 91266847391766) (lf 3522863) (lf 3522863)))) (node (node (node (lf 900803498022609030) (lf 3277179) (lf 909817291930681380) (lf 900803498022609030)) (node (lf 846773498580074636) (lf 9371729702649489375262) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61029271330831) (lf 141296774529038) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727597867093) (lf 7305649320498383061004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854089) (lf 8043708236831480463376) (lf 1107994367904022598) (lf 26939175854089)) (node (lf 31339772698647) (lf 8043708252224643252268) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907479) (lf 1157540563290570778) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578660539) (lf 765690009226657806) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10478020867438799962124) (lf 6715425574329711493144) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12685107357) (lf 9372062982216054931510) (lf 12685107357) (lf 12685107357)) (node (lf 9224362949183415074970) (lf 1157559257941311558) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 134151828045866) (lf 3244303) (lf 3244303))) (node (node (lf 127005875364007) (lf 7379454319987958022172) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393167559) (lf 17247879201) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 738665108095549448) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260743) (lf 111058056986646) (lf 3260743) (lf 3260743)))) (node (node (node (lf 15944059559941) (lf 7526956208386795044880) (lf 7453250308979743342630) (lf 15944059559941)) (node (lf 105015105904783) (lf 7527172388865490616350) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465169) (lf 11409825834) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513849524) (lf 9076563773175485513740) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 30238650343447) (lf 6198817661073102192664) (lf 9224480033421971603530) (lf 30238650343447)) (node (lf 3825655861) (lf 7527109347266800336942) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 909817293339967524) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975676) (lf 1098956382189502478) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 52231030431771) (lf 9371765728147973521432) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 9150566947541339553850) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 115459526328402) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 14093746258) (lf 3490073) (lf 3490073))) (node (node (lf 12416524455) (lf 9371765730346996776988) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 141296371859464) (lf 14027399367) (lf 14027399367)) (node (lf 16712081609) (lf 7453250292487068925960) (lf 16712081609) (lf 16712081609)) (node (lf 3359055) (lf 6272631660065350516762) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 9799024774) (lf 3211631) (lf 9224263834251578359834) (lf 9799024774)) (node (lf 102816082649227) (lf 9298140883638609985564) (lf 102816082649227) (lf 102816082649227)) (node (lf 129206375243915) (lf 1157533965281181708) (lf 129206375243915) (lf 129206375243915)) (node (lf 7315497005) (lf 1107960283043577864) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 9297870661063897497616) (lf 909820590465564714) (lf 1171471)) (node (lf 11879686313) (lf 8043618178033072422952) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 141298250317846) (lf 185823237144659) (lf 185823237144659)) (node (lf 9372063017957968363702) (lf 9224479999337111142412) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50031738724379) (lf 6862945483724127797272) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751533025091626) (lf 9371909855430677545006) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 52232909905947) (lf 91270270533670) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056895) (lf 10335649818) (lf 1056895) (lf 1056895))) (node (node (lf 1319071) (lf 9150512885654113337368) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 8855419053356566134862) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 1157560360539963508) (lf 14967038159) (lf 14967038159)) (node (lf 3424553) (lf 765702099425329174) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852209157) (lf 3342711) (lf 7748398213060121411620) (lf 40133852209157)) (node (lf 90673421238059478307602444) (lf 7895981169550786134046) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980237) (lf 747686058359308302) (lf 13758980237) (lf 13758980237)) (node (lf 16577896691) (lf 9396125708) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911367) (lf 9150368766067990708240) (lf 909835983628353606) (lf 96217938911367)) (node (lf 133053390684306) (lf 9371729710346070769708) (lf 133053390684306) (lf 133053390684306)) (node (lf 16443416787) (lf 141303753916438) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979451) (lf 9002704740385986658318) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102815008776331) (lf 6641611576436974796824) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124085) (lf 8043618185729653817398) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 1107978977626996778) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 108862791794726) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 6862900449926877265948) (lf 1368103) (lf 1368103)) (node (lf 14295867593) (lf 9298239994716249522262) (lf 14295867593) (lf 14295867593)) (node (lf 1827025) (lf 9126985736) (lf 1827025) (lf 1827025)) (node (lf 3522871) (lf 945849385739436054) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9224281854147646013476) (lf 9597722763)) (node (lf 34637770743847) (lf 8043600158137004769310) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858267791) (lf 1125988427059118094) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566549) (lf 9002749775282748817420) (lf 8389566549) (lf 8389566549))) (node (node (lf 82209907356971112272592904) (lf 9372026932528314974224) (lf 9076897071433748742214) (lf 82209907356971112272592904)) (node (lf 65424633159703) (lf 8855401020266358947884) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 1157559254988521498) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034555501002938) (lf 891790798793261070) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10478164998020239958028) (lf 7896017195049270280216) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091061) (lf 9298077849736501100602) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 1157562556476244038) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 115462009143366) (lf 3457297) (lf 3457297))) (node (node (lf 1035927981128999046) (lf 8043555121041219354652) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118211393151111) (lf 1157503178686709768) (lf 118211393151111) (lf 118211393151111)) (node (lf 16242262246) (lf 6125057697579801018376) (lf 16242262246) (lf 16242262246)) (node (lf 3424585) (lf 115456103563286) (lf 3424585) (lf 3424585)))) (node (node (node (lf 42334217805837) (lf 6420169578360718196752) (lf 9076689888258703278118) (lf 42334217805837)) (node (lf 792729753094504590) (lf 8855364983772758523934) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5436416017) (lf 13557309514) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 891789699415851020) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1252030385236410391) (lf 6715326495137909162008) (lf 1126015363751706706) (lf 1252030385236410391)) (node (lf 8120639541) (lf 8855274920576303972398) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 90167335747617) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 11140382742) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550798350) (lf 8043618169236979400728) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325103) (lf 9372026955618059157562) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 1157559258746617938) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 137453047332946) (lf 3277083) (lf 3277083))) (node (node (lf 101716168319113) (lf 7896044218846057807900) (lf 101716168319113) (lf 101716168319113)) (node (lf 1777865) (lf 1125988426656464904) (lf 1777865) (lf 1777865)) (node (lf 136355549855944) (lf 9076563770976462258184) (lf 136355549855944) (lf 136355549855944)) (node (lf 3293523) (lf 738675008532152346) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 9597689991) (lf 3342703) (lf 1107970178648211482) (lf 9597689991)) (node (lf 1053944579064430763) (lf 6346436652957855711262) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 981897982156300426) (lf 141296640294924) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574767) (lf 7748272099076415275020) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43433863667727) (lf 6862963493724590800912) (lf 9224281857446180896810) (lf 43433863667727)) (node (lf 16174686377) (lf 9298059825442386935848) (lf 16174686377) (lf 16174686377)) (node (lf 120410819158163) (lf 141300532297750) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372058511608756486326) (lf 93468018163726) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1270064576834273307) (lf 7822176175558769311768) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16845873339) (lf 9298239972726016966702) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694811) (lf 1125991177113255974) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105599) (lf 137449289236506) (lf 2105599) (lf 2105599))) (node (node (lf 1351717) (lf 8043744270026546003992) (lf 1351717) (lf 1351717)) (node (lf 2105535) (lf 9298239990318203011150) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 5239505895649074839560) (lf 14966972575) (lf 14966972575)) (node (lf 3244331) (lf 90167201529878) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 9224137738959569895460) (lf 40134926082057)) (node (lf 103915460059277) (lf 6862972508620426952734) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989769868) (lf 891801246435426318) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846348531) (lf 137448349712396) (lf 16846348531) (lf 16846348531))) (node (node (lf 6420178585566483398790) (lf 8043600150440423374864) (lf 9224281872839343685702) (lf 6420178585566483398790)) (node (lf 11363716799950966136868) (lf 8043618180232095678508) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1761367) (lf 1157516374034399258) (lf 1761367) (lf 1761367)) (node (lf 1702429936701104186) (lf 7453223274187839537166) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 8043492070650799079562) (lf 7527055291976643887128) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094074925) (lf 7896134305132256542774) (lf 4094074925) (lf 4094074925)) (node (lf 138003407855819) (lf 909835987185123398) (lf 138003407855819) (lf 138003407855819)) (node (lf 3449251) (lf 11140972582) (lf 3449251) (lf 3449251))) (node (node (lf 161631296618535) (lf 7822131141761518780444) (lf 161631296618535) (lf 161631296618535)) (node (lf 1736904) (lf 9372081014206750490710) (lf 1736904) (lf 1736904)) (node (lf 1810641) (lf 108860778528776) (lf 1810641) (lf 1810641)) (node (lf 3408193) (lf 909835981346619414) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10403045515) (lf 3506557) (lf 9224317882944665042980) (lf 10403045515)) (node (lf 34637770711055) (lf 7600896314765679738910) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439662223) (lf 10805788698) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104664576213) (lf 747674511339733004) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724190736521) (lf 6346382606463792283672) (lf 9076743951245441122378) (lf 79724190736521)) (node (lf 16577405111) (lf 9371927868729675431980) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002144061571270) (lf 1157562553523453978) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 909805197302775822) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939724) (lf 7379517368183718068248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 9298086856935755857978) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 111061479833674) (lf 8389369941) (lf 8389369941)) (node (lf 3227927) (lf 135253218738246) (lf 3227927) (lf 3227927))) (node (node (lf 22542605918217) (lf 7600842270470639566876) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789254) (lf 141296371154952) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2023655) (lf 7748371176069194350600) (lf 2023655) (lf 2023655)) (node (lf 3244363) (lf 7382859798) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112709673787531) (lf 8043483056850111528976) (lf 9076743931454231822374) (lf 112709673787531)) (node (lf 3288719405) (lf 9371909846634584522782) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 17248698450) (lf 16174948559) (lf 16174948559)) (node (lf 1684412239320891446) (lf 909804097925365772) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 31337759301641) (lf 7600770210677578252312) (lf 9224471030620763357266) (lf 31337759301641)) (node (lf 12416639157) (lf 9298077843139431333934) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 1125990077601628196) (lf 14564384969) (lf 14564384969)) (node (lf 69826975227999) (lf 14093533206) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 122608365592731) (lf 7822320290746845429784) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819292319) (lf 8855365009061525962828) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 1157562557281550418) (lf 6376087631) (lf 6376087631)) (node (lf 3473693) (lf 16778215532) (lf 3473693) (lf 3473693))) (node (node (lf 1400875) (lf 9297996768450533867548) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9396297740) (lf 1663051) (lf 1663051)) (node (lf 136355549610152) (lf 891787500392595464) (lf 136355549610152) (lf 136355549610152)) (node (lf 3359063) (lf 7453232287984164061210) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 13355835527) (lf 3457393) (lf 7748380198661611896868) (lf 13355835527)) (node (lf 1417261) (lf 6862945487022662680606) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1125988426924900364) (lf 1679437) (lf 1679437)) (node (lf 1648386740367253550) (lf 9395421196) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 113809185431691) (lf 9371720687753653223440) (lf 9076743933653255077930) (lf 113809185431691)) (node (lf 16308953269) (lf 9372026945722454507560) (lf 16308953269) (lf 16308953269)) (node (lf 1089990970819895442) (lf 141301337702422) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13872528070710259286072) (lf 9530343438) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 102815008792731) (lf 9150341748868272947224) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845889723) (lf 9372080992216517935150) (lf 16845889723) (lf 16845889723)) (node (lf 121510733439179) (lf 909820594022334506) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 111061680865316) (lf 3187075) (lf 3187075))) (node (node (lf 3020201989) (lf 9372026936926361485336) (lf 3020201989) (lf 3020201989)) (node (lf 2105533) (lf 9371909876321398472788) (lf 2105533) (lf 2105533)) (node (lf 1056863) (lf 630578721870413832) (lf 1056863) (lf 1056863)) (node (lf 3391789) (lf 1125990074983677974) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 891802893555384356) (lf 110511187435657)) (node (lf 846773498580123812) (lf 8043564129339985739806) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 61028197556295) (lf 945844441963970574) (lf 61028197556295) (lf 61028197556295)) (node (lf 2056435) (lf 6272586616372495335436) (lf 2056435) (lf 2056435))) (node (node (lf 7600842271574581174406) (lf 7600977371862391160848) (lf 9076743949046417866822) (lf 7600842271574581174406)) (node (lf 16443220149) (lf 7896125292435443646508) (lf 16443220149) (lf 16443220149)) (node (lf 52232641470487) (lf 1157533966220705818) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204713140459) (lf 9002749776382260445198) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 8043618172539877081226) (lf 8043564126041450856472) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107757) (lf 8855401025763917086774) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 108862456561734) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 111062083518506) (lf 3383707) (lf 3383707))) (node (node (lf 96218610196615) (lf 9150296715071022415900) (lf 96218610196615) (lf 96218610196615)) (node (lf 1468220762757857351) (lf 9372063014101892137072) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 9127706632) (lf 2105561) (lf 2105561)) (node (lf 3522881) (lf 1107994367903711254) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624369291) (lf 3506559) (lf 1107975676206366756) (lf 13624369291)) (node (lf 97318524510351) (lf 8855274911780210950174) (lf 97318524510351) (lf 97318524510351)) (node (lf 999913480378728590) (lf 11006910500) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104664330421) (lf 7453250294686092181516) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252833928) (lf 7526974227183351070744) (lf 1107996566927278154) (lf 7674638256168252833928)) (node (lf 16577388711) (lf 7896026214343152943150) (lf 16577388711) (lf 16577388711)) (node (lf 1108007568621101254) (lf 1157518573728776228) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 114852675792889672658288700) (lf 78072708431886) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696870935) (lf 7896026202248525037592) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 9150548933142830039098) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 1107996569813041226) (lf 14832853205) (lf 14832853205)) (node (lf 3375385) (lf 13556891722) (lf 3375385) (lf 3375385))) (node (node (lf 101716168335525) (lf 8043591149838238384156) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399367) (lf 1157533965012746248) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 9076536749378697986056) (lf 16577781927) (lf 16577781927)) (node (lf 3375437) (lf 135247849963542) (lf 3375437) (lf 3375437)))) (node (node (node (lf 95118293082253) (lf 6641539514444890226704) (lf 7453376411968333201450) (lf 95118293082253)) (node (lf 7583703085) (lf 9371927861033094037534) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 2105454) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672183) (lf 945832894944395276) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 101165808427144) (lf 8855148807692109463576) (lf 1108019656671527020) (lf 101165808427144)) (node (lf 12416622761) (lf 8855364992568851546158) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 891803996489564198) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889951) (lf 16509747222) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 999903581619609754) (lf 9150485864056349065240) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325151) (lf 9372026965513663807564) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 141303753916524) (lf 8523604055) (lf 8523604055)) (node (lf 3309861) (lf 135256305746036) (lf 3309861) (lf 3309861))) (node (node (lf 163830319906859) (lf 9371864809538799108124) (lf 163830319906859) (lf 163830319906859)) (node (lf 181424653697099) (lf 1157509776025010188) (lf 181424653697099) (lf 181424653697099)) (node (lf 137454725709994) (lf 909801898767892488) (lf 137454725709994) (lf 137454725709994)) (node (lf 3408225) (lf 7748398207562563272730) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1138823) (lf 3539297) (lf 891797395997245466) (lf 1138823)) (node (lf 129204361732267) (lf 8043744272225569259548) (lf 129204361732267) (lf 129204361732267)) (node (lf 113813212455051) (lf 765700456734605324) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930605) (lf 74774173548552) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891648401546) (lf 8043492064049366286352) (lf 9076689890457726533674) (lf 918828891648401546)) (node (lf 11879702697) (lf 7379517376979811090472) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 16778535034) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310323383) (lf 1098955282677874700) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269787) (lf 6420223625954293252120) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 8855401021365870575662) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1157540564095877158) (lf 1794139) (lf 1794139)) (node (lf 1153061709118423230) (lf 108861986488346) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 270365) (lf 7822347312344609701912) (lf 270365) (lf 270365)) (node (lf 499761) (lf 9150548944137946316878) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 141303753916526) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 84669643309078) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541129293829) (lf 3252619) (lf 9224119724561060380708) (lf 22541129293829)) (node (lf 59926403964941) (lf 6420241643651337650206) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432139) (lf 141296773808142) (lf 14027432139) (lf 14027432139)) (node (lf 13577380161132323012656) (lf 108861046964236) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 113811198713999) (lf 7895990169053459496976) (lf 1107978974741250090) (lf 113811198713999)) (node (lf 102266796671122) (lf 8043564137036567134252) (lf 102266796671122) (lf 102266796671122)) (node (lf 1531287651155116117) (lf 134151224066070) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 9445854497302812229816) (lf 6051225688587089690638) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407060603019) (lf 7527046284777389129752) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001260044443) (lf 9372026952319524274228) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139035) (lf 93469293789226) (lf 138003542139035) (lf 138003542139035)) (node (lf 3260675) (lf 135250937036836) (lf 3260675) (lf 3260675))) (node (node (lf 11544101029) (lf 6420178592157042720796) (lf 11544101029) (lf 11544101029)) (node (lf 2105521) (lf 9298140915524447191126) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 7305550239107557474312) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391797) (lf 1107976775717404694) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900812294115631238) (lf 3309947) (lf 909817292064899108) (lf 900812294115631238)) (node (lf 1433647) (lf 6862999530218191224862) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 1098966829294845966) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727597867061) (lf 7453223273088327909388) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361898505) (lf 8855364976076177129488) (lf 1126008766681940038) (lf 44531361898505)) (node (lf 65424767508503) (lf 8855364991469339918380) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 141297579819034) (lf 65426780905495) (lf 65426780905495)) (node (lf 138004481663163) (lf 9076563774274997141518) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10478164982626875817996) (lf 7379508360984463310872) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980091067) (lf 9372080996614564446262) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 1107994370789785670) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 135251339690026) (lf 3293455) (lf 3293455))) (node (node (lf 819750800968704134) (lf 8043537106642709839900) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127007486189767) (lf 137449759055994) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 74774038626312) (lf 1925351) (lf 1925351)) (node (lf 3293511) (lf 1098989367538040854) (lf 3293511) (lf 3293511)))) (node (node (node (lf 24740957921293) (lf 7895891089861657165840) (lf 7748524314949199642662) (lf 24740957921293)) (node (lf 105015105872015) (lf 8043681222930297585694) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965261) (lf 17248370730) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982617780) (lf 9224137725765430362124) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 47830836387863) (lf 6346391613663047041048) (lf 115456103776338) (lf 47830836387863)) (node (lf 3825655833) (lf 7600896323561772761134) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 1157536165915082788) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 1107963581578461198) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 34636696838159) (lf 7379535382582227583000) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 9298140900131284402234) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 141301337915474) (lf 16980353237) (lf 16980353237)) (node (lf 3522841) (lf 14093762642) (lf 3522841) (lf 3522841))) (node (node (lf 11342766217) (lf 7379535384781250838556) (lf 11342766217) (lf 11342766217)) (node (lf 14564270279) (lf 88519813742600) (lf 14564270279) (lf 14564270279)) (node (lf 16712081577) (lf 7748398197666958622728) (lf 16712081577) (lf 16712081577)) (node (lf 3195219) (lf 7305649328194964455450) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 872488965) (lf 3244399) (lf 945840591391571994) (lf 872488965)) (node (lf 129205167055019) (lf 9371927859933582409756) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 909815644810723340) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792233005) (lf 78074720927756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 9371657637358869921808) (lf 909820590599782442) (lf 25840603766799)) (node (lf 11879686289) (lf 7822320299542938452008) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 141298384551958) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372063017957968232630) (lf 84671925010446) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 50031738740763) (lf 7379454317788934766616) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751533025091610) (lf 8855419035764380090414) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909840411) (lf 141298385141798) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056893) (lf 10335666202) (lf 1056893) (lf 1056893))) (node (node (lf 1319069) (lf 9298086838244058185752) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 9150566958536455831630) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 1157562559563251828) (lf 17114587351) (lf 17114587351)) (node (lf 3457321) (lf 891802890870751254) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134925950981) (lf 3375481) (lf 765702103854563364) (lf 40134925950981)) (node (lf 97318390292645) (lf 8043555122140730982430) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 1157516373229092878) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846332147) (lf 9396142092) (lf 16846332147) (lf 16846332147))) (node (node (lf 113810124955783) (lf 9297942718657935556624) (lf 909835983762571334) (lf 113810124955783)) (node (lf 133053390700690) (lf 9371765739143089799212) (lf 133053390700690) (lf 133053390700690)) (node (lf 16443449557) (lf 137449758998550) (lf 16443449557) (lf 16443449557)) (node (lf 68727731871803) (lf 6125057700878335901710) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120409073901723) (lf 6715398552731947221016) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124077) (lf 9371846809433940754486) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 1157560355573907498) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326211) (lf 111061815083046) (lf 3326211) (lf 3326211))) (node (node (lf 30239724216359) (lf 7379409283991684235292) (lf 30239724216359) (lf 30239724216359)) (node (lf 14228750536) (lf 9372026971011221946454) (lf 14228750536) (lf 14228750536)) (node (lf 2105567) (lf 90169080578056) (lf 2105567) (lf 2105567)) (node (lf 3359035) (lf 93465736462358) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10403029131) (lf 3416479) (lf 945846088949710884) (lf 10403029131)) (node (lf 25841409253391) (lf 9371765731446508404766) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439695047) (lf 1157562552718147598) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389566517) (lf 9076536751577721241612) (lf 8389566517) (lf 8389566517))) (node (node (lf 82209907429036952849072140) (lf 9372080975723843518480) (lf 945866979670638666) (lf 82209907429036952849072140)) (node (lf 11437512784544570728470) (lf 9371909854331165917228) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804653068499) (lf 1107974029354909722) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034554964132026) (lf 891790798927478798) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914386186381) (lf 8043591147639215128600) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 7896134307331279798330) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 945866983227408458) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 13288439878) (lf 3490065) (lf 3490065))) (node (node (lf 1035927981531652230) (lf 9371720694350722990108) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575865450695) (lf 10805641224) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 958573) (lf 6272631650169745866760) (lf 958573) (lf 958573)) (node (lf 3457353) (lf 1098993765584617494) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9887797121270329483268) (lf 6862891436130552741904) (lf 7748542329347709157414) (lf 9887797121270329483268)) (node (lf 855780697969082510) (lf 9371873817837565493278) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 7583965201) (lf 13557047370) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 9076689873965052117004) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252047977422454807) (lf 6862900447727854010392) (lf 1098993765584846930) (lf 1252047977422454807)) (node (lf 3825541145) (lf 9150422825756193669166) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 141298250924068) (lf 5973286937) (lf 5973286937)) (node (lf 69827243729007) (lf 11408850966) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 86441664369572614550765582) (lf 9297996766251510611992) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 9372026963314640552008) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 1108000967859552338) (lf 16980353181) (lf 16980353181)) (node (lf 3375389) (lf 901228) (lf 3375389) (lf 3375389))) (node (node (lf 12416524453) (lf 8043618171436002656284) (lf 12416524453) (lf 12416524453)) (node (lf 14564270217) (lf 725157614727577612) (lf 14564270217) (lf 14564270217)) (node (lf 136355549855912) (lf 7453376393276635529224) (lf 136355549855912) (lf 136355549855912)) (node (lf 3342675) (lf 738675008666370074) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 11208302727) (lf 3375473) (lf 6272640672762163413028) (lf 11208302727)) (node (lf 1053937981860438154) (lf 6420223629252828135454) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1053955576194228362) (lf 88520082178060) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129856700463) (lf 639588120148426764) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1216014782356914191) (lf 7600833256674315042832) (lf 945849387484594218) (lf 1216014782356914191)) (node (lf 16174686353) (lf 9371864816135868874792) (lf 16174686353) (lf 16174686353)) (node (lf 1089990970954121427) (lf 111061479538710) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2039929) (lf 108861181181966) (lf 2039929) (lf 2039929))) (node (node (lf 1270064576834289691) (lf 7895963151853741735960) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 103916399583387) (lf 9372026949020989390894) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072629275) (lf 1157562554328760358) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105597) (lf 91270471270436) (lf 2105597) (lf 2105597))) (node (node (lf 24741763391493) (lf 9150548914451132366872) (lf 24741763391493) (lf 24741763391493)) (node (lf 1548473) (lf 9372026966613175435342) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 76974940848136) (lf 17114587295) (lf 17114587295)) (node (lf 3260715) (lf 90167335747606) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92918464454791) (lf 3473785) (lf 7453376408669798318116) (lf 92918464454791)) (node (lf 97318390243469) (lf 7379481342685233922078) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1157533965415399438) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 738667307118805004) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600770206283894702214) (lf 9371765723749927010320) (lf 945864780647383110) (lf 7600770206283894702214)) (node (lf 12416622757) (lf 9297996777246626889772) (lf 12416622757) (lf 12416622757)) (node (lf 48934106587207) (lf 765700457674129434) (lf 48934106587207) (lf 48934106587207)) (node (lf 1702428837122097210) (lf 7748371179367729233934) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 8043618172539944263826) (lf 7600842268271616311320) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4094074909) (lf 9150512902146787754038) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 1157536168196784198) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 134151559610406) (lf 3482023) (lf 3482023))) (node (node (lf 161631833489447) (lf 7895918118056491204636) (lf 161631833489447) (lf 161631833489447)) (node (lf 1736908) (lf 9298239996915272777818) (lf 1736908) (lf 1736908)) (node (lf 2105565) (lf 111059801817096) (lf 2105565) (lf 2105565)) (node (lf 3440961) (lf 945864778902454294) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11476787339) (lf 3539325) (lf 90167336337444) (lf 11476787339)) (node (lf 61026049777679) (lf 7822257243650597011486) (lf 61026049777679) (lf 61026049777679)) (node (lf 999913480378728646) (lf 10335821850) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104933028053) (lf 9076545758776975998988) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674566190327676371080) (lf 6420169582758764707864) (lf 9224317903835385970762) (lf 7674566190327676371080)) (node (lf 135802102669479) (lf 9372026947921477763116) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917878962176198) (lf 747687708901818404) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 68727732084845) (lf 9002920913168100835342) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990895282853224588) (lf 7527091320773662916632) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341815) (lf 9371873833230728282170) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 141300801060938) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 137452242026566) (lf 3277079) (lf 3277079))) (node (node (lf 10920724719606218145800) (lf 8043564128240474112028) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1035945575865442438) (lf 747686057956655112) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892551) (lf 738665112927502344) (lf 1892551) (lf 1892551)) (node (lf 3260747) (lf 135247849947158) (lf 3260747) (lf 3260747)))) (node (node (node (lf 95118293049483) (lf 9371648630159615164432) (lf 9224317884044176670758) (lf 95118293049483)) (node (lf 3288719377) (lf 8855419026968287068190) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 1319020) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 9002920912068589207564) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10330573028833030774806) (lf 7822131139562495524888) (lf 9224480037820018114642) (lf 10330573028833030774806)) (node (lf 12416639145) (lf 9371864819434403758126) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 1157562554194542628) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634616894) (lf 884758) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122608365592719) (lf 7896107267041817853976) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325175) (lf 9298086866831360507980) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 17247879276) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 16375513198) (lf 3490077) (lf 3490077))) (node (node (lf 32438747504683) (lf 9371783744745506291740) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 17248124940) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 9002902895471056437256) (lf 16846250187) (lf 16846250187)) (node (lf 3359067) (lf 7748380193164053757978) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 13356032135) (lf 3482023) (lf 747687705345048612) (lf 13356032135)) (node (lf 26941055131685) (lf 7379454321087469649950) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162635) (lf 1157562552583929868) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648379043718479918) (lf 84671790792716) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 87420906365063) (lf 6715398548333900709904) (lf 93465871220778) (lf 87420906365063)) (node (lf 12550840467) (lf 9372080988917983051816) (lf 12550840467) (lf 12550840467)) (node (lf 1089990970954113170) (lf 10805411862) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13872528070710125068344) (lf 9530359822) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 120407194837147) (lf 9297915701458217795608) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001528610987) (lf 9371765743541136310324) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003542139091) (lf 1157536166317735978) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 115459727441956) (lf 3195139) (lf 3195139))) (node (node (lf 10773132750418941878276) (lf 9372062965723380514840) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1515697) (lf 9372026969911710318676) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 630578722004631560) (lf 761945) (lf 761945)) (node (lf 3440941) (lf 891803990382395414) (lf 3440941) (lf 3440941)))) (node (node (node (lf 110512261177481) (lf 3195259) (lf 9002902910864219226148) (lf 110512261177481)) (node (lf 792728653582860428) (lf 8855220868584682405918) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 43435743043599) (lf 88520216379406) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990867) (lf 693631315676971020) (lf 1990867) (lf 1990867))) (node (node (lf 7600842271574514024582) (lf 7896125277042280857616) (lf 9224317901636362715206) (lf 7600842271574514024582)) (node (lf 16443154597) (lf 8043699245025388494892) (lf 16443154597) (lf 16443154597)) (node (lf 65426781003847) (lf 909815645750247450) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067163867) (lf 9076536752677232869390) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1286173) (lf 9150368770466037219352) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 9150548930943806783542) (lf 8389107741) (lf 8389107741)) (node (lf 8191345281055680184474) (lf 141300532609094) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244301) (lf 115460130095146) (lf 3244301) (lf 3244301))) (node (node (lf 100616656707719) (lf 9297870667660967264284) (lf 100616656707719) (lf 100616656707719)) (node (lf 179225630408775) (lf 9372081028500401651824) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777825) (lf 134149546344456) (lf 1777825) (lf 1777825)) (node (lf 3547567) (lf 1126008766681628694) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624500363) (lf 3539327) (lf 1125990074984284196) (lf 13624500363)) (node (lf 97318524477583) (lf 9150422816960100646942) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480378695822) (lf 17248321572) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135043461982863572) (lf 7748398199865981878284) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1269907) (lf 7600761203478323494936) (lf 1098989367538335818) (lf 1269907)) (node (lf 135802505322663) (lf 8855256906177794457646) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 891802896977936420) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672121417788) (lf 1098956382189486094) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882915351) (lf 8043600154838469885976) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309039) (lf 9298122885732774887482) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 1157560357721391178) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 134153975529546) (lf 3408153) (lf 3408153))) (node (node (lf 92919941079177) (lf 6863008536317934354460) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270279) (lf 909815644542287880) (lf 14564270279) (lf 14564270279)) (node (lf 15503777959) (lf 9224110701968642834440) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 137447141654550) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112711552868493) (lf 6715326490739862650896) (lf 7748524317148222898218) (lf 112711552868493)) (node (lf 3288670225) (lf 9372026940224896368670) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 16375881844) (lf 16174948553) (lf 16174948553)) (node (lf 136905775308983) (lf 9076743917160580661260) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118757994471560) (lf 9150296712871999160344) (lf 1108019656671527022) (lf 118757994471560)) (node (lf 12416622745) (lf 9150512897748741242926) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 1157533967026012198) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889919) (lf 16778215446) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8191210140627843104910) (lf 9298059816646293913624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9371806279240076607646) (lf 9372062994310682837068) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604047) (lf 137449758998636) (lf 8523604047) (lf 8523604047)) (node (lf 3162407) (lf 137455329034356) (lf 3162407) (lf 3162407))) (node (node (lf 163831125213227) (lf 8043708243428550230044) (lf 163831125213227) (lf 163831125213227)) (node (lf 181425459003467) (lf 738678858970333196) (lf 181425459003467) (lf 181425459003467)) (node (lf 8389533805) (lf 9002920909869565952008) (lf 8389533805) (lf 8389533805)) (node (lf 3440993) (lf 765696606296424474) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1204359) (lf 3178861) (lf 9002902905366661087258) (lf 1204359)) (node (lf 102815948431499) (lf 8855419025868775440412) (lf 102815948431499) (lf 102815948431499)) (node (lf 129207314784459) (lf 1157518572118163468) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 1107960283043561480) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828892453707914) (lf 8855148803294062952464) (lf 9224263843047671382058) (lf 918828892453707914)) (node (lf 11879702673) (lf 7896026211044618059816) (lf 11879702673) (lf 11879702673)) (node (lf 1522266157846528083) (lf 17249026170) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204310192311) (lf 1107962482066833420) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673631771) (lf 6641584554839210524696) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 9150548926545760272430) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 91270270517286) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153061708849987774) (lf 111061009776666) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 270361) (lf 7896134288639582126104) (lf 270361) (lf 270361)) (node (lf 1056829) (lf 9298122896727891165262) (lf 1056829) (lf 1056829)) (node (lf 17114587355) (lf 141304022384750) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 84669777526806) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133315338245) (lf 3277175) (lf 7305676355290286866468) (lf 40133315338245)) (node (lf 59926403915789) (lf 6862963501421172195358) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 725164211931660302) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380161132188794928) (lf 111060070252556) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 96217938911371) (lf 8043564121643404345360) (lf 9224471008630530801706) (lf 96217938911371)) (node (lf 133053390700724) (lf 8855220876281263800364) (lf 133053390700724) (lf 133053390700724)) (node (lf 14564368595) (lf 141303619682326) (lf 14564368595) (lf 14564368595)) (node (lf 2056315) (lf 693632415188598798) (lf 2056315) (lf 2056315))) (node (node (lf 120409073885339) (lf 7600833261072361553944) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224227824150619963546) (lf 9372080995515052818484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066955) (lf 141298653577258) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 137449960325156) (lf 3285391) (lf 3285391))) (node (node (lf 12080971941) (lf 6641539521041959993372) (lf 12080971941) (lf 12080971941)) (node (lf 2105505) (lf 9371927891819419615318) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 7748272096877392019464) (lf 1827037) (lf 1827037)) (node (lf 3424565) (lf 891806189405683734) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900812294652502150) (lf 3342715) (lf 9002920925262728740900) (lf 900812294652502150)) (node (lf 26941189349415) (lf 8043591150937750011934) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300615) (lf 1107974028549603342) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121131093) (lf 7748371178268217606156) (lf 8121131093) (lf 8121131093))) (node (node (lf 44531361882121) (lf 9371873810140984098832) (lf 1107994367904038982) (lf 44531361882121)) (node (lf 34638307581975) (lf 9371873825534146887724) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 88521021702170) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372081034555501134042) (lf 7453376396575170412558) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10478164998020239958042) (lf 7527082313574408159256) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685058221) (lf 8043681238323460374586) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1157560357452955718) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 137450362978346) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981531660455) (lf 6862963500321660567580) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 113812943986823) (lf 725156514947497992) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990887) (lf 1098953083653898248) (lf 1990887) (lf 1990887)) (node (lf 3342663) (lf 1107996566926999574) (lf 3342663) (lf 3342663)))) (node (node (node (lf 42333143965709) (lf 8043465042451602014224) (lf 891803992932794406) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 7600977379558972555294) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 13288874054) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 7748524300655548481548) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 6420178589958019465240) (lf 1098993765584830546) (lf 47832447000599)) (node (lf 8120639543) (lf 7896044228741662457902) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 1157540563961659428) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606779068) (lf 10334978070) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 52228882882575) (lf 7600896311467144855576) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 9371927876426256826426) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 115459526344786) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 134154512400466) (lf 3195163) (lf 3195163))) (node (node (lf 97318121808009) (lf 7527109337371195686940) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 1157559253780561928) (lf 13490512009) (lf 13490512009)) (node (lf 16174882985) (lf 765686710691774472) (lf 16174882985) (lf 16174882985)) (node (lf 3227987) (lf 7453223280784909303834) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 945840591525789722) (lf 2483101701)) (node (lf 129205167022219) (lf 9372026939125384740892) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410416439435) (lf 1157536164304470028) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314162220) (lf 6051171644292049518604) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 43432789811215) (lf 7895963147455695224848) (lf 9002920928561263624234) (lf 43432789811215)) (node (lf 16174686381) (lf 7896107275837910876200) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 93469293232150) (lf 185823505596499) (lf 185823505596499)) (node (lf 9150697582724241866934) (lf 90169483231246) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1270046982769180699) (lf 7527028270378879615000) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107371) (lf 9298140893534214635566) (lf 12685107371) (lf 12685107371)) (node (lf 67626072694859) (lf 1157559255793827878) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056889) (lf 134150754304026) (lf 1056889) (lf 1056889))) (node (node (lf 1319065) (lf 9371873814539030609944) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 9298140911126400680014) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 1126035157578367094) (lf 14967038111) (lf 14967038111)) (node (lf 3506473) (lf 909817289648668694) (lf 3506473) (lf 3506473)))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 765702103988781092) (lf 22541666230281)) (node (lf 103915460059301) (lf 9371720695450234617886) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432077) (lf 765700456868823054) (lf 14027432077) (lf 14027432077)) (node (lf 16443662547) (lf 134149814779916) (lf 16443662547) (lf 16443662547))) (node (node (lf 113811198697607) (lf 9371729694952907980816) (lf 9002920943954426413126) (lf 113811198697607)) (node (lf 1482805) (lf 7527109346167288709164) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 141304022384662) (lf 16443482325) (lf 16443482325)) (node (lf 69827243499579) (lf 6272631653468280750094) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120409073868939) (lf 6862972505321892069400) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124061) (lf 7896125297933001785398) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 1125993376136511530) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 115459861659686) (lf 3350935) (lf 3350935))) (node (node (lf 1324087980348211239) (lf 7526983236581629083676) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14228750536) (lf 9298276023513268551766) (lf 14228750536) (lf 14228750536)) (node (lf 1826977) (lf 91268592222216) (lf 1826977) (lf 1826977)) (node (lf 3350935) (lf 93465870680086) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476770955) (lf 3441021) (lf 945846089083928612) (lf 11476770955)) (node (lf 61026049810471) (lf 7379535385880762466334) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 1318934) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 9224110704167666089996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072136) (lf 5829873772398985314328) (lf 945866979804856394) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 8855419034664868462636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 1157560354500165658) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 9002902898769591320590) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230797) (lf 9371756720948718764056) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091053) (lf 8043708259921224646714) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 1157540566511796298) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 13288456262) (lf 3522833) (lf 3522833))) (node (node (lf 1384489) (lf 6862972507520915324956) (lf 1384489) (lf 1384489)) (node (lf 963883583378350214) (lf 17248092168) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 892965) (lf 7305649318299359805448) (lf 892965) (lf 892965)) (node (lf 3162443) (lf 1108000964973576214) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9887797121271134789636) (lf 7600761199080276983824) (lf 9224281855247157641254) (lf 9887797121271134789636)) (node (lf 855780697969049742) (lf 8043735266125826129950) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448525) (lf 17248632906) (lf 14027448525) (lf 14027448525)) (node (lf 69826975031351) (lf 9224263826554996965388) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047979033067543) (lf 7379409281792660979736) (lf 1108000964973805650) (lf 1252047979033067543)) (node (lf 8120639529) (lf 9297996778346138517550) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 1157559255659610148) (lf 8120901657) (lf 8120901657)) (node (lf 69827243728991) (lf 13288128534) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 105014032031887) (lf 9371783742546483036184) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 9372081006510169096264) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1157560358258262098) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 16375513196) (lf 3391773) (lf 3391773))) (node (node (lf 11342749833) (lf 8855274910680699322396) (lf 11342749833) (lf 11342749833)) (node (lf 1646729) (lf 1157503178955145228) (lf 1646729) (lf 1646729)) (node (lf 131956832010408) (lf 7748524298456525225992) (lf 131956832010408) (lf 131956832010408)) (node (lf 3391829) (lf 9076536759274302636058) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 13355786375) (lf 3408241) (lf 7305658340891777351716) (lf 13355786375)) (node (lf 1053944578930204810) (lf 6641584558137745408030) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1053962173263995018) (lf 141296640311308) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 69826438094895) (lf 639588120282644492) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1216014783430656015) (lf 7895981161854204739600) (lf 945849387618811946) (lf 1216014783430656015)) (node (lf 12550856885) (lf 7896134297435675148328) (lf 12550856885) (lf 12550856885)) (node (lf 981902380739747986) (lf 141300800765974) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 13872528070710259515448) (lf 111060204470286) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87421711769747) (lf 8043537104443686584344) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325099) (lf 9298276001523035996206) (lf 12819325099) (lf 12819325099)) (node (lf 104576584825608357357961290) (lf 891806195512819754) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105593) (lf 93469494558756) (lf 2105593) (lf 2105593))) (node (node (lf 3020234789) (lf 9371909843336049639448) (lf 3020234789) (lf 3020234789)) (node (lf 1548465) (lf 9372062995410194464846) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 630578716099051528) (lf 778333) (lf 778333)) (node (lf 3309867) (lf 1098968476816801814) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110510650499207) (lf 3506553) (lf 7748524313849688014884) (lf 110510650499207)) (node (lf 103915460010125) (lf 7600842271570151194654) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139655) (lf 909815644944941070) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023667) (lf 891789696731103244) (lf 2023667) (lf 2023667))) (node (node (lf 7600842263877932630150) (lf 7600896307069098344464) (lf 945864780781600838) (lf 7600842263877932630150)) (node (lf 16443187381) (lf 9371783753541599313964) (lf 16443187381) (lf 16443187381)) (node (lf 48934106587159) (lf 1157518573057687578) (lf 48934106587159) (lf 48934106587159)) (node (lf 1702429936633724986) (lf 738668411462385678) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 8043618172539944263818) (lf 7822203197156533583896) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8389107765) (lf 9371900852629469298742) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855771) (lf 945864784204152902) (lf 138003407855771) (lf 138003407855771)) (node (lf 3514795) (lf 137450094542886) (lf 3514795) (lf 3514795))) (node (node (lf 161631833538599) (lf 8043492070646436053020) (lf 161631833538599) (lf 161631833538599)) (node (lf 1630279) (lf 9372026973210245202010) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 115457848393736) (lf 1810593) (lf 1810593)) (node (lf 3473729) (lf 108858899480598) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624270987) (lf 3359103) (lf 1125990074984267812) (lf 13624270987)) (node (lf 61027123585039) (lf 7896044219945569435678) (lf 61027123585039) (lf 61027123585039)) (node (lf 8191291231262545068174) (lf 17248239642) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028021) (lf 9224119711366920847372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850316) (lf 6862891440528599253016) (lf 111058057265226) (lf 7674638256168252850316)) (node (lf 12819292327) (lf 9372080991117006307372) (lf 12819292327) (lf 12819292327)) (node (lf 1108007568621101266) (lf 1157516374705487908) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727329366109) (lf 945833994321805326) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1302559) (lf 7600878297068635340824) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 8043735281518988918842) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 1098989370558283850) (lf 8389369933) (lf 8389369933)) (node (lf 3293463) (lf 115462277578826) (lf 3293463) (lf 3293463))) (node (node (lf 10920724719606218129416) (lf 8855220867485170778140) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1646665) (lf 765700456466169864) (lf 1646665) (lf 1646665)) (node (lf 1892519) (lf 738665113061720072) (lf 1892519) (lf 1892519)) (node (lf 3293515) (lf 137447141638166) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112710479093899) (lf 6346391609265000529936) (lf 91266847965222) (lf 112710479093899)) (node (lf 7583703087) (lf 9150566932148176764958) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 2105452) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672231) (lf 9076707888363561631756) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 84628054252200188107210760) (lf 7895918115857467949080) (lf 134148204118124) (lf 84628054252200188107210760)) (node (lf 12416639129) (lf 7896134300734210031662) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 765703206922960934) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186097745982) (lf 901142) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 855771900802187406) (lf 8043681219631762702360) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819226783) (lf 8855419052257054507084) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 141303619682412) (lf 6376087583) (lf 6376087583)) (node (lf 3359007) (lf 16509747310) (lf 3359007) (lf 3359007))) (node (node (lf 1342104577880981547) (lf 8043681221830785957916) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486237360290627659) (lf 88520081457164) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846250155) (lf 9076689871766028861448) (lf 16846250155) (lf 16846250155)) (node (lf 3318163) (lf 9224119719063502241818) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 891803995215036551) (lf 3506545) (lf 747687705479266340) (lf 891803995215036551)) (node (lf 33538124898341) (lf 7527028273677414498334) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710733) (lf 10805690382) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584177088541343790) (lf 90169349013516) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 96216999387271) (lf 6862972500923845558288) (lf 1098971775352274986) (lf 96216999387271)) (node (lf 12550856851) (lf 6862972516317008347180) (lf 12550856851) (lf 12550856851)) (node (lf 1744981) (lf 17247862806) (lf 1744981) (lf 1744981)) (node (lf 16712130805) (lf 134149948997646) (lf 16712130805) (lf 16712130805))) (node (node (lf 102814874558611) (lf 9371702677753190219800) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550758555) (lf 8043618184630142189620) (lf 12550758555) (lf 12550758555)) (node (lf 121510733439131) (lf 945849391041364010) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 11006738468) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 9372080980121890029592) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 9372081013107238862932) (lf 1515681) (lf 1515681)) (node (lf 1056861) (lf 9076428662987640897544) (lf 1056861) (lf 1056861)) (node (lf 3457325) (lf 945847186716147734) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 9076689887159191650340) (lf 110512261243017)) (node (lf 846773498580123788) (lf 9150368773764572102686) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 61028197556239) (lf 141296774512654) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007157) (lf 6125057699778824273932) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 9371864802941729341456) (lf 108859034009670) (lf 1187857)) (node (lf 1098981675520925860) (lf 8855355984270085161004) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 1157536165243994138) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067163835) (lf 9224110705267177717774) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 33537051025421) (lf 9297942723055982067736) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107381) (lf 9298122883533751631926) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 108862456578118) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 11409391658) (lf 3326221) (lf 3326221))) (node (node (lf 127005875314855) (lf 9371657643955939688476) (lf 127005875314855) (lf 127005875314855)) (node (lf 179226167279687) (lf 9372081032898448162936) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105553) (lf 135249057988616) (lf 2105553) (lf 2105553)) (node (lf 3211591) (lf 945866977925742614) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7453250302387237781643) (lf 5756068777307456864272) (lf 9224471005331995918372) (lf 7453250302387237781643)) (node (lf 105015105904807) (lf 9297996769550045495326) (lf 105015105904807) (lf 105015105904807)) (node (lf 999912930287337614) (lf 11141390374) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135043461982863540) (lf 765688909715030028) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14161240211) (lf 7895909108658213191704) (lf 1107996566927294538) (lf 14161240211)) (node (lf 1107989974287311014) (lf 9150404811357684154414) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1777753) (lf 1157533966891794468) (lf 1777753) (lf 1777753)) (node (lf 114852675792886373586534460) (lf 1107963581578444814) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696870927) (lf 9150404799263056248856) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309023) (lf 9371909862027747311674) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 1126010968322555978) (lf 16980353243) (lf 16980353243)) (node (lf 3424537) (lf 135253487173706) (lf 3424537) (lf 3424537))) (node (node (lf 11342766245) (lf 7896026204447548293148) (lf 11342766245) (lf 11342766245)) (node (lf 1646791) (lf 945844441561317384) (lf 1646791) (lf 1646791)) (node (lf 16711999657) (lf 747672312182259720) (lf 16711999657) (lf 16711999657)) (node (lf 3457357) (lf 1108019656671526934) (lf 3457357) (lf 3457357)))) (node (node (node (lf 112711552966797) (lf 6862900443329807499280) (lf 891806191956049962) (lf 112711552966797)) (node (lf 7583703081) (lf 9372080983420424912926) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 17248977012) (lf 14027399313) (lf 14027399313)) (node (lf 140204310421719) (lf 9224317869750525509644) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118759605141657) (lf 9297870665461944008728) (lf 1126034055449444462) (lf 118759605141657)) (node (lf 16711622837) (lf 9298086850338686091310) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 909818394999078950) (lf 16711885001) (lf 16711885001)) (node (lf 1153061709118619870) (lf 90170288537626) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 999903581619609742) (lf 9371846792941266337816) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 516153) (lf 9372081008709192351820) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 141304022384748) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 137455463252086) (lf 3211559) (lf 3211559))) (node (node (lf 163831125229611) (lf 8855364982673246896156) (lf 163831125229611) (lf 163831125229611)) (node (lf 181425459019851) (lf 1157515273583230988) (lf 181425459019851) (lf 181425459019851)) (node (lf 7584194637) (lf 945830695786921992) (lf 7584194637) (lf 7584194637)) (node (lf 3473761) (lf 7453376403172240179226) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 1204363) (lf 3244397) (lf 9076689881661633511450) (lf 1204363)) (node (lf 129205167038635) (lf 9150566931048665137180) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410282221707) (lf 891801246301208588) (lf 120410282221707) (lf 120410282221707)) (node (lf 8389500973) (lf 1098953083654619144) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828892453732493) (lf 9150296708473952649232) (lf 7748542331546732412970) (lf 918828892453732493)) (node (lf 16174686383) (lf 9371765736944066543656) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846528083) (lf 141297579147286) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372063017957968363734) (lf 1125976880844750860) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 50029859676187) (lf 6715371531134182948888) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924883483) (lf 9298122879135705120814) (lf 67623924883483) (lf 67623924883483)) (node (lf 52232909905995) (lf 141298385125414) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105473) (lf 115459056353306) (lf 2105473) (lf 2105473))) (node (node (lf 270353) (lf 8043708241229526974488) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 9371909873022863589454) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 1108019657409740916) (lf 14967070879) (lf 14967070879)) (node (lf 3408169) (lf 747687700647411734) (lf 3408169) (lf 3408169)))) (node (node (node (lf 22541666164741) (lf 3309943) (lf 7453250307880231714852) (lf 22541666164741)) (node (lf 90671650296583557193433100) (lf 7527046288075924013086) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14832738507) (lf 1157509776159227918) (lf 14832738507) (lf 14832738507)) (node (lf 140753663295664) (lf 115458116829196) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 113810124955787) (lf 8855220860888101011472) (lf 7748542346939895201862) (lf 113810124955787)) (node (lf 133053122248850) (lf 9297942734051098345516) (lf 133053122248850) (lf 133053122248850)) (node (lf 14832804051) (lf 135250735710230) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979483) (lf 693632415322816526) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102815008776339) (lf 7895981166252251250712) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548349) (lf 7896044233139708969014) (lf 1548349) (lf 1548349)) (node (lf 138003676356819) (lf 1157559256062263338) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293443) (lf 93469628776486) (lf 3293443) (lf 3293443))) (node (node (lf 12081004709) (lf 6715326497336932417564) (lf 12081004709) (lf 12081004709)) (node (lf 9445588753034933305504) (lf 9150666042126304673878) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 639585921259388936) (lf 1827033) (lf 1827033)) (node (lf 3359031) (lf 909820588183601174) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812294652559497) (lf 3375485) (lf 9076707901557701165092) (lf 900812294652559497)) (node (lf 26941189316623) (lf 7896026205547059920926) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 1157560353694859278) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528305913909) (lf 738667312084975628) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82208726765350394861289480) (lf 8043744265628499492880) (lf 1126008766681956422) (lf 82208726765350394861289480)) (node (lf 65425170161687) (lf 8043744281021662281772) (lf 65425170161687) (lf 65425170161687)) (node (lf 119311441748167) (lf 141297579835418) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372081034555501134010) (lf 7748524301755060109326) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 85837127663781805736280076) (lf 7600869289869380583448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 8043699252721969889338) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 1126008769299300422) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 111063962566726) (lf 3440913) (lf 3440913))) (node (node (lf 1035923583082487942) (lf 7600833263271384809500) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118210990497927) (lf 1157502079175065608) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 1107960283042856968) (lf 1990891) (lf 1990891)) (node (lf 3375433) (lf 115455969345558) (lf 3375433) (lf 3375433)))) (node (node (node (lf 42334217707533) (lf 5829873768000938803216) (lf 891803993067012134) (lf 42334217707533)) (node (lf 855780697969082534) (lf 8043708244528061857822) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 7583965257) (lf 17248600134) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511255) (lf 891789699281633292) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447049751) (lf 6641539518842936737816) (lf 1108000964973789266) (lf 47832447049751)) (node (lf 3825639449) (lf 8043618181331607306286) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 141298250907684) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609204125884) (lf 11006148630) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 86441664369572614550798358) (lf 7896044216647034552344) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325111) (lf 9298239979323086733370) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 141301337931858) (lf 16980353229) (lf 16980353229)) (node (lf 3244315) (lf 135254024044626) (lf 3244315) (lf 3244315))) (node (node (lf 11879653541) (lf 7822257242551085383708) (lf 11879653541) (lf 11879653541)) (node (lf 1712329) (lf 1107974028146950152) (lf 1712329) (lf 1712329)) (node (lf 16711753897) (lf 765686710825992200) (lf 16711753897) (lf 16711753897)) (node (lf 3277139) (lf 7748371185964799000602) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 2483134469) (lf 3309935) (lf 9002956948562189631514) (lf 2483134469)) (node (lf 837765199746654346) (lf 9372080982320913285148) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1053962173398221003) (lf 945844441829752844) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826572574799) (lf 6272532573176966791180) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863553039) (lf 6420241635954756255760) (lf 9076707904856236048426) (lf 43433863553039)) (node (lf 11879653521) (lf 9150485872852442087464) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 141298653020182) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957162926262) (lf 91268994875406) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1270064574955225115) (lf 7600815246673852039192) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107355) (lf 9371927869829187059758) (lf 12685107355) (lf 12685107355)) (node (lf 50033349713947) (lf 1157560355305472038) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056881) (lf 135250265948186) (lf 1056881) (lf 1056881))) (node (node (lf 1319057) (lf 7896161310237346398232) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 9371927887421373104206) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 1157562559697469558) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 945846087204503574) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 9076563786369625047076) (lf 40133852274697)) (node (lf 95119232770189) (lf 6715398556030482104350) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738445) (lf 1157518572252381198) (lf 14832738445) (lf 14832738445)) (node (lf 2007283) (lf 135249326424076) (lf 2007283) (lf 2007283))) (node (node (lf 113811198828687) (lf 7896026197850478526480) (lf 9076707920249398837318) (lf 113811198828687)) (node (lf 1387141674337476644) (lf 7600896322462261133356) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1098999269854716114) (lf 747686059164614682) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1702429936701104218) (lf 7305649321597894688782) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 6862900449933387776138) (lf 7379481339386699038744) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8389107771) (lf 9371864823832450269238) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356763) (lf 1157562554597195818) (lf 138003676356763) (lf 138003676356763)) (node (lf 3416479) (lf 11140956198) (lf 3416479) (lf 3416479))) (node (node (lf 1324087980348211239) (lf 7600770212876601507868) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1671368) (lf 9372062999808240975958) (lf 1671368) (lf 1671368)) (node (lf 1810649) (lf 93467615510536) (lf 1810649) (lf 1810649)) (node (lf 3375425) (lf 1107978974740693014) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624254603) (lf 3473789) (lf 9076743930354720194596) (lf 13624254603)) (node (lf 61026049810447) (lf 7527109338470707314718) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439694991) (lf 2105366) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905641320629) (lf 747674511205515276) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 82209907429036952849055752) (lf 6198808653873847435288) (lf 9002956974950468698186) (lf 82209907429036952849055752)) (node (lf 12416639143) (lf 9298140892434703007788) (lf 12416639143) (lf 12416639143)) (node (lf 135804653068487) (lf 1125988427864424474) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372076526007534436538) (lf 7748542316153569624078) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 990895282853224602) (lf 6863008534118911098904) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091037) (lf 8855364999165921312826) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 141300801044554) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 134153707094086) (lf 3211543) (lf 3211543))) (node (node (lf 31338833174565) (lf 7527055294175667142684) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035941177416278150) (lf 88519813021704) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 958501) (lf 7453223270889304653832) (lf 958501) (lf 958501)) (node (lf 3195211) (lf 1126015363751493654) (lf 3195211) (lf 3195211)))) (node (node (node (lf 95117487743115) (lf 7895909104260166680592) (lf 945847188461338662) (lf 95117487743115)) (node (lf 855780147877691534) (lf 8043744273325080887326) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027448521) (lf 14094180434) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537923154006) (lf 7748542315054057996300) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252047979033116695) (lf 7526983234382605828120) (lf 1126015363751723090) (lf 1252047979033116695)) (node (lf 8120639513) (lf 9371783754641110941742) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 1157560355171254308) (lf 14564384981) (lf 14564384981)) (node (lf 69827243728959) (lf 13556596758) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 122606218076303) (lf 7600959361861928157208) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292335) (lf 8043708269816829296716) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 1126015366369067090) (lf 6376087639) (lf 6376087639)) (node (lf 3440925) (lf 16509747308) (lf 3440925) (lf 3440925))) (node (node (lf 6789194545579406164104) (lf 9150422815860589019164) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399305) (lf 10805673996) (lf 14027399305) (lf 14027399305)) (node (lf 136354878521512) (lf 891787500258377736) (lf 136354878521512) (lf 136354878521512)) (node (lf 3424597) (lf 9224110711864247484442) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 11208351879) (lf 3441009) (lf 7453232293481722200100) (lf 11208351879)) (node (lf 1053944579064422538) (lf 6715371534432717832222) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1053962173398212746) (lf 1107974028415385612) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1648386740367253582) (lf 9076437672385918910476) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1216014783430770703) (lf 8043555114444149587984) (lf 9002956957358282653738) (lf 1216014783430770703)) (node (lf 12282405011) (lf 9371909852132142661672) (lf 12282405011) (lf 12282405011)) (node (lf 1089988771796639890) (lf 115459526115350) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 113643749955258445950812216) (lf 115458251046926) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87421711769739) (lf 8855193843688383250456) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819325083) (lf 9372062977818008420398) (lf 12819325083) (lf 12819325083)) (node (lf 104576584825608357357961242) (lf 1157533967294447658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105585) (lf 108862657576996) (lf 2105585) (lf 2105585))) (node (node (lf 2751766533) (lf 9298140881439586730008) (lf 2751766533) (lf 2751766533)) (node (lf 1548449) (lf 9372081009808703979598) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 7748263089678137262088) (lf 778329) (lf 778329)) (node (lf 3326251) (lf 1107975676205760534) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110512261111943) (lf 3539321) (lf 891802893421166628) (lf 110512261111943)) (node (lf 6936768500368374268044) (lf 7895990176750040891422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 1157536164438687758) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846315731) (lf 6051225687487578062860) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842271574581174410) (lf 8043618164838932889616) (lf 9002956972751445442630) (lf 7600842271574581174410)) (node (lf 12685058213) (lf 7600977387255553949740) (lf 12685058213) (lf 12685058213)) (node (lf 48934106488855) (lf 891801247240732698) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204713140467) (lf 738668411596603406) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8043618171440365453450) (lf 7895990173451506008088) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094009373) (lf 8043744286519220420662) (lf 4094009373) (lf 4094009373)) (node (lf 138003407790235) (lf 1157540566243360838) (lf 138003407790235) (lf 138003407790235)) (node (lf 3547567) (lf 108863060230186) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 8855148809891132719132) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757857351) (lf 9372063002007264231514) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 9127690248) (lf 1777873) (lf 1777873)) (node (lf 3506497) (lf 108859033698326) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476885643) (lf 3383707) (lf 1098968476817408036) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 8043618172535514284062) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 936862535504150670) (lf 11007172644) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641074869) (lf 7305676342096147333132) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850312) (lf 7379400274593406222360) (lf 1098989367538319434) (lf 7674638256168252850312)) (node (lf 16577454263) (lf 7600878309163263246382) (lf 16577454263) (lf 16577454263)) (node (lf 1108004270019068102) (lf 765702107411333156) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727329366077) (lf 945833994456023054) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 17044242358287) (lf 7822239225953552613400) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 8043744288718243676218) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 1157559258209747018) (lf 8389369885) (lf 8389369885)) (node (lf 3326231) (lf 13556875338) (lf 3326231) (lf 3326231))) (node (node (lf 97318121824421) (lf 9371729701549977747484) (lf 97318121824421) (lf 97318121824421)) (node (lf 1477229061658451976) (lf 891801246032773128) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16577781959) (lf 9002749773083725561864) (lf 16577781959) (lf 16577781959)) (node (lf 3342667) (lf 134148204118038) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112711552835723) (lf 6420178585559972954128) (lf 1107976775717978150) (lf 112711552835723)) (node (lf 3288702993) (lf 9298140884738121613342) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 1319022) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672215) (lf 945832894810177548) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10330573028833030774792) (lf 8043492068447412797464) (lf 135247849963628) (lf 10330573028833030774792)) (node (lf 16711622839) (lf 8043708253324154880046) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 1157518573862993958) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711701987074490430) (lf 16375513110) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 999887088878043278) (lf 8855337958876459368472) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 17114325167) (lf 9298140910026889052236) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 135250735710316) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 16778215534) (lf 3490079) (lf 3490079))) (node (node (lf 1342104577880981547) (lf 7600977378459460927516) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486237360290627659) (lf 141296639590412) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15772246187) (lf 7748542312855034740744) (lf 15772246187) (lf 15772246187)) (node (lf 3375457) (lf 7305676349792728727578) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1122313) (lf 3539313) (lf 9002758795676143108132) (lf 1122313)) (node (lf 24741897609229) (lf 7895963155152276619294) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052440094493458444) (lf 17248141326) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1648386740299874350) (lf 91268860657676) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113809185431687) (lf 7527055287578597376016) (lf 1107978974741233706) (lf 113809185431687)) (node (lf 16308986039) (lf 7527055302971760164908) (lf 16308986039) (lf 16308986039)) (node (lf 1531274456747122770) (lf 10805428246) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 16712130777) (lf 738668406630432782) (lf 16712130777) (lf 16712130777))) (node (node (lf 120407060603027) (lf 6420241640352802766872) (lf 120407060603027) (lf 120407060603027)) (node (lf 16845856939) (lf 9371864822732938641460) (lf 16845856939) (lf 16845856939)) (node (lf 138003542139083) (lf 1157540564364312618) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227907) (lf 11006754852) (lf 3227907) (lf 3227907))) (node (node (lf 98967590600869) (lf 6198817663272125448220) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105529) (lf 8855419057754612645974) (lf 2105529) (lf 2105529)) (node (lf 1056857) (lf 78074452492296) (lf 1056857) (lf 1056857)) (node (lf 3506477) (lf 91266713174038) (lf 3506477) (lf 3506477)))) (node (node (node (lf 756688309946753158) (lf 3244411) (lf 7748542328248197529636) (lf 756688309946753158)) (node (lf 846771849111306380) (lf 9297942726354516951070) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197523471) (lf 88520216395790) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389599349) (lf 6272631652368769122316) (lf 8389599349) (lf 8389599349))) (node (node (lf 9346855575561) (lf 7896134284241535614992) (lf 1098987168515063878) (lf 9346855575561)) (node (lf 1499191) (lf 9371864818334892130348) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 945844442769276954) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578791611) (lf 7305676343195658960910) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 51129237069837) (lf 9371729699350954491928) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107373) (lf 9372026953419035902006) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 141300532625478) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 11409408042) (lf 3211535) (lf 3211535))) (node (node (lf 100617059360903) (lf 6862945485923151052828) (lf 100617059360903) (lf 100617059360903)) (node (lf 179226167328839) (lf 1319041) (lf 179226167328839) (lf 179226167328839)) (node (lf 1712289) (lf 137448081276936) (lf 1712289) (lf 1712289)) (node (lf 3227975) (lf 111057922768918) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155085) (lf 6346364587667236257808) (lf 9224480012531250675748) (lf 1155085)) (node (lf 96218744414351) (lf 9371783745845017919518) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965263) (lf 17248337958) (lf 7583965263) (lf 7583965263)) (node (lf 1117027414004367540) (lf 765688909849247756) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1728659) (lf 8043483061248158040088) (lf 9076897073632771997770) (lf 1728659)) (node (lf 1515577) (lf 9371765740242601426990) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 909817295487451172) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 1125977980356362254) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 52228882915343) (lf 9297978751853001097240) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341879) (lf 8855419042361449857082) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 1157562556744679498) (lf 14832853149) (lf 14832853149)) (node (lf 3473689) (lf 137452510462026) (lf 3473689) (lf 3473689))) (node (node (lf 11879653543) (lf 8043600157037493141532) (lf 11879653543) (lf 11879653543)) (node (lf 13490512009) (lf 1157540562082611208) (lf 13490512009) (lf 13490512009)) (node (lf 15503794345) (lf 7305676339897124077576) (lf 15503794345) (lf 15503794345)) (node (lf 3490125) (lf 6125057707475405668378) (lf 3490125) (lf 3490125)))) (node (node (node (lf 774704907479523466) (lf 7526983229984559317008) (lf 891806192090267690) (lf 774704907479523466)) (node (lf 7583703057) (lf 7600842277067709333544) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 16510099574) (lf 16174948497) (lf 16174948497)) (node (lf 135805995245751) (lf 76973196804108) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 972878685320454280) (lf 9371657641756916432920) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416524441) (lf 9371873826633658515502) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 1157536166049300518) (lf 14564270233) (lf 14564270233)) (node (lf 1153061709118619838) (lf 91269800181786) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1318945) (lf 7600977376260437671960) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 8043744299713359953998) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 141303619682414) (lf 8523603999) (lf 8523603999)) (node (lf 3227943) (lf 738675003700232214) (lf 3227943) (lf 3227943))) (node (node (lf 102816082665643) (lf 9371873816738053865500) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 747686058225090572) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194605) (lf 945830695921139720) (lf 7584194605) (lf 7584194605)) (node (lf 3490145) (lf 7748524308352129875994) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p36886 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a4820513f809a013c79c44418046055c220832d239111062ca802302ae472400581870182008c01091ad235e1ce442a87f10f560b0416291db05920c2489f8441087e06c43be87810e3a1c943f1883b0ea61abc0758709070e1ec4397876d0292166c2a991b8a27f46b416282c923be1abc89f883aa3bf1c242bd86f6a393472408951dd8e121bda8d7c76b0f5e46ba8edc70b0aae0e1c0a487b123b3212c3b651d78e1e188c8eac3871032206c3da51d3866e089c3cc879d0e5e1ccc3d88771235f46bc8e151d1885242228e7c6330935473608987690e4a1f4c1fe483f8fca1456411883e896f12f425b85150b461fcc42b87f6a3970f741e545778aee10fc25e843b096e168c3fb87390fe6215428a86f70d61472689f8764a38f0134117807ea38b03a43a987250f0206ca8e1c2c1058a0e1a716ce1d057638b28e0c6350b9146fe31a868ca37b0aac31a86391ef920e641c8804a36f44ac1fd51b5809e10a404045958b2a008c8a0c24b0b3943c63c781f88b3b45040fc4595804600840ab824b235a0b1416082c9057e04ec06081870016003410c83370b2a05243b687710e5e1ccc3d8879d070e08a45f885cb0496008c05e807f000e167415583051b0f45048cc459d8c5e18d46c3459582ae0084011824b235a0afc16482c1058a46d40758337001a002c0c380c1043204ec05e859d0a9a0e1c3d8872f0f3208a40d8877d0e3a1d943f18113060a0c1c2ca84bd0b9646f487891b6a37b46ec15590f18c5e18e431d90f0a377037c71345958a9a16741c387af0e721fc42a9859b0b2a46e624584c4a36f01fc00382aaa36b092c01191b38ea61c943c081b0a3631e8c3d2872f0e621ec43b78387235f16740a451ad835a03a48d5c781235320343a951a78e2e1c4c3888b970c222e428d2c24d04a630ba8d1c7170e261c4458c8b130c022bca8d0c5b30b56037c06d853ca33f14448bc519d8b7a0e941d1807b01a946168c283baa3371fd43e1472d8f0a123439687eaa333092c0fe51978e5a1e5a8cac7950e4f00043948726a3270ff48c8d12b03f9463e3968784a31b1e141df918b8e5a1f128c4c83d0e7d461e38b87150bd217ac1ea81cd077606c48c2c7c30fea1e0a8c1c48b230312741d95115a22a0eea8bfc7bd0e3a45f63e783fca2f745cc1df5179897645de1df9175891a45ce3de87d1907a1f8a324c8230fa106be3898711035e192431c86c4a26b0f741e84649835e1924890c6390b911926890864918e11e4621483b28c9306bc38987110b8a1b1c18f85030e2a192432d914f093a2c5418f8791223733642e68d208f230c1488387910e421f942454b1599d617346b94649a2360c1428186491a4e441c3c887210fca45cc2464649860a140c2e581a907220e8c13387150e26348489a824d0f221c843f2848b0c8a192458a51738ba2362425d85d31a8145c63fa87e8a2df0ffc1d9516d901a1f9a8b5c3dd0bd145a612681f8a2cf36248b2c5cb1af1458e12981b4a2c3360c21c8d44a24306bc38987110c6e1b1c298831f2241457e2e98452a2bb0fec8a5c0010fa244e6411871ea2430c1428181a907460e641c88267224234946a991391ae6452c8ae8238a29716cc1d28399229607ec3ca87290faa0fec20e8aa7182a092c6208049029e02128a5c5b3074a0e641118221182a33ac0d181cd029e02140248c41049644fc8a551399aa610641fd87d50e521e546b9913922bb453c8a651478ba2360a890c5c9060a140c89051438cda2c5a5cac66b172944c62e58d409aaf172c6ab5121a28e453c2e991212262441c8a1879522b710e48a4514f8e2a1c4c15d865ca28f451c898d1311a41452688b83fca28f450c88387950e521f541268399074608e40d4839104ce0fec1fe8439154e174c69d4aa78e2e1c4c8a48aa6a2571e5488bc7f50fa92b6e00c8008835f1c4c38885c70be617d488b86c9228e16cc2d5853b0a0606a41c883a304ce171c2e187170e2a44ac6908d73049a2b6c1fe87cf0e3a1df406f81af05552b6e0d487170e220e7c1c884391a76453c6bc8c9d05ba0b2456d860f15bd44ae2d985ab0a76171c8959131a26245662e58d26a2af10e48aac3fd22a70efc8a8d1290f9d44c638a8713226144ae8a385b30b5614ec0d483910746099c2e387150e2644ac2e591311afd453e38a8711099a1a1a8a6c5cb1afd44ae28185c3049a452c38e877d0e2e1c5489581b0835f0afc89581aea2971e3c3e781f907f6452638b87130c0a182c58851478b6616ac29d85c72287353c38a87130b96355c898c4a90cb52a9e55386011549445e2fa83050b861c5438b9131222e446c8959142a28b172c6c4511ba23635fa8a1c24d220e45063c7913f8e3a1df40d85121a242350288bd1171a4d44c62e387150e26197415d9130a27b012489dc011001144e688381fb226f088467551359a42441c6b9513380920022898c1a9225f170c38b871507460e7c896c5e90bd60fb40f7512b839a17aa894c83d0f79449e4118790a24b331c6a9850f1acd448e0da87210efd44862e58d3aa23f2e3c3088b88a23b134c343511b8b9635ca88cc6050c162eca88bc5cb1a4144561ea85e8a227441c888c1b5221f1e3c886c83d0ef9442e21c83bea21332841268c8ea20f09340fe5105849a06d2881c5d90d1144066b3824d1a0543fe233827d0c45) (ReplayFast.packedGroup 6 0x3cac7af8c6d18d2069418c81d9074d2876670850f143a31c631c863b1ed12876670810902ae008450e82bf01d21d3c3a8871d0e421e3c3a08097087a07f479f4a1d99c2143c86981090a060b0409d81570206008405e8089001a0aac15391ad143a021c20c8c711e2a07f489f878f087a1c743a780eb0962126c8264c71854e0acc155833d0346474c0fe878f0e3a1d3c07584b109363da47968c6f18e246ba8f0c1d7074d474e15382b305560cf47938c6118c63d148d7c1d7235d287628180250042008c006801f043201dc8708a1d07e6025c39f871d0f1e29860fa8f14943b28744778a6105f247460c684ff01fd438615990e1033a126424d88e109de47260c680fe99c3434c027810902ae471467086391ebd471601082bf01d21d3c38e878f03fa3ce2670d0d3009e000c2a681090582055c08180210186061c044800d003e0aac15391752372405c8138ce103fa1e3c38e873f0e9e025c07584330ae212c425b90332387176c1e951b9867a0acc7af8c6d18d203e418c8175074e068c14188e4a2eb46cc78c50d38a9a0424160813b02ae00840618187017a003403f8081043245d40fa878f0e3a1cfc3a7809701d603a415f84b10ae2140c004842921a6143c21d91b90c7218ec839801b217546e624d82ab054e438480c801b2069438619f823305663da46378c71235d434e8dc91b30c6a18e431d90e1097e434a8d9c2ab23660a9a8dcd01719c2006c25b9032a3670cfc11982b31ebe31b463491af86320e9a8bac419085245d28d6c18906d605d28bacf39227e10f479f513f812e3a261fc8e718e7e20f43e74e638bb2175c420c01d00111bde3e8877c8d5f0fec2ccc6490fc916563fa884288871d4c3df42c18582008c01081570b32165400584431c42398c37b86af1082094c047805b0fb239c2731c0250046002c8dd8e2f0c6a398c2e485f71c563894129843d07fa06c473ed10d0f9d398e00585d71c46396625e91750779210600f800b0b2a008c01081570b320b0471084430352022437b86af04a6023c3ec8009003a3a1400585d71ce21f862fb85c88fb30ff48e687cf060a1c74155874f057e03a2357c00b0b321abc37bc6351c5d1abe8d682bf05560c148e444b98676476a221c2c1004600840ab85990b2a002c28184430a22144c8dd8e210d5e06a4044800b003e12e426284330dee094c8e8477b812e1dfc3a9c8230e811bde74287d91cf112e673a87d91cdd110e28182c1004600840ab85990b2a06a408180c1030e0224005801f08860fc428791bb09721bdc3a982531c6246ec31c85f5063e1b3c8de82a906e60bc416e8685093639e23a9c599001600348d682bf23a646f418a831f0412081460c817514451bde00591bb004600842cc81a9003e1bdc18f841f237a090c15f91ac8def3a243ec8e7c8973398402e87d91cb5110e0ab800b0886397c25c86af80b6389225cc00b02ae110c7438e5f0972090c20f44b982ae12e401191d08973002c2198e250972016c7104443804600842cc800b04a606c43bf87810e421c943a08753012e03ac219843f0962389425c800300b639842218e56897312e4262c5f7082d12e67318e59070b17cc20b42c1804600840ab85990b2a04ec0608187017a02241c2824304a6094404784c50fc212e400591cd07fa0cb43e787d30e3a1c943a7884101d603a416091af23b61ce435788550e1215e437b44b98042061c3bd83fc896b12e425a85a28ef7002c3e787d30e3a1c943a787690ef51f86281850f0a261f840268f3e8fc3008c0108599035202f4006801f00fe1f8479f50a5877620163de87f18e3a1f3c1fc47e1845e15dc20f905120be1f6631980090fb2007220fc5f5083d1f66266849a8ef7044c074832d061246bc38cc8570f55166616491c4898b04ec006913f098915de06f8f1a898b01fc0408441045e10a478c444188523ce220fc31f042d0e16011815723a2008c0108157235a0b242ca813b017a00342198385237210f421d81b10f021c943a980eb0962107c001804d20fa16641e9441f80fe3cf41179052870b008c1c288050e321dea1c2c433098a0cec1c284410212140c0068595004600840ab91ad05920afc09d80bd083e10f421d850f0a26172c0d887810e4a1d4c07584b10aee001c02687d90c5e18e485247d9893642522bbc07f0aee08bc3ec85d320711f663ec91bd000a037c1e990348fb30c7c82d45778aee3cdc2ccc5d7214515de8e58f36883f1534006800b030e03040118021235a474c16282c9057e04ec0d884330a06008406080c3030e02f4005800d0efa1e0438e872510761d4c07584b10aee107c2cc807f01021064306860f0d621f6411787e10b86105c82385d720651f8611787e1085240ca3f0c3d3000a46f418f8207082e41223ecc7d90852423c1ee85d707951f6621490788b33000c026804f211e41e4221c5d707a5107e2b884430fc21ce43ec8813083e188c30644c588821534006800b030e03042ca80230042055c8d691d3058a0b0409d91db235e052439c876d0ee21fc439787330f621f748e1802302ae4744387859f0b32008c0108157235a0b2406180bd0016003420f877b0e32201430691b9098a46cc07544c58876143c262477b8ef606c220fc3f3083d110601181570882474604b87410e421dfc0d851b9a27e01fc04091d1045e)) (q (ReplayFast.packedGroup 6 0x8c0e1906111da238416080c104620d441c4838d239a47840f78c59057a179c31e82d511f623a41728381097223cc32c88fca3c302f40c381572026418447088ed0276067404388e307520cdc479855302921db43b8872f0e6620543ce8227060e23ac1b6836911fe1104384824f0bca188c47c51cd801a002c0c380c10042008c470802511da0e441c483510d4a239c19985e711f60ba425c91b1056223f431e86470dc6158c479438189ca154c25187ed0fde1cbc398882d0ede1a6c1c081488463007c010901300462384352813b017a003411891cd23c20d1419e807f11d601341838f14a39b238409d91c7056e47a2118c021004a23b401188e10d4a02f400691e723c20f7478b8231010e01fc214804d1e323c54289843b060e4732118c231067e479478a51e198ae316c1d382890522021c47188f9085e3c7437291e0a3cf471c0d38289046a479a8f4c6a502060c948f388eb03ae0c1c79351e78d4a040c631832523cb0c1c47541c38582055c08180250042008c044800b001a007c0e191e5071640cc8f388e11c3a076470f51e7873a46ba8f2c1c30582055c01080230016003400f901320c223848f1ce1d03ba387a8f0c60311f9474e18c82d5238b18e415550f18bce23ea5fec1a71c392fee1448345033a2ff45fd83a699e70ccc8784cf199e233cc1d351c3831a47242dc83a6a3730524158876f10621e928d9c6310b9146be17f8cd6a35b18ac821c5f50b91404e0818089031205d408190130212410a8bac32d05be0bec17f82f5142a285c878c35321c346c415750d3868a0a241d35061831a03e2821c38f011205dc1ba85a70b0e16448e48939011e261a819c18902e9404e1c7808902ee0dac1ba85a70b22472466cc965011e24b266bca1b18d713fc07d4a9194320bfc47547738ee60e1c39a87b694c3317462f83a6943b159c373473f92364744548472599ea33dc1d344b78baa1722220ca3323a223920e1c13b02ae02f400681c3009a01fc040822f08323c9420f842904863c6478f843d227d070e160813b02ae008405e84b70e7e001400380df00fe020410c8441038618d431c8a6088831064002800d0aee3c5478984291e320fec3e787d50e3a1ca43a7879501d603a40fc84bd057e090c78b85db0395070e20c821902ae008422083fb0f9e1f4c3ea871d0e4a1ca43a787690f2a03a408982bf060a0a9415d819d0fe207e4121824f03863cc23f8cf3d0b963d02220c21902ae287422087f1060a410c63582bf01d21d3c38e90f098d708cc11a82a505760acc0ce842f08523cac6368c690392070c1d386e70b860ddc363473f896e055c010873f0c6a18e431d8a619efa3da425f80eb091a1f463e8874e8fe3044c0fa87d98ed220343c9473f896e0b0409d81570042022439f87f10fb2040c0108023017a003453082bf01d21d3c38e87650f1e1f3c0898305055240cc1788219068a07e48098cd719b20b540ba8c6b074d298605e82ab060a044c3b487250f261f4c8198305001a086453047f18e7e12dc160813b02ae008404487f10fb3023c3ec47f1804202f43f882bf01d21d3c38e87650f1e1f3c089830505520bc415b9033043208cc0fc90e11e4d1fc60818023017a0aac1538305235a0acc08987690e4a1e4c3e987f12067021c670c41907f51fc619e8305043208cc0ce81f514260da4631473f801a1cfc3f8804f1e3131c62e5904098d70a041448a128fe31cfc25b82c1027602f403f80810432055c010800d085200248139017003640cc3f890d303f11fc63c787930e3a1c943a7876901d603a408984c3057e0c148de473f858204ec0ab810301121cfc001804f18e2090c83091b3046a08cc3f88c6a98e3008400f8c71034e46bc8dc82aa98e3003411a823322ea47143f8c30519c20aa239fc0bd00fe1cfc04044b7827602f408484b7011e1fc400380df00fe020410c8419143a143c8958f3a943b10a479c824f1eb11fc650e850f18e212dc3f8800d1e2a093c78f47f182ae04ec1608109096e023c50e8021017a1fc415f80e90e9e1c743c787cf2386021c20c83f8a387086411a823303f63c9c16790e185aa318e6308c63074d1fc6044810302ae04ec1608503021212dc0478a1d0a1e1fc400182430042008c05e801f21c2021c20c91c31e4e474c0e151c3849e0fe43e7871d0e9e03ac258849b1ec51fc605e800d00fe020410c84190fe23c54895c3f9225607ea3f8c0bd0102106403f80210046007c87082bf01d21fc43a750e185560a9c8d690e0943b04ec05e8a1d0c72470c0278f5ea387020431c904388523d7a50ec4b7048604241608157001a2874001804f18d6410c8d9d061235f069c0d182f1056e3cac6368c6905aa4782830c2ab054e0cf41598f2b1ebe31b463491af038531ae010800d043245d415f80e90e9e1c743c791b3043208d411981fb20c2346468d82cf18d5287625b813b017a00340408a1d21a546ce0fd9026a1a710a4821d027049e410a50ec13b017a01fc04082c10e7f08d4119873f08522874670c2f11e5631b46348c6b85aa0e9a50ecce105511cfe21491b2896f153408482c10276055c05e8a1d000a001c06f807f0102086420c84b70a1e44fc21e8f62896f055c01080c3030e10a47aa8f2b18d63ce428481f50f1e1c7439f874f012e03ac21984b1096e470c7a34ce18852) (q (ReplayFast.packedGroup 6 0x25e418586a50d5a1aa44ba897b0caa1574371520fa41e036c27b92252445483e237920f0b81486e3148688a41f02f4005800d003e486c06d920ea43711bc90d522b830e28548d88a1719b21d9c384832d028248a63b6872f0f620e1c17292278bce48764c4808f127533ce074837906ea0dc41b58765004a008406081870112002c0068cf3242a164490e5215a42a25f2912c46f00b24882911c46f026e45bc910c3db08a9487e1e28008a43b11bc1ee845aa437016490cc3dd08a9483e09b855b010238b2679c187142a33643b38a110d1f0b8467940e98eca06240128021004603040618187017a0224005800d003e40cc0be85a50b56161c2c685910b2603a408a81170232483c1a383a70d1e242c48e89151226243c3848483011e24444818281240a054a347c347074e022414191b10d1e179c14c921903be0b7290cce630d0d1a3e1418cd9142e0d1c50a85e722ea46f2345c68b0b8a1a3a8dec2ab237a18bc31c86ad0d521b8c4cb520f830e483c482891d121e24240048709011e0b044818907037e484616e86350551483e9078187242248649095211830e02249088283142233641608a1524330aa431a800903760b72908c3a7029638b65098e1c81d302240c4817d0b2616342c385ab0b4a15b43b281750042008c0618187001603a471688cf123a245448987090a9a120c0a189110ed61db439c872f0fe61fe42d184b509c2145c48c86a50d5a1a9c32b890912360cf4371520f8e12252c2f3897c9c5b003400580c1004205d43b280e9017a0224819818902fa16ac869899b0b22061c90782830ece1dcc19b81410ee21ccc3ce8229001600342e58e2ca41f0e9c005800d23b70adc70e499b809601fa3b9c91f011e2492074c089031205f42c9858d0b0e15b43b281750042008c061818700160034908894b01d224144678919122a244c199877281d3022481980db01d1252e384870d13352516003920c8ee715340a084e10ee51d3e39b880281d3003400580bd0eca0224819818902fa16ac90780c30182008c01081752422164c2c885870b5216940aa8187026e012c02b805917fa38745f88e211c4a086414483a7064e0d34218894512d61d9c4a58141057e1db4074872f0e9e1ec438e878f03f207ec047835513120ba41c3496b83ba09924a5c187142a285c3b382e105820d7c8ed896a928b252c4a383f312894846044818902fa164c2c685870b5616942b6818724222414467891d122a244c19981410e1215343b5876d09061ce439789110fe61fe425a85170d4a1ab4353890912360d0c90bc6530dc54846044818902fa161c2d585a90b4a40cc05e920f01b6484290ac709242725444a182c112c5484609b804b00b210c42f383aea41f0624094920d05120cfc1d3520d80fe2ff23b2c1890112007c3b2838b02fa169c07d520b8d324826398882ea35f050c3b9c5a30eda212c3fc4765831203e2241c5470905070e3b9814082eb009401080230182030c0c38089001a040c0ab81c302ea0e2c1c9839d206646bc46688e105f20bcc18088e711d223ec38682c1021a1d9438e874f01d6053c903c5450abe159447b88f3090715bc24152058752020a160c3530581480e0ff81b904c946be1ce801f235d479638682b10f461cbc3d8882d070e0b1c34b41758386055c0818021003e41840ba88cd031647941c4814f240315948ffc5690765127e0c5856900fa0542241c4df0906168c24f91fd8ff247ee42587ec8fff1cd43ff85a2a3ef0da48fb88eaa3f3163c1bd51f786a20dbc1bb88e911fe47d638482c0a3cb055c010801f001a002c06180c10046040c0e1906102ea23340c588e123ca0d1c0a785650ad215ac8f788ef11fa238c8f9c3390f3d47c61e2801c8f371c4c38a871711fa23ec47c8551067219042728603094608a43f788310f3547be5fd91ed80fa0eca8f2c01f001a002c0c380c30182008c01080250206055c0e1906102ea23b447088cd11ce47948f7832706960d3c47188fd0f3e23bc1d488f30c9a069c8f68f20a3df062c0a783a70ad215ac14488ef11fa238c19a879ea3db179c33147df89ba13c427e84f711ea23ec47982e90c8e1544118479f8aaa182c11484210f3e20043ef51eb870e47748f4c7af23cf215c42a51e5801a1c1c38887130e2a23fc47e88fb066a190c17482b10f461cbc3d8838706b20d7c08680e90eca478e41e874ea3c31c1c38887130e2a23fc47e88fb06c6473619a82e90983190c2604175803e008408181c320c202240c4817502ee0dd41c485a50b22053c3b351b1925e023c4b751758cd219b44c95013a0a2143c8244c59942601d41d942c186520b841c382c1055d285e49f808f13192856495808f12a9284e0ee83dd10812846494808f128d1d9e469808f11b51306158838705831e8c42587b084631c3425187ed0e5e1fe441685a309821a5a0e1c1570206008401180c1030e0224005800d03861a9411882df07160e4c81982c111c20be417988e711d20ccc6798a91064a07c415787a523621cc41ad879b11ca089c0ff88e285830e4c1c582df05f60bfc17a91751432285c50a8325066607c415787a523621cc41ad879b1426089c0ff8a1084630b040ab80210046002c006801f20264184470823123c512e608987e50703208c3b34231803e00848098157004a003400581870186) (ReplayFast.packedGroup 6 0x2c006801f022a090c141811b0096015c02c8bf317e22ff45f78e2104ca389410c83a7036e0cfc0fc81330f2a140c39487d507fa023447488eb0582239a08dc283025e483419f8a13055d0456044811b009601645f98bfd17de0a241d3833f0266045428bc583128a05062ac855b076504565f98bef074e0c9c0c38767142205043b787310f4a045208dc0bd025e483419f828902360abe62d8c57074d06b623a921f0b060ffc22a411b8112284a08ac771055d01de18580e902ea009401080c1030e02f4005800d00ee001c0d688ed011624bc08d8283000e045428b876586ee0da41b79214835b01dc0038175017a002c00681ad02373bf408d8e1a8e3b23c40458932835b1d941c8838f00ee001c18580e902ea00940108023018202f4044800b001a045410c8efd1c36314c8e380811e021064214842f1e0a1fcc3ce8433128a0fe42c787cf19b2077438e82bf1dfe1df412581ac8fe700840608187001a090c0fc87950e521f541fc8773811a47dc47346e38f620e1a28bcc511dfa315428b8e1a80ef0c2c0748175004a00840608187001600343b2835107120e4403b88ed011624bc24ac37706d20dbc371921480ef1d941c8838f02ea009405e80890016003403b8efd1c36067403f8087009e106421783a91e0a1dcc219894507f2160c2c487cf092a1c7478387bd0fe60f7478147f3897a0ee23b9c1750016386c05e8077001a3bf40ce808700fe013c21791c71e02007c3b2839107120c2c0748025004203043b9836906de3c2478282ab057618e431d8f0d143a3c4478385410da614344cb4773833a314c1a881870ece1dcc3f9833706ce05049148a1480ef007c3b28175017a0224005800d1dfa386c8e381a71e0208644b5807702ea00944b6824303f21e3c38e87bd07ba10cc1dd8f0292db007c044817508de003477e8a130016386c027896d01d2009466c8e630b4a4862731c36709ee0aa431d862f095d3366219837b060a0f740fd8f030f2e462c1dd496d88de163c90c4077876601dc509496b80160304010830b0eca05d4629879d06d20dbc15147ab81ce25523cec351030e1d9c508833302821db439787b1070e1dc61749226844f0a0c19b81410ee21ccc3ce822703e209aa3b2c30b01d205d40128021004602f4005800d003e1d943d5843318a23bf462a8e1b21a6471c03f80871e02013c20c8f0507f21f3c38e877d056e0e9c0eb8eff129b092c0d8494588de48842e0492b91d2022c49547ab817a1d940448c511dfa315470d90d3238e3c044a2828303ae3bfc12587aa928b0e9c4b5833d0fe5246e25e89848fe71dcc66c81f30f57110404689328ecb314477e8c551c36069c1448517846a0e9a185c01f20c1049e24a84970c6e14fa08dc19d00fd045e2ea81ca822b01fc0d38e3681d305d401280210046030406181870112002c00681890eca03a416f838b206605f42b685870b1a16442c9811b0232045408b81271216247448a891312121c241ac86ad06160bdc1788919120a199c19484b58de60eb68f48386861724743848913090624443568359120e19b416086f3120a215417e873912321fdc27083a90b461524486412787360e2c04482f905e60c044a58127001205c60dc826c824f061c5088a150582336208dc08903120e2c0be85930b1a161c2d2856d073e0e4c0c3811b119e247448a89130e121534241814312221dac3b687390e5e1fcc3fc85a3096a138428b89190d4a1a9c90b891a823702240c4838b02fa164c2c8858d0b0e40cc16f8187017a0be4179811b05e60c04345894b05f20e6c1c58171024e251418583ad22ea2564333895c875b3c8c717822f12d50c2e4a6896d058225820b8c39b071605c4025805712d638720b8c2f907360e2c09b920d03fe0784132411b830e285c3b38a11142a0ccc1af90e081d31d940c480250042008c04480e906ea0c2c08d890b1206023c487859108de05dc08a81170f55046e18580e906f20dd41b8836b07220e241a887650312009401080c10186061c04481710b2205dc08a81170236398c4be8963125e25444ba87090d5a0eb473d85c1227e25e433491bca27f13e42798971090625ca73dc5730e1211c44bb86110dea39ae42a87391026188a1d6c5650ad20eb2731c46f0f57487c22d4171861603a41c481890f5616940b8814e98b331647f647ab80421d940748375001a061c060836b19b20dc450a8379142e1c241608a11004a46c400f830b072206240aa80bd0112002c0bb8115022e046c3d584f109fa13dc8ba868b19e61064731807d0ee6083c1ed87911e863d447ae81f3087644fa731c4f709e2336472583db033a12547358773041e39ec73084bd03e624da3d5ca17142a02f404485e70f56487471684750cd233ca716c68b1cc61a243198009078e134a679cf231c5e067404147ab8b820534716430b81d20de41ba837106d60e441a88765031205d40128021004603040c3800b19e6242c467891d1212241c4818709065a023c0a0890f0ed61db42c8846f0e721cbc3d587b1070e0b9448c830b09fa1ab435485c1122a157448d4cf381d20de41b8836b07220e241a88765031205d401280210182061c044800b19e61b8c9118591241e05da911c37906ea0dc41b5835124551b8e46b897d12c62544384832d02821dac3b687390e5e1eac3d8838705ca)))) (q (q (ReplayFast.packedGroup 6 0xa0c3b584c108de179c1628441031621544ac89930e1a0b044b3834106d20e9c388868b132a19a4640485581ce25743d888550e22258434588cf8cce320242ac18b074e0ddc1b48961129e199c25a895b026b157c09a47b185d21c34193834f070e257c3d886430fbf1cbc3d182b089830a0c0c5844112aa0b843ef85e713121c34160896506820e9c38984c113151f7e1bb8369131a47d44b2476b928e0b143a8c94901ce2504220c36f08811386045818b030e022408d892909c213742d385af0b7213c427e84f7126e24ec49a870d05d2191c24182311272153c3b8893089c311bc045816502c6061c04485e712761c3417482c5126e039c495875109c21c4c49e84c1866a1302270c18b09c217023a8c55f0aca24e4241893489c31384174870d0b06163c49c893f0cce12d4496835b0512247c198838724161eca25ac2e90e1a12d2162c46f0b120f0422d41ad803e003406180c100420094074807701f2061c04488e7035a090c14191f7088223a48788077031603a401080c1030e003438682e905820b14475809706821d041d387210e261d4447e80eb066a190c27091e488830a0c1d6c1b704d90b16174870d03160b044758341074e1c44389871711fe23f447c835f0cd20cd430783ad23bd06b6473818b030e022408d8441058a13742d784f109fa13dc3ef88f511f623cc47e870d05d2191c241834f046223dc0a7854f023e048c0d688ee858b239c8f0846f0316070c47a876b0bce23ec38682c48ed7070c47a88e711d2179c47d870d0cd60b0447592070adb0d04237818b029e170408e81210b1e1a2c5098f228a2f127c47742c5858a481c2e042c585d21c342b685830b1e23dc47f866706c60b141ad88eb096b0ca435684b486b7062c1a08367074d0b161b182e90e1a0a2414888e311f20cc430891ea838711bc0c585892402170207cc18b01f1050e1b781b72421049e093853a80ef03a40ba80250042008c0608187001601dc16f81430386242c50d89c105f60c0c0b18a81058a2a3a0e1c2df05f20bfc180894311da235c28b8978828701dc1cd838b05be03a40ba8021004603040c380890016007c0a1835b11c2233c045816312061a3c0e1832d066e242448081ff04d51a3e386870f1232178448b435b873a31aa0a1c077073e0e741cd838b05be03a40ba80210182061c044800b001a0be417982ff0602050c1ad876b1c3a07640d3868f04c91dae17f82f305f20e7c1ce8187017a02244cd876b0d1f07fc34781328ed70e6c1c9838b04ca076411c435b830e24ac3b5808b06b6233447382c511f51dae47288d3125224ec28bc163058b0ccc38681c2844f023c04688e482870bfc17982f907360e2c16f8187017a022477e8e1b03b2471c77f8f0104ca092c49588d312520b1419990e080ef03a40ba80250042008c06181870016007c03b81431216286c4e091c902ca137427d850115162a3c2a9870d235d050e03b80e902ea00840118187017a0224005800d003e474447088cf0116058c0b2808d1206243c0a1822717e638745f781a503461dbc1a28281026612561b483a6844f0034005801f23a22384467890f028611bc0258081044e0e3c1c8836906de04cc48385830ab6039c2e084f112250c2e31585c8844f266c140804b0102145c4b5414398a23bf462a8c53034a068c3b78281068a24541d3854d06ee0da41b78143123a2424483876b0d5a039c39c891310aa13c42c483c109b219943794115850208f203bc0e902ea009401080c1030e02f4044800b001a0c2c03b811511da235c0458163125e25b45f98bf11c3a2fbc11383890929089e141822714220e9c490822d067e09940db921292db036c4b64a11844e2fec490496d8506012c4cd8009025e246e1b49202822b01dc0748089022a0e3c1c8891b0ede0c5c099491b801603a403b811512da0c2c0128021003e046c1bb836906de04cc0a080db025e0164712891b09e213f41ed868b1c4638bc21d84c31309246e010800b07220e3c1f383dd0b82388c2c085290876246c71349978f7a0ef24b6c04b062e25ae06d812e826b160c2e04115822a01dc18580e9004a008405e800b001a007c09a88db13362fcc5f7811b12d60a0c1d3496b822a003400580bd00ee236c4cd91da928b13dc257411b82361c7246dc28911b504d608a807701d2008c05e80890016003409a83a107460a244cd8e1d03ae1dbc70f8133060a0c74710824b1b0d04d646d899b17e62fbc1d3833d0ede04ce09a800702651dbe237876e91b706741a282ae8fe716042e0479d8506284c00481b903dd1dce2d585ad074d1d9e2c18391071e1dca347c79d02820234347846f0ecd1e9663985cb18f51a3e46d894712ca1a3c4aa479d919a23a4475868f11cd1d9e2c187668ee7156c3b8c3ff1289045608a80db00ed1dbe2c181410ecf1d9c4a24517883208640068305067e0abc8e38c632256145c1d3842918d9145e2148c688237023c0468440822b0c2c03b80e902ea008406081870016003408a811b04860da4099812f0a06012c02b805917fa3884712821903f21e5439487d50ee60ff208dc391071e022408d804b00b22fc43ce83170a2e04ca08dc391071e0224098812f06da046c237921f0b0611542908767a2de13dc2e0411b8f3a1c2450b4115861601dc0748175004203040c380bd0112) (ReplayFast.packedGroup 6 0x258433384b502ea253a0cfc08906020bcc17c839b07260e2c16f818711da239c47488fb0e1a0b04548819f11e6139432391e50662238c113c1ff038709940ec91ed046d067e044839b072602f40bac5650316053c0a98121023a002448d920482370bcc07d8089044e24ac38e811b0116039c49782c5126d046e07d82270e3a0bcc495830105f20e7c1c982df030e23b447388fb0e1a0b04548811b11e6139432391e50662238c0ba84f111ea120c11888f70a9e049428b417588de070c09a88f5090623da08dc2270e3a11bc179892b06020e7c0c580890aca13dc2e081c30b1e23d447f866d0ad903ee0c582ff05ea05d408d8a8301ce2a3427a80fa82eb0bfc0c58cd68237062c63540f980ee03a40ba80250042008c06080c3030e02f4044800b001a007c08d80f911c2242c045816302ca0234481890f033e0d3c38387130e2a1cfc48c83ad0f3a24421d6c717122e0ea4486860118e90d3e1a3818b0d1e0d3c48881ad0b4e16bc278891301ce120c483891506de1eac1d38281075a048c00484c1837e47c21d6c18b024e054420683ff01050d3e1a3846f0316159427b85c1029e054c2c4804b1226039c483836f074e0a04902419f920a067c38387130e2a1cfc8e68918833f2414485846f0d1e067c48881ad09ba169c27884fd1226246424182e90c8e2454118854f121a0ffc22c41ad922211bc09a81ad122a120c489419f921613dc0cf41ad88de062c2c491ff0b81067e485846f031615942e085891226039c483836f035a0e9c140819f0aca062c77e83a902a60c9e0258082835b242c193834b069e240439f879f0752243208dc077031603a401280210182030c0c38089001a007c07c811b11da022c0b18165011a24bc4b78283035a0d1c26083a7075a0ddc1b4836f09ba16bc4be896312a2039c4b984ef09e625c44bc866911de25d43d58751024600243b2c3c9037200723a8c5af068e13860c5814e89831c5c4bb871312f60e4446d89210883180c63a43ad868e0a0c0c583a706ee0da41b7897d12c6254407389730b120eb44bc8669098225c427288ef12ea110409a44c1831615942e0849588da0eba1d6c3ad0761110623683b2875b0d1c0c585650cae053c35180db05c318d415541ad8506062c4a18765035a0e9c38387130e2a25ec8e68978835b1d941418341069e25ec38583ad2425046e00f800d0016030c0608021004a03a403b80f9031605d40c380bd011206b41a382e102c60594046844109ba169c2d785b909e213f427b811b05061dac1d3837706d20dbc34588d3098225644ca896722ea23bc4c887ab0ece1252260c37706de1a2c4a5834701ce1fcc4b0895d0f561d9c33384958f36048c679411b8116061c044811b126e24ec49a80e70e1a24ac24189390f561382220c08d02ca058c0c380bd011213043a887070e261c5424a8441058a26244c589830f3b13943ce444188821c54388868b119e25644ca91751901233e38a871101ce2584467895c91a7255c073898e892b0e445f9849518a91d46141834703160e9c1bb836906de179c4a58751058a26344b28955131219a417288e51306139447789870abe16042e0847512fe153c42ac5a324161fea3a8c34703160a0c1d3837706d20dbc2f3894b0ed611bc09a87510fe625644c9899512ce263c4c884e522ea23ba3f9c0e712ae120c4ad4751868e062c2b2814f02a6012c26fc0db027113060b2808b030e022408d82c5126e039c4958751126a137c26087070e261c5449e893b0f3b19042a885a323fa128a260c46f026a24e4241870d0bce24ea170c347030e02f404482e10982169c2d784f109fa13dc47a88fb11e61c3424188f70f56235c3cdc18b02a2049c027879c8983110447487f311e20b1447a85e711f619ac26088e911ea23ec335870d08de0a0c1a3818b074e04d41bb88f70d16120c3cd88f28fe7110447487f30e0e1c4438a871711fe23ec47c857b06be19a43078e6b23b91fce22088e905060d1c0c583a706a20ddc1b488ff11d615ec46985e711f619a447288f309ca215447788f70abe1fca477c7090a8e1ab43d8c5a30f621bca472c347031615943cd814f02a6012c06d8e2d0b0204e2469c34703160a0c1d3837711fe1c2422088e911ea19b42f3868b0f3623cc24188f70abe1eac46988d782461e72469c347031631640a848558af61c2423a847b11de23e42a7860f0b4647743d8d1e70fed1e6e1a3818b0aca053c0a9804b075233ca170c187017a022408d82e10b7213c427e84f711ea23ec479870d09061e6c47b44e189c2048c20681268f570d1c0c5811f029d1e6e0c5876e85c311bc16288f505c2179c47d870d0ea223cc24188f7026a0e443cd91ef11c51d461a3818b0aca053c0a9804b052e138690f800903760072170c2c511ea23a42f388fb0cd60b84260c7110d163202170c8e9058a23d42f388fb0cd61c342378347031604d447b848311e61594170814f02a6125646d804b240904d60c5813485c311bc0c585650b8215b48fc41ad803e003406180c100420094074807701f2061c04481ad02c6059404684e1098213742dc84f109fa13dc3a8876b08820a0c0c587ab12b2264c4c782e10e1a191c16091e512ce0c9c24a47ab8506062c073895d12ae1c3417487b10c8e120c1d3823112b6153c3b389528ed7261422087aa8983)) (q (ReplayFast.packedGroup 6 0x46e23b8c0390e221c4c5be871716f201e4220c441157d09f601c85b3074a0e6405e827d033a021c041804b029d09f638885b9074a0e7c58f827d0ed71c543888b7b05d21c4c5be8335032213b43ef87150e222dec17487070ecb20b434d42558b7a0e941d1803b01b100e638885b3074a0e6401c876502a627e201cc7110e2a2dec3898b7d0c7e1c5c38a871116f62a4c17685f10ece0644388871316fa0e642d983a502a627e419d8557030616e41cf8039117a095400f802d04fb04044c042558e2e1c445bc846b04fa1c4c5be870707460e440ea87870f121cbc39888490e8e1ecc40b86dd019a0e1c311808904aa09b48d140398e2e1c445bc827d0e2a2dec38385bd074a0e8c06c801f007207544c0878b09da1ccc419869a8ecb1c443b28b1f0e262df438b8b790b7a0e941d1819d03da2afc06c851711791d9e38b87150baa07742f547658e2a1c445bd871316fa190c3b282271ae91d96388871316fa1c5c2fd8b788ec71db4425875a8ea31ccc40c471d873e0e6431e82bc8aab0e8c1cc8241009a08e228bc13b0432180c031808718210b7e34d83d71066206c3e542798ba21a220afc7170e2a1c4c388870716862cfc5a082df1656119c2748517155609e43018625102e1cc43e483d702be017c388833112c20b7c59585bd074a0e8c00f802f01b222ca0afc7110e2e2cfc16f8b2b08ce1c545a087131686145c55586030e0e09e431288150e5e1e640af8d750c862c6c19c839f073208a40c882bc8a2f1c440af871516820b7c3898b43073e0e6428b864316360af438b8715033a17c228bc7110e2a2d04198896105de057c38b8b3f05be2cac27484670e262d0c3838d750d3618044198b2f0e661f2c1eb87110662258416f8b2b003e00bc26e88b2884307b40d1415f8e221c5c59f871516820b7c59584e908ce1c4c5a187070b720e941cf863d02be2aac13c86030c4a205c398882f0d360bbc07e896082bf1c54389871705be17a42e2865d0baa17c431e871107460e7c1cc80c1033a007c120815f066225820afc05f0e221c5c59f871516820b7c59584e908ce1c1c177869b105e1cc40af81850e8e278403c88b304fe033a0afc05f0e221c5c59f871516820b7c59584e90e262d0c383854f02be1804459807b165d0e0e3098d7285bf1c4438b8b3f0a2e2cbc2318713168618042aa871516821c1c1cf839905be017c21087db0fba1cbc3998815109e18941c1827904fa1b745558a870c7a190c58d8551833a0af216fc7110a2e2cbc38e801f0b7a0e941d180d905be22ca0afc7130e222d0c19d85570e2e2cfc235827f030e1c545a08707074a1a6c416882f0e5e1cc43b687470ff6051c06585a30206057c04480771495145e38887131686145c38a8b410e0e0ea459a864109ca154434d882d0e5e1fb425142df8e221c5c59f871316861804608806505be278239fc05900111c7628b87510e39145e3888715168216e41d2839f05de1d8c28b471d8e221c545a08b3509ca1c4c5a186410e2e2cfc39f8601165e180c555870707460e6434d882f0e621d1c1f684dd17ca22cc13f86630cb61c742e284b504811c7602f807b1166061c38e476385da0bbc543803d12c11d463888717167e1c4c5a183a9165e180439fc3ed17c11c7623580ce8d1f144c6a6456d84fe11ac312456b866a1b722a7c33b0aae1a6c36e882d0a8b212c42445178202258226ec5bd074a0e8c03d80d889831cdc3b144b5833a17aa241c1090d5633421d6c0db06490d3e6908c11043e339a198c5b9074a0e7c07e42df8b660e941cc815282cb18dc0b242c58c720c8406d82aa858334846b9824d1a0d08c66a484391b09089e317914e8387014409c41ad891a067e00087e7101a1c8a0bad1270fc9059638987110d8a14d40d741359a76341c1d1839f07320e44008809d193a2f848e1813482c70f541d741358b7216ac1cf83910cca130c16484d905ba25640da88af005e04a63c2918b0779048e1ee83ce8243037c004411b80a2002207dc50d091503e6388858f0b8103a62af812302a1030e1b5812902f50306144819d03dd01de1c885ab02f5008601280210046030406181870112003400f80e900ee062c07c82df073e03ec08d88e11216022c0b18165011a240c487868f024224440d684dd0b4e16bc27884fd122624640738483120e245417889050c8e08c42a7877112190486237839f0316159427b85c1026a163c2c48915123a244c073890705ee0bc448c89050cce12d448484c1023a048208dc0fb05be061c05e808905f20bcc180811b033e058c0b2808d02ea25444b7894312f2039c386897324261d9408e812112e2139432391e5066a25ec2b581c2824315940e1411d8242047400441c3872613820bac30105e60be41cf82df02ea0d3c11382c511a625644a4899309ca191c8f28331124e070c19481ff12cd070e1cd83930716070a113c30105e60be41cd839307160b7c4a389551312260c38684e50c8e0b048f289650662089c492434f831612c407388d312aa25044ae84e50c8e08c438685450a9e1fcc4a985830ee105d618082f305f20e6c1c9834f075a0b144ac894913261c34160817512cd0eb618082f305f20e6c1c9894712aa262438682c102ea25921a7c4f70aca0c0417982f9073e0e6c1c9818b01ce25544a0895d08de04d42e0895b0b1e) (q (ReplayFast.packedGroup 6 0x128a08ec7110e2e060c38a8bb90eb60cc44cc84ed05de03ca063c7070d35026e38987110e2e2eec38a8bb900be0cc44cc818509da0bbc0638721018e1c4438b873514f6026c1988999030a16cc1d28399029e040c025811d066a00245b48847023e0d5c39c8bb50eea15d40b343358e261c4438b8bbb0e2a2ee42328b230c860cd404d8707009604740048b69023e2ed42a586ab0db1031e38b87110662266439a8a7b01c62eac063809b0b7216ac3cd84d501be0024024804b18aa055c60f479b8e2a1c442ec82d90ed718d43444465818e0e7c1cc8767057a031c2ea87670e221c5438b833113321c4c317865b007a17a43b283a90f860a5c232815f0f361daa3e1c09b0b7a16cc1d283a307320024899804d0096035c0a78239010d1e2e40d878a8f371c54388921a8ed71c4438a8717177216e42d58ca909aa1daa3b2c7150e2612a4316865a8ec3012c004475d90621d7239ac46101360024394c5ab074a0e4406d81788e4328342ab81490ec603ca2bec7b3070d11861d280490f3503263978764818f1c4438b83311332031c0648461013600243898bbb0e2a2ee42328b230c8631f419880c70e221c5c4cc80c908c2026c00484650e2a1c4c32e87170e2216e42d5839f072218a431682dd09aa20ca232c7170e2216ac1d28391052e036c0af817901c229ea230c7130e221c5c5dd85b30b560e641c8804d0092012c0278c2b035e0c9429f8c4b16d21aac5da40c9818e026c38887170b560e941c8808902fa29ec0ab8461001201340258cb5019232c2230c0db18a9031e06383398e2e1c542e9916a81931c5c38883a30722022412582651625031e64587170e220e8c1c880c7184603241328339191d032604d87110e2a1c5c5dc833113320bbc27681850e262eec38385b90b660134064801f01ea00243b08735106a1a6c31e86411736046606f84ae819301341c880c7074609b423240c7991632440638243019204642be822f034632840e681b10efe1c8440586188193022404d87110e2a1c5c5dc833113320bbc276818500be007c06880f5119200fc020875d039a0f5439881b10e8e1e0c064872908c21f0c1dd457d872209ce1d18266818f012464587110e2e2c4c06384652211031e04487110e2a1c5c5dc833113320bbc276818500be007c06880f511921d7413987310e8e031a232c09b023208bc00481a70536083a08ccbd119161c5c38883a3073e07bc64481d11531026e3888717000604641e48019002e027404f8b131726026c6488c8b1942442421c8c950bee084c03d841281371c4438b8119066226641e4809b14f6027c5c9857d013a2c4c1b08019002e022438a8bb905de13b40c2805f0e262eec38385b3074a0e6442586650d3220ac41687390e5e1dd43b681690206053c506855702910f2638a87170b7a0e941d180d7006a00cc2f8433984962c4a0b8c3a3072205c2158c00500061c5c38887150b560e941c8801902fa29ec2e983c90bd22eac90f80e31726023461141198e221c5c464811905621194230846904fa2e4c5b58003000a487c2de85ab0852114a08cc7110e2a1c5c5dc833113320bbc27681850e0e09cc13d827716262a6456981b9023203dc5e68761002a1cd462788351096199434c42b18e221c5c46480030e2a2ee4198899905de13b402f871317760e8c1cf88b3003e00bc0168b6b153222f40f7811901060ac432083a917350ac61138c7c8233007c1cf83a30e221c5c0168a99117a07bc0c8871517720bbc276871317761c1c08c80c11646190c19c82b0917b1c5c38885ab074a0e4400b81b9183e05f4589808b14f5046638987110e2e2eec2d983a5073e0e6419d8335065e28345918b69029e030408c8017037229ec60f808b162522ce0c280f7019e215e3ae88310e8d212e38b87110b7216ac1cf839109b20b74419cbab01ca057a1e4c7170e2216f41d283a3079200541e38b9301ae2dac464802f011a2f22410c3c70bd120661278d0a8f4f215c3d34815897a2eaa3f9c8010ec11f7e13a86248fbb33ec68b824d1a7d1f2e02a87ca8fb7155c2d147cb802e00220a4c33b029115ae321856a806f00dc2f447c99a1a32941cf839105ba3624164815e806f00dc2f547498eba20c43fd47338e661d223d5c5b90b560e941cf8391239200440be47a38e721dd40b4479f90ae1dd23cec83d10411e6e02580768aab11042aa80088f3307b40d2478780de0022302cd3b1ac612ec6bc44418e2e1c4c38884410c0a2eea3b8c0d911911dae3358baa8e9b1c543898711177a19ac5d847458b461a6c90487fa8c0b181456a44418e2e1c4422047378e2e1c542f844418c02182c56943398d361e8c425882c84fb1c5c3888b790e262df42fd8c7484530fb41d7403d8e2e1c542ea81e30bd500e6388871716f21c4c5be8399074600e4120844080771cdc3a640398076068c38880390e262df438b8b7907460e44117876704ce2bcc2fd82c080770ebc01c805f03221c443898b7d0e2e2de413e801f007622f40c3827f08d6033c3a2872f0f3200f458f819d157e180c19c8228807b1c4413e803d13021c545bd871316fa190c3b5427d8e221c545bd871316fa1c5c5bc827d0c862c7c0ce844084fb00e402f81910e2a1c445bd871316fa16f41d283a304fa22f406b80490ee227e404285570676067458f82e90306) (ReplayFast.packedGroup 6 0x7c00a8013002203340be845b04da29f45cb809116310b7e1d285bd0746036400880d481cb03941f6839f0e261c441d285b905be03f44ce42df81ca1c54389871116da007c31e8bbd006a1c1c17782de81cb119c1ee84670e261c4438a8bbd0c7a0e941cf85b902022674177870709da1a6c4178831102e00d438b85ab07221d9426982270c5e197432d83a916fa118c40a80e516860b7414b85d50bd606dc58c85550fbd205638a87110ba21a1a233c715073e1c5c1d185f10bd2175411381ee85bf119c27482de8fdf07bc2f547ed8d1603923e1c6290f5717442e447758b7a16ac22c4039807209f23b8c0db00111d361ef83ae81cb1c4c388874d01ca2ec23b6c49d0cb51d8e2e983d28eb70f7c02240e581ca32a233fc67f141627cc08589bc8cff19fc52f810716c91ce62e985c88e6f042c66847318b660e641d28151006a1c4c3888731141e180c4e54731874a01dc2de83a301aa00d438987110e62180c4658b19172e018c0478bec8e6300d43888ac5155228b45688613020e331a063c27d0882031a397c2ed0c4b4754312471d87be010a33fc109020a29e22b5c5d30245120e1cc82b1874608f20a2c711028a275a0a3c30703f50516389871116322c3c2418aee823b042466840c9860e2bba063c71107460e64608823d018b031443980691131031603280671395026e1ee83b0806b1c5c38885b3074a0e6404d803502a6283201ac09b0e221c5c2de83a5074600d406c88c9028a09f40328bf2807311046084035818a026c2de85b3007200d40c187130e221c5c5dd85570676007c0648b9b023a031c0a3809b07460e640348ad3044e090201ac1830e261c4438b8bbb0aae0cec00f80c91736047406381470b7216cc25780df028a09f401a83ae828b16cc062809b0b7a10c2063c0c5013616f42d980c7007310c401c40c78e221c5c00f80c9173616e42d980c70c7a12bc06f809b08320ebc0a280351821051638887170e262eec00f80c9173604742dc85b30c7a0e6420c83af095e037c062809b07461b4c220811f006a08f460d85f5063a14d436540c78eda1cbc41687110e2e0cc44cc8715177213b417780c6823f32f420e8bf8823b031438b87110b7216cc2d583a5073e0e44081817914f604140838b69176a14fc361867e8193031438987110e2e2eec19d85570e2a2ee438385b30b560e941c8864109ca0324081817914f6041c5da853f0a761a9424086d9109a1cc43f784a081931c4438a871717721c4c5dd833b0aae16e41d2839f0eea13940c182ef01ee1d8c0a240c5819215ac38b8711018a2ed42998059023a047c38b87110b7216ac1d2839f07220024008801502fa134c53d8bab01c61dd208fc537234103262b587170e2203145da853723421c5c388856b020603245cd82b10e2a2ee41d1839107320e7c08e91c313320bbc27680c5176a14cc3898bbb0676155c0c187070b7216ac0a2876d0e5e20b434d86990c86199459184d5053220ca064c7110e2a1c5c5dc83a307220e641cf91c313320bbc276871317761c1c32080c9023d0ac6388871707460e441cc839f023a470c4cc85bd074a026c06c88c90ad603145da853300b216e42d580090e6e1ce40168a990562177c269871d1756038c53d47398e221c5c2de83a3074a026c06c88c9178e01941d480388e6f1c4438b83a307220e641cf91c3133216f41d2809b01b223242dc85ab16d600bc1588bdf09a620545ec40c58ad6016438887170b7216ac1d28391018a15c42ba856f172629ec5d5817d0156113426980dd001103162b5810301891c762d58391074a05f438b87150e2216e43d58019002e266426986871095031604d87170e2216e41d2839f01fa03145f9456b81361c5c38885ab074a0e440bc8a7b0ad62ed4083857517f20cc4062c9990e221c5438b8bb905de13b43898bbb0676155c0c1809b0e0e16f41d283a3028a1db4397875b0ff203dc2d1801f018a1dc22b5cc550e221c5c1c885ab074a05e453d8399020a2da439b856b0f862e6c39c86a5064a016c38e47c38e221c5c1c885ab074a05e453d810516d21cdc2dc839f0cff19fc3bac0fd13311c7638e80088cff1c4438b83910b5604741d2817914f616e407180e11756057c247867f09a915ae3888717072216ac08e83a502f229ec082856b16d11ce638987110e2e2eec19d85570e2a2ee4383864109ca1b6442687310fde128a2b5c7170e2216e41d2839f053a057c07e856a869f0e641d1823704fa11041a7473787320e442fb85f306491c763888717072216ac1d2817914f604740ab8c1f0e2e1c441d1839f07320e440088019002e470c4cc80e301c2212c5d5815f0cff174433f85c88ad703844cc4167815601da08ec09b17ee0474388871701360e641d1816704822b4c1128c88823b1c4438b8167023a1cbc424871317760cec2ab871517721c1c2b586dd0e3a2c8a39ac06918210cd60088720806b026c38b87110b7a0e941d1839900ca01a401a416782ce0fb419a403591922b4c06a8035047a1c86029800888cb110413e433582ce07b439b41678e2e1c4408e872f023e2e6c3b687110e2e16f41d183a50136036446487131776155c0c1814900ca00e41d48b6b0e221c5c2de83a3074a026c06c88c90b720e7c0808bcd005e266208fc7110e2e1fb43898bbb0aae1c545dc864109ca))))) (q (q (q (ReplayFast.packedGroup 6 0x82447288d311da0472469c7130b7a0fc42d9843104fa234c470420984fa1c5c5ba8b4716de183c471411f87e216cc2d5853f07320e940a887170e22082408f83070a262d345af89eb16ca2ac430780691829047e08f8cc291b72ac43548ace8413306c20e8d7c840b23cc100807107460e441358c410412012c46d820100e223cc1d183f1072209ac62082090096309c2d985ab07320812104cc3d07e216f42d9820908622fb41268223083a2a7a479c4830092012c47988db835e236a479c4830092012c61383f1040201c42d985ab07320e44102c3250a7e312c10283070a262d32241c201090523c61cc823c91df46dc0fd48ed8baa099a474c3f10b6616ac29f83fb07f2239408ec11d11cf18543098034823b1c5c0a2860f15d22754356811c91cb331c2898d8491c7331c1838d8491b7175461548cf8baa33fa44fc89f1172024443f42018e2217142e18713040222d618f86c6841316f42d984310b562fb461b8c2b187a176c20e8459188230cc21c88c88403016c2d980570b5614fc1d2805300ee0e640268151074616f406a8711072211641008cbd1abe30dc6a988b5041209b4462c67f0bb21bac6ad48b58e2e1c4445a88c519fe094c45388a10c1e22b2462c7110bb617646998d5b087e1bac46248b58e2e1c4446d808d011e28ec3078a408403016c2d980570b5614fc1d2805300ee01341d185bd01aa0e441008205087a10ec6638d851a7e144c2ed826d114b22d44418091114922d6046808f1471081638883a3072231046138c4b0872144c61985db0bae09b462386eb006a184c587420180b616ac02985bd08b216cc02b853f074a01dc1cc804d02a20e8c06a87130e2208046638c15188236142898b8d13f62e3c4608a670d52018c0458b4d158207fc57b420180b616cc02b85ab0a7e0e940298077073201340a883a30b7a03544678c4b19a22384100820511ae236c45a810510d9238660d85bd0b6610c46be841d1191236e46b808b13a2041c57b48d78e2e1c445358a690c2228d2467c057119e144c2868cc10eca332446b80e50da6330a46bc7130d5a1a9c8d38b5104122bf2469c6a716e5233e38b87130e222e245c68b8f0c221aa457b8209169901c60388d20919717142e187130e221b1c09686c4918732d468d87110b6616ac697853f0a261bac5c7473196ee2dd43018aba80e30e8c0388399047a17142e187130e220e942d9839f07223494461805500b230bc1358cb502a2234c46784070d8a1cc469786eb1a5617642eb87251a2e10fc46548cf985e0e8c1d285bd01aa0e6411e8717018e174c68b843f11922a9c30888cf234d234e02a85bd0b56100c22d83c387860eba461cd2507460e6411e8c050b7a16cc2d58d1b086210741d788c311920f0c22948c984fa1c5c389846116e1230e69284390672345a230c60f156e180c5b9407187460e7c1cc8391009209ac2ea85d1119101be23087170e262be45348b910116230c038806f16e2233e3058ac291931c944648d2a91970e9403b8399072246940d78a3513a20c940828ae29193349438885bd0b56013c024804b1a36116461791a5035e10f457f86eb1a5d22f60ab8741812e000489c874082cf0e940b3489983060bac07b4873805e09dc03188b28ca319442e4484d85160352425c61b07f2445c40748498b0a1c12423cadd22862c12419d10f03ed11d623a855b0b8120be3878622905b1c4c17e86550d45054e0c58152822b07fc08a481b851608f240bc635102b037c24d47ed86761b6a3efc5a50b5210c23edc4f10b1211bc2e0474983061c2c3ed433185de13b42d1874901e509e6027841081cb0cc41d285bd0b660e8c1cc80e500920144029805502a209e406c86478b7a16cc1d18399047a10c4063427987da040621883ae81cb0394004839f0662005c19c87170e2a0e4408082bf05ba174431a85eb0bd220540e683d5096204a662f8c67023304a40d941018e221c4c1d2839f066216e400880ff133a0ce438a8b430fda1c5438885b90b56134c26c863b04f1039607287130e221c545de83a50b720e7c3ef8c7d07da04044ce8119173a191c59282970e522d0c62780e114f9046607285b90b6604623efc0e50b7216cc08c83b088cf097c10b433186620f74233474b809a0022331c6331029155617681d488cf0cc438b87150ba617a2198cc1f18ce0cc463c446380961dc21e2c0dd0ec10cc638987110b7a16ac21f845b172d05c6400874a81cb1c4c3888715177a00d4383863d01ca0cc44ce818505de13b434d882f10621d1c40b846300be119c1e488cb04fe11ac31180cf005e00b45b68a9b078a2e5c0b887de878b16f42d583c508b5119e231805f0e261c4438a8bbd0c7a0394198899d05de1c1c276869b105e20c440b8747030a00d404480cb1196027404f8b19172e09d422f86130c45032e13f846b0195118e38987110e2a2ef431e80e506622674177870709da1a6c41788310e8e061401a83a50b660e7c1cc8153141e0b7c465827f08d6118c2338089002e032c066806300ca00bc0168ad516fa2db454d80c10752198a233c7110e26039416f88cb0aaa119a3efc613163115565f980bf183d119e388871301ca0b7c4658bcd08c700d413f87070e261c4438a8bbd0c7a0394198899d05de13b434d882f106211ac3a38185074a16f42d583a30722) (ReplayFast.packedGroup 6 0x1ce4738711234e1aa45c7407187320e4419280710b6616ac29f8d5f197a354c183824d11ce33fc30580a480e316cc2d5853f07320e4419285bd00e201cc06180c711ce457c05240c78e2e1c4c6b988e515622d7c3018b62814b1c4c3888b4d16a61a9c5a84071848616cc2d5853f07320e44192821900e6030c0fd87950fea1f5405288e9093e01c2052c0c707fa239428980a4818f1c5c389871107e62d945af8b630c2a18046b940c391c60c1c052c24d0baa32c2039cd85049a175468940718e2609f45a486a7168d01be2e285c30e2e1c4c38883a50b7a16cc2d583a307320e441008071014a022413580730d8e1b1446580c300de013c206840701aa054411e80c70a2e01cc46581af08c101be03988cb035e01bc4674073874602940448391040209ac03780710e2e16f42d980730096016460687751aa6093c07484311a9e468c111820881d3080403983a3009623c2053c71101ca2c3c3558aee80eb1c5438880e50c7e2c5a039c3a3014a02241c8820104d601c438b8713074a16f42d985ab07320c940398075009e03540a8811d08b6100c20685db018e029c074824f0906029410080710b5616f4044807300ea047422d85db009e0e8c1c8826b080610341cc8325074a03542d98151018e03a408f80a7049e10cc00385c505560afc2209162823b16cc1cc83a5009e054404483a30b7a03541c8832500ee09ac38b87130e6e101c1a7824f023a051410488a113a22b8c0f9806318350d3e2d98399074a054466388e3069e2714512810715611cde2d98399074a054404483a30b7a03541c8832500ee09ac38b8713018e029c28bc24f04121cd457c8afd1142145c4e847358c1e229c0468a3a84132a943078aa0814f16cc1cc83a502a2238c60a834f155a2714032889080eb01cc1cc820107220c941d180a5011209ac0378071197a1dd46a98d5f00ba353c1278209060e2a9c03a8ae080e70294044820107460e6403987350ee901ce44e839904020e4419283a5014a022403b83a304d601c438985b300e6013c0a88737028a0ac408e88d715fa2bdc0538ae285631c4c6c288e3056104760a28717023a183c58547378402029439b807080e70e641008391064a0e8c052808904d601bc0388d5300ba01cc104489d840216cc2d583a3073214fc39ac04f0479120e57489cd15da145c44e44418f061fd43a18095012e110408586ad19a1110638b871316162c3428b89d2823f30041118d0681d30e94044807701d2092c54f8aa314462a74553810b198503a63898d13088232c2037c0a50112080403887130e220e8c1c883f1023e09ac037804b119603a424187350c8e0d3c12788e115fe2bf43538af68c8f1c444628ac481d3029404483a3074a16f4037804b01aa232c1c8820107e209ac08f80710e260e64074812d0906191c39a88c5069e23840f9824f15c507ce0f986a915f923162de83f10b6610c438b8ab715862a8430883828e6b01bc02585bd07e216cc21883a3014a02241c8820104d601c421e873507060d3c1258a9e890701bc02584828e6f093c12584618baa342a037c3a3014a02241c8820107e209ac08f80710b8a170c389871100ba11840d786c70d8a0c14281873507fa1f543fa879503f607f41278d730bfe01ba39ac43d0876342c2ed8d3e88c30e8c044839104d60fc42d985ab07320c9429f84610e6a2b8c5a6824f11c91cd61f885b30b5614fc1d2808900ee10f44728a5701222b9a230c3f10b6616ac29f83a5011201dc389871111c6093c21e88d715fe2bf457b80a78d521cda052c0a5023e118402880550c1633fc0d780a68c1716f42d585db08a5029e2308055009216f42d9820107320144052811f197a0e940a880a70e2216ac1c883250a7e357c33f8d5308a61bac2eb8d5a88c3029408f820100e217142e187130e220e942de85b307460e641c88c37009e0164201840d01aa2fb40a88c270d8a08f461e8c4b064a031c1118441860e236c3538ab2823f16f42d583f122bd031620e822311dd029608f80c500a2015405281af119d029602a8d5300a232f42d98399074a01240a8820100e21c442d583a307220c9429f8d5f0412099c05288c4841332f46af83070b6616ac29f871304121bac6ad85d919fe0934158cae70d4e2bb2104c711006a05143098b52840b20f4155877d057e06d2062c11f040201c42e285c30e2e1c4c38883a50b7a16cc1d18399072209ac6208c37009e016406a8bed02a2081461e8223018a08243628407018e118455e4209984e1c441cc839118960c941838a9d156a185455740c58e2e1c440628aa70c2a184456142058732013c10082b0823f080403885c50b861c5c38987110b7a16cc1f888f3040a01240288431023e06bc36386c5060a140c104827d07f61f543fa879503f607f41a786150c222dc21a7cc15044635ca104c5b307320e940a8820100e20e8c1c883830412090c13391930bb610e4604841d1a75082638b838307e208040388209069e11048c98aa70c1e304403489d488831c5c30a8611234e27f43058734869f16f42d9843104020e941d1864708820d3c06c8d0703b6068a104c71703f61e543fa87d507fa0824307861515490e0e60a841d1ae50826388803508820e0c554411f8b660e641d2804900a205442de83f10862080403885ab07460e44192853f023e)) (q (ReplayFast.packedGroup 6 0x10e428688e082d316ac2d9853d00de171438a87131b1e35c425d8169098a10cc1df87bd107a1f8c244849d113905a60b482311abd23e628688efa2960ff20b4cd8f1ae233446af81458a1e45e209ac5c50b6616ac06f8169092e126c4778145063a04d429f48f39a7e35246a28d3b0dd60394478c5fb006904d62e1871700de1c541d1839f090600440568413075217c40f7822718f2321464082430dd603943e486d3026905162e280df028923be06f839f0722120c47782dd192234fc6a48d4519f60b24375815e91df171406f8169093616cc2d5806f0b86085c18e853f060a084c28184970e2e1c541cf839100220b7415380c10be20f541d4841308660eec3de883d1076321463c8c8111db1bac35a44659ab6353c3758464870716cc2d5853f0e2e1c4c6b98d5311ca0e0c398489d8cb62272474c51307f9235e2e888d691c3447c57b42018e261c441008b5691af312c6238c410dd6039401a85fb187923162e58d68914f340c65886eb097614445d2489d9b16172c6be47938f7e1bac397c8231016187a376c4331025117e393878286c7360c2618ca084eb057c38b87150e261c1c59e8b3115b22cec59c8a4713ba2cb4542845f06c609d40c0833b0c021cba124c12b0f263512095c6ed0255091638b8711048a2bd2038c0710492175438885c50b861c4c1d18391073e0e643928891835e211e19086c6849317442ea8248907f2cc43f3c66917051e8e38b8715174e19a459c47939a6e1db625f8c908ddb12ec2618c988c1700040fe91270e3d103625e8812849301c42e985c30e22171438986c70d8a140c1248305064206bc6878cfb081a33fc2988d03097612343f3880d0f2607f44739178881b10e48c983fd05821f543fa87950b9607ec6868221044e3352124cd0b064206ba038c0710ba217546928d2f1a561bac1d1839f07320e4439282dd02be0b2464741698b7216ac26c40718baa01c2095cd6d097a32a2064c6b5107e1232038c5d30ba20e441cf82dd07460e4413380c901b601c42e287170e261c442dc85ab0556182c26c812b02d2101c6a28ca9049235b425e8b0916062c1c30786a722ed09262e28533093505a62d585b909b2171438a87130e2210343ee88e7049a1bac64580e50f46130c1df8b87175e1ef41ff883d09361f8c880863f1a1a1db4244412b8b5616e426c81030e2e1c4c3838bc11a7e342c6c18ca1080e130c164824902be2ce459e86ed0d4e2cdc299812b1ace291c24681690fc61ddc41e88010f7a1df440e83bd21fe06ca305c5b90b56182c6c784d9080d211626188128f2f239c38b8711169e18445a940c98baa0322158c7970d6a1eb442240c98ba20e8c1c8826707320c940388711113a174c42388c50562342c65880c91a1d0ac621987150e2216cc2d588d711220afc4708aef15d61bac15886670a7a2b944538d7291c3238c375861f2246202a46bc5c50e261c44666830703fa2bbc576878f0d4e20f4573877d2342234e0da88cf857e0aaa462c39907220c942e287110b7216ac20687dd118a342c65886eb060e1e8c1ff8b650a22340c06f88cb89b2126a462c40d08660e641c883250b8a0e7c1268cc7233e359c06f811e914f171438a8713091e196c8a640c98dd6032244ec39f0722363c30585d305ba22462e285b90b560aac20380df09a5211e03785c50b860e7c1c884172342047a409c3bf101300043de883d0e351e8e01a80e504fa18041604737907a265a038c0710baa17442e98d2b07460e441cf83990e4a349468d85bd0b7216ac68b84530872323c26c82dd0592130c598407180e217542e88d5319fe09341d1839104ce356c2e985b90b560e7c1c884d905ba101a038c5d100e11aae389871115fe2bf435486a72325182e6c2824d1a2501c62ea80708a2f1bac30f448380de0022203c7150e22145a122cb870c222e02038c0710e2a1c442de85b90b560e8c1cf839104ce101c2e9845309b20b7412284830a2f211c28b86690cce2b6228bc7110e2a211c0af866b1611120e1cf839105ba16ac2dc84d90e261c448b08ca915ae2bfc57e8af50d4e039c06d81f315ee04ac51a4245873e0e4416e85ab0b721364388840d0fba036c0f98245049a239c3758c8b08c3130c5c3424582061c5c38987071782342c650824504920b24261815f16722cf459886ed0d4e10d459b86230256204c3d18a46888320f4404440d9b06093468744078e2a1c442de85ab1b0a344c6c7824d0ba6114c6a4823115f62bfc3348667080746340da434f9b121d946b6420197461aa45d241f38b8a05161cf8391023f0b74155411d89620efa074c6ad0d560392038c5b30b560e8c1cc8391064a14fc03880731a5e346c65a85131a4a03a42ed85d704ce029c69540e99a4a346c38987110b7a16ac68b84530872030e0528b8f0d522e32039c5b30b5614fc1cc8391064a01cc6af8d5307460e442ea85d104ce029c6ad40738ba601cc2d985ab0a7e0e641c883250e2216f41d18453018602942ea85d104ce45845738aef0dd62392063cd73087234ea061c39907220c941d188e3060e17542e88267199a029e37580a680e7174c38a87110b7a16e42d583a30722114c11885d50ba2099c6c78afb15fe199c26c8af480e316cc2d5853f07320e4419280711a5e346c65a85131a4a239c06180731699030e2de85ab22bd) (q (ReplayFast.packedGroup 6 0x1cc47f877d0a6a1b123bec5ab0b7a00e4044845b07460e44132881904ea174434a8d5b1b1e1aac69546958b5616f401c808908b60e7c1c8866505ba23f2039c03901fe20642d585bd0112116c09280df07460e4413285c50e261c441cc8073113a0c942e882ab057e1c7c57f8afd15c61a543548d8e8e3f00e440c8465036a1df441e878f0e3e352421f8d848e3f1ea41cc8391064a1c7c4718307087e32e23d4cd17087e349238fc81907460e4404482650e2e1c445748aef0c1e07f469246958e261c4457f8afd15c622443548d1308063522039c03901fe206409285c50b861c4c388827500e61b1c362816506bf0c142818cf7232633fa039c03904ea03fc40c85ab0b7a022422d80730ba234944618d2a81ff175407f42ed8e3e000207fc03901120e8c1c8826d0ba623ec48285c30072240c47d806f042e022438b87150e261c4438383a50b7a16ac18e807708b617442f891471a8a33341ea843f15fe2bec57e8a7f146a03fc1af82ed02ae0b2c3d487bb0c7e20dc34a490391f6240c482c5d11a1d240e47d803904a6451a47fc533082d23f656b87150e222bfc3348afa91f701bc2e18217063a1c5438b85f10ba616ac33285b909b200e4044812501be05442d585bd08b601bc2e285c30b66126c24b853f0752104a44ec1250b8a170c38987110a621b12412c80d104904962e9812491231c543888aff0cce2bea092c5d5024920fe38885c50b861c4c36391a105551ef641f8b868d1f023c04888808c8316ac2d9853d0b72134438b87150e22090c241860504022e2c5c48b8f0cce18446c14483848a120c6c246059a921a3c6c7454f91fa343a092c5d10249119667d843f1a150b961cc8391035e0c9213ac89d08ca34fa092c039011217142e187130e2216f42dc85ab07460e4426882751a8a343c6b6860504ca116c6c1843f048a12cc4488713007234ac1258afd0e2a2bec3888aff0e2e2be438383990722363c35486a715c6466457b8325024a1e3c4e8883d0efa458c31f82e50bf6153a302c2751a8a00e4044806f0b8616f42d985ab07460e440a88d8f08b609b410b831d0a7a13143de44838e261c442d985ab170e2e1409a86a90a7a0c745a542758b7216ac2688039011216f41d1839104ea099422d8819080e0afc320848311f623f48b1877d107a1e3c0fc860511fe089c3f4843f22611fa638b871315f2180c57e4641880e0afc2d585bd0072022422d806f0b8a170c38b87150e261c4457a8b0316122c1c582860f1a1634fc6b381b508761e0c6a987f5082e1fa42818485093a1904480c65b1afd206640c824b04a6349240cc81919ed23fe47d860503f2088467284bb19b923f667d84bb1a0523ee68f84bb1a2d23861df91290f1d235e1d183990471229e36980e4913b10f421f8d3290170b2464c919f190d1e4e67d82c919211db6457808b148d09d601c808907460e4413682748d1f12ec6b8466b9a260b246564275873e0e4416e827489bb16ac2de808908b6361469f8d53090610ec09a44839a7e12ec6b342758b5616cc037841f0b86085c18e853d0b72134401c84070906094c67d82751a25120e2d585b300de107c2e18217063a14f401c80890b7a116c6c28d3f098a059c232c43b1aa500e62ea85d300710806100868f19810806288850d1979053e6b38d831a1616e42d5839f07220b7426a814f194105a606e853880e31c5c389803517661aa45af403980e200e40a8c7110b8a170c38988b4807301c446b85d1007104d63898711170a2e1c3538b7e81ff46140da40798e261c4410080e916ba1a9c5ad40398e2216e42d5813509a200e406d91a101fe01e412180392342036c09a806f02d204ac0a884c5086632040b383838f260efa16fc8231015054601c81350256468406d85b90b5613442de845302a2360c6ad8ccd1ada10e40f9c50f16fd054601c85ab026a04ac06d8169234216e4268871102a2080489280e90dd62d720a8c1350072036c14d815080f300e48d080db0b7216ac09a84d100de170c3888217053632040a88d3f00f235220a8c5b90b66171438987150cba12bc2d584d10e2205a463c812b0dd603943e48b990c9a2c820a7c2c9097e2cda01cc039063a07ca01cc5b90b5604d426887110b6614f401c80ff9a7e35246a280799a6e32e437585110eda2e9201cc5ab0b6604d429e807900de00e4262809d815a002201cc13500f205a42d585b30a7a16e4268806f074a16f41cc845301fe07cc0ff8039226602740a7807e80731c441d285bd0b660e640a88431070611943758439158a27fc01c806904f903fe6c18d5b1ada10e4286812b16fd01e62dc85ab026a134403785c50b861c5438987110b66085c18e853d00f234fc6a48d451a6e32e4375851101ca2e945db866b02be0a5432e863f1a8101e609a806f0b86085c18e85ab0b6614f410985b909a205a403c84c5086603fc13a81670dd600242e28711073e0e4400882dd02560a9c203815f018206ac54b42758e22229c68541679ace467c66340ff80de13141d285b9073e0e446668d6d0a22120c008816705ba04ac65480ff14de2cdc070899080f316e42d584d100de17141d285bd073e0e4422987bd0906004416e817902560a9c20380b701820b7c03c84dd04ea227468588e7048922760d582c9152a239c65047bd8e2e1c446c18d5b1ada) (ReplayFast.packedGroup 6 0x63c06a417d831205f20bcc18902f1188e38b862681fb063407e46058e261b9a2a8c7110e09137638a86a282ef06240bb417b831205ea268c7110e051316388870089071c4437f445d8e221bf222bc7130dc90e9638986e086bf016c262429f80f2345a137c1d3070e1ecc134c8310f1109561c385a30e9e1ee2124c5cd2195091e3d78386848b0e1c3dd87b8840300641e941f380920344041416787f6122c0b2c4192301057e06880b282a31274281848a829f0ff409ac5990919047e25d850d22ed027622e85a908ad01f6134838d04dd01e604e879b00f201f469d85cb023e350203cc09d0f361c5404e80390e2201e43198689057e198c258871700fa17a42f583d5039a046468385cb1a1a047e113912e813b01e401c8743013902a62d585bd08b6360c620827501fd027604e876700f20e7c1cc80df0c7601f42fb871f0eca0af4154409d813a17dc03e40a581fe239c203409d80fa01e406f85c70b6616ac1cf8391013a14fc18e811e813b171c3d4807880fb0d7c03cc0790bea059203cc24711e6091c03c807d0bee02a203cc5ab00fa00e438a85c70e2216e488e80530b7a16ac03e85f708a600e438a87170bd617a403c825f002e1d2405a82550e5244ca03cc5b90b56134403e85f70b7a114c2e38623029e07cc03c81350efa10e4320407d848e02943b385ab0b7a027422d83a50b660e8c1cc83910152016c20984170a7a468418e8215048201f40be812e815316ac1d285b3072214e4054820103e6015c18e80db02fa04e2054c5b30b5614e42dc84d11b06137462040a5813a0e441d1826d0b5616f422d85b3014a016c20b829f042d029604e8391074609b42d585bd08b616e426880a51b0a18143918244814b02940a7409d8072014c04e80170d2a119c14e8008813b02a402985ab00721c5c38a85b3073e0e641c8809d082e14f48d0831d042a0b742f585c9054618bc2a8409d8b7216ac268843302ce027412486051a26363c38b839f07220b74335815f02a10276029831d01b6027410b424982ce16ac2dc84d10492199c01c85c90c5e120c37591668907039431f87c882cf014c01c8d0b1b0a360c0b3831d042e090c8c340a98b7a16ac22980a908ce1d241d285ab07221db2054c5b30b5614e42de845300a616e4268814f014a18146af81f304620c740548482814b16cc2d585390b7a114c2dc84d1026a01e43be8439014a0c74320477d9ab612ec6a646418b7a16ac22980390c82461a0a7c5b30b5614e46c28d671aa614340a7476d863a05e23a4c05304be005c05d446780a6119a123c0390e2a1c442dc85ab048d1d0e2fa86b483e716f42d584531abe08c42d585b30a7616e42688d5f1ae218140f98cd08d6b18dc2e440ff81fe1c5438887bc86bf00e41af45958d6a16543ea472384ea10e461b471f81be18ec2dc85b30b560c7429f88ca8a9f10fc8bb41358b6616ac35285390b7213442a78cff087204d2383c72300011a5612f8017039508062dc85ab09a216f4229824900f316cc2d586a50a721c4409a807908720c746ad82010dd62e92333c6a50e2a1c4c38885b30b562eb45d786a90d4e2d645d0829f863a14f2061c25f002e172414f81ca814b029407487130e22030a311c39f07220c7406d811e813b015c04e40a981b6070c054800882bf057c3088b388bbf02fc04a457b8b963432274c039230d127e288848a88cb00e438a87110d121a1c21bc2bf0962100a1afc63b0b910d3e3fa874284a3130c1df42478c6a44720b2c7130e2218e445a41518806202c33541258a22123203bd1371a4901ce3c283fd0f5a1f5a037ca47011a22ba01cc5d50ba6049401c808900de170c2de85ab08b601dc039827508ca105c44e88ff05ca20fc15f871e80e700e403b85ab0b7a022422d812500de170c03988ff0efa17142e187130e22211a039c03900ee20642d585bd0112116c3898391074609b457e871115fe0e640a8832515c601cc3548aa10fd235f2039c12501be17141cc8077072200e440c8151064a0aa4039819d11ad054609285c50b861c4c38886c70d8a059444e835e80ef16ac2de80390112116c1c883a304da01bc2e183a50732084c10b831d00ee054412382750826467424f82510ba2451c21f8d4484a31c5401c808907220e8c136825100e6170c2d585bd08b601bc13a8417024a171438b87130e22177c1a7808d115a22ac39a86671146123c31f8900869f1c5412887170e261c443838877148228ec51f8a33134611ac13f857b0e6a13a43a486230ea21ff2128ca3d011a22a2123c151007202241c883a304da16ac2de845b024a120438a871315f62bf412385d10c7e0d3a123c151007202241c883a304da1a520a8c3a50072022403785c307220e8c1368217063a01dc10985ab0b7a116c38b87150e261c441cc815104ea1194047809111ce104c1288247178234fc8ce849f086e222443388851116221c19d91470cd221ec14a91d705d221e20a8c03902a2174468782531b0505461c8839f0cca0b74037803901120e441d1826d0b86084c2d585bd08b605442d98217063a199441e853f082646741d280770b72136407f87150e221db43f38b86907b049406f85c50f5316e42d588ca81ff1c5438880ff172a057a07fc6670cda2cca039c5d50ba603fc0928039011201bc2e285c30e261c442de85ab08b6)))) (q (q (ReplayFast.packedGroup 6 0xfcc78d4609919617f4304861b03f224968cb88108feb09343d9c7f503f2182446585d307ba1eca3fac795222e174c3fa49218872442c47f83fc923f10e4128491d848607f248dc6370932125c26387fa8a4f18dc24c84970a4e0ec2484c6371212243a48cc6cd0d8e0dcc33349178d9e1b141a1860490f70d2430242f785ee1372293c52710f5244606f82a88feb0f743fa83ce8f0b10ec3c24905a24e07ea480c5cd120a172c48086372072415c25489130a0624441fd891588320eca488c7cf2252037c48884969227037c24c49118962141a480c5cd12011e163c283ba921f12641d5850319c124362e58f949217042c04b4909876612641f4852708e924162e689010b962412483c4a90761241682b89038952026a480c3f3209923fe28184b109c923ee18084dc90f713c426c47fb8a36149c2e047f5886621ea3dec3dd075d139631b849a886b07840e343f38b9a0fcc21a87f50ff61ef4272801711f6235c75748fb887a093c46544e58ff61ef421a84e511af10e41fc87cf107344a488544e58ff61ef41f985cd086a1fd42e5903b0c561fd435788390446017c7f185d509020fc40f8866509ca0fe4219843d1d5e235c121826304b607e411d879522e2122424e88fb0fbe136c2a88acb0c1e2b2447ec4770c4523ee55c83ab07d2135a46bc0510baa071c05a80bb03c6077c06c816f047611e426d8ab890733f8c06d88388ff71ef420c83f30b9a1fd43fd8f16907339043b08fe28f7b0fcc2e687f50f79202e33886930bd21f36238862289cb1f3c3e687d30fae1e7441c916d232e12240fc849d0486072c15f86710ce61a4c30884e50cb514161fe84638b32122a21ac5cd07e61fd446b880b11ae173421a82230a0a1abc72384631fd51fd62ea801b07ba1ff41e784b10fe910d61f985cd11ae23ec21a880b802e202c20c903910023ada442c5cb1d71202e47d88d70b9a202a37fc0010fd6122424e860d80021f14283c3bd07aa0ec2282c8fb11ae17344429038886b23ec46b83f30baa17344058419086a1f8c3f291290f3a449c32486ff03f207ec1fd8243060a140c0e582bf207219c433983bd0d261ba41ea85e90d921884272c6d10c1910d62ea86a50912123424e85070a0a0ec41ea9039077a1efc3e091270c9220940fc81fb07f2090c1aa843503960afc33886730e1a139437a885919d21ffa405c80b075e1f8c1ea9129077a40e247dc8d707e6175400d83dd079e1fd621987f491e7127442548d787e6173425884bb0ffa40e2467c1df038d22d6098818b029a17023dac50f0f6922261a787949097067c244480ba30212223fec01b11390fce3fe85cd111209341f988b51016212c3c78795221a445c1fc8439119d212e12681f90bfe212c21c8f16919f222c7c5480b849a106430485fd03f21e3c3ca844122e2202c30d48b587e61ef2455c3ed07610fce12688ab07e622d4465c3f910961f5c2ff88c3a32e07e245ac3dd0ba610cc21e83cf00323a32365c3df076112161ec83ce87e7106430485fd03f21e3c3ca844122e2186c1f98485093a0f741d546c98d96171c36448ab897e3b9a444c5cd1e3d1ff63fe85cd203a22244559015115b10e488587bf0c9222141fc48ab80323aac21e83dd0feb1ddc3fa48a9849e07e23fec5cd203a22a480a8439097622143fe48a98b9a334c66a85d307ba22741e78589092a21ca44ec5d322690ede21c83b691330034393489180323a7a445c2c90369222625f8f86826b04d41fd471f8e3e0e1a3aac8250ea9221e28787650fc61f948948649077a1df41fd488588321fea3c4c789104d21ee3bb83f88feb0fe43e9916d0fea0ec243cc24b036921de88881f890e70ec41d784ef0ac21702426c301109313cc26e48478b9a405241fc3d5107b12741d84831860a233a411c3050549203612581f890170fcc1d9849d0909201e8b8911702cf143c0b34803839a068a400c43b0ffb454c1fc47fb875e0ecc1ea849d0ff30ef43fbd17309111fd624e84888fdb00043eb83f88fcf0c4415447dd88f2035a3eac42f07651f261b8817c80d702fc03547bd897612fc7c547bb857e0b123dcc3fd096210cc1e947b78a1e0f3c1e8843309621ed61fe85990ec91abe28786af0ec91ece21983ce8f5f02fc00582ed0dfa01aa3d6c33f04791ea615d87a38c720c843d0c0db05511e268b884888f0b0fe43bec3d50eef10641d747378e6e06023b6c3df002a01023b4c41d07f11d96287848c8eaf10ec1df47558ce6123437485030d9d1cd623488728663185439a4185830a0cc23a7c05911fd1cf627388988e771e8c01a472b8e161fb20c1c0790fb905260c181488e530be4869469b8e1a1a6a34cc70d0d311bce38486f28deb1c2437a46978e1a1a5a067c187019d03de0c280f681e7061407940f5830a03d236cc70b0db11b7638586dc8db71c2c36d47238f761e8238fc8010eed00063d680008e371eb43ab47058f5a1cf2381c7f50ea91c0640687688dff208c40346fd90461cea2d1c8030b451b9e3fe85a28dcb1fec2d146e18ff2168a351c7f70b450e1e3db83868cd71ed41c340018e5600020c0c71b000103360c380cc82d706040b546678e222122331c18f1099045619f81148197061c065456d8e1e15b2060c2f9018119063898a1c8c4f239c8d340d9831e0362069c18f01a5035e0c780d681ab) (ReplayFast.packedGroup 6 0xeea0c1c65d0af504a61398a41025200e438b87150e261c442de85ab08a60d8c0c185eb0bd207341ea859d07761efc893864903f60ff4182850301d21b24689459d83e244241268a3c86c71c5c38980a915f909ce52080390e2e1c542f585e9039a0f541398cfb03061672139c43914f504a669d80c71a0e07c416084e88153230c3008af8814b07c41cc83a3006e1d9c11c4037806e1d9c01b801b0252191c01c87170e2a1c442dc85ab0bd606ec0dc80a509b2134c3198688814b16f42d584550e2a1c443458a23014a02a201bc27300721c5c38a803706c5101e0f8897913e509ce19c81a303da0074094c64700721c5c38a87110b7216ac00b801900220d8c0d181cd04e617a41ea840709b2134c3198689057e04a2203c39f072229ac16e8c810e761e4c20385ff1a0d1e4e1cf839114d60b7439d87131a761e4c3018b3c880f046416485ff19390d8e01c87170e2a0e8c1cf87ee84e70e7c1c88017096229ac16e8019148216f42d58273080e114c0c18363049a02946874407880e343c6a2916109d109ce00b839103e209ca323c1f107460e44323801704ce191c00c871700721c544c181a30bd20f5400b81cd14fa2832540c3a3073e0e641c88a6094fb16f42d584530306082453dcd0b194228f651e8119057e0b243b58d82947b12c45358362941b16f42d581f90f1e443422982090362342a323c3390c8d260e01c87170e2a0e8c1cf8983002e00443f7498380721c5c38a8647130617aa323c1f10b7a16ac22a800314820e8c1c88a3d04d631046b982750792191c5068082932717d44c94a6b80721c5438886350d0d29a619c807894bf18bc2e44a4b96c604145044a419a9e355c6a782270b9a338a26fc05709bd28fe289830723251cc638b87130e6128f62de85ab07460e4422c826b041128ee6ba82211a4d28ce671843919b928b600d81c893070e8c1cf80151305288e6bc822119dd265607287170e26265457e4a1d82aa090c05d4a1b806a18040724a178dd6032250ac0130011284e44480969423016c10a48a79a5e262c4538d26930f016c10b47978f2e261a507c04f0852104a40cc23900fd1fa62de841907460e4413585ab08b200e438b871510321fa412783390bd20a7c4fec3d513f920662de841907460e4413585ab08b20e7c1cc82090472206446183390ece0a7c4bd872490331d9c40c4a0d8832349462088c31032282e3b389ff8b9a33aa464c5bd0b660e8c1cc823d0862191c3f488c9182a093c60248c9883a088c4648d2493fb10ec85249fb80360f423b5c0390e2a1c443b549f9845e068a4f9c819188127861d1839f07320e446be8cf1044234ba4ebc049047927563758d7e8cdf1bac337471d802a1c724e9d19107f1272e00591949187230c1fc43ad87320e441d6498b931634924e2c157012d0ac615881fc93831d9c13349bd84a606c24cec01507a126662a286e0932f45243ca49958c1e2c424c9c0570646085a4c7c6a91619261e57187170e22261c577498d9ada1bac6b8498b9a5e1bac6954989863a085a4c3c60f15d1260e00d81ee9303143409a497f88be06ca4bdc07904ea25ea4bec43d087230ca4bdc81909d125e6127824d18551aae14f81830d563522104c7170e2208224bbc00b0e4d25d614a81a6841325cc1048aa892e7239c38b87111586184456249718ab214fa4b7c055001125b61a5823c92cf170c1f183d109e617a2143c2870c45259600d81ca92c701f4135801b050607224b0c37502f5257e31b853501ba12624aec8090775256e1ea85ec92af0aa41538305057e444a4aac0bb0166254e14280d892a310e41fc494f849a1672482c9050f7d252e21c88129293163c22947058e0a1f5a4a3c62b0f39182621e824f0c11250e36c85450dc525068ca81fa927f24641b986050b4a154249ec53501ba1392401c219100524ee144823c821f1c1c380810e927305e405d4937868a0a041d3487b8d9e1b1c2ae887a926b46540fc47e78c720adc3f342fb85f624c627d80fc925f11dc496c28d0c4524ae412878092530aec0d2491580a21dc2405c5d51015243e15f81b292131b5c2a58254920312fc16480ee919712ec1de48918ac210c241cc471079d202e0ee81c68f3b0aec153466388f2198a293c1ed07ca17b21f9c3f3120217343ce88cb0b960014332880b0c1210e421e88390a4e40ea41cc637000a00644488eb90f060f742549117121d202e31b8005049a093c4058839002e3ae4293c4a90a4d20e680f883909522452465c8cb0c1210e421e903500323aca465c24d049e406400b8eb29123202c44588909017006c00c8eaa8f67452c40489208f3b172c3d988cb0b9a24043ce8609087210f481d84a901be337466d880b12522422461c8c30fad1e7646580df1202173446587b30486093449685cb0c6e20e43ce843911ce336c81d892f0952209c88b89088f3b0fe43e791290f3a24bc4958637092e12c4885492f8c6e40ec2ea84a90396172424c8497057e1aec25886710d26196a41cd015203e10e425483f9092e1f3c2588838925b172c20c83b3125712a4790480b9d5e44cc72047f581be0aaa3d9c9010f661fd42ed8243038e072c15f892707ba22742b581df096210cc1fc87cf0f3a202a493c4190f791fd62e588cb0b9a24043fa892692531f5c11188c2924f240c80f48cb8b9a)) (q (ReplayFast.packedGroup 6 0xff238ac42707b6029a389c05b0bee176c00d8987038e084c1b3871185e6189a355c2170c4e084a345c3710b1a05f2336c3fd1ce2025a325c36b02f9191e2fb8a108c4f0a2419f803c8bff07742ea85ee837f005c0df41db831e063400981da8bfb06240c5831d025d076e0ed803e8b83063c0c481bf84be02c2052c4bd22ed01be1cb83a10471009e0c788bf0312220404888a30b7a0384037839d071e0b740db81bf038202941e98027006200043e283bd18c916f60c78189031a2614431808d11e916e631d84968b67176c1e745ab8b1a05da2d0c0ef077e1c6c3e2459d89de15ee2c480a68a0314c420a44e98c720aa225ac2bb054911d631c82a686970d2c270446589de123c26a441b8b36167c2d086a906b2250a174c2e90c861a5a203c5f7042e084c19f828b048110061a68456879318bc15c82a4875b140407e43a787d217ba1d1c04d04260da410a439f8ab6158424c4399810a020414580d68723078416981c8806b00d449b4363806a21ca1adc03511690b0601a891a853f00d43fd4227806a11d20fbc0350fb5060e01a876e81cb00d439440a9806a0d6a053c0350b8100f601a83a680730d1c06d84e0806f19b430f4035806e00d42f98039224100d601e862f006901d62818433082d00d60fb80e5006a01d42fd8d7480eb02a40fb80e5044e29a41d183910da6060c05381f700e9060e0fb80e501521b4c01e86351af229a46908183090200e438885b90b56090c160824f187a005c0e5829909aa327425f864b1641089e1138d7283ef00f431a81f6814f173c053826683ef02a401e829f1ae618bc2e581f6853f02a401e86eb053e18bc6c4429f81521bac8b241f793aa36220c1c03d0c760a7c01e8d6303ee060a14fc0e5006a0a7c2fd8d62853f18ec01e42278da635fa104c50306bd07de31488c4830726346b3412b949629da074c10713e100f601b80390fc200f463a407995da2bbc3538ae6807b00f44ff803d044e453203bc4b5047100f601c85c9015200f403b86a711e101de054803d01d200e438b87150e261c44072807713161a2403c861116ce0a5432e915880f3039403b898b00721c5c38a83a3072201e413381f7086617a401c87110e2a1a1c1d1839f07320e44133872503ee11941e0829e80ef00dc38b871307460e4403b807904ce07dc58884010bfa2bc203cc79b015203943758767080d01de05480e50dd600f40748503006e1c5c38985b90b560934308824f0c4e2d9c1d680770f36311c2268d4509b22ea424d812a80ef00e438a87130e22343c3448295030500f601b80390e2e1c54389871107460e442e4836300f20f24344879b057e099c01e822700ee07dc2058b0d0c222eca0fbc627132901de05486d30d52343412681b50efe449c30381f6807b0e8c1c883c90f36099c38a80390e221a2415f8687096202a42e4807906c60e6411c803d0412088466a824d036a265436986a90e5a01da1e4c0a90072172403c86eb0792101e2e68cee879302a403c86eb044e451203cc0370e220e8c1cc8391006a039403c8603080210145c78ad111ce08e44e08b0e86c700dc01c85c90e220e8c1cc83c9114e262c113803501ca01e411c860306c50f2601c85c90f36172c89782271a4d0d8e2028ad080ef00dc01c85c90bee0e641d182390e2a1c4c01e836300ee1e5c14a865d147633b203bc0370bee01da1b1c7150e2608246b38d7f0cb619742478295156100f601b8401081600f2054cd7d015235f41d1839f07320e442e6822719e10ce6226841685cb088c0fc427d8afe0d943d842759366038446e42718c62410a118c9a11456042451241af81a2010207fc5f506460852054c5cb1b15029e3b38ce680f3286c13e403d8e2e1c4c01e8abb159e1804566403d84321c5c38991190e6100de19c803d035201e41d1839104ce00da038c30703f900de2d980ff0b5602a401b853f007a01e417285bd0e2e00e438a85e907aa06a4520807108a617e42e48635014e06bc355824d09d1029e4738231014e4582038c5b301fe16ac05480370a7e00f403c82e514821c4c4728d731b0a34944718b630bf601c20d7c079053e34bc65a83bb0253144c8bf40ff81fe02a601e81a900f229042de85ab08aa04a4054829f12f630ba054c07903520e8c1c882650e2e1c4c20384e915f22bf469d8603015104a6520897d04ea310207fc03d035e00de02880370ee100f62de85ab08a600f454040c78872429201ec767148200f406380ff0b9a28ca07fc03d1482282c063403d8ece2c54520871700721c542f483d5007a1d9c07f812919ce2f8469d800d12b904a63b3807902521efc1b185cd19b904a61cc83a304721c4c38891270c920fe41fe841d0836140c094830501d21b244f0897303f104a60fe81fb04e2189c11091f281ff01e488d4037948200e438b871507460e7c1cc8391000600dc09480ff00f20a7c6908725002e17ac3b38775079230bc0dc82390876232469287e9010503fe01c87170e2a03fc4108a6a81ff00e438b8715104204a400d8d0f073e0e4416e8019185629043ba80ff087a342a094c3390e2e00e438a85e907aa17ac0e6803700f20a7c64781291a5629ac3b584b1057e0462094c4c305920462052ca1f152a02344464037867202940f883a30722099c0528037043204a21b1c0390e2e1c5488a427387aa) (q (ReplayFast.packedGroup 6 0x16d41cb84570c0a18ac31e8189136a0d5c0c7887102fe16fc1d0869b0c4620dc502827f048a0cac19489c913b2131436785c30bea01da262c5ad071e1ae4165c7c30aa109de0c4818b136a0d5c0c78871025616fc19782cb140e0bbc27684c504ee1b4436484ed05de1c2c2d6817f071e091441b86990cca1542262c18b031201e42d6838f1af61e9c262867f0312062c4da857f0e16063c438817f102e281413f846b048a095441b86d50d35205e2df83a10c451e9e385818b031e21c40bf85bf0cca1a6441b824504ef09dc13f89c9125a2812342c63501be0aac342881685971b4409582cb0d9201e40c5818f10e206244da86a917d200bc01689f50bce270a354c6a90e3f0fb40c7818d00811aa60088c4902ae32aa165c5ad071e1544197870b0312062c4da8357031e21c4095817f0b7e0e84332867913be03841718623140a09fc12387a7059501e62d6838f0d4a134403c46a7831e062443e827f14b119ae0c4818b14b6041c4f740e98312062c074463f8312062c0c688d5020e23aa166c17f019909be082855714ed04ae0c4818b031a23dc08288de819b1c3417784ed10a901e62da83970d4a115c0c78189031616fc33f812b0d4e22dc03c80cd04ee09fc46d892d16bd03360c589eb0b6a0e5c352845716c6155c19d818914ae15fc1b2818d12d2063c45b870902fe0334122883704de2d7c1668b610bc22d1423484eb04a90b362da83970d4a115c5b1818d12d213b431f869a84df05fc122881f031e136c45b40cd8312295c2bf818d12d2063c45b870902fe0bac1778a8916c2178c5af846b0bce20bc5a2881d09d61ffa03cc5b5072e1a9422b8189031619fc09586a713d62d8c2ab833b14ae15fc1b2818d12d2063c45b87090b5a05fc2df83a10c462d7c308827f08d6183c03c8b4d059a09bc2298459011219ac37386a304aa1ccc3cf80cd01e205aa335c4e309d62d5c1e08b44859b06344b4818f116e062452b817f07420e3c133826b01121aa459481b7151200b417580cd0e6619aa137c5b5072e1a9422b812b0d4e16fc1d0862316be183c0c788b704fe1844375818914ae062c4f58b63067615fc1b2818d12d21c240bf838f0e3e09b40d4826f151206dc59480e105c6091c3d382cc84df09fc01682eb04dd1c7e5a68aa5031e22dc2df83a10c462d7c13f818b13d60cec0c689690312295c0bf80891446097c35485fb1a72341420180e319351aa607082e30e3e05aa095c18903161ab4354812a8d4f06240c586a701d303a452e4aa58b5a16fc029805b08b12a8e2148a0f082a25ec0c183ae900b0bc416e43b788720ec41d983d5083220141db4aa1930a029a54ec37704da17642a84a9b8502090254cc55f09c126664cc8ee68697157c1a54a9781b60c3c154430d861a0aa40038214952b16042694a9384be071a548c24f0c351dd62fb8774951f0a2c06c4a8d895612b4053466d887a094c3364a8b87a211bc1e94a13942607f225cc1250a2212e2543c41508da105a4cec3df13392a1621e88ee95070c743234a818b26131253ec2bb0c5e19823a7c0dd0e9e14cc2e3849a84b3098412c803c94f7036c48bc2a905e20aaa388c429082116762f9891686cf0d9c0d38711034904a621c812922150e7e2368637073e18dc272859d093129ae25283b094d30b4415a82a49483174c1ee85ec82c7058c1dd4a3d83ba072251dc4bf142d28ce0c7818907420e3c05b80b3002e099a40cc18f03160e5c1d08818945712ec25e8ca6944b328c2e58c9a9447063c0c48a1f8032113405945fd81b617f250dc69d0cb928463ae857c941b0cec36c4a0b8b7616b42ec85db09b127fe34e85ee93e710cc05949e18c720c4436340b985f20bc40e440b7816e000c05c49d5825e157c0a949c187ca00541e7464f8bd617b427e82fd0c9e18d426e49999d1a055c77e486391020384431423f99fa0b24649423b84760e5411f49958876204a42bc045007e13c423e80a689b709fc235882e81eb0bbc27680f510ae033226bc4db0b4e135a4c6c08b06c205aa34bc2ef0d2d262e21483ae930b13dc27783d0930716942d88458846708cc11a803c92fb0dcc2c586850aa125ee02a844d082525e625e848892e707241b782f1006925961d286050b4a15742a886ce82f70de42c9817a9287157422b48f1845623c249bc215042e08b4115825d0079246e0ee82fd034923c611685d503ba07fc0e28367034a0bc401e43a3845e0e8a3fdc5d104e10e8e109821507461fea473c5f706ee0db44c348e589fa13e41d848e38bee0dbc1b3898691bb0ddc3b348c98d921b3c315860490e7016c2fb87db034e068c10a833d10e50d0e1a18214918b016c2fb88a70ee922fe2c080a709e213bc1d848b583ee16241d884ef014d229e1d98415075e13dc2c1855908de029a451c5f70eea0d7c1e783d3044f160411347fb845e27e43d887fb034d14162868504911b266436c48218006085410981a3034e1f6c19e88208ff70cf43fd48738bee191c109882186d21fee141803c8fdf15a40a947e98aca054a3edc1a705f2068a0f4c1e903491ec611789f905f2069a2d9c01b0b651e6e0d1834503491e5e0ee81a28f27006c1e9477580b6104a3b7c50d09191dae23684588ecf163c2a8473b8bb625920a7c50d029d1cc629884e48e53085c19f8212844f13c41134717887a) (ReplayFast.packedGroup 6 0x63c43e846b08d229642f08a4c807701dc0c4818b01e626a42a6818f10fa18fc0bf87ff0dc2168c428878d23b247ec01d84c101d229642f185e114322934175835681d301dc0c4818b01e626a42a6818f10fa18fc03c85bb073a0e5c2da862104fe03d431e860509ba03a42e8872b0c02180c5278231020a294c0958a4305ce0d5c1d48a4c825706240c7887d073a0e5c095805f019e00b415e819d143104ae1cb83a1048206741d485ec820b06240c7887d031626a41cb83a10c9a0524521805f048206440ce8a19005a0bac0ea40f58312062c4d483970b6a283452e86050ca6128c52940f380ee18fc0c7818902fe062c1cb85b5020e15d443580f50cfe1c2440b89ed08d603cc22b8605119218f42f981050cd6194c4f3854709ce1b8463491fb0a1e1282082c18b00ee041c40b8575031203d433f87090b6a0e5c07986050c7a115c464863f05de13b42e18693031e062c43589ed08d605fc2f4869b106a1ffc2a4854713ca0ea44f340f3831e062c03b810710d6205c4f6846b04fe062407a867f0e1203cc2ba863f00f205fc07486c90a9635ec082866b05de13b412a87ff0dae20d434d4105831e062c43586a917d200bc01689e30bce26fa07ac18b00ee041c2df83a101ea188c4f640f580ee041c0c5813d139a03cc0c7886b0aea18fc2d683970b6a0e3c2a884d1020a199433584ed0256152c4f886050d7218f407a86970d021a0c41589e913b61e7c073898c827b03cc03b8575020e18fc2d6818b072e16d41d0838f0aa2134433281050cd613b4095854b13e2181435c863d01ea1a5c3408a9d0d0620ac4f4808913b61e7c073816a825701dc31f818f0316041c435846b0aea0b32082c5ad071e15440c7818b020e21ac235827f0e1e15d431f817f072e16d41aa827713b627a407082e31936138c34e86051946242407440f583160e5c2da854b0a8e27c44f386510c0903ce0c7818b00ee041c435863f03120dfc1b2815d02b20d841ae867f139a276c40b835513da19ac23580f5005a1b544df407780ee16fc1d0812b031a01dc4b4810516c213b4177826f031627ac0c788b70312295c0bf83970b6a0e8413f846b02c2292c22b86050c5604fc0798333066e04f458e8ab11166007c0168a89033a030411c815b8baa410a09fc18914ae062c1b284c50cfd03ce0ad846b04fe09541c3813f02e21fcc065815701e5056e13f815a82c309fc27682ef067606140adc16102b60e1c3f980f2830b0cec2ab846b04fe13b4177825502b20612082c26f00ee06344b4818b13d6063c45b818914ae01e42dd839d02fe0e5c2da827b020a0bac17182e715122ca458e85e306aa2d7c33f846b0afe0cac30284dd0bce292c3328b450aae13ac13e432b831a25a40c589eb0312295c0bf863d0cae19545aa8a4b0aa6139c446426f80ee16fc1d0870f0257188c5af410580ee0cac13d8105031a25a40c589eb031e22dc0c48a5700f205fc1cb85b507420e1c371857d02e21fcc123854504d22d141378a89005a1cf45aa812b0c0a292c2f085570e5607545af819108d6180c0678ab100be0902137c077065609ec082826e8657062452b818b06ca0d7433f8355165109ee0c5807713d6062452b83970b6a0ccc19d8b1d0cf2292a137c18d12d2063c45b817f070e091c2f38b44848f1fcc2758356825718f43298a4b0aae1b62082c18f116e09ec13f8a890bc62d7a03bc079031e06240bf818b025601dc082832d1106091c2cb859f0b36139c27184eb09da29b45378a6314ea09bc13b867f06560df4122827b04fe28842f28a7286fb062417585e714410cae2dd839d0312216c42986f30cca137431e86530c8509de2d6838f0cee1542137c18903160d4c1ac8a4906aa19fa123c18900ee04140c78883065a04ac0bf818b048e2884016827b05d609bc33f881714e61c3c235827706a629241aa8a7511660bac13d802d0312062c1cb83a100be018c11880f704821d7c0c8878b0aa909de175832a84df04ac175818f03120414441832d02fe1c241ac832a848f062403b8105031e220c095807902fe062c1cb85b504ee091c1be82e305de0b9c5248a75148a178c539846b06aa19fc26d86650cf629bc2bc86f310b21ffc13786798caa181226dc189031604141aa867f031e220c235832d0b7605fc41682f704de29dc364863d1b1a1b6442788510ea21ffc37884da86ab16b41c786790aa1091e03b81050312062c123835506a60d6451c8a490cfe1b560db875d0da91e9e2fd8d7a8dab16b41d0838f0da91d761cb85b508ae1c3626286048dab154426882670c621b462fa86cc848f01dc082818f0312220c2df83a1048e09fc3118a72848f01dc0828277031e0624441832d025605fc2be875d06ae298c12385e714e9190e36c8a76848f01dc08281890256063c441817f04ee0cb42be875d06ae298c2f28a73048e1c641228853106e0e5c2da86430c0a18f434d464380ee0cb408280790312062c1cb83a104de29dc39586d90c86180c5228231033a08e4184c1f106110d5e01780f684ef0624387870d14e6178c53a40778256063c0c4817f03160e5c2da89b510e20d5c13b8a090c0a01dc32a865313b2280419482e709ce2efc19589c30bc6281413f857d0eba03dc01785e713e90cae016827b142203da03bc18b04ee28240958a0705de13b40c58a070e1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc01f45c185b21a522dcc2d90d19168e25e83be8b3f093449a459b897a45ec4bc459786ea05e2243c50f00021fac243457d897a0ef22bdc4bb077d13fe83080fd09fe010a2bcc5a50b5e134a2b4c07f010615a42704575807a1dcc2dd84d28ae7160c4b8457189620b322b7c46307f515b619282aa8acf105c20985810ab614f22aac07f0fba02122a9c0050eb515360c5818f00fd152e20985830a79152616c81c48a8f0d1419e86468a8b0af418f82f1048d150e1b7803488570ddc3444425884a10aa2a0c417150e15ea293c0130391142e1ba817c8a03037c28045098a1e0fea280c2d9054d13b60f1804489cf0b6406d82a689c7037c15344df860e441a26dc5590ac21052262c3bf00ea1232260c31f048912d6298832b073e105a251c50306ad1286287915c88d70c743d0420988660822215c42b014d119611384168837169c29e413b827608640424407833e122a0c3c24d12ad058617981608233061c08c44018b8a193a1adc04b06b50eb60278aa287230f6438a438780b6101a1bfc8a708250df6275873482e311b40b8406b801601aa1b0c7130e7502b62e880ac80f3174403c4359802e2a4a1abc63b10290d561f48a6a86a7015450f433f8c5e29a219dc04f0e210cde2c08464866717441c8432b8be61402194c0530b8106fe02981be860718bc25a42ff863a137a177c05713110bae2e9852685d300543ad41d38bee074a09ec36d02790b9e02a8a22859b176c3c942cb8ba6270213fc379150109f62ed89fa84f7015c2fe40ff80ae03fa13bc0df0b7109be18183ac84d3159c20042558bee261a123c63b0fe9091631d89108473140c258849a846f0adc15242318082075617f80fc83a7016c20a4185869a158c22b417f85560cf415e417188de0eba0b5c43f04a6100a0b0c36f05b905762a185a50a81056619f838d062a08da0a4c4c3077904fe2e18423075e11bc209413d8d8204ae2c284d0823309fc2358624820b013c20a40f58bb21722079c6cd0d9218c43b340e9831e062453388c101162bda067c6eb0ce5032e0c7818b236900ee01d8189031604cc62840ad8d3a17a203cc69d0bd501de3fb83be80bf10f412788c2807716b41c780cb0b86017c165805f0c7a032c2e180ad031601dc01d810b031e06240848867102e26dc235827f0e1e0634466807902fe0e5c2da867f11920d6422b89bb0a960cbc36c885110a617542e987ff048a34446a384e309d60bac171811880bf032c056818b00ee00ec085818f031204244338817136e11ac13f870f031a233403c85bb073a0e5c2da860500be26ec33f854b065e0d6406784ed0ba213744dc40cb815a062c03b803b0216063c0c4810910ce205c4db846b04fe1c3c0c688cd00f20e5c2da80cb0c0a26ec2a5832f00be19fc36483591af618044d680cf09ce13ac4d883a91355033e0c4818d031623342dd817f0d4609548f382e305de1bcc4d389b90cca0bda02fc18b00ee00ec0858189021203a44d285b5072e18144dd832f0a9602b40c78867102e26dc235827f0e1e063446680790b5a05fc2df83a1071e154426880f30c621b3437086e70be617d42a287330db6180430189ad046210c411c805f033a033c016899e81d300ec0c48077021604240c585b5072e18144dd832f0a9602b40c78867102e26dc235827f0e1e063446685ad02fe0e3c17380e90aa2199407986e504aa48241a982e9134e0d544dc40f3831606240c688cd09c613b44d98277137103a603b803b021606240c581090b6a0e5c30289bb102e26dc03c86c90f4d032e056818b00ee00ec085818f031204244338817136e11ac13f870f031a233403c817f0c7a032c4dd854b065e1b6442887ff09ce138c27689b1136626e432b8277134a19fc173841a819718f4056818b00ee00ec085818f031204244338817136e11ac387818d119a05fc06586550cb226e44d882ef09da151c3a240cb8b6a0e5c22b80ad031601dc01d810b031e06240848867102e26dc13f870f031a233403c817f0b7e0e841c789a506520b9c074867f11920d642f985f5070e09140b8885b0dea18444d1826b0112032c02f8431047a26b4033823081d316d41cb84570c56033635c85c8815b01dc01d810b0316062408485ad071e15bc2b9850b0a1215c44d9867f01d226ba01dc18f031216fc1d080f310fa00ec235862314b100ee2df83a10c4601dc31f803b0cd613b40bf8189031603cc4d4854d01ea02b433f85730ffe207441a82ef031e21f452c869b0b9615b2056c0770c7e00ec3358189031603cc4d4854d0b5a05fc1c780ad0aa2199406640e98aa21344340867d01d217cc2e440e98b5a16fc22984cd1a9502b6079818900ee15c4528856f14aa18fc01d866b09da0bbc0c7887d0b5a0e5c2df85b5071e154426886650cfa1a6441a8247149a0f044a485f30f861814366403b81ea06240798077031603a4056803b0ade15cc52a82770cfd03d60c480f300f2062c1cb85b50e121c2c5e1867f0e1a2972056c18901e6062c03b863f00f2139c27184eb14a6295452682770cfe03d42f086a70312296413b80e9031e21f42d683970b7e16d41d0838f031a179c50c802d05d6033c3a3817104d220740e9882f035218443078a3114a2099c13683c1015a114c2fb88c9007e2fa207ac189031e21f40c589a900ca0ea452740e98312) (ReplayFast.packedGroup 6 0x38c51a48c394ae30fc614824d0872230a52bc43b00be230c1258d0894ab18d4153496f802225ba529c36d06492946317879c949f15842574a4d83b20acc0d24a4b8b1213520dec5c5037a0a9a524c5d9237d0dae31d80df06d62702145c1e7051529162c283568a9317642a44a4386ae244c277858909b1146e1d286050a36158c4894a3983920a0c0e54a318aa2199c2c5835694470a3c06c4a218096013c29f4a1f86de0da41c58389057a18bc1554a1b862213a245bca191ffa22dc8534a19943242ec2898ffe9433143c28690089427013c004447f82a61fbc2b283b281fb03f427d83b0852711fc1494a11809a08bc10741e583ca068a4d9c62f057626ca4b6c28912d9283624e88aa85170a2c0d14a098aca12ba503c4bf091128164bc883f0af9280609989fb868e1fa24fac24d0361150e17885e10a86107a4f8c62f055127be4f68fef1fce14347f249eda026144c288903e818717dc061846693d72a8422d4815902a41cc7f9851320d5205640a85110a1a3fc240ac8151fe9244e31d89128a83136c2a0447188e20a1a109c05b0bee084a0d0c2bb034127664ec815c93d318d416c85d90d21201612388050489279e3e789e58882145a4f1cfed0dd63faa20dc559083612ba4efc1410a79276e26b84d509e20f3a4ecc53d0ab61dd24e6c007083d272612284e902b9270e06d812f13830dc415549bf845a26de15b81a683af075c4db464f8162193c05a44e38c76138a4ddc56509c126e618e8057041d1dc602b877085270a4c06a49b78456068a4dac0050c5e0aec15389b386ce0aa24d8c62d000a269424b49ab8c5a1262239c08108e6027c1cc49a98c5a12a424b454189de15024d3c55909de160405349a5934a0ec207cca8701f2105a113c227084e07dc20b49a58766089c24c49a38b12116241cc3e1107217a24cfc5110d4d0dd614083748bbf1d4c2ef470f815604e2212c5d30fe90706025842482c307040b041198e1e0462313c0530c4d1cd6026873484df174c137498d8baa1d7a232c05508c912d62f984b489db004c27642e380a60b8a46fc5d911bd17062ec85c08e6717cc39946e380321b8a280c6330a0117862fa85e08daf016436b462580b218924c4c5d31339261e0688011008525ce00c896e86eb04e41ba826c92e3025c281830512d3055409c47218a0604e2355c0170e4101d625e807486530a241a6823c85c7176400b825f06520b8c355452788f624b20f1c5d503c6149a313c5f50baa189a1d1c04d07451aae1ac825f11be1aaa3fac055089a00643fa4201889a080230dc61b10a11cd62fa873492b710e40a24957886601da428d129221a0eec42881b08c4f0ca412f846706b2084c18d81e10c4d1b5e2f986d68c4b17cc312494981b6401a488c0db200124262e891b291ef19c41ea86930bdd20ce0d281a7039a086441981b091d740ac2fb904091bf0b6c13181ca91b741f42fb90a8918311dc46048d58a1a10e405248cd87aa15f2464c5ef11830a44311419f833e19da104c2090919214e25d8a168e8b18a450d47238baa1d1236ec6290d3a196a07ac62901e9095e36e82570e46214a45ec6350ba21f8245bc511216122ce3c189bc90b312fc42c48a79fda222c7ef488d8a2221f625f81ac90e3143c1fe486b851e035a42dc58b08b92166164882c8fa31f4424448558dd60ac2428c1cd12b5118e20c8462909f0de42a84837849e01c230dc6210c3520d622f9162905f117c43c482d8a1a033c351848c8227055c08944638a1e118c284482b849e07f2193c0bd04320c9a40fc50f11dd20761269192902f143454248158a1e41b2405c24d0de11ffe2c584d08fef055c3f9c7f30e0d1fd61e7846507a51a9e0ab86a70e0d1fce8d480ee8fbb209406747b98aca0e623d3c24f0c15197e314865e8f17093439387830f2a1e2a3d0c0db1e151e7e2f991b28cbf1a7432f446585ce1134232897a8f2705341cc478d849a1e2e0fc880303611dce11781a68aa71a7434343e58bea085a137c1ed07ca09bc2a947678a260fea3afc00503ba072414b81a48ebb1a740d381858cbe061432e4425884a029c29084108eb717cc89047518c72410a137c26f0bdd1d1e22682ca8e8b202c0ee81a512e6068a39ec2c903651cd61d1822f0a991cce2fa908a8d6b17cc35a472b887a1b9a38ad195220d1c4e06d8ee48e23036c7c1470d81be3f22385c0df1f791c2625881248deb094c04b46f1844207e20f9c21903e51b9e12788bc8dcb117c4de445188a2112405346e3899e11441e946e1887a42d2118c23100851b6e28787eb0fae1ee43b246d9887a22f236bc53708291876374861c8dab036c7fb46118e4e1842360c2210d73093c49a46a981b63bf2353c70102251a8e8b888268d37105c20982cd87fe16cc11382cc8d33037c7b0469781be3d5234ac0df1de119fe21d88ee8cfb10ec8aa467989621d5a0f9c41903e519de25e87648cd710ec45e46558fae2542329c22303f518fe0ab863e8c9f16440bc464d8afa45cc4bc4093a312024a0d7c4f709f606ba321c43f04a622f231fc4c301dd18f621f824f02ae284a312c537082d18463ca880c80eb204c03a81ac85c70b4c0e540f781d603bc17180f68c071f143f584c48c030afc07745fd897a1cda0eac0d1000a07522f0c31f0429101e287840683ab06bc0ea804289ff)) (q (ReplayFast.packedGroup 6 0x177e2ef82ec93af06ec40948438e4e210a065c0dd01952746024854c819706240c580ca8d0306240c58680912b037429981bc911f062c0c791b5034e471c010468180a204ba011c0530045032e2998059026101ce2e987508047008c008871e8047008c00c85d30bea16ec2d6889d12121d0c26a40238ff6008a030c6310b7616b42da84d3091e1a04447402380c231940c78189037e16ec2d6818d09b2032c3c189d113ae01cc431818f031206fc1ce838f05ba18e418f841f05ce00ec15582430a0600140598433112a204c01181b093af063c0c481bf083e090c0da8c5c93a3063c0c481bf073a0e3c16e80730c720c7c173803b0556325c281800513e645da065c0cb00c11cb631c831f055501ce1ce838f05ba01cc173c31f048d032e4e8872680e728ac0dd8c9680c3063c0c481bf17a6018418f841f01be00ec06585030a622f6c0398bd7031e06240df8bd3048606d45f1915b0f050b862d6818f031216fc5344073831e062400c80b3016210cc1218073036901864eb827b17ba17d42d6839d072e16d41d0838f0a760b9c2ba831f179e0b9c5eb84bd031e06240df8bd30a06085c1218061086602cc00280cb0e5a06d2065cbcf057e0b241708be680c32f3c0c7818903160634201881310c609d403080cb178928965f780bf1839275e18f803a93a3002c006818f03162fbc8e38c56939f117c0d84941887a21c20dec189031606f2450c00f043e2502198c331114126be8ca80709177002c000403f831e062401f489f8ba2470244acd0122ee33e2047c86f112a01a445d406f831e06240c5806f113e023c54f8063139d023e045808f14c9251e28183fb07fa10cc0374933857e0c1412346878d0e33f2449c8931795230e6aa85cf19bd0fde8a883f69127002c5f7488f89521672436c18f031616fc2da83af238e10c2434c5f30f551d7e0e8897e8cd3140c0d64549895e026a0fac059025d03160628c6083b7133489a406f831e062403781db03ea01a443a8091111d07d60c78189031621a4048886683b706240c58067011a01944d0406f805a01940fa402d831e062c449806910d900860ed802d004201bc2d685bf07420e3c229866904d607742a44669805a063c0c483970742005c4eb80b283b700b400d80210bb201bc16c8a3c804300b4010806f0cd2176c3af81da8cd3008401683970742275c53541db802e0e5c1d09133047906f60288130804300b401085db00360e841c781bd04d6071a0dec02d03ba01ba013c43d049e145a010cc4d00de00b401385bb0b5a13642df845503b631945e581bb18d2307421d8020837712f42618d6a804f31942dd85ad09b20d5c01381bb144a130c63f41bb8b7616b426c83570a06307433e8c68804f18ec06f802d00de24a415d89f1037a138c2e481bb0cd20022010c0270042204a0e2c1dd0baa0712452c3bd07aa17fa343c43b1851017e1908535007500b602f802d04321a1a450c24b1a451a1e0c781890b5a16fc22983a1071e099c05b86871136318463288a10496093c68448a18006063c0c4818d03f224cc4508a350f1e44a41dd83bf07aa00bc0718041179d226e44d8d31151234f244dc43b087e35423cec0e310251dfe406910f10f11a1e0c781890b5a16fc22983a1071e099c05b8c1c8cd304b43618122830f30fc6168187185108fe06d813083eb06240c589d1011626ba02fc397074208f40c7818b010210642d685bf005a114c519838f04ce086402f8a591a31017e02f8d3d1aa2295c61f405f98d2017c4618c30805b00b463b41238b5a0e5c2da838f024500fe56b889b011a28ba016c397074200fc4eb802c82470c9429f803a805b00b460e403f805a00fc1d0838f04ce063c0c480b1183900fe00c8c1c805b0e841c7826700de08642dd85ad0b7e16d40448459047e175c31a81230cd200b401d80e9060a0c840fa82bf07ba0f3c1d880050f3a12ba016c5ad0312062c2da803f0a76036c3d182c5025e000c01646698bae13348e54123847e18d42eb85ad0b7e022422c806f0312062c2da838f09a2048c06f84cd07960f4c348868706ae000c29f812f052a179c0d24123871e16b40c4818b072e16d429c803b064a036c09880030b5a16fc0448459047e175c091423f8b7e24b411f41f5866206740da877f224e07d468c8d1d0a1e32ca0ceccfd1a02143c657403f8b5a16d429d83210a7100b615f833100de08640c7818d033a00fc01681f90f1e1e548869117052a458c01d8cfd0a061c5a11fc38f0b5a154419885bf011211641d0826700de08642dd839d031e06240c5818d05ba08fc49988a113a228d457f8ad701c2324c52e8ca70832019433486eb17ea2bec65588a5128e1372198c39d072e0e841c78a7e805b16b42df808908b20e841c78267073a0e5c68c8bd50e4a10f4129802c847f0e741c782dd031e062421e83311ab208fc56f4a7f849e094c392402d831e063449988a1005a29fa452c18f0316001c04040e9831e062445280e8951310e421e8c30932f265c0fc4a81897a06b253bc5d7238129d60f6804694e746540a34a6d9a02347438a8d6494d716b40c781890b7e005c534c4530165298e28183050075297664f8c8d00be308252dc0b1016e00642294a5994b234f4618805f1a2929661ce8189072e0e841c7818d1186348c3928c2d191a10f412988011266) (q (ReplayFast.packedGroup 6 0x174c10585c900c216ec1ce85bf074207d40d382bb09ba07fa105c5bb0b6a18bc31d854883eb170c1cb838f040e0c943ad802083b716b42da803b048e14ec3ad81f4830f01840c381db0b5a16ec26a818d031e1db41ce83a1071e0b740f785d307ba227443a85ef000a18bc04d8657054d076e2d685bb00c2061c26a87fc830f01841cb838f03b6061c1058325024600ec402840b041b006c2b5420b830e170c0ed80610b7616b41ce85bf0b6a0e842fb86230a7e244c25484dd22d5076e030839d072e0e3c0ed891306ae12a415e84e305ba282c1ce85bb00c213742df83a103ff188c8b541db81be0e741cb8531030e1b0c4e489030579061e31d873880c307fc1058187099a175c03085ad0b7e0f740ed83cb003211620c3c1ff0416018401f85ad073a0e5c2df889f0bea0084229818706620af41db81a30d86073412382bf05b225fc106433181be18d44d484a909321b0c35d88d1048d061e2d681ff041601842df889f08a617d406f8635007e063c0c483a1071e138c28082bf04ce083439380b70f06061c19881b4876f082c44f81ff00761afc18285ad00c216fc22985f50042170c31a803f034e068c14a86890bce0ebc3cb879f041a27443938c1d0f2a4664630420d831e06241d0838f04ce02dc1db8c2880c3037c298873112261334030875a841707fc1058cbf041a1c5438f8cb68e2b00fc62684bd10263314219843f184a008c02a8a32841b082c65f8c4d007e32ec662820d196e12f44a5420d841607fc2d685b50a7600ec18f8cb3060a00fc305824314ae32bc16c873a841707fc01f85bb0b5a16d410587150a7600ec182831f1a3a0834536471f8bae1d6a38ac1ff0cf718d4434420b8c6a07fc43481ff0b5a16d429d803b063e0c1401f85bb0b5a082c68c8d510e2a33f4106c2d9041a134c39d82430c15082e287820b0aeb10cc01f88ee841700ec18f85bb0b5a063c0c483a1071e082c51980b70006099c106856b09a5083631a89e90d7e12da105cc4d00760c1401f850f0d4e0e741cb83a1071e09ac6168c3f0e2a30a416c873b0aea2a2461884bd16fd07fe31a803f0b5a0e5c2df838f03fe07d418283250ba247043f0820b041a236422c867b133e30e461a816589420594203467b999e32fc65d8a2b184915b621c88e883ff0e5c1c781ff00760c942e8803b122612a42b68357099a037c31a85bf074247043f082070416083446c86230e3e0a5433d81a7073a0e84896471f8c6a0e741cb82a7057a1084420456d873a0e5c2ec82d90a02470415e820b038907fe06f86350b5a0e5c2da838f0a7e07fc2ec82d90fc215b20ffc5ad0b6a14fc45e81fe892300fc39341ff871e16b42da853f0c6a00fc1cb8325048e0afc24887270f0607fc02a87ab081628ca248c38f072e0e741d08a6083ff06d401f8a3d10f2093461f40e989220eca01fc03f135a004c38f403f8316063c44991b50b5a16d41d0838f1246022401f804d04f603a401d853f04da107a074c03f04f6062c0c78893236a248c04485ad0b7e06344d6876d08aa01342a685b503fe0c7c29f80e90316063c44991b518d231442898c82807f00fc449881900061c7c4d6cbcb007e0e741cb83a1071e00341574923807e224c0c5818f236a16b42da8c1d0092153440c802311b207fc01d81690a7d23662d6818f031216fc52d403f9126062c0c791b5238e00842a68049183a224c0c5818f236a471c010854d0092266c2d685bf07420e3c01f88d904ca11641db48d99126062c0c791b5238e00843cb48d18cf6196a1dbcc4d073a06241cb83a1071e33f465787251a1210f40ab824f146900fe1db8893031e062c8e391b5004215344cd8049000631342d681890b7e0e841c781a904ca00fc22c833103b6226c51a815718a1076e2eb81da807f0e841c788930316063c8da91c70042153402481a904ca068c0e68867083231342d6839d0b7e0b7422c8331036200fc3c182c9222e35646c0888f887a0fe21dbc18b031e224c8da91c70042266c44785ad0b6a14ec01d85bb057612bc1d883dd07aa0c144338419076e23441dd87bf0c920fe463448d19126062c0c791b5004215340248867083234546988d3d1862093c4e943b78316063c44991b5238e00842a68049111e16d42dd82bb095e0ec41ee8c4d113630c461c8c35187e12f41db489391262fbc0078c569127224c0c7818d07da29d243fc49d0c991e7e2df85b50f3e10c243ac5d30b7616b41ce83a109ba13542f7898904fa07ba42fc10f0e02019442ec06910bd1c060c7818b031a043c468806710b9043662687070e020432433c18f0316021c040804d0041081638a824d03020c14102486190ce21d2087c18b031a23640c7818d1246018c430410d82ae0434531810e90cf063c0c4818b10ce26b4031887e90cf063c0c4818b00d2019c4334a5d986a144c624499f989a267c6a58a5d1add267e62686a7133e143c6ae4a5d8a261a9a513c5d10d2126860c781890002182c3eb824307fa10cc05b4875831e06240c58a271342019443a49f78122182a45cc18f031622e455b806313ed29660c5818d11a20194491490584322412087c157021d295e659824d198928f661688351a4507d601d85ad0312062c2da853d0a72036c0fa41698b5a06240c585b5007605a40974a2f886623ba515c5ad0b6a1204286853901d1) (ReplayFast.packedGroup 6 0x6240c585bf025e001453440878026014401f8c4d0b76063c0c4818b0b6a0e841c78895146610cc03085030816008c043812f000a000405883b3075e1f1413384af07aa03d40dd83b8810f313400980510dae01842818023146610cc1c785ad09a2225401f8305010e005c06284bd14d90316011803f1025021e62680230026014451984330b5a22542dd818f03120d4c269803f07420e3c058826713d2275a030c0130312062c11f402380460184632402f807e452c017406180c212c4001889c80c3018401d808680c312c403040878042004c0c7818b0b7e16d41ee899b0201018e25885d32395018644e8013031612c40c480050262174c1ee83cb07fe0eba02fc019113900be1fe8c0a8047004c01180cb005d008e011802f00be004a011c03f031e062c03080231a6200043eb83fb083200ec0108087180e107469c4023804600ee13d8012804706340c7876d0026008c06e8c4d0b7616b41ce8189072e16fc1d0838f004231845e5806300760d6c5f78a251106225c43280e1043e22c44ba82ae80c7008c6348c1d0042004c1d0838f00c62fbc062812d01d2099412382d903e903a601f914b128d0316010806317de31a40098169060a031463940638b5a16d4510854c80c3004c01180dd0d020c1401f80611a62268413d8d1480c3008c00c889d002601440c78189003202cc06e81bd099a0cdc1e083b0804716b42da85390b76008c26981890026036c0c58131000631a42ba856a805f00fc0d68c6e804716b42da8539031a2644626818914de038459b818b1406063c463803b002616ec2d685bf053a09ec1ad8021158e018c5f74013807e31342dd85ad0b6a01840c384d90026008c29f8357005e350c45b887d1a6900be62685ad0b6a004c011853f00c216ec0c384d906ae00fc0dd802f199e32ec65f850d035900be2d685b50026008c29f80610b76061c26c803b06ae31340dd8305007e267c0748023030e16b42da80130a7e01842dd84d9071e00ec1ab8305007e267c62681bb02460e740c781890316063452e81bf05ba00bc13a89dc805f008c0c385ad0b6a004c29f80610b7613641c7803b06ae0c1401f899f14ba048c02982e10022063c0c481bf033a0e7416e8c4d03760634083820b148e23d4440802f05922f9a074c38f002616b42da80230a7e048c03085bb030e1364626839d031e06240c6899114de038459b82dd037e3072011c06118fe061c6328c4d002616b401f83970b6a0e3c261873707aa03a4192803b004614f2074cc4d007e130c39b83d5102610cc00985ad06be2764011c9070f49004e0118061030e32dc62680130b7616b426c803f01ee32fc105870707aa45b441e89788047004c03085bb0b5a061c26c803f189a03a401180f7021a35ac6a18d29097a12443ca86ed0316063c8da8c17031202dc12182e51aed043603085bb0b5a061c26c801301d2008c07b8055189a062c0c791b5007e0e740c4839707420e3c08681bb0922204c3c18795086602dc0598243002e222c3928bff05ca3412086c0610b7616b40c384d9002603a401180f7189a345469a84bf1a6a062c0c791b5180e00fc24881ad0f2a140c01d83050ca634e207bc0df0e6103a603085bb0b5a061c26c801301d207fc1358127189a055c2f9818b031e46d4352803f098604340c088130e6e1fdc8f1843305860b1c20b85030d4e0cb40c4818f1102063447a802f09d631341cb83a106fa03dc5148759047a1c64184426b80c231fa0ffc06118fe049c03085bb0b5a061c26c801300b631340748157031e00fc0c483a1071e130c409868f04d628da074cc4d002601842dd85ad030e136401f8c31188a130c0c08707102644a48b6843301d230e4244849d189a130c28340e98be61cc42988007082d004e0308187007e31340748867083207fc1988013186230d46228c3b0986000439b84a10f8a0f5461c89070b960eda009c18700c200fc00087d7002635646a184a388760fe2009c03f030e0cc40c091e300021f5c3e285ad0b7e115403085bb09b2004c69884a107f6128c69a4013989a00fc0c78189031a18fc261814904a20b2443189950b7a0f54343802f17b6004c0204331830e01846268ccb196e32ec61284c3100107fe024802300421532074c061007e3134093818122520cc463f814901d20f5443640e9866207fc07484a9073a0e5c15e84c08663061c0ff803f189a049c0c09129073a16ec03080e90952137431b85ad09b20e5c1988c7f029214ec1ea8a6b000e126c2ff82bd048a1b0c25b453ba252307462684c30eae229446143b7989a130c6aa875718850cc60308127007e31340c0912918fe130c1988c690eae3072198cc4d031e06241d0838f04a210cc13380b683ff03a424e818700c200fc62681ff1a8634d465b8d31097e121a0ffc061189a06ec2d685b50a7600ec182803f0e4e06043838795225245b40ff8489007e063c0c4881308661d5c61c8023016e247468e41ff8912352a074c0610b7616b40c384d901d207fc626818f03160cc46a18d35196e34c460384bf0a1e1abc463806514050cc66268061007e06ec306420b807e31340dd873683ff18dc2494127830e3192074c0610b7616b40c384d90b6a049c29d85bf086203a20edc2551536191a0c3c061030e00ec1ce838f0ba6076c16e81f58ffa0cdc04d4187830e)))) (q (q (ReplayFast.packedGroup 6 0x127404d45bb889a15aa2dac5d314bd122625d84888b5b140c33e45879ba6172c6eb4575802e237a2b9cdef0b9637ca2acc2d91491154e06f80128a9f00f4086854d83ce068a2a4c43f0dcd150e15980348a83466c29ed1170f090d9e1e9848506cd02fe2c380bf0a7a057402a80af0ab6104a05fc58712c1024e05f80930301128e31c84a28673015419c417b856205ea29dc4fd09b9147e2c4808a899b2624455874d059613bc2b0858902e20192096c3dd0ba6133431983d10796001404d812d0935141e027812689db17442a94463893a118a275c5f302460ea42958414896b44a4466402387da008c45544a3863e0a6615482990555125e29984290846109c02c84a500ca0d042c685910e9d0d0609c813106821fba14cc2f104aa191c471803481fb0a5414c8918808b03f402244958bb628b2248cfcb0b963f1a236c1310c9604da22ac5310931114619d84290866058a1ffc00b0e0d06fe1ab81bf12250f0606d82a914f600d21dcc63900ae0b140dd846a876f0bcc01e42e18be60b821d6c3190d9e0dcc155427d8b6e13cc13e845a86870e941a683428747173480043a18b9a38ea1cfc5cb1e110e762c285388027004c5284301860200f21cbc3e90761033635b80cc859b0b3471b8fe104463fa2010c47900410e461c8838f20fa089472b4391a06e39041119024871f088410f8e6686ff0cf41b4803c86fb129403240f38bee189429b832301e50de642685ec86cf1e440ce833a86c710e440e43618592130c07641bd895206f21adc4bb0a9d0d4e2378064866f07446d443319f363e8c25d8f9c865b17347e9430983a200344e742f5843e003c49a42e39e3a088c70e42e18a3e1052166c2cd044a087c7fd42cd9c76088471c42c78b061d8a161c1570ef504b62c18559094a04b4032806909290b062c3858d06ad03be0da91ab01dd0ac6158859306f20b8c2a842b18b260de4157c5f509a10a7e18e82aa853b10f44f383fc84f71bac183824d056109d618382b084d71e44507849d12ad09961f383ae84b316241d7846d011508fe24b8573093508ce31684a90381089e00a842103da09bc3c3871c84170ebc216808a8383070424b41ff87660ec420c89fc83ef001c00280b483eb46340d84013802626ca0f1c0131369070600989a4837f004c2a040f9802603e20dec013136106ee0098542833b004c4d3418f8026089a0c6c01313d5062e00987228313004c0e0418780260e8a0c1c013059905a6009869a825b004c2284127802612d2091c0131519043e00983ac821b004c1194107802624da080c01310ad03de009825881eb004c1b340e9802623c2072c013073d038e00988be81c3004c41040cb802622d2062c01310e502c600988c4814f004c1c840918026228a047c01306c10236009837e806b004c01a408b80260d8a043c013058101fe009829e80df004c0fb40698026060a033c01301c9019600980a6807b004c01e406187b2108c1d7403f8026006402a83cd134e105a017c88b0dee1222016c901143a222a011c1e309da0bd4498402180f62a3a009c0130316063c01191b5009601fc13d80208047004c01180590b6a00b42df8430804716d401685bf0862004c0c4818b00460c144b54023802609ec00980cb007e313401187270f2a00bc0c4818b01b604c42818a811ac2194c68e403b8bb24702017c0130076302c02c802f0047008c2818060805f00bc6078c4d097a004c01d8c0b00b200fc3348060807700bc607802d0832004c01f83f1007601445f5800101d21f5c2518c0680770fc40178c0f007603a4603403b989a00bc607802d0832004c01f8189031612f400089950fae2fac1fd850300ca04c2017c02d0832004c01f81890316032c06e8c0b005e04c4281915c805f004c0658c0b005a106401f805117d600043eb83f9087a304a016c03b005e30745f78069005e004c2dd85ad072e0e8401680cb010e134c281823d004600fc626886100de02343ce8066805b16b42df802108aa226c016406f989a218407a80e3031e062c0474069802600fc0c4818b076a008c2818133060a021c05880c501d201a43058503010e06240c5801301c204ca034c3b50046140c043802110c200fc62680010fae1c9c3ca81890316004c09982430116024403780f501c601a4070cd190a1a0c8469640698312062c00983b50046140c099830503f631a40c7818b07f201a4070886e81d306240c58013076a008c2818133181614341908c18818b02c41da80230a0606240c5801302660c1401f80c51806182c1278c12818b02c401780c5076a008c28181890316004c0998305007e3184074860a81eb063c0c6810f10ba1c02074c3b50046140c04380b10042090c037835701c30f041d740c5876a008c2818087004221840c4818b002604cc182803f0b5a16fc68e89f708b200b2058c02f1839021e009805900c100be00980510312062c017823e80cb004c028818f031200140598433007e1034626402f810e140c01180b1060a00fc0c78189005e10cc05b824300ca302c4d08c0280cb008c05883050042063c0c6886110be3134011803f0e4e1e0c0098051076a29ac63480e1036a268467a402f8042063c0c6802f10c2019442f4067821e019c52c4065807e008c3ce8c4c805b062c45c802d00ce01944e340b1876a004c02885ad031e) (ReplayFast.packedGroup 6 0x9e400483c7131508961128e77043e412a112c223044a39123d6c2890f59233687386eb21d1232613c8a12918f1f5403248c5885a0eba3eac4a70fa9230e2d885b7095e11961ec83b0807f17cc030801900aa0ce42268465007e160429b8a0f0d9602d2460c5d307ba1b8a451c15302650d4e27584a70eb20d4c1d74673849a19ca1f2c23b15360f9205ac0b501b2254c1c689388fb3174c18544eb884e13aa089c30700e21f64089440f8b021624207441380aa104a2a2c54505ce0d261a480fc87c70c1c45143d18ba62a2c1f183d0917f12f433e48b98b8a22d68c7919710bd22c62e68ffa914b16044ef48a38a22032244dc00f001636aa44bc5cd1ced2256155833d054d089611282211cb5146629285188ce70b24339888a912738640078ee691133c4c40cc00f1c3d19ce49586728e9f1d3c70788191d590f8e1f180649107093488891688cbb18ac36f865c91030ec452783ae86030a241804879862a00f243ac7bf0fca2812343c0df0d0d0906120821090e713e413b42f185520aac40282f107120af20dfc05b037d21be15a827e90db18e4155897d0d9121a606f851b0692286a433c3410755217e8cc883110f11fe648980dd048a27ec09b4663887e2384415464b8876047a2dfc4bb0c0516b64d4869b096216b22afc2ab05521a2c50040b9802e02e22adc55b054d0dfe17c837e82870bcc0a1407b80f6198a278c34d153507be17981ee88eb17dc325844710c9102e2e385c303c21a8434685a90bde0f0e27884d2873b092c4e74367887e094213fca1b08ea0b3c01e412f84fe04bc09c855f073909e6002800708521e444c5836704f21d341e1898507b2113422587b900c90d9e002810f0b86102c1b3457d8b2e3c5c3fc849d0766109c2df83d5000e04fc2bb86a90b8617442ea83e900ca3b9c2be87c12352040c0038e590a06105c2278f131e46266448047f98b7e0f542bb85971e2e174479184bb0ff11c6e21f895c8b7f15dc35485970762127438d8e8d10ce217c2e8903d0b7e3e2a433c8670ba23c8a433c4bb00ee10fc78f45bf82ae16fa38dc3b1093a1c6c2ea8f128e3715dc2cb85c30ba23c5c7918005000e12ec30180770e36463c219802d1dcd219600387911316283c431c4db09ee2186227806490bf175480a485d860e1c922d5c6f1111227120bbc5ab02ee16441e9484f887a1ed238cc4290dad17a62f788c10bd11b8e46485e88a331464032412b8d3a13b434683730255156e05c82aa8a7f156c3ef853e83df0a0c0db81ee8abb0aa407a8a5484b326741ef825889fb1574302446f809e11ba13ec4fd04f9024e0058092807f113401f4473800611ca1d6c6390759125e06e84968b7317642dc457f862e270a1b2c57f06c9196e06d871889db18a427644558c6e115221ac5d508690a7e06d829e8c4f005c31344e78c6a139a2c9c593109d191e2eb86e28c1b1a74314865b0692197a2d4c68d0b161a222cbc005050b174c2cb40ad875e174432380ad0d3a16a446440b3800a001c05d80b3050a18344a9419d8d760672018d12900620ef242bc6910d1215e435d858d09e60192075c7eb01d60002426c5cd1c511e862e68f3c8c9717dc5074285800a001c325895481db173474c4031a21a478c0768031036503ae3f191e3097a44a43d0857d005203ac0aa83bf087e442c88682849043172c822428580560f54219800b001a007c1428e951316382a142c3af000a001c05d80b304860a1423c81b101b2262c795898d1e311e863d084bd00161f9432487e3225238ac1de83d5075e262c20c85091eb11d3e3a7821f0442384a40ec5cd1d81206610f82251d811fde2e68ed88fdf10fc21d90d481a7034c02047d1844a087c84d41018b9e3b82069c06509ea0354069828f02011e962e68db687df0fbc0324267872a099a3d1c1d10f3f087c4a742e385c6087c1108e2889c30e54270433186621e7c83484bd20e11e7e25f84c320c51e762e790de8f0f173486c477b8b9a3dba272c07f09c91b361bb83690d8d0cde77483371dcd161636685850d8d1a061b4803481c71a042948064819702c4211842701c6032c1af46a78a020b642ec86a68edb18ec51343c185ce06ec260421580ae0c7417783c104291d8e2878a848d0b0b6c169803c856b0ad415c803c8cb314d44af87a306420b1432c86c906e61a1451847598be614c4207474f9c1a088c75a4739887a242c38b451f800a147c1e847259056093c4f2878e8e4708a445583ed08421e640f6807b0e3f0bec02343a791ca0e9a38cc31d05451c560108a2308fb11f41d741c78036176c0e347018a5a0cea379c639063e107c00382a88dcf174c1ee85e909f2026a31fc4c3059205aa2cbc3dd0c7d02d6059859701691b16003823280d7089420e806a86cb0d9437946c381b6004a35dc5a90b6e134a35bc06f075d13ae211806488df17cc507898b0f2211bc27542918d3a170c05685ef052207ba357c43f0b351a9e05c82468d3712a44d5468f8d1a1a241b687fe817328e40e580b906fd1a1e02a81268d03126c24c834b8992020e2538064810302041a580828cd30b64162465794621b12017c4bf005d192e237847d0165191e1d880ad08ee048a209c447082518fe1e8825984b20f3a285c3d114960f3a057c591015e142a316c4770115183623c83ae8b7f12fc3e889008b7b)) (q (ReplayFast.packedGroup 6 0x3972149c11d104623cc3438292926b1734871429385263d8a479c6870611208e185811d001e1c9c3ca8823043e45a431c85f300aa003c00085bf0f56173487b48238be618e441148cb87aa17f2411c055001e00042df87ab03351d3e3ca8783049a234c883411d8352269c08e463fa33645c432b458b8b9a3b72211c5cd21f10c262e6909285d718dc07cc4230ac214c4175800701f1066e2e6909e823b17cc31c819b023a3a4418487ab075a162c70843ad8c7217cc29880df0d360eb22c5cda50f463b5a184c19b023a3a4431c822911561584211874f0612384406f82ea8613003c393879522d23a6a08ec30b0b1604741258865061218e42f987ab1b3a366c31f8d948b17066c2c5811c8ef317347b0458b8c72065400791bb045222ac2b08423112e0bae298869b0e620a44041411d83360c2c08e82ad801e388208ec0010f8a173c2e6811d07de424a148c58b0b39066e31c830b0be60bac465800d03a21c9c3bc87830f2a06cc15f88f3103a0a4470a821f03360ab441181fa91e718e42f987ab001a07441ce8899000220fc85148cb91e61c9c46587951b42364410f91691b4d23ce0078d92919700040ca87ab107e37a2175c30b05d6232c00785cd1c25232e2f989090e4e1e5417588f31196087c8b487f69197232c70b48f39d86232e47988aa85d717cc2e689091196003c0cb81991cfe0bac8a084bb1cc1232e2f989090e4e1e540008935107f1fac3e28657919620fc24443ad90d20eb432b411da12e4284298843f023a0d5a49ac9350c863f4c4058fae926b428c742893521ed25ee2f9899891a300342e68d98879b16dc468430b8eb6174c185403f8be60ce4295844d12f6006401f80a70799219600789aa8de3092c37844138852104c432499b87d6262a185c99b0be60c2c4d2c5cf0b9a42fa4cdc99b134a003c1f249a5934a26524d5c21f0c210f962e68e66869b17142f9831f0bc20f942a3834d13c226a634182a4934b266c4d489a500aa17142f985d10d9926a64cd81a9134a269e02d831f0bc2107c140826d07120f924d2c5cd0b3e41f20cac611032a0e724d0c4bf0ea9267e43189989337173c2e6846f217d26664c58429141e01a40824863809e262c3c88a0f02e2218a4cac5cd217926462e68ec89313173476a46cd863e178420f84f10d9922ce2e690b2831f0ec40c78492881f103c1a9489983a2226445949878b9e43aa4c2c5cf216d2606129829c8eab0b2444587810b8a170c8b6875492fb0c4401e472393521c8c34d46c587821304362854492f318d416c803b08160ccc17e869f12ea00140bf8a5492eb0b640e485e711010bf6314897485ef137417b82fd054d0486029801702411b3636686c70b0a15424bac69d066525ae00d859708bd258625d81ac92af005c899495593021df472c48cf80360a123b7c4bf0edd096e00b825b119d254e47782f9035923fe40988ff11dd0b9e16c872c81fb17d443484c101fa0b9a2cac59507f906ee0dd872c8b7316e43ab4937887224dc8be494b80320a120fac24d0872167c0cb81f4928f13341ee80cc8d1f18d434782aa844f037c2718227048d24e6258876e8b3f06042cf910d032a27d2469c30511a519560008654926f093421c861b8882186a47dc49d140d21be35d8efc81f722ac07d8228907312ec37f47dd948245ac37388fa823f10e408f4259802a09623b6c5cd201509de48982770e47140c2589156810f119404346bb8b9a3c22339c6eb0ce51a8680585cb201d16e628185b883770c7c0dd82a88d1b0f544c345b989620d5a267c4b111ad11c6029821688570774494408b8d3a18a42ec82d9011616e2199c5d90d1a022e2d486bb0786022a0efc69d0c52176400d87fd08e220e419984cf03be10ac091860c8d0b1f743e04471803615ac0e38471148115c68e9886e88571764342803d08561cea22fc63505b2156a17cc4330ae10bce31482bb0eb90a4622f89f4819b1744314869d0f860a442f7838b05e60be42d486890e8a03342684227912a1eac2e882af0d3a089a157c5a9055d0bee2db843085d710fc12981f48527093417a42278d420af204cc1ed0596089c175871d01320a4a023c79911560bec0f6822907da1c8c3ef837d08f2011a09ec357048e04f43b646bf949a1a060e286810f2d0fbe0de86c502410abe344836d0d7e0abc52940f589c603d412243eb87d60fba49ac24b05c9010627d84f7008103e631b8431095212942f980f90b3924ae70c8e231cb2389a491c5cd213523ce25d88f2923b07446df490b8b1e11723bfd08f049a4372084c1990efd01b6036810907f5241e25f8005000e44a48f1910d077e10cc01647098f2a1ba48b8870913d1166604d80fb883212741fd859901f524063fe856b096210cc0a748f5843e4502478c34d047a250c0e9436989561e42133c36904ce0c92470c04f01011ade1a2838d064911f602784a711c21adc28c847d01011ade25386b691c314cc35bc3570d6e0cea430c44710c112be4329132869716942d384ae847f1dd403481d281c7129c1a584e501c608fc1e543db87b60eaa1bec56106f9237e1ab82770a520df246cc63b01be0a6228cc4a50a311b4e7a58f530da63d3a1a2c3450479234647288c087b30a342f8408389de020a1e3c4c9098e13ac1e383d9075d0f1e26484c709d60d2c1d94279809e) (q (ReplayFast.packedGroup 6 0x63c2848f550a820d9479d4509817a063c0068db5099a3d220c7c0bd031e14242878425117e182c2de461d9fba172c7e9460b8876143c8bc85f50c7d16f605e818f0a12143c0c984251e7d064e21d824b0325101e00684068a13142401f80bd001e16f2221c253138a110c2d145bd87ae3892284c03f017a3ce427ec199032e45020c9c99707fa064c3e7910d129911068a48292859708a423188aa849313f4363418f859602f431c800d031e10942de850904921102284c00d0de21e5488b850908321ef41148df085970b2c05e45bfa22e21c2165c18f0a1e1094006800f0b7a0b2c22081bb009a38aa165c24b0442265c21983f3218a0b2c70445bd9c06133485e4441a0fe13346f3442592821f3c88681971379063e01f800d0b9a42a42668df8817b063c05e8988849317d43d5410b849623bc212810b0c1502f605e803f031e16f4124403784a610ec894910d08821d5c01b91628b7b00042cec7c50fae1e1229bc5d113fd063e05e818f007e109c00087d710e210e43fb418f807e063c05e45078ba21c9c4078181087e094c41a881310a20afc25886210c3a1a42278c5cf2119063e0c7872d057e20d42e690d509c3143c33f418f8c721c9c14980010fae063c175c5cd2111063e21d8870817b02f41758988817b00fc17580bd031d0db62e6836c817b0f5c45980bd049112662e68fc686db173c87240bd8c721c9c149909503024624129843d11321b9404a8de3039a02f438e42eb85d60db2249c5cd0b9e3b6a1ebc04d03750bae01f849305d6174c01f83d7235a12621ebc0010fae1c9c26685d30f2a18e489083d721aa1bc439944998b9a173c86b44938e4e05940724447a17a1bc483f41bb8c7206ea0c7c18f116613342e987510b9a39dc6fe90e30f46424a0c7c18f06db0db44c844278b9a3b421b6c03f0b9a0bac768418f807e063c1b6440f8b9a4352203c5cd1bf1063e2e984cd00021f5c39387950c721d441eb818f1cfe1bc472f418f8fa2184484d818f21150f5e4a08899052637821b6c03f06d90df643d82a886db00043eb872701ca250485e818f1cd10cae2e78ecc85d716f420342e1921e1cb2072c639215620d414982bf01c9063e20e84a081f30c7c27440e58e5a41e201fc03f01f2141c35a80e50af9041631b85310be6001c19582eb082d03e6072803f0c6e14c42f984af0936126427780f9081d03ce21f881281030fa44c5403f81e6039401f80810b1e3f9a079c0e5007e0b842628fe681cb03cc38c80f30a6e189436b80e5088e113c2f9842709d60fa448483b1024613e42f485c50b3a164c2a8838906da228a079c0e500aa17cc0798105007e1db2079c5310c6e0cac20b8a87089e0df40c740e592f600fc1eb86250dae14dc0728989007e0f5c29b86250dae039444b803f07ae03cc43285370c4a1b5c072830887af04141eb85bf1c350bae1758427076201bc24943d7820a06a4270800f09e206a401f83d70a620d5c48984b105d61bb43ac44f18352041401f83d7134e13c2072c0dd01c913c67fb85d30d690f5e4d38ff8807f00fc1aec5f3133d01a6034898a839f184421f8221049a18442128001073a060441a821d06ba20440e791891522046404a403f87ae163c01f43d7898a00fe01f83d71df900fe278858f007d18fe4848fd8874717347da43a18b9a41f201fc03f09e20f5c1d085f31212015400780010b9a180c25d9010807f13c41eb803f0745163e06d85370c4a0154190870f122913c626284f107ae386a278c58f098b016429b86250be61312079c5370646264c07f84f101e60ddc364458f87ae06a42df89a70b1d16fe007821f10ca1c9c3ca91691d4d163e1eb88b089c3269c71c44c581b618e419084c50b1e1b3a262c2c506421f2409c442584961d021ebc48101010d364428eb481030b842f98863020a02042bb810501020b841a690291c8a18e44b78dd100160814826434d8c7201542f9834c8103040c17083d70be602021ebc3d7084a0b82259c89b1c3911a68b8919b09761312212c63900aa04142f984af0946109423484e1096616fc8c786870016391c31f8e328d0f37546e0863f849a222a259c7ab096615ee0058e4a89c317cc0828639095e1c9c000874f0b7e1eac82c44b38f563762234c5f3020a18e4257896e884b12bc02a8e3f0f5625bc8178dcb117616fa1ebc2e10c7204142f9842520724484431857d1c8225bc2518dcd204a002c1024399849a234c30542e192f60b821b2c63905250b860d489a7020a3c6c17081050be618e425783651d5a1eac75d8eb70c7e1d3a1b2c5f3020a18e425786a507320d942f981050c7212bc89087ab20b222e441f4365849610fc3a7919b069e1c9c2bd83bf0776025404b84b3004a11a41eb87c723ce0d9430f88b5102112be2be85c8873338fc3d5902f205a12ec41f843f00ee000424e800b1156372a170c1050be63c5c2e9912085271e0c3ca885e823b092c3a7843f069e2712082c11d0be6040c040811d009e17cc08182928103013c2148a0f02e20414257809f01010a4e2148a0f02e2041417088e105260e6427080d6852717cc21481050a56013c170899a823b047402a82930be618e41a6c75b069a1b32185c5cd21cd0a4e08e829306161a1c713430b90460a4c08e830b0be6242402a8e2f1c5616fc126919705c607e2411c2930b9a) (ReplayFast.packedGroup 6 0x21c34b803f010e133c203844308c617d48d685cd0b7e001c25d831f083e090c3aa8fbe8a0f090c3aa4463807e17342319088899f22ac255849d07da110c043862b003e00fc22384cf0bea001c0ea86cc899f133c24487e3120e3bba267d08f0efe0bd40ea8e748887021c01f84378b2e3d1a170c051227501e629b852700f1021e04383b9010e09c41704403929636c2175c4bd0dfd0b8600f808700a244ec01f82eb001e00344a58db31b5e36d42838da9058a12f415f82e10a890bae20182ea881f08148714403810e007c16282bf0ebe18e4028913b0b9a081470142eb810e007c028913b0b9a37940e887270f061eec0d942e1887209342014087803e103c043800d05c2014c1758335001206f41ccc5cf1b750bae029800d227610da170c087001a003c207803f003e0b8431b894b0886133c28382390a890b86006800f12960b8431c8db5045244f420c8e6f1cb6142473c42e19bda44f47324087803e042401f80870c1618dc1758399047217341f782e087330bac3d9892285d718dc1cc82ea8b57173485440878c1600fc04386250b562652312c5cf07de4202284c50912a1182e20789350e4e18e43a783088b7f242486c423988721d3c8cd9117221608e41fe45bd839a1a322d5c6370409124e2e690c0881f103c2d584928b5b12f444345ab801a003c31c803f10de007c267894b0a0e16fc2a2ce2b227a36e2283cdb1227a388a267ce25227a36ca249c63910de103c24984cf0b7e17340cf8fd0899f103c249886f0a1e18e400f84c1003228bc2b544c1840a265224dc87d1f6d124e01f840f0c720e6639385cd0f060e6486a44638b3e4352207c01f081e003c00681090887388489e8dae881f103c437801f0212110c00087d701ca248a223c3ed0159110e00f886f02120e84213c019084b174c1ee87b6881f007c01f82eb0213014c0dd401f803e21bc06d81088783003c71343758b9a38121b2c5cd1de5073e0aa87208213007c4378109039e0b1415f8e9b049a21dc1108e98839f0ee47484109803e21bc0e78109003e21bc2e683b91e79042616282bf02110a4e0cc887681ff015c191899306ea03fa0e7c1cf003e21bc149827106ca26243fb8439081a173475043658526124c149836503520f042cf89471d950f0614983650b3e3b641f98ee286cb007c43783b910390a4e00f886f058a0afc41783b9058a0afc149432b8b9a0b862e790f4858717342e7909c8527173441a909a84e324f429a8659064221a443642418ba20d920e7c03f084e00fc207801f10de0b1415f8834831f17347a5410b887a094c16189bc817b118c3a6401f817a037c00f40e38b9a3daa01bc4390caa1df44ae401f817a00fc00f803701c62624287810b1d36455c25e8ef90c62174482189371d21042e28784bb22ae3a6a072c43910e1038e74a8037806e0034071843b01ca36d47b18ef10452094c20c8e89138903962878425117e3bd2071cf590d2e3bbc21f8442806f038c270843b021618e40038037212a1c3420f82430cd500de0c086430a0e00dc7e640e380021fac3e287270f2a18e4071865701ca43742e88271039d039632185071f89038e7de86432199007e05e803f003e038c0c78597001a03920c7c59702ca3b1a072cec70596368a071c0bd007e007c07280e28207165c7a6410187aa0332072c5971e9210947a640e38b2e00043eb80e312823d32071d0b51f66094c36c401f800a007c1428ec4803f038c00f85970205038e6d984cd1e8d02f60c78241001a039407180bd05261ecc080429387de02f2120c0e501c602f401f8241001e367c74a8e0b04520d5420c842d1d36133c2724241807e02f407180e5084e1ecc1f78100844f3b4c2e58ed0831f00fc071842681cb02f401f80e301ca021c0e8800d0e4e1e0c76589f5031e3afa072c0e3017a00fc07280871b45039607180bd007e021c45584a90655038e11380e3001a039405e803f1b66173c2d68dba844f00fc05e80e501c600340438db0839f089c86a418f83a20b82071c0bd01c6063c05e80e501c600fc0e785d10e8609020e7c2ed224e00fc0e790d50782089e378908a839f00fc0e7889907823782081cdeb113242aa071c0bd007e040c043c5d30c6e04b41ee8087095212943ee80e308ee1ef2081c0bd01ca0a4c31b810305da449c24d82270ba20afc3a18835088d126e6fa889921890a4e33280e5017a18dc39383c1052641fc44c8dde878317d436240e5817a0394125c4c10bea18dc1f787ab0a89064e26182c90b41039607280bd007e092c00786370782064c710822906aa10642168801096213920c9c1930526140c8cd867909350f0631b8f391dde04747ac424b81ca02f401f818f04831c9c31b82931f4e190c845418f887623fa072c0bd01ca003c0c7824b002a002402685f503520c7c3968a77100a0e241c6836f0481092e1e0804d1c45063e266803f1e6e3d1c776824b1e963d3421e85aa81cb02f431b803f01ca17d43d586c481cb08a420c84cd01ca000417687d7224e223c22340e58e4e039205ec18f1312063c05e800d1b3e063c05e800f007e182c2de46218dee1cf2305c3d71c1516fe21c85bf0e9d16f611484191d2a3a4431c850f07f63a6c284d1170e9d118e23186ca886f17346fe43658d3a13b421b8688831f02f4007818f06ca0f5c7134365807e))))) (q (q (q (ReplayFast.packedGroup 6 0x6240de85d10eb63c541c3898b0f220f5424e8f1b0c9a3b9a1c3c44709660e1c7f5904d20b60eb47c94387888e10bc79284b3070e09347ef90191f0e0eb62888a80870f12cc4d786a8837b06f401f8f12837b3c9478f811d03123c540de83871e4506f67ef9019037a40820c4c3b5023a036c1d68f15088e0624259842f209a414c7c985fd0b960f540669056831310a40408a1313161e4400e83e708a2048c0c48a0908e511462278700885f111c259842f20323e1c80d85fd0b960f54066901e888f17441f68229088e17a4218c69f110110be31a843085bf1bac02c842f00ca14b4380859108a204e421987bf060a0b7c28a87250d62185c2fd8eb4875b3c7c1bf8f231e2a3c9478983879dce0d262618672859b10fc12783830976130c7c7415389761cdc42581ad07aa12742818866824f19347cb411d88fa054c08e812700460eb477e84b31e2a3c941718a72823b3c7c08e8665075a054c23e8f15059a0d2478980df0c760e1c7464431896608121c3c74f12de0e1a1a4c43f10ba3c92166c665075a182c23e8fdf1fde278c126823b059a220c55482bf04ce091a08ec15308fa3c8c78f85d10d6a037c08e8f151d1a25bc25983491e25047606f863b1e2a3bf42189023023a3e62218c24f087e20dc183878f0c7a186c7c3430f9fda20dc75d41bd89761bac1f1412781be1a9c0de8003024d06f606f863b0d4e0b640de82a7048d054e06f80590a6613bc23e891306ae1fe42188497061e054c208858908d900be24e802e8c5b0afc32d458f8a2225821c3c4b30e4d056602a821304aa0e1c0ac864e89df14cc489835709de016425384970b1d11f6214847d0f2118ae75e86eb1d75163e4308410885f012c217879285f314343758a1705f21652189c31302a604c227ac5cd20dd11e638b843d049e25c441542318126073c4774041808208c21e7c3df002a12ac11884790b1d034e1ef8015025a26741e785890a1616dc06943238a1a254a14ec50d0539034e27a85af01a504b609683228693037c31d82048647240c19180190692174c0fa84870ad50f4e42d890b07a507d600c81f480c710cc0314625a1be172c86c4611919e405a222c1050e610f8622283e10b65182e42d8a4508b9181612789ae8a7714ec2f545bf85561a2c09942f181be18ec178438b918a0192153c2a7112a0af41c583248b5b055c289866c8b4f38ac0058db88b4b387c0058dac8b1f03541cd828f12620ba2259c4b3113623422c0c6050d9115766cf800d1d1915166d4800b1c3114de0058e308a3b36f4284c00b1c5d141e79085cb1e3913c674e85cb1d3113b63c187950f19133e7b785cb1ef10e763088803073913260d2896d034d131e73e916287a310f437a43239206174c09683dd06460f3424787bd079611dc24343498b5e169c26383d084ff0b3c16a827f069200f2137c31d00ae0bfc4df89d4813309bc00a809900110abe2e382ae86a712941a9412b8ba204aa1e3c6290eb90c8e1e3832288631694218440b8bb625aa134c26911e108fe11f83ae844b07c411242d385a6102a262c6350ab912860ef8946891f174c3ee427fa3a609fa13ec5a704f90b1e2c082c684e3036c138445f8bb2117a0dfc5f7037d0676247819c86ff163c262419185060dfa00fc191003d0c8e09685d306461f742648488864706f4191448987ba18b43de44878ba61f7446087cd0736137210ac29f042a0dbc1774485924e1d9a232c2bf053d10c606f851d0862244a231c5f914bd11662e68f2e889317347e844318aca11b21bec027124a22a2191c89d0ad612a4264846508b10a4e31c837c83eb112424241d5801a05920d7c4bf0e7a1bdc3b24087a336445c0fa402d8b2e3d2200fc293003e021c0d7802d000a037c191800f001a389c6da80d111560fb402081d48647037c0c082ed225219240fa89348527021c2cb802d01be3d220fac43912a21df41dd402d835e021c00f81f5052600b423185f5121210c2016c293010e07d40d7801f08c617d4484859700590a4e201808703ea17d448481af003e0a4c1918463086312f428791571eea241c3f1867686470a4c04381f50bea1f648d68909035e007c016886f12920c8c2188992805b0014003802d1ea10a4e04381f50bea1f6448481af1dda0a4c221c5cd0e210a4e2878ef91dea10e48bc41f5835e021c14981f50b5a118a0fac1f50807173c77b429383ea021c2cb89a4805b12fc3b287b50fc610cc8f1910d005907d60d780870526100c22184bd090e122400681f51eea111c6dc4489835e021c0cf8462890f100c04381af0526110c25e84870a1e455c79f448788c6021a221ceeb0e263be477a850f0ba224da201c293010e007c2cb8443001a3d442238402888706bc043844308c7036c43744438b2e128420c83af07660f9c24e8123090e12c47a886f909d90a4e043801f08860a4c48387e30cae12243e2849d231e0ec439e83d5032e17f2149c443010e165c1648f371e9a0934149859e888706bc04384430976221c3894443810e165c77641af810e00fc22181af08c6173c06f90ce88c717d4484879d0b2e118c25d85cf000e1d4418f841f0a0e3f0a231c0071f621d4418f841f086312fc28341af810e00fc34b80870886007c01f81af080e13c42e7859f21b506be2408005045222ac2b08a4f0b6e06bc2184443807e) (ReplayFast.packedGroup 6 0x1b72075c025117a3c8a072cf19004a01dc46c8305108601dc01281bf0a0623b479240dd8a2619fa041c4b30c6603740e084a50106473c29488c7019310b413240838996020c10540bf802e097c3a4811702aa180203bcf1f0192001c01283b501b63b9c03b886f017e02741fe80e5207e3acc1208157138a0f441219019083e27b40ae867d14ce12c4261817b13d2413a072c3fd097a168c16f87bf0f823ac43a9916d138a0494121841f209102fe2bb80db00ee21bc7738025097a0b7c05f86350f5617d48248447024a03ac6e740bf81b621bc25e82df000e02fc072831f083e1d4412190171342411a072c4bd13da0eb48bc848d08721f8c4839016817f12f443783b504be170420f83ad09ae27b40ae8b0122f218542198ba502f61d2203bc577004a17dc7738077047e10a405f826d095e0a840ed40bf804a08fc21482eb004612ca03bc4bd004a17dc06d8005000e11d42178159048622f42be875b14be180c8c788a7017e10cc8bb80770a22127445581bc817f11d42fb835f083602fc45580b28193009406485f501ca18e4084872d0772128c1fe8eb3057e21bc7c781570b42130c3d5904e81cb032401281090e5a0ee425183fd057e21bc07284bd05be16840ab8eb081cb128c1dc886f0e5a0afc08481531f1a3a7c7c384c701c9054e25183b910de0b9c1bf40ef89860b2434282508193032478d40c38baa030a064c02501923b9c25e817f032618d407783fd0b461efc324815311aa03948118ebd10de11940b541539d62054c50686ae81df3b9c07788d51e4903be01280532276032477381930c6a05fc25e81f1202e1eac47580ef1cb20f54066882081df0094029863503e2140c4f782ff063a0a7c235815502da04dc53d82bf01de0d1c121803d13720a2403c8504832705fc0648ee7004a0eb478c843911aa05148bc902310de140c0c9815505fd05fe0648ee7004a05fc2e0863505b20ff414f89ef014905fe77380c9004a1aac1da84d7075a12f401282a7013a0ff41ad90490a0627bc37582ff0b262e1a0a9c153202d032601288bd019212f401285f700b60ed426b8603231e0d34135817f20be40841408fed0b7214446ec80a512de10fc75d42818bee0bbc5418243153606d42a3862c82ff12f401285f704d6016c301918f08d2203c413828108ce05fc4b788ab093a1abc75e83831d5505fe25e826b037a05fc09282c922da38f41ff8dc8850317dc1778a8305021652233cfef07063f7a140c5f705de2a0c2c882430502098413486eb111618642418bb10bf6406a1c1c2c902fd0d3601280c9069a016c50a838312ae10ba1a6c02500b628541a680c8885f17dc233825f002e0c740ac434d897a17dc135805b08d2209c2ea80c314be10bc1a6859b09ce19142e5866f20a9032601285f7113e00942bd80c91f2d16e6092826b22da0ffc72540c989763e647c886eb0a22172c0648f95060a18bc14c41bd9bb606f4726459584da2a6a2c8d055042a172c317905c8af700942fb8f911efe0854317890c8abf18bc10a42738872143c07287cf0fa644a48b6848b093a09cc1d84505904223aa273ce491bae002c0c4442f887e0d32206c5d10bd90e562e8869f0bd1054e75890410b964114080815284db17dc02d8389072a09b439443fd887210fc75843ada0be235482343839d761abc24e8791075a06221bfcf9712b63e321b1c439103d0d6e1ad836283ff141424e81fe86c710bc75842df88721ed2169c8b508821f142dc42bd8dd6144c206427789860e0a122c6051efd08e600b86a6812f25a404b41fd82aa27ca0a5c24f0599020e1f38082804b009478f411b897a14344aa4081802e046a012cf1506fe037c1bf8081004a18ec11c8f12804b008c012408186fe0fbc04082d2804b0dfc040814b0c763c6411c8f1310de10e40fe84b106ae140c1fe87cf0fae44a48c483bb000212cc4ab855d049e02544e280251b8107f688587bf0ea6192440484b312ae157412787390cc5052e1bf82df0c76139c13b8723048a140c1ab84b1029607f4028804b060a157a122cf1308720ff43e7910d06c624cc882414b84ee18ec1da84b1033a07f4182824514f61fe409b814b057907f688587bf224e07f41268f1289cf0dfc13880810c7617e425b44798bf21eaa228d1270c9211e2217c11f1d790dfe1bf8f1a881b0c1c2ca43ad8af637621c3c04b08f10dfe16f82a71dcd0b7e0408f1885a731c482242cd8016177a153c4bd115909063a991890f7e1f3c3c2423b92ba1df43f642259396194a0dec00b0dfd062621f840c82ff12ec06741538c5210fc12983bb04821efc374872e823b3a8c75e862b07c502061da811d031202040a986350bb20b643ad808b06661a7c4ba8005054e0aaa0a9c0810312047478a85d50eb6054c78d8f1f0f2212744c583d51e4a19347cb84bb0dd60f8c7bf41538baa1d6c01184b302a63c8c0bf8feb0b1e416a0bfcf2509761bac1f18efc82a73f9c8288e451ba225dc3ca8225028d02060c4811d076a036c040863505b2139c01d82d305fa05fa040cf1f06fe0204792412793161e441ea887e81033c540c480db00b2285408e81530102262c3c887cb07aa0f9c24e82df024e413a0a9c3b5023a062406d8059142a135c78a84b3037a3c8c37584bb02a6164c11d82e3159506f606d904f059a1f2c7594189823a)) (q (ReplayFast.packedGroup 6 0x3d347a8811d1dd902267a98081802e117c0448081061240a2040c7cb010202244378f551ed23d8c7b384390579022601187cb0102022443780e701d603bc6f490a3001a0d8a077c14508723cfa075d08f21223c14203858e81cf3c54044c7cb010201dc01180e710de02240d480eb1efa03bc70488d51b8d03be006881f033e10e47ec40eb8a1e12ec0a2876508721f941c091270a2a173c2e68f77060e0f8c03881470d660444377821d0436155c12b40e79e0a101c7ae858f1ebd03962e68dc281ab17347df40d3802e2452067c0d109fd03362e690e8817b0c1c11240b38a220c1c42a40af898623dc0a440a98baa096a047c53b0bd9018e25583aa808316dc34f802f87d21b8a012c139015204c200ac025002a04b478b402b9376244a00acf1b0306005403980af008221bc0478063030602f40d48f25005600ba057cf190306005402085f700c2016c1ee85d3117a297c1e684870ace0f2a047c08f008221bc0c180bd011e0104437806303063c940b28f130aba3b9c205843d029e12fc791402fa296121200ac183099a060c017801507ba03344618431118100be78a8f1b002a060c789824d07ba3c8c773802f0761005600a86390306029e205801b0bb60f7425b889d0ad6142c2c4848912cd024625f87f3039e21f2047c1830c22060c00a8f13081617dc02d81690bb601842fb808f050e297c373848680c7018c0208183002a21bc213813d10de41247c68067208e41042e580d480cf0b2425f80cf0249018e0208183002a04f4437801900c6109480b40638032176c20581f500be23042b584f31495010600a80910082060c05782591e4a019c28680630aba3b9c21e866d0e2e053c07384c680c73c9428688ef00c606b2033c1830082005405781a900ce3c62048c5c30b8a0852020c0411e25019e18e826d0bee2a0c12a810f1535010600a8057063a036c0c1801b142a019c3b084b300820c8c00a80db0306006c033809100ae28543b08eb1014e373a048c0670122060a020c057142a006c3b084b31d7a376c7268129087a08c200acf1b1e2a0104059801501a609347928e8d1dfa14440898ee681a7408c7ef8eab0a22093c0898f86802b02cc02080151e2a036c792850d1e263a3421e8981088218d479140159e2a01040598f251e263b9c78c809501b6060c00a8f230c6a081407784b28167060c05980d3084e21ba069c0b30082060c06980e5204d034e0c180d31e4a05dc2eb864703ea3c6400c80ea82ef05dc04a8f2282ef40847ef814b8a220472069c1830032034c2eb864703ea3e34075c44d00aa1d1c46480b481a73c947c38f7f1f2e144413d40b3830602be00c8914812b12fc3394041830601041f880b3012a27bc057801b0bb603ac205886f0db6465c069830f20bd034e08e84bf109e3af204ac01b01b6117c04a90311d5a40bc7c4843d097e053a04ac0db0036117c79180db0036117c2ed814b097e025417c882d060a0afc151873b143e258a04ac76101a612cc04a414b9d3e3e64127829c816701040c180b3029602be05790308297060c075859707e221bc4f7801b08be3c8c792811d860e28ea075c86f1f32102c7cb830705f102ce0c98182808302cc07580411d624124813886f13de093c0898f8c8083060c2cb80eb0166060c00d85db08be0f4c0bb804120623ab48178fe11f121bac25f851102ae29c44528a788083060c059801b08be03ac041801b0bb62324069804102963c8c25f811d05c61ae20a5cf99048a3a7a075c0b30306006c06d845f01d6006c2ed876101a6052c219820c81d703ac0c140b38306064c0de80b32092409c43789ef1f1a0c1c2058a3b208d02ce00d85db04021134059844d0b66176c3fa85c704020b642ba84950ffe179c88140b393b616342268747119202ca0dec01b08be25cc8249027208e21bc4f7830714763e32067c6a3019d064e00d8914831b17cc31c84b680cf097c03385c705dd060e0418f1682ff036c39f417b918605b61ee809b110213e4460416b928a0eca0a9c8c104fa142a0a5ceb11b9e409c0a58e42827b00642fb844d06720b1c4ec40af80362402053ce43041a10cc4c1809302aa029c2c18538814f015c18981388123006c2ed80611192023c048844b015e029c290818300ca06341ed40a78896018402b81d30682029c28f41298036176c75e90491bb6232404780911c9a090c21982cc81ab128482240959d7a376c21e824f0e4e060416687ed0f2a4624726841911520c9c04a40418082006c78b40418966232478b4015802a01841ef88c907620ebc02083cf01aa220414784fb05d103be21487bc81d7016400d806107ba165c3fe856b1182112c13e84d500ca13ac0ef85210756282423640e5803216ea041c02500ee414c2e583ef20ad009607580248057157478985ad1dcd00960158077004a0d5478c81bf0a4a13ac11f402b81ca01dc012816b010621bc21c80df0d560cd408487231e263b9c79280ef0ada04a43e784b11e4644a4886813d07760afc0d9802b0b0d020e06f86ab066a020c0a9416b804a01dc06f83351e3211f42594159a29615b2033c25f042a0a7c23589b90b860b54033835881cb01dc012824b01c9054e18e83ef05e1039607280eb80ee037c391850681cb01dc31d802501be07c407280eb208e1eac47585cb208a12a434d860d1286) (q (ReplayFast.packedGroup 6 0x1e9c1844097926a10fc184824f019a09dc1854093804e022c031818d0eda12640ab80971bc6425421f871b01260f544c58e5a812f152487190ef044229ca031c08b004e025c4c483b5013a018c07780a70932036c02b831d025e0ed426b85cd21c6439c46687ef08c103be2ec8978814f21bc031849900021f143eb80a7219a0d9c86840a78876071c12890f2812f022c2fb85d514be0db2045c027012e0ed404582eb0805025e01380970b161734196818921ed025e41c802680d717342e78f6c804f009c467800d004636c2013c027119e2642031c63902b5009e035809701de04a405390bb216a429c83d8117049e28fc43780db004e42e416c82fd1309009e1be8027043e203c40880631cc9029e035812901de029c0a9c63508f1029e04b806b025203bc0538153218a42ac286849a82a7205c7a34129812e22cc077809700d6173c2e690bd218607c42ea8817215a236c52f40ef812e03bc04589a481df025c459809701de173c2e690bd0baa3ed409480010d721fac1c8879111f64302094c3f111b6297c84040ef8baa025c2fb8a5f1349029e84290c721623eec127800103021cac39382f50fae462480487951cda036c1c340978816006a031c34f222e465c1c3401b812e006c2b583dd0ffa057c2c4876b00c6135204bc3e10036176c2b583dd0816054a035c18d0c7212dc01185f5014e01ac45980971f6203bc0ed8128812f064c4ca824f0d721b043d3872b071e0c1443789110096025a035d07b1f4a377c83c907d20fe1d8c21e886f0daa01ac3348321058a395c84182bf00960242053c639014d076e334886e83ab24d4360872b2195074e21d81fe824b12f409241cf8ea611420e5c4a70a621114148835280eb17dc02d807481e7130c07941c98b86267a0e3c43b11d106f600687a4836f10fc166406b8ed21c14035419b801a36c20c9d0ab0d8242a20afc01b025a1ff42b588c3134501a60038a0f085201a420a409785da1d4c542843d0a06025a08ec0151e3d045e3708ec681df1d8c7db40eb8872145a06ac00f1c49017e1aa88c6807703542cb80d5081600ec06a85db03ea005c05483dd00be15ac46087cd0ae20de206ac03b0c4e035407788b301d503be07780d501d6047401d8639002e045a09ec9190549045e011813b00021f1409e85cd022e439a0aac70b006e1c3209ec6950b9a432c48f90e2827700346da411d831a00ea077c0d501d600ec054857106d9035606a8183074203540c1803b002e03bc31c8117092503be33280d5023a060c01d85d50eb604a425f80ef134904a67d88fb907e63ed208ec0d50076060c05485711349045e045811c8223003c71740d5807603542ea875b0306044408b411d85b217540208975110215642d483c2822f173c2e68f6f01160cac20182a721ad044601d85d50eb612ec08880ef8152175431c8017022e098c15a811d03920afc16780ee823b18e40db81e112fa0a9208bc639022e10d415f82d5052e03be01e86df0cba1984349849d0f1219c206ac01708be060c01d80d501de04442e784228223173425d85cf065622b486b40ef8be6005c22f86390baa02a413f855a81ab00ec054857080ef01dc04040d388721da2040c015207100ee04085970075030e00a904c8077020401d80eb017f173434c403b8076165c0404071802a416a01dc0c30102036c0ae80070076097c2e0818309ae01c445b886f01a60e8c05f81d50252044425f86eb029e2e9421982b10e9102fe0f890ab215e28ec18285cd11b6085a038c081018600ec0c185c101b621bc09d8071023617042e68fd1023e3f4a038c0d50f0e12f409287e323c6467c21980be8077020406d80c3027a21bc01d88b7002e060c0aa815f03aa04742ec82d90396090c077807104ea1e543749171127227a208ec1d5025203bc0ea811d0221057e1d1818282ab04f47a9403b818604f404080db116e42c443790791f6242ac08e90af0bf200ea09ec13b027a060c04080db10de046c0b2800d004636a209ec13b0102036c0618f050a22060c00380171e723bbc18384bd150212e4052800f080e0554219815f1c4904ee0618f5f1df60a9c7bb4129804637c2088c0231be9030e06181110227063c0c14111810204f40c180db002e044c20984290f22262c2e185c7093a0f540c98129033e144424f87e30fca44a41c0912702223eb40a4819a8223001c1838147027604420cfc64d1f0904a624e864d08861e84288830710a60cb2089c183022617340944169801e38aa094ce7f02523f42089c18301b6044c15688b10a2217345408faa8227044c288830710a617347b785d905b2072c12180710e1209d2089c0db0b9a044c71d413d8306034c0b4813d0305064e00b82d90666179c0e4413d93160f543c8849d027905de0078e3082d3060c2e68e8102523f520a2c49f02ea051a09ec64d0b9a3f52094c00f05d5044e00782eb0885043e2e68e7e81df008c6ef40eb80ee40d2073c05315b5020635580170102176c073845f12e60f4c7b48f3b1ec63d9c7aa819310de057428983070dd60af442a84330c26090c2d98bb50bca071a073c081002e25cc073886f01d6109479c40eb802e117c2128f5d1eb23d7c288811d1ddd039e0c98080811317347b84081802e117c0408f490102022479b40d38b9a430a044c7cb01020224069886f116e) (ReplayFast.packedGroup 6 0x692082c10502a604e400984370026165c15d89290d8618bc0138a19034e06142f383b1075e127420c856e827304e4013817a822f026c3de8117112104e612281058272054c0be8104837f0b5c155417d82fa06867bd85cb1ee105f608d8ef30b963bda0b1cdc30b9637120a9c12b027324a415d862f034e06142ee84628257009c1258f648253046c6df40118086004403d410584923d6a07ec1a70f5a069207ac635056e0a5452987ab0ba204a4348869f09a5031e264834708fd01fe10c854c80df050429c40338c6a036c155813702660b5c028817c80570d2c3ef83b2804f18ec0158033008e01bc013831d00ae03bc53d836b044200f2037c0df0c760c844af8535127a1fe43f480c6804f154c129803301be18ec0e084a7004e14cc02c849706ae0ebc0378410804f01fc096863b02a6037c0e084a50aa60bdc07a82b30066011c01587e9094e009c07e88df07ce0ebc23b85f103ce00f42bf80510255009e30580df0c760704252855305ee03d41598033008e00ac3f484a701fa0d5c46f850307ce0ebc20c84770be207340f3803d06d60c5c2bf81cf00a21e0c88b85cb07f6436401390d506923d7a07ec0f5056618ec01980470056037c0e087e9094a04b425880fd09b20c1418b87df007a0ebc0f383d5034624141de40fd81be18ec096819d0ff2031e02885be808f0adc54b403384ae00cc2a98f0d073e00ce2a980c70066031c023802b0aa604147ad8f4103123dca023c0c7048200ac082824901be00ac09c8105008e03f406481891ed601b620e82231176089417687d70dfa01b209cc1051c4238ac1068e24818f18ec06f81c1018e04e402d81bf0fc204fc28c41398aa604e47bd81390aa63d040b18f72827300ac0d08f451c623dc41118f7701ea0adc01580df0c76253c09c88828343172c79e8f6b02c703d415b802b01be18ec26f878f221a27d48828139839a0afc0d186b70555031e2a9802b018e3dec7ad81391ee5031e01581631ebe38c47b8841d1eee031c46b83d509620ebc29f835682c7172c7ab85cb1ed604e6289843922ae15b425887cf06ae44a429f816281fb36bc0c48db88193169c0c4823b1b5d017e11581e7034100ce3fd80fc8057037c31d81a90056012c0e087d501ea129415b82b3006607941b58317027214a41f5838a8067096c07a82b3056e153c06481c300bd00c6025831d137e1ec414f8a1104420dbc01e402b81be03d415b82b3005600c4117804d13f21d2c8e38033051e00f42aa831504c22842018c03100ff154c3f8403188fa00c2015ca99005500c601880f505660adc31d80df038212942a9854f01920c6428d807f10da1392018c0470061096e096801d078900c612b81f101ea0acc15b8553025a06a42a7815304b6032402f8031078a070c00e40318b96098c7ad8f7b1ef23bdc78682c90986144c183803104bd098e2e58dfb0312381a12fc78f1076051c30386b283870dac06f83170a52070a013cea1004e3efa12dc1f102a6095c7798f711ede0d247b541e5807a04340f242578aa6094e096824484533d247aa81891ec501ee0f684210f320fb411488ab00f61c7a128cf471d263d343048f4a808707b421083ed0f36206c02141cb8016389a082c105046618dc08281cb08a9093e1ce8ea68497172c7b04245848a3d3a124c5cb1ead09162e58f4a82573d6c74e812b1e9d09062e58f3c847f0f74056423b80163882118c7cd11fa1dd2110c22b03460a0c107421d81b202da10dc6210edd085e14485f30b9208f419487ad0cba19d4363420d89da466c88b892084170ca43a242098c6217d418d86fb03ff092436741f5a31e465c3c6415f82be3b220f0d0c90b9643020efd0b70b9642ca0abc1571db1076e87185cb21d504ae2ce918f232e04ac4a641d5a19e172c86541cf836606c415f824306f505560aa90a8838f40142e59000837b3aa42e58ea48327433473c8dff21de002c0c941b788720fdc1dd41939dae42d406e900c831b37f42e58e008313021c276418180160baa022c1ed07da0044022415f8b963b320adc4bb110d055e2e58ee082ab172c856412fa1b642b46fd8e7304a606da095c8031019027606d809c80ef17d403b40cf8022033a020c5d1008104a62e182ae822f04b446140fb8c5204aa079c12d0a15035606a8f1881df036c13740eb825a290a034c41300d1033680c803b8076006a053c015203902761908292812f143407d40938a1a16643de4081a2e2466c10483be80ef0c7c14940278876037c31d82d28037009c040801b081601da040c027025a060a00dc0270106006c0404027804e0fbc035408b8b9a04b47a540638bee157a013c027004606f2013c0230116009c0318093012e3b5c01b8ece812f025c1da809d05b2029c06682fd130d033616c8635087e093c06681551f7a3f3c22f82ab147e000c182886f039e20ac3df853d0f2903362a4886f01b60aac18287a6814f0b641da85cf05fa425a04ec097013a029c8768fc9219a10ec42240a7814e3f34053824f1f7a3f3c0758541101d029e21f80f30476434204ed095213210fc4228fa8812f262424c80970cd221bc00087d703aa4254843871b0efa223a04bc097013a433487183f321d9027621f88450615025e84a80f32131024e0458989004e022c031818d0126126406d80970c6a0b641558305126a)))) (q (q (ReplayFast.packedGroup 6 0x74004862f009a1f84027c2bb0c5e24a40d385dd0309013600482bb0f32007402f862f0ee626fc4948139034e0f1c0e6803d030a0c543498303009a0afc0d98781104a25fc28e8545097e19c2026c00905761e6400e805f0ee6078c0138285034e069409c822d039a00f418a8303057e06cc3c1897f222e3d240e5804e80130024010c02100f501161ef874d0d9622042b082fa8043054c022400980ae00840044039937e084c12a822b10f1008600e805b137e00c42fb8343019602c406284190042086411588bd027200f41a8831511c6095412180f70462123c8308039009a018416484bf12b22cf44578b27167203c419785fb023101862a2883902be1ebc71a404d8c3a147417581e08073058c2b984bd01021e0c44584ce806301344df822f030e1dcc3d889f90b8e00c42b4828f007a0c54508826106de155406b82ab0b6200e202bc009003a009c02b822f009a061c4fc87b1137e171c01880370a9e079c2b480d7062a03dc5084057803a009c015806f00c2068c0d387db039a0adc23f8057022e079c01e809b062a084410785c7000e014c15582d70109027e0b8845280c3009c015806f003a08b4115847f00ae04e401b8117007a2a3c03081a5039a114c050809b848609840d887830136445c8b8809f02ce028a050c3150136028404f80a302ca14dc00585450236388a050c1f7016e0dc41514061803a08ac1168139007a009c08b802b00de11fc02b80610406098444f80858136027c04280a280c304e40d480c1003a08ac116803d062a009c01b8a8f022e00ac037847f00ae24b4229840100c2026c04f80a3010a02841ea840c81470924097822681430594287800b1255027e78281bd038e16740e988bb1c61026e2b98163097a0bac2d388ad049237ea042c1650a6e002c2848e230c9613c2030c1f7138202da004c01d001217dc0c38009003a26fc01380b1018a106410c822b031a04e401e831504aa03dc71387af1d2d002600e8027001204e401b8061004e045c0ef407f8b8e081c1524057863a036c02b8136801300740138139006e0024030c773030e27e4117804d056e171c2a78031062a15a4508826110d50026013803702720ed400e802b08a600240d281a703ce1c54116803d010a0c540e683b505460aa40a183710b8e0bbc05b81d509221a840c9810b1d2d00260138037010a002201bc5b707ce2202004c037004e00740c681cb00c203843b8807f0011018601b82b7004e00740c681cb027206a411580c1007a018420088fd0a4e0eba030c315042a0aac030836f08e100de2e382b7004e00740c681cb027200dc0d181e7007a0c54155837106de03bc107807f80a6018201bc5c70b860adc03f8027003a06340e581a90182081c15582bf03aa124400087c5105200dc05790ec80ff009c00e804111020f9c03f8085800e001406d802b076a114c0c681cb016a064c01b81d480ff174444f813900fe068c0f385e7007a0b5c347407f8c6a08ac10381bf007901860ea86a11d2e03747b4404f9bee365c6ff80d31bf9007600e82bb0c5e0414030801d03520aec0d280fd034e082c0f5830312760e2416e401d8fe20414027862f05760074030c1a7030a0704494404f820a05f400e80270392013c12c8060809f013c21480270f22262c27b8a09010a08d410c808d02820cec21991b5128a158c2d883d50696127422d809f01460284899817f0272153c0d0814500fe093404d861f0dd202ac41986ad131d02ae14d829706f5026e407919b0776071a03fc19f2005007600e82bb02fa04140d381a50d8608640e68289047a09a407e83c914fa0afc24e807f028a253c7bb407f91063c2a00ec011034205f400e802700fe026c3de83dd01560e54527407f8f16252c03f40b38f1601fe1ce8156803b00740be8dbf1df63d4c29b82ea803b007406d817d026215140b587c50fd628146d880598016388a00ec01d034e069414481a901fa08f415183890726484200ec17d00fe007402c80bd0a3a169c0b5883f049a02cc0e34059820a05f403f801d035201f415b83a5004e05bc1a5845d01ea0adc23f81a900b103d628e85a702d620fc12686eb0da62c6200ec89f0c6a01fc15982b7020a009c0d4801d02fe002420483b3069603d415582bf05ae00f40f381a304320794539878b049d01fe082817d004e06a40b9807f015604c63c581e91c56088c7b540ab8a3a151404a85a680ff015415b847f056605bc03f808d149e0ea447285e90b8a15fc01e81e707b2068a03fc05500120acc15b85c30b8e05042bf8131007a02ac0f38411074e293a02cc2b3056e000439387eb0f2a0164182831703f601fc01e4173820a015415b847f0566009c0d48635113e01040a0888107ce073c0b982ab057e0b5c01e81e7034608640f281e994e61e2c78541e59106169a0b9c2b701ea099c192844f02e60e3410e41cf8ba218d42bf816f026e04c41a5829509a2215a0b5c1f50b4d0506202814102a305ac1d740bd873a382c74c8d9f017a3a2a02cc059026e05440b740f38ba60f1c2f380f2838716bc27c845714f907062f3898a82fb04ac15d8027034e069410c81cd129e3d8a030c04f0f22018413c81c90852262c4a282010f7105b6030816c82df016406d80c707660e5c0bf84eb0a5a04c40b7801c82f714447824153856607a209cc2b303d6) (q (ReplayFast.packedGroup 6 0x36c00f8009001621bc022803705d6167c7e040458012036c022886e806f036c0028007080e03547778f5f01a212f401b830722ee07f425c404582ca007c165803480171a5c2e6800b0b3e438a005c3c10276002c7b1403f8a1a086c0cb887c806700244374025805e0094013801f00661de401f85cd218242f486180951f6900fe02381d1001a173402580451fa200fc4fa404b8b3e43da023d13d06ea20fc8c780e5059244142e68e02808b1cf401fd18f107d00ce019804512de0024259859f0b9a0cac701862f007d01164b780090966167c087403f83a20102019c77900660b8401f8f4705963c0a01fc03f001e20e47ae82cb1e1d00fe7128e2f02b6386a019c033001212cc1f285cd0b9e00fc31790be807f01040e88dee80671de400f884d007e01143178009096600ca022c4bb001212cc022801f035a010401b891c808b00242598051001206a417a88a100820c1419b81ab012100fe7ae8f7d02363be2019c59f006500de286817a804b00bc0048025007e009c01b804506d21e4425688610676067407d4045a26625bc21481c90f2247040a881410aca11cc19d403792de01140048779096618d4260896f0c6a00dc00484b3040a1122022c96f001212cc31a8205065500960178027004a44f43bc818f003e00d42e682eb1de500960c7801f0c6a00240228025040a0bac77a402581aa009408d8892808b18d41e085cd081d00de00484b3035200da020c8a1106225fa01bc1010bf900d60068407025236a2019c01f0b9e3f5c87e811b21b500be06f8233005b01ac0048506804f00240c1402582ee3c92005c439049a002c3c787cf03f207cc1fc401180820f74440400ba21a44a41dd85bd036100260048639001617cc008831f00b61d6c0138255044200bc0ff8025005a23743ba402f860624a447183b6805b18e42f980270eb60c7c0ff80250c82239c33386d080230024005801100570aec2f9863908de069c0d280fd0652085c09e40118fe2002c004835d0022002c004875b0ba600ac095800b00120d74017878b005a3d32017c51d02d620fc02c8572805b00b42e5883921f500b641c90f68057002433d800b801218e400585f5063e009c01582bb13e20c0c379800706de08841db89288057002431c800b0bea009c18f81ff005600b42a889650b0900b6004800b004a1d42015c37306ee27343964027856e08b41864025863e17d431c8025000e26fc2f0841f03fe08242a189a8804b01dc341872c803b000c00281ba801706a4004801d0016009c01482bb0f52078c31c8285034e069409c81cd00c2043418c8303057e06cc3c1919b22e20094040908f0cae41e2012d087212a426483d891f1f5100763f8800b8012002c15d87a90052007431c81a9125204e40d381cd03ce018411a803d06320c0c15f81a7043206cc43b8783049a445c8b88f0b02ce3d62005c02100160074019813900563d640fa8155107e1892005c0330012007401381a9004a04e4015800b0e0e00043c5916d0fae059c785402b8ba61ef4247804511f9002e01380370272002c015802d005e00d440384ec806b040c0ad8f74805f002431c87e70a9e0e3418c862309d2471415f8373036621ec0e685c3011d00b6785824d031206d480382c91f0100ae3c188071e1606240e3400b82d6147441f800b1b61009609c8639008e0b14190806f05ba0dc42e18025018e00ac0168132804b0e34162837101b604e431c804b0afe00940a6852f005d00ce019801d02720024013804111020f541ee8f590f1600d402b82d70a9e04344db40359e8e15140b584bd0f8a0ef2019c033006a001400381390012009c01b85970082013402b829705ae04340d340578c72015c188823680af174431c854f06321bec3488579152a1602026c0270056027c05a80b30b4e06241284035806604e4004802703521f9c262806d007a079c14581a3006a043408b802b02f2027c05b805d108100ce0048027058a0b4406d806d0c72011c01e81e70346043419085d108fe00ac019802d8a4600ba00ec0090c72009c0d4801d057600a44948139034e0864030810d06320c0c15f808480530aec3a2865f0ba2017c36f86510d7a0cfc01e81e7034900760108027003a075401681da803b007401381d50272002431c802700ca0e3418c84e9238a0afc1b9887b0b86013401b8623091e015c04781cd03661e0c248919b0e063d240c4814906c200a46ff406580121f9c09c802703520b7401e91c503ce0c140d18219014100be01b806511ca00ba022c1e703460a34047401d801218e401381a90ba2007404c879903da10840a98045071a0b5c37d806d068a215c067807d0155011600e842102a60434022401d804e026c7aa801d004e3d8c016c4ed010e00b200ec1390012009c3f3806d007a079c00e8f5480db0c6416b91c4803b04e40048639004e068c04e80a3238a3c1c16b810d003a0814871806d1cf1028e10c81390012009c1828319014307ec0869127003a0bb204ec1a3004e37fc01b8189125a29046f6409b8272002431c8027008e0b1415f82d7007a079c0d18219010b21dc1268f6281033c047a181af1dd501be31c82c5064224fc04e406192761eb41c482dd0549017e31c831905ae0a9202bd0ed031242e2022c027008a08a2005c00b0192388a026c78b03b500760e58db48013) (ReplayFast.packedGroup 6 0x62c002401d80960012006c00703ba1754047852700ba24b2003c0311236149c2ff400580fa004c0278053008a00140068f12800b001c79580051e6a01f4009803310de00741da804d0b9a017a026c15920e900ce0278053008a01f400980051e6a18bc026801d000e3cac18e846b00660ae407b89b901820ed402f85cd20ea01e408f9076809f3a3c0038f2b009a001479a81d30039001603e804d003a001c795804f00ce00141dc8e8f057621bc44484e0809b020404c803f802601f2010c06f1e65007601f804d0042001c795801d00b501360108007009a1dc44378f2b084a00fa010c021009b00fc266803f00a23a3c04080071e5601847988f2d0b4a1d8c77f8e8f000e3cac21e88f9009a2a12030c0071e56020439a8f35012601c202dc0931e690136281804d1e69010e0098086807f021c0098060804300fc0534007800e0084797400780420214003402f80b6010c2fb8063005d001600283d680cf001407c4051800a039a027c0050211013600280fe808b001489d4043800a06ea020c00512dd00e60029132800f001c79680218122012a003c021000d00c60ec85d500ed008624080910075001e0038005018a08ac11685f7030e016c0468021027200e401e804111c60a6449780310182100201fc5cf0b9a3ccc1f7906e806f08e4028403580123caa019c005122d00c600282a280270014009402f8f2210a426d802e805700ec80a40258b9a01340354005804a165c0028eec804b00c42e68025006a00cc0028fbf04e63f42012c597006600c4012801f000a00ac2fb8069117a17343888fb51faa003c2c78fd2806b01140184033817e00c60218009004b001404a8ee8800b0254002802501be00a60048f2c804b001406f80c3017e00160128095000a001e22c80a6800b0094018862f012a00ac06d80df000a26fc15d8929034e1dcc003804f0fc2172440a815d00fe00a40c28f2b03860c0416b83730f3203cc2f185a509ae0cc45408b9f029e2e943079066805300c404a8007004a3cd2003c9290056001c3a8841f063e0c0c0148160804b00ac0048033006a060c0398024806b173400f8f710067002408e80330a2200c4317802b006e1f8401f803502ca001414280ad07aa39642d54035807e00c4317802b006e1f843528005050a02b41f68035033500fe018862f005600dc3f0809b0b9a00fc7b74037806218bc2e187ab0b8600dc03480330056019c446800500ea173414290c080cf05a40338110806f170c0188005050a1f0c04b809b023600da04dc0331eb2019c7ae4097806605942e690d500ce4362018c02d012a3ccc0188005050a172c175809520c900c60188095005a3ccc2e78f12806300b404a802b004200c42d2406b80d6141a021c597030500ae06f8005012e00ac00ac0151e4d00ae00a80db1dfe026c00a809d014600ac795809f1f42256c44f8fa2805702ac04e80a10c721724051809b002a001400380691dd204fc0528433082e14ac0158f331502173c2d28043095d00ae04d80150056048c04183b11032232a055c09d0142028c04d8015000a001c281850f1e5601a47748385097a10cc40988190b4a010c05340a1813a005405080691e6a028c04d8015060e3ba47978e1f024a05d432940a1802a3cac05080a38b2e0054794409d8b2e0054794809b002a3ba425e80a11e5617cc7978f311e6a14441f18875024e029430a912705ca0272050c0151dd2026c25e82df1e61027e04d84bd002a3cac28781350eca10643f184b5075d027600a809f013a3caa04fc0150136037c2f98e511caa14440a58a811ca6111c2d2409d813612f400a82df1ca1026e00a80df012a3cb204cc4f50199025606f8094812f062c01d4095931a00ea00ac01500021e8200ac00100120054816409183ae016c2fb82310f2e17540ee85eb01d2246c08340879e66172c8324017802e006a042c3ef00d902061f7807d9e66172c7974077923617aa006c00d1b5901c63b9906f057601b2037c5cb20dd01b62e58f3280cb02e400d4061908e4192008c23f0021017e041901480bb16dc26e85fe80b329344c682d90c6a295434082aa805300a4179405180a2006a02bc84910e61372028ca4d05b214043408246809b1f0c7b7404b8076048400d4047891e2304311839b079a1372020c115034606440d3402f8a961052013c12d02d900662e69064800300040138041003213344a5802f003e06542e683dd13163b7c0498ed0805f002427e855c8033009c00084cd001212cc2e785cd008e074400c804b0f3e23d40178ee0809706547094019808e07442e7801f03e20064025879f0ad611340268f728097006400484b3003e07c42b5844d009601362e984628097167c7414047801212cc02381950b3e369a023c01f03e200642e9856b089a17e452f83988083009c2e68001025a3d82017c62f0b2e0102013c009023900960048070801f003c714400b8012044a000c0010012047400584fd0329002e00480ed023900060138025005e063c05f800b008a011c39380010f2a1fac025812509be1122025c7270f2a007c0258fdb10163f52025c7270f2a007c2fe83d51316012c10f91691eed012e00f8e8710163a02023c01f06ca21d489385cd0332051c7b8404581b61aea005c00b1e9200cc7a38165006f007c0cd80971ea500ce06d80328017))) (q (ReplayFast.packedGroup 4 0x4b40118004803b00b400e85d5004900b600e8037003a008c1f7801d059e003400d80a9002e0b5431d85d5025a015c002c4b7007200b40f7803301b200f4002864f005e0154075858308a500f600184ef04e217e2019c3e7006317a41d7402f816e02ec0248a22805b023c02285ee801b0774215800d0345009612384e3003f1afc032401d87de0074004812d0116060a00ec12d010d003e0068796800f010403d4005858205e2001c0030012047400f80050062173400385f7003a01ac0128f710abe00bc784800f0b1d007600385f70006002408e85cd00d616d47a540078006002408e85cd1eae00140018009023a1de40018009023a00b400385cd003a2164779401d80060074004877b0239001e0038002803b0074016c0030012038c08e401d803a00b4018850d087200cc1ea83bb036e1f0420c916d230500ce28680330fa645b441e848a806710e43bb83f48063001400180090ef20472016c003001204742e68f4b00060024250806a803b000c004811d000f007c044400587de00b4001c005003a012c0018007003a012c001822d000a075c018803d04ba00ca025c01d000a03a4002801d03ae069c3ed833d10f100c600e81e30061000e0188003003a00140d181b9041d00c6018801c808b11ec31140338f2e071416d800c8063) (q (ReplayFast.packedGroup 3 0xe007811d0012000c00a8f9e80070474009800f023a002479985cb000a0474004800f1bba393c0c0906e800300040014019823a004c00c800b0f7a0064005848f08ee011a00cc08300060004007803e801b004c010400380060032007c005001e00ea005c00b000a007400d803b00310076004800f00850056009806c801f004c00a800e80370014015401787ba1a740184015800a016401d400d800a005401d842b0fe10016002824709c600342ea801e801b0fbc00e80810012020c00080030585001600e800d0106000c1f7800500020b0a006c009000b02041f78037059e015c006801b0152005c16a863b0baa) (ReplayFast.packedGroup 2 0x2003c22c8007023a003c00180350012001400580131f3e12f44569074800b00140088018800f001408e800f0051000e00180190bae005c0134003823a001c002800b023a0024007800313161e441ea849d002a19340064015823a00240078f9f00270474004800f0029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36886 : (runProg 6 (evenMask 217) (s36886,get4 s36886 0) p36886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h10 h50 h66 h74 h75 h89 h98 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36886 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3763,(R Z7456 u118 118),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1071,Z5173,Z1071,Z1071⟩,⟨Z1900,Z6052,Z1900,Z1900⟩,⟨Z2748,Z6866,Z2748,Z2748⟩⟩,⟨⟨(R Z295 u66 66),Z4778,Z7657,(R Z295 u66 66)⟩,⟨(R u96 Z1229 96),Z5342,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,(R (R Z6228 u10 10) u74 74),Z2083,Z2083⟩,⟨Z3042,(R Z7030 u118 118),Z3042,Z3042⟩⟩,⟨⟨(R Z617 u74 74),Z4937,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1457 96),Z5572,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),Z6422,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,(R (R Z7190 u10 10) u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5028,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1632 32),Z5824,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),(R Z6694 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3503,(R Z7298 u75 75),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z152,Z3852,Z7499,Z152⟩,⟨Z1102,Z5203,Z1102,Z1102⟩,⟨(R Z1950 u34 34),(R Z6106 u75 75),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2840,(R (R Z6905 u10 10) u74 74),Z2840,Z2840⟩⟩,⟨⟨Z335,Z4818,(R Z7682 u119 119),Z335⟩,⟨(R u89 Z1299 89),Z5423,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R Z2159 u10 10),(R (R Z6280 u75 75) u119 119),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u116 Z3087 116),(R (R Z7063 u75 75) u118 118),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z652,Z4956,Z652,Z652⟩,⟨(R u89 Z1511 89),Z5642,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2330,(R Z6476 u118 118),Z2330,Z2330⟩,⟨Z3322,(R (R Z7212 u10 10) u74 74),Z3322,Z3322⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5058,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z5854,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2467 48),Z6736,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3543,(R (R Z7328 u75 75) u119 119),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3870,(R Z7541 u118 118),(R Z189 u66 66)⟩,⟨(R Z1147 u118 118),Z5234,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1997,(R Z6156 u119 119),Z1997,Z1997⟩,⟨Z2958,Z6950,Z2958,Z2958⟩⟩,⟨⟨Z359,Z4878,(R Z7789 u118 118),Z359⟩,⟨Z1368,Z5483,Z1368,Z1368⟩,⟨Z2208,Z6324,Z2208,Z2208⟩,⟨Z3147,(R Z7113 u118 118),Z3147,Z3147⟩⟩,⟨⟨(R Z692 u10 10),Z4979,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1548 96),Z5706,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2346,Z6592,Z2346,Z2346⟩,⟨Z3385,(R (R Z7235 u10 10) u74 74),Z3385,Z3385⟩⟩,⟨⟨Z980,Z5078,Z980,Z980⟩,⟨Z1796,(R Z5938 u119 119),Z1796,Z1796⟩,⟨(R u112 Z2487 112),(R Z6765 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3647,(R (R Z7373 u75 75) u119 119),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z258,Z4742,Z7570,Z258⟩,⟨Z1188,Z5268,Z1188,Z1188⟩,⟨(R u48 Z2039 48),(R (R Z6186 u10 10) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2997 u114 114),Z6980,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z518,Z4921,Z7817,Z518⟩,⟨(R u32 Z1414 32),Z5533,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2248 48),Z6371,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3206 u118 118),(R Z7167 u119 119),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z740,Z5001,Z740,Z740⟩,⟨(R u32 Z1580 32),Z5744,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R Z6634 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3437,(R (R (R Z7273 u10 10) u74 74) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u116 Z1024 116),Z5137,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1850 116),(R Z6012 u118 118),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2671 116),Z6821,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3680,Z7399,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3820,Z7460,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1082,Z5185,Z1082,Z1082⟩,⟨Z1907,Z6068,Z1907,Z1907⟩,⟨(R u50 Z2753 50),(R Z6879 u119 119),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z300,Z4782,(R Z7662 u118 118),Z300⟩,⟨(R u96 Z1238 96),Z5368,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6240 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3047,Z7036,Z3047,Z3047⟩⟩,⟨⟨Z628,Z4941,Z628,Z628⟩,⟨(R Z1488 u25 25),Z5576,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2308,(R Z6434 u119 119),Z2308,Z2308⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7197 u10 10) u74 74) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5033,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z5828,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z6704,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3510,(R Z7308 u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z156,Z3857,Z7505,Z156⟩,⟨Z1121,Z5216,Z1121,Z1121⟩,⟨(R u98 Z1957 98),Z6118,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2921 113),(R (R (R Z6912 u10 10) u74 74) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z343,Z4823,(R Z7771 u118 118),Z343⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5430,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u98 Z2170 98),(R Z6288 u75 75),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3109,Z7079,Z3109,Z3109⟩⟩,⟨⟨Z658,Z4966,Z658,Z658⟩,⟨(R u32 Z1520 32),Z5658,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2334,Z6486,Z2334,Z2334⟩,⟨Z3326,(R (R Z7218 u10 10) u74 74),Z3326,Z3326⟩⟩,⟨⟨Z936,Z5062,Z936,Z936⟩,⟨(R u98 Z1749 98),Z5858,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2474 112),(R (R (R Z6748 u10 10) u74 74) u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3579,(R Z7336 u75 75),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,Z7545,(R u65 Z221 65)⟩,⟨Z1159,Z5253,Z1159,Z1159⟩,⟨Z2010,Z6166,Z2010,Z2010⟩,⟨(R u50 Z2963 50),Z6956,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z375,Z4900,Z7794,Z375⟩,⟨Z1380,Z5495,Z1380,Z1380⟩,⟨Z2226,Z6340,Z2226,Z2226⟩,⟨Z3154,(R Z7140 u118 118),Z3154,Z3154⟩⟩,⟨⟨(R Z697 u10 10),Z4985,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1558 96),Z5723,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z6600,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,(R (R Z7258 u10 10) u74 74),Z3395,Z3395⟩⟩,⟨⟨(R Z986 u81 81),Z5097,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1809,Z5960,Z1809,Z1809⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6793,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3654,(R (R Z7379 u75 75) u119 119),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z267,Z4754,Z7603,Z267⟩,⟨(R Z1197 u119 119),Z5288,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u48 Z2048 48),(R (R Z6202 u10 10) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3006,(R Z7005 u119 119),Z3006,Z3006⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4925,(R Z7826 u118 118),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5538,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R Z6385 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3211,(R (R (R Z7175 u10 10) u74 74) u75 75),Z3211,Z3211⟩⟩,⟨⟨Z748,Z5007,Z748,Z748⟩,⟨(R u96 Z1600 96),Z5749,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),Z6644,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3446,(R (R Z7277 u10 10) u74 74),Z3446,Z3446⟩⟩,⟨⟨Z1029,Z5142,Z1029,Z1029⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6026,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6827,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3704,(R Z7406 u118 118),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3825,(R Z7481 u118 118),(R u65 Z115 65)⟩,⟨(R Z1090 u81 81),Z5193,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1919 u97 97),(R Z6084 u118 118),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2796,Z6894,Z2796,Z2796⟩⟩,⟨⟨Z320,Z4802,Z7666,Z320⟩,⟨(R u96 Z1245 96),Z5380,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2116,(R Z6260 u75 75),Z2116,Z2116⟩,⟨Z3051,(R (R Z7041 u10 10) u74 74),Z3051,Z3051⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4945,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u89 Z1499 89),Z5582,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2314,Z6446,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7201 u10 10) u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z883,Z5042,Z883,Z883⟩,⟨(R u96 Z1647 96),Z5833,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),Z6713,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3521,(R (R Z7315 u75 75) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z161,Z3861,Z7511,Z161⟩,⟨Z1129,Z5224,Z1129,Z1129⟩,⟨(R Z1974 u118 118),Z6134,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2930 113),(R (R Z6916 u10 10) u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z347,Z4844,Z7775,Z347⟩,⟨(R Z1333 u10 10),Z5459,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2189,Z6300,Z2189,Z2189⟩,⟨(R (R Z3127 u53 53) u57 57),Z7087,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z666,Z4970,Z666,Z666⟩,⟨(R u32 Z1530 32),Z5681,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2338,Z6570,Z2338,Z2338⟩,⟨Z3333,(R (R (R Z7223 u10 10) u74 74) u119 119),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5066,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5862,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2478 112),(R (R Z6755 u10 10) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3615,(R Z7362 u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3878,Z7551,(R u65 Z231 65)⟩,⟨Z1165,Z5260,Z1165,Z1165⟩,⟨Z2021,(R (R Z6174 u10 10) u74 74),Z2021,Z2021⟩,⟨Z2978,(R Z6967 u119 119),Z2978,Z2978⟩⟩,⟨⟨Z380,Z4906,Z7801,Z380⟩,⟨(R u89 Z1390 89),Z5502,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2236,Z6348,Z2236,Z2236⟩,⟨Z3158,(R Z7147 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z721,Z4992,Z721,Z721⟩,⟨Z1572,Z5730,Z1572,Z1572⟩,⟨(R u48 Z2360 48),(R Z6614 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3425,(R (R Z7263 u10 10) u74 74),Z3425,Z3425⟩⟩,⟨⟨Z992,Z5107,Z992,Z992⟩,⟨(R Z1815 u97 97),(R Z5968 u75 75),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6799,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3665,(R (R (R Z7388 u75 75) u118 118) u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z277,Z4763,Z7616,Z277⟩,⟨(R u32 Z1203 32),Z5302,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),(R (R Z6208 u10 10) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7012 u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z573,Z4929,Z7831,Z573⟩,⟨(R u96 Z1440 96),Z5557,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z6398,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3228,(R (R (R Z7181 u10 10) u74 74) u75 75),Z3228,Z3228⟩⟩,⟨⟨Z766,Z5014,Z766,Z766⟩,⟨(R u96 Z1604 96),Z5792,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),Z6652,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3455,(R (R (R Z7286 u10 10) u74 74) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z1042,Z5146,Z1042,Z1042⟩,⟨Z1871,(R (R Z6035 u10 10) u74 74),Z1871,Z1871⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6852 u119 119),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3716,Z7415,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3829,Z7494,(R u65 Z127 65)⟩,⟨Z1095,Z5197,Z1095,Z1095⟩,⟨Z1924,Z6098,Z1924,Z1924⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R (R Z6901 u10 10) u74 74) u75 75),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z330,Z4812,Z7671,Z330⟩,⟨(R u89 Z1284 89),Z5414,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2134 u97 97),(R Z6268 u75 75),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3077 u52 52),(R (R (R Z7048 u10 10) u74 74) u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z647,Z4949,Z647,Z647⟩,⟨(R u89 Z1505 89),Z5586,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2326,Z6462,Z2326,Z2326⟩,⟨Z3318,(R (R Z7207 u10 10) u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u50 Z902 50),Z5053,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1651 96),Z5842,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2459 48),(R Z6726 u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3528,(R Z7319 u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z185,Z3866,(R Z7535 u119 119),Z185⟩,⟨(R Z1143 u118 118),Z5230,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1989,Z6142,Z1989,Z1989⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6934,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z351,Z4868,Z7780,Z351⟩,⟨(R u89 Z1340 89),Z5475,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2202,Z6316,Z2202,Z2202⟩,⟨Z3133,Z7092,Z3133,Z3133⟩⟩,⟨⟨Z670,Z4974,Z670,Z670⟩,⟨(R u32 Z1534 32),Z5694,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2342,(R Z6582 u118 118),Z2342,Z2342⟩,⟨Z3341,(R (R Z7230 u10 10) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z968,Z5070,Z968,Z968⟩,⟨(R (R Z1787 u3 3) u33 33),Z5870,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2482 112),(R (R (R Z6760 u10 10) u74 74) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3619,(R Z7368 u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3885,(R Z7562 u119 119),(R u65 Z238 65)⟩,⟨Z1177,Z5264,Z1177,Z1177⟩,⟨(R Z2027 u119 119),(R (R Z6179 u10 10) u74 74),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2991,Z6974,Z2991,Z2991⟩⟩,⟨⟨Z405,Z4912,(R Z7810 u118 118),Z405⟩,⟨(R u89 Z1401 89),Z5526,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2240 u75 75),Z6356,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3181,(R (R Z7163 u118 118) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z736,Z4996,Z736,Z736⟩,⟨(R u32 Z1576 32),Z5740,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),Z6622,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3432,(R (R (R Z7268 u10 10) u74 74) u119 119),Z3432,Z3432⟩⟩,⟨⟨Z1017,Z5122,Z1017,Z1017⟩,⟨(R u98 Z1845 98),Z5996,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2616 113),Z6804,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3671,(R (R Z7393 u75 75) u119 119),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z287,Z4771,Z7652,Z287⟩,⟨(R u32 Z1216 32),Z5306,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),(R (R (R Z6220 u10 10) u74 74) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3032,(R Z7018 u119 119),Z3032,Z3032⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4933,(R Z7846 u118 118),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1450 96),Z5562,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),Z6414,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3249,(R (R (R Z7186 u10 10) u74 74) u75 75),Z3249,Z3249⟩⟩,⟨⟨(R Z773 u75 75),Z5018,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1608 96),Z5813,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),(R Z6684 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3495,(R (R Z7290 u10 10) u74 74),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5164,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6044,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2731 u118 118) u119 119),(R Z6858 u118 118),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩,⟨Z3759,Z7427,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R Z7457 u119 119),(R u65 Z24 65)⟩,⟨Z1072,Z5178,Z1072,Z1072⟩,⟨Z1901,Z6054,Z1901,Z1901⟩,⟨Z2749,(R (R Z6874 u118 118) u119 119),Z2749,Z2749⟩⟩,⟨⟨(R Z296 u66 66),Z4779,Z7658,(R Z296 u66 66)⟩,⟨(R u96 Z1232 96),Z5353,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,(R (R Z6230 u10 10) u74 74),Z2084,Z2084⟩,⟨Z3043,(R Z7031 u119 119),Z3043,Z3043⟩⟩,⟨⟨Z618,Z4938,Z618,Z618⟩,⟨(R u96 Z1458 96),Z5573,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,Z6424,Z2295,Z2295⟩,⟨(R Z3261 u119 119),(R (R Z7193 u10 10) u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5029,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1633 32),Z5825,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),(R Z6696 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3505,(R (R Z7302 u75 75) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z153,Z3854,Z7500,Z153⟩,⟨Z1105,Z5208,Z1105,Z1105⟩,⟨(R u98 Z1951 98),(R Z6108 u75 75),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2865 u52 52),(R (R Z6908 u10 10) u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z336,Z4820,(R Z7683 u119 119),Z336⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5426,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z6282 u75 75),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3101,Z7068,Z3101,Z3101⟩⟩,⟨⟨Z653,Z4957,Z653,Z653⟩,⟨Z1512,Z5649,Z1512,Z1512⟩,⟨Z2331,(R Z6478 u119 119),Z2331,Z2331⟩,⟨Z3323,(R (R Z7213 u10 10) u74 74),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5059,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z5855,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z6739,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3564,(R Z7330 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3871,(R Z7542 u119 119),(R Z190 u66 66)⟩,⟨Z1148,Z5236,Z1148,Z1148⟩,⟨Z1998,Z6158,Z1998,Z1998⟩,⟨Z2959,Z6951,Z2959,Z2959⟩⟩,⟨⟨Z360,Z4879,(R Z7790 u118 118),Z360⟩,⟨Z1370,Z5484,Z1370,Z1370⟩,⟨Z2209,(R Z6332 u118 118),Z2209,Z2209⟩,⟨Z3151,Z7116,Z3151,Z3151⟩⟩,⟨⟨(R Z693 u10 10),Z4981,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1549 96),Z5707,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2347,Z6594,Z2347,Z2347⟩,⟨Z3388,(R (R Z7236 u10 10) u74 74),Z3388,Z3388⟩⟩,⟨⟨(R Z983 u81 81),Z5083,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1797,Z5951,Z1797,Z1797⟩,⟨(R u113 Z2511 113),(R (R Z6774 u75 75) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3649,(R Z7374 u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z261,Z4745,Z7598,Z261⟩,⟨Z1191,Z5272,Z1191,Z1191⟩,⟨(R u48 Z2044 48),(R (R Z6188 u10 10) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2998 u114 114),Z6981,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z519,Z4922,(R (R Z7823 u118 118) u119 119),Z519⟩,⟨(R u32 Z1419 32),Z5534,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z6372,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3207,(R Z7168 u119 119),Z3207,Z3207⟩⟩,⟨⟨Z741,Z5002,Z741,Z741⟩,⟨(R u32 Z1581 32),Z5745,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R Z6636 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3439,(R (R (R Z7274 u10 10) u74 74) u119 119),Z3439,Z3439⟩⟩,⟨⟨(R u116 Z1025 116),Z5138,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1852 116),(R Z6014 u119 119),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2672 116),Z6822,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3699,Z7402,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3821,(R Z7469 u118 118),(R u1 Z36 1)⟩,⟨Z1083,Z5186,Z1083,Z1083⟩,⟨Z1911,Z6070,Z1911,Z1911⟩,⟨Z2754,(R (R Z6884 u10 10) u74 74),Z2754,Z2754⟩⟩,⟨⟨Z308,Z4783,(R Z7663 u119 119),Z308⟩,⟨(R u96 Z1241 96),Z5375,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6244 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3048,(R (R Z7038 u10 10) u74 74),Z3048,Z3048⟩⟩,⟨⟨Z634,Z4942,Z634,Z634⟩,⟨(R Z1489 u25 25),Z5577,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2310,(R Z6436 u119 119),Z2310,Z2310⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7198 u10 10) u74 74) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5034,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),Z5829,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),Z6708,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3512,(R Z7311 u75 75),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z157,Z3858,(R Z7507 u118 118),Z157⟩,⟨Z1122,Z5217,Z1122,Z1122⟩,⟨Z1959,Z6120,Z1959,Z1959⟩,⟨(R u113 Z2924 113),(R (R (R Z6913 u10 10) u74 74) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z344,Z4824,(R Z7772 u119 119),Z344⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5453,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u98 Z2176 98),(R Z6290 u75 75),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3115,Z7082,Z3115,Z3115⟩⟩,⟨⟨Z660,Z4967,Z660,Z660⟩,⟨(R u32 Z1521 32),Z5671,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,Z6488,Z2335,Z2335⟩,⟨Z3327,(R (R Z7219 u10 10) u74 74),Z3327,Z3327⟩⟩,⟨⟨Z941,Z5063,Z941,Z941⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5859,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2475 112),(R (R Z6750 u10 10) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3589,(R (R Z7338 u75 75) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3875,(R Z7547 u118 118),(R u65 Z225 65)⟩,⟨Z1160,Z5257,Z1160,Z1160⟩,⟨Z2014,Z6168,Z2014,Z2014⟩,⟨(R u50 Z2964 50),Z6957,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z377,Z4903,(R Z7798 u118 118),Z377⟩,⟨(R Z1383 u25 25),Z5498,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2227,Z6342,Z2227,Z2227⟩,⟨Z3155,(R Z7141 u119 119),Z3155,Z3155⟩⟩,⟨⟨Z705,Z4986,Z705,Z705⟩,⟨(R u96 Z1559 96),Z5726,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z6602,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,(R (R (R Z7260 u10 10) u74 74) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R Z988 u81 81),Z5101,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1812 u97 97),(R (R Z5962 u10 10) u74 74),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6794,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3656,(R Z7380 u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4757,Z7605,(R Z270 u5 5)⟩,⟨(R Z1198 u119 119),Z5291,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u48 Z2050 48),(R (R Z6203 u10 10) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,Z7007,Z3009,Z3009⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4926,(R Z7827 u119 119),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5539,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),(R Z6388 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3222,(R (R (R Z7176 u10 10) u74 74) u75 75),Z3222,Z3222⟩⟩,⟨⟨Z749,Z5010,Z749,Z749⟩,⟨(R u96 Z1601 96),Z5785,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),Z6646,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3451,(R (R (R (R Z7283 u10 10) u74 74) u118 118) u119 119),Z3451,Z3451⟩⟩,⟨⟨(R u116 Z1030 116),Z5143,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u98 Z1859 98),Z6030,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6848,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3706,(R Z7407 u119 119),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3826,Z7489,(R u65 Z117 65)⟩,⟨(R Z1091 u81 81),Z5194,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1920 u97 97),(R Z6086 u119 119),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2797,(R Z6896 u118 118),Z2797,Z2797⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4805,(R Z7668 u118 118),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5389,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2130 u97 97),(R Z6262 u75 75),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3052,(R (R Z7044 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4946,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1500,Z5583,Z1500,Z1500⟩,⟨Z2315,Z6448,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7202 u10 10) u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z895,Z5044,Z895,Z895⟩,⟨(R u96 Z1648 96),Z5834,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R (R Z6714 u10 10) u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3522,(R (R Z7316 u75 75) u119 119),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z173,Z3862,Z7531,Z173⟩,⟨Z1133,Z5225,Z1133,Z1133⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R u113 Z2933 113),(R Z6918 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z348,Z4848,(R Z7777 u118 118),Z348⟩,⟨(R u89 Z1335 89),Z5462,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2191,Z6302,Z2191,Z2191⟩,⟨(R (R Z3130 u53 53) u57 57),Z7088,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z667,Z4971,Z667,Z667⟩,⟨(R u32 Z1531 32),Z5684,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2339,Z6572,Z2339,Z2339⟩,⟨Z3335,(R (R Z7224 u10 10) u74 74),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5067,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5864,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2479 112),(R (R Z6756 u10 10) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3616,(R Z7363 u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3879,(R (R Z7557 u118 118) u119 119),(R u65 Z232 65)⟩,⟨Z1167,Z5261,Z1167,Z1167⟩,⟨(R Z2024 u119 119),(R (R Z6175 u10 10) u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2984,Z6969,Z2984,Z2984⟩⟩,⟨⟨Z401,Z4907,Z7802,Z401⟩,⟨Z1395,Z5505,Z1395,Z1395⟩,⟨(R Z2237 u75 75),Z6350,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3163,Z7149,Z3163,Z3163⟩⟩,⟨⟨(R Z723 u74 74),Z4993,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1573 32),Z5731,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),(R Z6616 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3427,(R (R Z7264 u10 10) u74 74),Z3427,Z3427⟩⟩,⟨⟨(R Z1014 u52 52),Z5110,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1817 u97 97),Z5978,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6801 u118 118),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3666,(R (R Z7390 u75 75) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z281,Z4767,Z7617,Z281⟩,⟨(R u32 Z1209 32),Z5303,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),(R (R (R Z6214 u10 10) u74 74) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7013,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4930,Z7832,(R Z588 u10 10)⟩,⟨(R u96 Z1444 96),Z5558,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z6400,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3234,(R (R (R (R Z7183 u10 10) u74 74) u75 75) u118 118),Z3234,Z3234⟩⟩,⟨⟨Z770,Z5015,Z770,Z770⟩,⟨(R u96 Z1605 96),Z5794,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R (R Z6676 u118 118) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,(R (R (R Z7287 u10 10) u74 74) u119 119),Z3456,Z3456⟩⟩,⟨⟨Z1044,Z5147,Z1044,Z1044⟩,⟨Z1873,(R (R Z6036 u10 10) u74 74),Z1873,Z1873⟩,⟨(R u113 Z2724 113),Z6853,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3733,Z7416,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3830,(R Z7496 u118 118),(R u65 Z130 65)⟩,⟨Z1096,Z5198,Z1096,Z1096⟩,⟨Z1927,Z6100,Z1927,Z1927⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6902 u10 10) u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z331,Z4814,(R (R Z7678 u118 118) u119 119),Z331⟩,⟨(R u89 Z1286 89),Z5417,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R Z2135 u97 97),(R (R Z6274 u75 75) u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3078 u52 52),(R (R (R Z7049 u10 10) u74 74) u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z648,Z4950,Z648,Z648⟩,⟨Z1507,Z5597,Z1507,Z1507⟩,⟨Z2327,Z6464,Z2327,Z2327⟩,⟨Z3319,(R (R Z7208 u10 10) u74 74),Z3319,Z3319⟩⟩,⟨⟨(R Z904 u17 17),Z5055,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1652 96),Z5849,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),(R Z6727 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3530,(R Z7323 u75 75),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z186,Z3867,Z7536,Z186⟩,⟨(R Z1144 u118 118),Z5231,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1990,(R Z6150 u118 118),Z1990,Z1990⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z6941 u118 118),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z352,Z4870,Z7781,Z352⟩,⟨(R u89 Z1342 89),Z5476,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2203,Z6318,Z2203,Z2203⟩,⟨Z3139,Z7093,Z3139,Z3139⟩⟩,⟨⟨Z671,Z4976,Z671,Z671⟩,⟨(R u32 Z1535 32),Z5695,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2343,(R Z6584 u118 118),Z2343,Z2343⟩,⟨Z3375,(R (R Z7231 u10 10) u74 74),Z3375,Z3375⟩⟩,⟨⟨Z970,Z5071,Z970,Z970⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5871,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R (R Z6761 u10 10) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3620,(R Z7369 u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3886,(R Z7563 u119 119),(R u65 Z239 65)⟩,⟨Z1180,Z5265,Z1180,Z1180⟩,⟨(R Z2028 u119 119),(R (R Z6180 u10 10) u74 74),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2993 u114 114),Z6975,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4913,(R Z7812 u119 119),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1404,Z5528,Z1404,Z1404⟩,⟨(R Z2241 u75 75),Z6366,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3182,(R Z7164 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z737,Z4997,Z737,Z737⟩,⟨(R u32 Z1577 32),Z5741,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),Z6624,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3433,(R (R Z7269 u10 10) u74 74),Z3433,Z3433⟩⟩,⟨⟨Z1018,Z5127,Z1018,Z1018⟩,⟨(R u98 Z1846 98),Z5998,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2617 113),Z6805,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3672,(R (R Z7394 u75 75) u119 119),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z289,Z4772,Z7653,Z289⟩,⟨(R u32 Z1218 32),Z5309,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),(R (R Z6222 u10 10) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3035,Z7020,Z3035,Z3035⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4934,(R Z7849 u119 119),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1451 96),Z5563,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),Z6416,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3250,(R (R (R Z7187 u10 10) u74 74) u75 75),Z3250,Z3250⟩⟩,⟨⟨Z774,Z5019,Z774,Z774⟩,⟨Z1624,Z5815,Z1624,Z1624⟩,⟨(R u48 Z2409 48),(R Z6686 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3498,(R (R Z7291 u10 10) u74 74),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5167,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6046,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2745 50),Z6860,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3760,(R Z7429 u118 118),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3810,Z7458,(R u65 Z25 65)⟩,⟨Z1076,Z5183,Z1076,Z1076⟩,⟨Z1905,Z6056,Z1905,Z1905⟩,⟨Z2750,(R Z6876 u118 118),Z2750,Z2750⟩⟩,⟨⟨(R Z298 u66 66),Z4780,Z7659,(R Z298 u66 66)⟩,⟨(R u96 Z1235 96),Z5357,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6232 u10 10) u74 74),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3044,(R Z7032 u119 119),Z3044,Z3044⟩⟩,⟨⟨Z621,Z4939,Z621,Z621⟩,⟨Z1466,Z5574,Z1466,Z1466⟩,⟨Z2300,(R Z6430 u118 118),Z2300,Z2300⟩,⟨(R Z3262 u119 119),(R (R Z7194 u10 10) u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5030,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1635 32),Z5826,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2430 112),(R Z6700 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3506,(R (R Z7303 u75 75) u119 119),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z154,Z3855,Z7503,Z154⟩,⟨Z1114,Z5211,Z1114,Z1114⟩,⟨Z1954,Z6110,Z1954,Z1954⟩,⟨(R Z2866 u52 52),(R (R Z6909 u10 10) u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z340,Z4821,Z7686,Z340⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5427,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u98 Z2164 98),(R Z6284 u75 75),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3105,(R Z7077 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z654,Z4958,Z654,Z654⟩,⟨Z1516,Z5652,Z1516,Z1516⟩,⟨Z2332,(R Z6480 u119 119),Z2332,Z2332⟩,⟨Z3324,(R (R Z7214 u10 10) u74 74),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5060,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1657 96),Z5856,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z6741,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3566,(R Z7334 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3872,Z7543,(R Z191 u66 66)⟩,⟨Z1149,Z5242,Z1149,Z1149⟩,⟨Z2004,Z6162,Z2004,Z2004⟩,⟨(R u50 Z2960 50),Z6952,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z366,Z4882,(R Z7792 u119 119),Z366⟩,⟨Z1377,Z5487,Z1377,Z1377⟩,⟨Z2210,(R Z6334 u119 119),Z2210,Z2210⟩,⟨Z3152,Z7137,Z3152,Z3152⟩⟩,⟨⟨(R Z694 u10 10),Z4982,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1556 96),Z5712,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,Z6596,Z2348,Z2348⟩,⟨Z3393,(R (R Z7237 u10 10) u74 74),Z3393,Z3393⟩⟩,⟨⟨(R Z984 u81 81),Z5091,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1798,Z5954,Z1798,Z1798⟩,⟨(R u113 Z2512 113),(R Z6776 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3651,(R Z7375 u75 75),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z262,Z4746,(R Z7600 u118 118),Z262⟩,⟨Z1195,Z5277,Z1195,Z1195⟩,⟨(R u48 Z2045 48),(R (R Z6198 u10 10) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2999,Z7002,Z2999,Z2999⟩⟩,⟨⟨Z522,Z4923,(R Z7824 u118 118),Z522⟩,⟨(R u32 Z1420 32),Z5536,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),Z6376,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3208 u118 118),(R (R (R Z7173 u10 10) u74 74) u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z742,Z5004,Z742,Z742⟩,⟨(R u32 Z1582 32),Z5746,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R Z6638 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3443,(R (R Z7275 u10 10) u74 74),Z3443,Z3443⟩⟩,⟨⟨Z1027,Z5139,Z1027,Z1027⟩,⟨(R u116 Z1854 116),Z6020,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2673 116),(R Z6824 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3701,Z7403,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7470 u119 119),(R u1 Z38 1)⟩,⟨Z1088,Z5189,Z1088,Z1088⟩,⟨Z1912,Z6072,Z1912,Z1912⟩,⟨(R Z2758 u53 53),Z6887,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z309,Z4793,Z7664,Z309⟩,⟨(R u96 Z1242 96),Z5376,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6246 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3049,(R (R Z7039 u10 10) u74 74),Z3049,Z3049⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4943,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u89 Z1497 89),Z5579,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2312,Z6440,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7199 u10 10) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5035,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),Z5830,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),Z6710,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3514,(R Z7312 u75 75),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z158,Z3859,(R Z7508 u119 119),Z158⟩,⟨Z1126,Z5221,Z1126,Z1126⟩,⟨(R u98 Z1963 98),Z6122,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2927 113),(R (R Z6914 u10 10) u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z345,Z4825,Z7773,Z345⟩,⟨Z1307,Z5455,Z1307,Z1307⟩,⟨(R u98 Z2179 98),(R Z6292 u75 75),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3121,Z7083,Z3121,Z3121⟩⟩,⟨⟨Z664,Z4968,Z664,Z664⟩,⟨(R u32 Z1522 32),Z5674,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,Z6490,Z2336,Z2336⟩,⟨Z3328,(R (R Z7220 u10 10) u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5064,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5860,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2476 112),(R (R Z6751 u10 10) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3613,(R (R Z7339 u75 75) u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3876,(R Z7548 u119 119),(R u65 Z226 65)⟩,⟨Z1161,Z5258,Z1161,Z1161⟩,⟨Z2016,(R (R (R Z6170 u10 10) u74 74) u75 75),Z2016,Z2016⟩,⟨Z2965,Z6958,Z2965,Z2965⟩⟩,⟨⟨Z378,Z4904,(R Z7799 u119 119),Z378⟩,⟨Z1385,Z5499,Z1385,Z1385⟩,⟨Z2229,Z6344,Z2229,Z2229⟩,⟨Z3156,Z7142,Z3156,Z3156⟩⟩,⟨⟨Z706,Z4990,Z706,Z706⟩,⟨(R u96 Z1560 96),Z5727,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z6604,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3399,(R (R (R Z7261 u10 10) u74 74) u119 119),Z3399,Z3399⟩⟩,⟨⟨Z989,Z5104,Z989,Z989⟩,⟨(R Z1813 u97 97),(R (R Z5964 u10 10) u74 74),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6797,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3661,(R Z7381 u75 75),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4760,Z7611,(R Z272 u5 5)⟩,⟨(R Z1199 u119 119),Z5293,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2058 112),(R (R Z6204 u10 10) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,Z7008,Z3018,Z3018⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4927,(R Z7828 u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5540,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z6392,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3223,(R (R (R Z7179 u10 10) u74 74) u75 75),Z3223,Z3223⟩⟩,⟨⟨Z764,Z5011,Z764,Z764⟩,⟨(R u96 Z1602 96),Z5788,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,Z6648,Z2401,Z2401⟩,⟨Z3452,(R (R (R Z7284 u10 10) u74 74) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u116 Z1031 116),Z5144,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6032,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6849,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3708,Z7409,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3827,Z7492,(R u65 Z118 65)⟩,⟨(R Z1093 u81 81),Z5195,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1922 u97 97),(R Z6088 u119 119),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2807,(R Z6897 u119 119),Z2807,Z2807⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4807,(R Z7669 u119 119),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1281 89),Z5391,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2131 u97 97),(R Z6264 u75 75),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3074 u52 52),(R (R Z7045 u10 10) u74 74),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z645,Z4947,Z645,Z645⟩,⟨(R u89 Z1503 89),Z5584,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2316,Z6458,Z2316,Z2316⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7203 u10 10) u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u50 Z896 50),Z5046,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1649 96),Z5836,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),(R Z6715 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3524,(R Z7317 u75 75),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z174,Z3863,Z7532,Z174⟩,⟨Z1138,Z5227,Z1138,Z1138⟩,⟨Z1978,Z6138,Z1978,Z1978⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6923 u75 75),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z349,Z4851,(R Z7778 u119 119),Z349⟩,⟨(R u89 Z1337 89),Z5463,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2193,Z6304,Z2193,Z2193⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7090 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z668,Z4972,Z668,Z668⟩,⟨(R u32 Z1532 32),Z5692,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2340,Z6574,Z2340,Z2340⟩,⟨Z3337,(R (R Z7226 u10 10) u74 74),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5068,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5865,Z1765,Z1765⟩,⟨(R u112 Z2480 112),(R (R Z6757 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3617,(R (R Z7365 u75 75) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3880,(R Z7560 u118 118),(R u65 Z233 65)⟩,⟨Z1168,Z5262,Z1168,Z1168⟩,⟨Z2025,(R (R Z6176 u10 10) u74 74),Z2025,Z2025⟩,⟨Z2985,Z6970,Z2985,Z2985⟩⟩,⟨⟨Z403,Z4910,(R (R Z7808 u118 118) u119 119),Z403⟩,⟨(R u89 Z1397 89),Z5508,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2238 u75 75),Z6352,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3175,(R Z7153 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z724,Z4994,Z724,Z724⟩,⟨(R u32 Z1574 32),Z5733,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),Z6618,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3428,(R (R Z7265 u10 10) u74 74),Z3428,Z3428⟩⟩,⟨⟨(R Z1015 u52 52),Z5111,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1818,Z5982,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6802 u119 119),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3668,(R (R Z7391 u75 75) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z282,Z4769,(R (R Z7623 u118 118) u119 119),Z282⟩,⟨(R u32 Z1210 32),Z5304,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),(R (R (R Z6216 u10 10) u74 74) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3030,Z7014,Z3030,Z3030⟩⟩,⟨⟨Z590,Z4931,(R (R Z7843 u118 118) u119 119),Z590⟩,⟨(R u96 Z1445 96),Z5560,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),Z6402,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3235,(R (R (R (R Z7184 u10 10) u74 74) u75 75) u119 119),Z3235,Z3235⟩⟩,⟨⟨(R Z771 u75 75),Z5016,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1606 96),Z5807,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R Z6680 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3460,(R (R (R Z7288 u10 10) u74 74) u119 119),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5152,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6038 u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2725 113),Z6854,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3756,Z7422,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3831,(R Z7497 u119 119),(R Z139 u75 75)⟩,⟨Z1100,Z5199,Z1100,Z1100⟩,⟨Z1934,(R (R Z6102 u10 10) u74 74),Z1934,Z1934⟩,⟨(R Z2812 u51 51),(R (R Z6903 u10 10) u74 74),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z332,Z4815,(R Z7679 u118 118),Z332⟩,⟨(R u89 Z1292 89),Z5420,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2136,(R (R Z6276 u75 75) u118 118),Z2136,Z2136⟩,⟨(R u116 Z3080 116),(R (R Z7050 u10 10) u74 74),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z650,Z4951,Z650,Z650⟩,⟨(R u89 Z1509 89),Z5603,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2328,Z6466,Z2328,Z2328⟩,⟨Z3320,(R (R (R Z7210 u10 10) u74 74) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z920,Z5056,Z920,Z920⟩,⟨(R u96 Z1653 96),Z5852,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2463 48),Z6729,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3531,(R Z7325 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z187,Z3868,Z7537,Z187⟩,⟨(R Z1145 u118 118),Z5232,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1993,(R Z6152 u118 118),Z1993,Z1993⟩,⟨Z2946,Z6946,Z2946,Z2946⟩⟩,⟨⟨Z353,Z4875,(R (R Z7787 u118 118) u119 119),Z353⟩,⟨(R Z1359 u74 74),Z5477,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2204,Z6320,Z2204,Z2204⟩,⟨Z3140,Z7094,Z3140,Z3140⟩⟩,⟨⟨Z679,Z4977,Z679,Z679⟩,⟨(R u96 Z1546 96),Z5696,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2344,(R Z6586 u119 119),Z2344,Z2344⟩,⟨Z3380,(R (R (R Z7233 u10 10) u74 74) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z971,Z5072,Z971,Z971⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5872,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R (R Z6762 u10 10) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3644,(R Z7370 u75 75),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z244,Z4733,Z7565,Z244⟩,⟨Z1185,Z5266,Z1185,Z1185⟩,⟨(R Z2029 u119 119),(R (R Z6182 u10 10) u74 74),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2994 u114 114),(R Z6977 u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u65 Z450 65),Z4915,(R Z7813 u119 119),(R u65 Z450 65)⟩,⟨(R Z1411 u75 75),Z5529,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2242,Z6368,Z2242,Z2242⟩,⟨Z3184,(R Z7165 u118 118),Z3184,Z3184⟩⟩,⟨⟨Z738,Z4999,Z738,Z738⟩,⟨(R u32 Z1578 32),Z5742,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),Z6626,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3434,(R (R Z7270 u10 10) u74 74),Z3434,Z3434⟩⟩,⟨⟨(R u116 Z1019 116),Z5132,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6002,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 Z2663 116),(R Z6813 u118 118),(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3675,(R Z7395 u75 75),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z293,Z4773,(R Z7655 u118 118),Z293⟩,⟨(R u32 Z1219 32),Z5312,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),(R (R Z6224 u10 10) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3037,Z7021,Z3037,Z3037⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4935,(R Z7850 u119 119),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1452 96),Z5564,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),Z6418,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3258 u119 119),(R (R Z7188 u10 10) u74 74),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z775 u75 75),Z5020,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1628 32),Z5816,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),(R Z6688 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3500,(R (R Z7292 u10 10) u74 74),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5168,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6048,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2746 50),(R Z6864 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3761,Z7453,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3813,Z7459,(R u65 Z28 65)⟩,⟨Z1077,Z5184,Z1077,Z1077⟩,⟨Z1906,Z6066,Z1906,Z1906⟩,⟨(R u50 Z2752 50),(R Z6878 u119 119),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨(R Z299 u66 66),Z4781,Z7660,(R Z299 u66 66)⟩,⟨(R u96 Z1236 96),Z5362,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6236 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3046,(R Z7033 u119 119),Z3046,Z3046⟩⟩,⟨⟨Z622,Z4940,Z622,Z622⟩,⟨Z1486,Z5575,Z1486,Z1486⟩,⟨Z2306,(R Z6432 u118 118),Z2306,Z2306⟩,⟨Z3264,(R (R Z7195 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5031,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),Z5827,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),Z6703,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3509,(R Z7307 u75 75),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z155,Z3856,Z7504,Z155⟩,⟨Z1116,Z5213,Z1116,Z1116⟩,⟨(R u98 Z1955 98),Z6112,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z6910 u10 10) u74 74),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z341,Z4822,Z7769,Z341⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5429,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u98 Z2167 98),(R Z6286 u75 75),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3108,(R Z7078 u119 119),Z3108,Z3108⟩⟩,⟨⟨Z656,Z4960,Z656,Z656⟩,⟨Z1519,Z5657,Z1519,Z1519⟩,⟨Z2333,Z6484,Z2333,Z2333⟩,⟨Z3325,(R (R Z7215 u10 10) u74 74),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5061,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1658 96),Z5857,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),(R Z6744 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3572,(R Z7335 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3873,Z7544,(R Z193 u66 66)⟩,⟨Z1154,Z5252,Z1154,Z1154⟩,⟨Z2007,Z6164,Z2007,Z2007⟩,⟨Z2962,(R Z6955 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z374,Z4889,(R Z7793 u119 119),Z374⟩,⟨Z1379,Z5494,Z1379,Z1379⟩,⟨Z2217,(R Z6336 u119 119),Z2217,Z2217⟩,⟨Z3153,Z7138,Z3153,Z3153⟩⟩,⟨⟨Z695,Z4983,Z695,Z695⟩,⟨(R u96 Z1557 96),Z5720,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z6598,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,(R (R Z7257 u10 10) u74 74),Z3394,Z3394⟩⟩,⟨⟨(R Z985 u81 81),Z5094,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1800,Z5956,Z1800,Z1800⟩,⟨(R u113 Z2515 113),(R Z6777 u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3652,(R (R Z7378 u75 75) u118 118),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z263,Z4751,(R Z7601 u119 119),Z263⟩,⟨(R Z1196 u119 119),Z5287,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u48 Z2047 48),(R (R Z6200 u10 10) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3005,(R Z7004 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z531,Z4924,(R Z7825 u118 118),Z531⟩,⟨(R u32 Z1425 32),Z5537,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),(R Z6384 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3210 u118 118),(R (R (R Z7174 u10 10) u74 74) u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z747,Z5006,Z747,Z747⟩,⟨(R u96 Z1599 96),Z5748,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R Z6640 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3445,(R (R Z7276 u10 10) u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u116 Z1028 116),Z5141,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6022,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 Z2674 116),(R Z6825 u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3703,Z7404,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3824,Z7471,(R u1 Z41 1)⟩,⟨(R Z1089 u81 81),Z5192,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1918 u97 97),Z6074,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2795,Z6889,Z2795,Z2795⟩⟩,⟨⟨Z310,Z4799,Z7665,Z310⟩,⟨(R u96 Z1244 96),Z5379,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,(R Z6248 u75 75),Z2110,Z2110⟩,⟨Z3050,(R (R Z7040 u10 10) u74 74),Z3050,Z3050⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4944,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u89 Z1498 89),Z5580,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2313,Z6444,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7200 u10 10) u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5036,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),Z5831,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),Z6712,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3519,(R Z7313 u75 75),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,Z3860,Z7510,Z159⟩,⟨Z1127,Z5223,Z1127,Z1127⟩,⟨(R u98 Z1968 98),Z6124,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z6915 u10 10) u74 74),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z346,Z4843,Z7774,Z346⟩,⟨(R (R Z1328 u10 10) u25 25),Z5456,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R Z2185 u74 74),Z6298,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7086,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z665,Z4969,Z665,Z665⟩,⟨(R u32 Z1523 32),Z5679,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2337,Z6492,Z2337,Z2337⟩,⟨Z3331,(R (R (R Z7222 u10 10) u74 74) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5065,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5861,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2477 112),(R (R Z6752 u10 10) u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3614,(R Z7341 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3877,Z7550,(R u65 Z227 65)⟩,⟨Z1164,Z5259,Z1164,Z1164⟩,⟨Z2018,(R (R (R Z6172 u10 10) u74 74) u75 75),Z2018,Z2018⟩,⟨Z2976,(R Z6966 u118 118),Z2976,Z2976⟩⟩,⟨⟨Z379,Z4905,Z7800,Z379⟩,⟨(R u89 Z1388 89),Z5501,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2232,Z6346,Z2232,Z2232⟩,⟨Z3157,Z7145,Z3157,Z3157⟩⟩,⟨⟨(R Z720 u74 74),Z4991,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1561 96),Z5728,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),(R Z6612 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3424,(R (R Z7262 u10 10) u74 74),Z3424,Z3424⟩⟩,⟨⟨Z991,Z5106,Z991,Z991⟩,⟨(R Z1814 u97 97),(R Z5966 u75 75),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6798,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3663,(R Z7382 u75 75),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z276,Z4762,(R Z7613 u118 118),Z276⟩,⟨(R Z1200 u119 119),Z5298,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u112 Z2061 112),(R (R Z6206 u10 10) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7009,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4928,(R Z7829 u119 119),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5541,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z6396,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3224,(R (R (R Z7180 u10 10) u74 74) u75 75),Z3224,Z3224⟩⟩,⟨⟨Z765,Z5013,Z765,Z765⟩,⟨(R u96 Z1603 96),Z5791,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),Z6650,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3454,(R (R (R Z7285 u10 10) u74 74) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z1036,Z5145,Z1036,Z1036⟩,⟨(R u116 Z1863 116),(R (R Z6034 u10 10) u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z6851 u118 118),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3710,Z7410,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3828,Z7493,(R u65 Z126 65)⟩,⟨(R Z1094 u81 81),Z5196,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1923 u97 97),Z6094,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6899,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4808,Z7670,(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1283 89),Z5407,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R Z2133 u97 97),(R Z6266 u75 75),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3075,(R (R Z7046 u10 10) u74 74),Z3075,Z3075⟩⟩,⟨⟨Z646,Z4948,Z646,Z646⟩,⟨(R u89 Z1504 89),Z5585,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2318,Z6460,Z2318,Z2318⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7206 u10 10) u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u50 Z899 50),Z5049,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1650 96),Z5837,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),Z6724,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3525,(R Z7318 u75 75),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z177,Z3864,(R Z7534 u118 118),Z177⟩,⟨Z1142,Z5229,Z1142,Z1142⟩,⟨Z1984,Z6140,Z1984,Z1984⟩,⟨(R u113 Z2936 113),Z6932,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z350,Z4854,Z7779,Z350⟩,⟨(R u89 Z1338 89),Z5473,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2198,Z6314,Z2198,Z2198⟩,⟨Z3132,(R Z7091 u119 119),Z3132,Z3132⟩⟩,⟨⟨Z669,Z4973,Z669,Z669⟩,⟨(R u32 Z1533 32),Z5693,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2341,Z6576,Z2341,Z2341⟩,⟨Z3339,(R (R Z7229 u10 10) u74 74),Z3339,Z3339⟩⟩,⟨⟨Z967,Z5069,Z967,Z967⟩,⟨(R (R Z1786 u33 33) u51 51),Z5867,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R (R (R Z6759 u10 10) u74 74) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3618,(R (R Z7366 u75 75) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3881,(R Z7561 u119 119),(R u65 Z237 65)⟩,⟨Z1173,Z5263,Z1173,Z1173⟩,⟨(R Z2026 u119 119),(R (R Z6178 u10 10) u74 74),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2988,Z6973,Z2988,Z2988⟩⟩,⟨⟨Z404,Z4911,(R Z7809 u118 118),Z404⟩,⟨(R u89 Z1399 89),Z5524,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2239 u75 75),Z6354,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3176,(R Z7154 u119 119),Z3176,Z3176⟩⟩,⟨⟨Z735,Z4995,Z735,Z735⟩,⟨(R u32 Z1575 32),Z5738,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),Z6620,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3430,(R (R (R Z7267 u10 10) u74 74) u118 118),Z3430,Z3430⟩⟩,⟨⟨Z1016,Z5114,Z1016,Z1016⟩,⟨(R (R Z1844 u34 34) u52 52),Z5994,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2615 113),Z6803,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3670,(R (R Z7392 u75 75) u119 119),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z283,Z4770,(R Z7625 u118 118),Z283⟩,⟨(R u32 Z1215 32),Z5305,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),(R (R (R Z6218 u10 10) u74 74) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3031,(R Z7017 u118 118),Z3031,Z3031⟩⟩,⟨⟨(R Z591 u10 10),Z4932,(R (R Z7844 u118 118) u119 119),(R Z591 u10 10)⟩,⟨(R u96 Z1446 96),Z5561,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),Z6404,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3236,(R (R (R Z7185 u10 10) u74 74) u75 75),Z3236,Z3236⟩⟩,⟨⟨(R Z772 u75 75),Z5017,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1607 96),Z5809,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),(R Z6682 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3465,(R (R (R Z7289 u10 10) u74 74) u119 119),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5157,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6040 u75 75),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2726 113),Z6856,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3758,Z7425,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3832,Z7498,Z141⟩,⟨Z1101,Z5202,Z1101,Z1101⟩,⟨(R Z1946 u34 34),(R (R Z6104 u10 10) u74 74),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6904 u10 10) u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z333,Z4817,(R Z7680 u118 118),Z333⟩,⟨(R u89 Z1293 89),Z5422,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R Z2158 u10 10) u34 34),(R (R Z6278 u75 75) u119 119),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R u116 Z3086 116),(R Z7054 u75 75),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z651,Z4952,Z651,Z651⟩,⟨(R u89 Z1510 89),Z5624,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2329,Z6468,Z2329,Z2329⟩,⟨Z3321,(R (R (R Z7211 u10 10) u74 74) u119 119),Z3321,Z3321⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5057,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1654 96),Z5853,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2466 48),(R (R Z6731 u10 10) u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3533,(R (R Z7327 u75 75) u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3869,Z7539,(R Z188 u66 66)⟩,⟨(R Z1146 u118 118),Z5233,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1996,(R Z6154 u119 119),Z1996,Z1996⟩,⟨(R u50 Z2957 50),Z6947,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z354,Z4877,(R Z7788 u118 118),Z354⟩,⟨Z1360,Z5480,Z1360,Z1360⟩,⟨Z2205,Z6322,Z2205,Z2205⟩,⟨Z3146,Z7109,Z3146,Z3146⟩⟩,⟨⟨Z680,Z4978,Z680,Z680⟩,⟨(R u96 Z1547 96),Z5704,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2345,(R Z6588 u119 119),Z2345,Z2345⟩,⟨Z3384,(R (R (R Z7234 u10 10) u74 74) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z979,Z5077,Z979,Z979⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z5887 u10 10) u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R (R Z6763 u10 10) u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3645,(R (R Z7372 u75 75) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z247,Z4736,Z7566,Z247⟩,⟨Z1186,Z5267,Z1186,Z1186⟩,⟨(R u48 Z2038 48),(R (R Z6184 u10 10) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2996 u114 114),(R Z6978 u119 119),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4916,Z7815,(R u89 (R u65 Z452 65) 89)⟩,⟨Z1413,Z5531,Z1413,Z1413⟩,⟨(R u48 Z2243 48),Z6370,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,(R Z7166 u118 118),Z3191,Z3191⟩⟩,⟨⟨Z739,Z5000,Z739,Z739⟩,⟨(R u32 Z1579 32),Z5743,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),Z6628,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3436,(R (R Z7271 u10 10) u74 74),Z3436,Z3436⟩⟩,⟨⟨(R u116 Z1022 116),Z5133,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u98 Z1848 98),Z6004,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 Z2664 116),Z6820,(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3677,Z7398,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4775,(R Z7656 u119 119),(R Z294 u66 66)⟩,⟨(R u32 Z1221 32),Z5332,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),(R (R Z6226 u10 10) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3041,(R (R Z7027 u118 118) u119 119),Z3041,Z3041⟩⟩,⟨⟨(R Z616 u75 75),Z4936,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1456 96),Z5565,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),Z6420,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3259 u119 119),(R (R Z7189 u10 10) u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z777,Z5021,Z777,Z777⟩,⟨(R u32 Z1629 32),Z5823,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),(R Z6692 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3501,(R Z7293 u75 75),Z3501,Z3501⟩⟩,⟨⟨Z1070,Z5171,Z1070,Z1070⟩,⟨Z1899,Z6050,Z1899,Z1899⟩,⟨(R u50 Z2747 50),(R Z6865 u119 119),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3762,Z7454,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36886 ok36886)
