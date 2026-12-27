import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s41971 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 3162439) (lf 747680004066017302) (lf 141841429446666)) (node (lf 59926403915789) (lf 1117002669690388552) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 9371846811632964010042) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507191861423) (lf 9126969352) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 9961448981879765196810) (lf 3375481) (lf 8707755000186771390490) (lf 9961448981879765196810)) (node (lf 12617973941) (lf 7526974227183351070744) (lf 12617973941) (lf 12617973941)) (node (lf 14027448465) (lf 1107974028146950152) (lf 14027448465) (lf 14027448465)) (node (lf 17114783927) (lf 8781289767206029213708) (lf 17114783927) (lf 17114783927))) (node (node (lf 48929945329673) (lf 954852741401444376) (lf 15972810802) (lf 48929945329673)) (node (lf 1126004373065261210) (lf 8043618171436002656284) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978075) (lf 141303216979988) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186097745982) (lf 9076473702282449567758) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86441664369572614550798358) (lf 927836092177694764) (lf 8781713137456840015942) (lf 86441664369572614550798358)) (node (lf 1548449) (lf 7527082324569524437036) (lf 1548449) (lf 1548449)) (node (lf 1990885) (lf 15973228654) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 9224434964440348983310) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261111941) (lf 3375437) (lf 129752439291926) (lf 110512261111941)) (node (lf 131403519221903) (lf 1135020366734786638) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806735) (lf 9298077857433082495048) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194289) (lf 747672307484622856) (lf 16175194289) (lf 16175194289))) (node (node (lf 44531361882121) (lf 3473789) (lf 15972810788) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 8043618169236979400728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 88520215658510) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 76969169682444) (lf 2056315) (lf 2056315))) (node (node (lf 32437539397643) (lf 918823944650850332) (lf 137452242026566) (lf 32437539397643)) (node (lf 12685107357) (lf 9372080982320913285148) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 1157560354231730198) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 1098956382188896270) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627843072142) (lf 981880387217866798) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1459212463588810818) (lf 9371864818334892130348) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 136355549839528) (lf 111061479538756) (lf 136355549839528) (lf 136355549839528)) (node (lf 3490079) (lf 84666958954516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155085) (lf 3440993) (lf 9076870023447705403414) (lf 1155085)) (node (lf 3288703017) (lf 1135043456478969976) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 9298239996915272777818) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407239156768852) (lf 108860778528776) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7674638256168252850316) (lf 734173610343907344) (lf 909835981346619428) (lf 7674638256168252850316)) (node (lf 3825639465) (lf 7600770212876601507868) (lf 3825639465) (lf 3825639465)) (node (lf 16577667223) (lf 88520216051726) (lf 16577667223) (lf 16577667223)) (node (lf 140204578660539) (lf 1062926485121548300) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 102815008776339) (lf 837756396606275614) (lf 108856349327410) (lf 102815008776339)) (node (lf 8523341879) (lf 7379535385880762466334) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 108862456250404) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 129751902421006) (lf 3482023) (lf 3482023))) (node (node (lf 10773132750418941878306) (lf 1135006073083625524) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14027399367) (lf 9298077843139431333934) (lf 14027399367) (lf 14027399367)) (node (lf 62129722466349) (lf 1157559258209747018) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391789) (lf 409620) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112710479093893) (lf 3309935) (lf 10335322138) (lf 112710479093893)) (node (lf 32439284441139) (lf 7527046280379342618640) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125265038) (lf 141296371138568) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9150688575524852891828) (lf 9002902895471056437256) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1252030385236410391) (lf 1134996725959720976) (lf 129753513033766) (lf 1252030385236410391)) (node (lf 9150418326558640242840) (lf 6862972507520915324956) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901705) (lf 17247272980) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792886373586534460) (lf 1062927584632930318) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 837761900606865448) (lf 1126030756914511922) (lf 85837127663781805736280076)) (node (lf 516153) (lf 9150566932148176764958) (lf 516153) (lf 516153)) (node (lf 729169) (lf 1125991177113255974) (lf 729169) (lf 729169)) (node (lf 3457297) (lf 1071934784022282254) (lf 3457297) (lf 3457297))) (node (node (lf 26940786663461) (lf 927843788759089210) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918146) (lf 8855355988668131672116) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1080994217999302828) (lf 6124949611188743929864) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3391803) (lf 111055641018388) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 10872832132) (lf 3293511) (lf 1071939182068531222) (lf 10872832132)) (node (lf 130304812884109) (lf 954875282128011340) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323595) (lf 8855364999165921312826) (lf 130306155323595) (lf 130306155323595)) (node (lf 131957436039342) (lf 1107960283042840584) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 96217938927759) (lf 3473785) (lf 9003074042152501477402) (lf 96217938927759)) (node (lf 16376103093) (lf 6862900447727854010392) (lf 16376103093) (lf 16376103093)) (node (lf 16174948553) (lf 76974471151628) (lf 16174948553) (lf 16174948553)) (node (lf 66528440393785) (lf 9395404812) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84628054252200188107194376) (lf 1134996726496591896) (lf 13288128580) (lf 84628054252200188107194376)) (node (lf 4094124085) (lf 9371783744745506291740) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185242) (lf 141304022384660) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 140204310388959) (lf 693632411296284686) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 105014032031895) (lf 1116987276527599660) (lf 8781713139655863271498) (lf 105014032031895)) (node (lf 2105529) (lf 7527109346167288709164) (lf 2105529) (lf 2105529)) (node (lf 1941733) (lf 17248977012) (lf 1941733) (lf 1941733)) (node (lf 3244315) (lf 9076897040647423164430) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110512261243017) (lf 3359055) (lf 137449020801046) (lf 110512261243017)) (node (lf 131404458745999) (lf 1117009266760155220) (lf 131404458745999) (lf 131404458745999)) (node (lf 61029271330891) (lf 8855392030659290234956) (lf 61029271330891) (lf 61029271330891)) (node (lf 9445818464107209818288) (lf 1062924286098178056) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 82209907429036952849072136) (lf 3383707) (lf 4563812388) (lf 82209907429036952849072136)) (node (lf 135802505322663) (lf 9298077831044803428376) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135043605) (lf 725164211931660302) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732002875) (lf 91268860657676) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 50029859659787) (lf 981870486714081308) (lf 135253487173706) (lf 50029859659787)) (node (lf 16980091061) (lf 6862963501421172195358) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 10805788698) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 747675606824828942) (lf 3187075) (lf 3187075))) (node (node (lf 270361) (lf 1144009973803499566) (lf 270361) (lf 270361)) (node (lf 1468216364308684866) (lf 9298140892434703007788) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 7449976939) (lf 141303619682372) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 1098962979258581012) (lf 3227941) (lf 3227941)))) (node (node (node (lf 42333143965709) (lf 3539297) (lf 9224480004834669281302) (lf 42333143965709)) (node (lf 7583703081) (lf 5829855753602429288464) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 9372081028500401651824) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576213) (lf 134149546344456) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237139) (lf 783715955024183312) (lf 1126008766681628708) (lf 1237139)) (node (lf 8120639529) (lf 9150296715071022415900) (lf 8120639529) (lf 8120639529)) (node (lf 2023623) (lf 1062938032275816462) (lf 2023623) (lf 2023623)) (node (lf 1135045111048782010) (lf 1062926485121695756) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 981871590655615122) (lf 954852741804097566) (lf 135247849619506) (lf 981871590655615122)) (node (lf 12819325111) (lf 8043618172535514284062) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 134151224066084) (lf 14967070879) (lf 14967070879)) (node (lf 3211529) (lf 137448483930126) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 900819991971561526) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 6863008549512073887796) (lf 14027399305) (lf 14027399305)) (node (lf 13429734148749316948012) (lf 1157555961956515948) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3440943) (lf 15838576660) (lf 3440943) (lf 3440943)))) (node (node (node (lf 918828891648401540) (lf 3457393) (lf 130852219371546) (lf 918828891648401540)) (node (lf 1378133375436873762) (lf 8043618164838932889616) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436465225) (lf 9127075848) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511223) (lf 9003074032256896827400) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 87421443301523) (lf 734173610880778264) (lf 137450094542886) (lf 87421443301523)) (node (lf 67624059232283) (lf 7379508363183486566428) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777865) (lf 1056788) (lf 1777865) (lf 1777865)) (node (lf 139104664527037) (lf 1125977980355641358) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103364831715482) (lf 981877088682983464) (lf 1062958370958917700) (lf 103364831715482)) (node (lf 499761) (lf 7379508369780556333096) (lf 499761) (lf 499761)) (node (lf 106390194915959185433296928) (lf 557089) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195157) (lf 8781541969884674048014) (lf 3195157) (lf 3195157))) (node (node (lf 97318121824393) (lf 1080966176089964602) (lf 97318121824393) (lf 97318121824393)) (node (lf 99740291233317385788735498) (lf 8043735278220454035508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 639585915219591176) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375425) (lf 1062958370958917652) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 22541666230281) (lf 3457353) (lf 91269531746326) (lf 22541666230281)) (node (lf 129754989961356) (lf 1117004868713644108) (lf 129754989961356) (lf 129754989961356)) (node (lf 129756332400842) (lf 8855392020763685584954) (lf 129756332400842) (lf 129756332400842)) (node (lf 13577380161132323242064) (lf 8781325793804024987656) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 95668115996815) (lf 3219847) (lf 11140382756) (lf 95668115996815)) (node (lf 34638307680295) (lf 7379454317788934766616) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794261) (lf 17248124940) (lf 1794261) (lf 1794261)) (node (lf 13872528070710125068344) (lf 1098955282677137420) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 972865490711134344) (lf 756694358065217564) (lf 16375513156) (lf 972865490711134344)) (node (lf 4094074925) (lf 9298077833243826683932) (lf 4094074925) (lf 4094074925)) (node (lf 14967070875) (lf 10066599958) (lf 14967070875) (lf 14967070875)) (node (lf 9445881521099197104318) (lf 9224065669270903930894) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 122608365592731) (lf 810743601377476654) (lf 9224471046013926146158) (lf 122608365592731)) (node (lf 9445588753034933305504) (lf 8855274919476792344620) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16711983305) (lf 16778535034) (lf 16711983305) (lf 16711983305)) (node (lf 3391773) (lf 747680004065902612) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812294652502148) (lf 3391829) (lf 1071939182068645910) (lf 900812294652502148)) (node (lf 1071961176731410574) (lf 1135026961187029059) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 61029271330831) (lf 9372026965513663807564) (lf 61029271330831) (lf 61029271330831)) (node (lf 16846348531) (lf 1125974681820889096) (lf 16846348531) (lf 16846348531))) (node (node (lf 97316511015049) (lf 3539327) (lf 130849266090020) (lf 97316511015049)) (node (lf 1107989974287310998) (lf 6198817663272125448220) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 102762974726248130400518164) (lf 747686058359308302) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13946306041455445885018) (lf 108861046964236) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 10404368998033204142090) (lf 1144003926019784732) (lf 135255768875116) (lf 10404368998033204142090)) (node (lf 9298010295745849426076) (lf 8043564129339985739806) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241755165) (lf 1071945232335880218) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 8781397854696597929998) (lf 3252619) (lf 3252619))) (node (node (lf 1319065) (lf 900818892459933748) (lf 1319065) (lf 1319065)) (node (lf 13826064583) (lf 7379508373079091216430) (lf 13826064583) (lf 13826064583)) (node (lf 7449960523) (lf 1062958374515998790) (lf 7449960523) (lf 7449960523)) (node (lf 3211559) (lf 108856349065236) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9887797121270329483274) (lf 3260771) (lf 909811792090529818) (lf 9887797121270329483274)) (node (lf 11879702673) (lf 5829873768000938803216) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491847) (lf 88520216551438) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104933028021) (lf 1071931485487251464) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46732801155093) (lf 837759150552727568) (lf 1126029657402867748) (lf 46732801155093)) (node (lf 12416639129) (lf 7379454319987958022172) (lf 12416639129) (lf 12416639129)) (node (lf 14966907031) (lf 1098966829294845966) (lf 14966907031) (lf 14966907031)) (node (lf 68727732084829) (lf 693632409685622798) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1286173) (lf 1116982328389730334) (lf 1098987168514752562) (lf 1286173)) (node (lf 12819292335) (lf 9371783745845017919518) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 11140382753) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 1062927584633176078) (lf 3244301) (lf 3244301))) (node (node (lf 1324087979945549858) (lf 981884785264377910) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 50033081294923) (lf 9371765743541136310324) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091565) (lf 1157562559026380908) (lf 139104396091565) (lf 139104396091565)) (node (lf 3277107) (lf 16778215444) (lf 3277107) (lf 3277107)))) (node (node (node (lf 17043571204107) (lf 3178869) (lf 84666959151130) (lf 17043571204107)) (node (lf 64325524299827) (lf 9150485859658302554128) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965261) (lf 88519813251080) (lf 7583965261) (lf 7583965261)) (node (lf 205617131085878) (lf 9224470989938833129480) (lf 205617131085878) (lf 205617131085878))) (node (node (lf 100615985488019) (lf 810737553325326360) (lf 1107976775717650470) (lf 100615985488019)) (node (lf 11585104751533025091634) (lf 8855247889082935050268) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885013) (lf 4563673108) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609204256956) (lf 82472901722126) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 17044242358287) (lf 1144006675268616232) (lf 1071986461069115460) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 9298077839840896450600) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826977) (lf 13288874054) (lf 1826977) (lf 1826977)) (node (lf 3162391) (lf 8707773007988211138574) (lf 3162391) (lf 3162391))) (node (node (lf 11342766217) (lf 1135009369000796218) (lf 11342766217) (lf 11342766217)) (node (lf 14631403723) (lf 9371900851529957670964) (lf 14631403723) (lf 14631403723)) (node (lf 62129856700463) (lf 639585917232857096) (lf 62129856700463) (lf 62129856700463)) (node (lf 3506497) (lf 1099008059235991572) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1188989885655154697) (lf 3195211) (lf 10066739222) (lf 1188989885655154697)) (node (lf 11142328850567662002190) (lf 954876381639639118) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 129756332400780) (lf 9371927876426256826426) (lf 129756332400780) (lf 129756332400780)) (node (lf 16175194349) (lf 84671522357256) (lf 16175194349) (lf 16175194349))) (node (node (lf 113261375897743) (lf 3375485) (lf 557092) (lf 113261375897743)) (node (lf 65424633258007) (lf 7600842268271616311320) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794195) (lf 1157554856002420748) (lf 1794195) (lf 1794195)) (node (lf 16712114393) (lf 84671790792716) (lf 16712114393) (lf 16712114393))) (node (node (lf 1269787) (lf 819744752848519196) (lf 129755660517446) (lf 1269787)) (node (lf 8389107757) (lf 8855419025868775440412) (lf 8389107757) (lf 8389107757)) (node (lf 14698504347) (lf 141297310908438) (lf 14698504347) (lf 14698504347)) (node (lf 1056893) (lf 891790796242845710) (lf 1056893) (lf 1056893))) (node (node (lf 7010483411371519295630) (lf 918829992434565166) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 46734412161093) (lf 7600977387255553949740) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712081577) (lf 141303619682354) (lf 16712081577) (lf 16712081577)) (node (lf 3359007) (lf 1107967979624251412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033271307) (lf 3391835) (lf 1107967979624628246) (lf 5033271307)) (node (lf 3288719405) (lf 1135039058432458864) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300615) (lf 9298239990318203011150) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 8781397851398063046664) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697043081) (lf 131952334995523) (lf 130849266237476) (lf 114908697043081)) (node (lf 3825655861) (lf 6715326497336932417564) (lf 3825655861) (lf 3825655861)) (node (lf 2023641) (lf 17248141326) (lf 2023641) (lf 2023641)) (node (lf 140204713140467) (lf 134149814779916) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 120407194837147) (lf 783713201077731358) (lf 137454926381166) (lf 120407194837147)) (node (lf 4228341791) (lf 8043591150937750011934) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 2105380) (lf 8523604059) (lf 8523604059)) (node (lf 3318163) (lf 9529868302) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 954862087988478004) (lf 319523) (lf 319523)) (node (lf 12101424440460528091144) (lf 8855274920576303972398) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 68726792478765) (lf 1098987171535028294) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326247) (lf 1062940778772611092) (lf 3326247) (lf 3326247)))) (node (node (node (lf 95118293082253) (lf 3244397) (lf 7453232287984164061210) (lf 95118293082253)) (node (lf 16174686381) (lf 8043483056850111528976) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297862) (lf 137449759055994) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664330421) (lf 1098953083654275080) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1243039680132481045) (lf 954852740864573456) (lf 11140481062) (lf 1243039680132481045)) (node (lf 16711622837) (lf 7822194192156302082076) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 1125988427059118094) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 78068681179150) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237069837) (lf 774711505823563816) (lf 1126010965704917042) (lf 51129237069837)) (node (lf 17114325167) (lf 9298077834343338311710) (lf 17114325167) (lf 17114325167)) (node (lf 778329) (lf 141298384650278) (lf 778329) (lf 778329)) (node (lf 3244303) (lf 1125977980355887118) (lf 3244303) (lf 3244303))) (node (node (lf 95668787273890) (lf 1135007169977540662) (lf 95668787273890) (lf 95668787273890)) (node (lf 58829979639883) (lf 9297996781644673400884) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307497500845) (lf 1126035157578367094) (lf 130307497500845) (lf 130307497500845)) (node (lf 3359031) (lf 129749620244500) (lf 3359031) (lf 3359031)))) (node (node (node (lf 25840603750411) (lf 3211639) (lf 1098962979258777626) (lf 25840603750411)) (node (lf 64325255864357) (lf 9372080975723843518480) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965201) (lf 1157554855733985288) (lf 7583965201) (lf 7583965201)) (node (lf 17114800375) (lf 6124958620587021942796) (lf 17114800375) (lf 17114800375))) (node (node (lf 13745439023113) (lf 900809545872900120) (lf 557106) (lf 13745439023113)) (node (lf 138001528610971) (lf 7379535384781250838556) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711884953) (lf 108862456250388) (lf 16711884953) (lf 16711884953)) (node (lf 69826975227999) (lf 7453160223793056235534) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 52228882915343) (lf 819749701120606252) (lf 1126030756914511940) (lf 52228882915343)) (node (lf 1564833) (lf 7527055302971760164908) (lf 1564833) (lf 1564833)) (node (lf 2105553) (lf 13557047370) (lf 2105553) (lf 2105553)) (node (lf 3326231) (lf 9224281842053018107918) (lf 3326231) (lf 3326231))) (node (node (lf 1417261) (lf 927851485340483656) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 9298077847537477845046) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503521126143666798638) (lf 9002650693891923230728) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3195205) (lf 84672461881366) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 1204357) (lf 3211591) (lf 10066624534) (lf 1204357)) (node (lf 59927477723149) (lf 1135017068199903304) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 8043699252721969889338) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773255855) (lf 74770146295816) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 9961593097067841052682) (lf 3408249) (lf 9002902905366661087258) (lf 9961593097067841052682)) (node (lf 134153036562613) (lf 8043483061248158040088) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432137) (lf 1125988426656464904) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371822262) (lf 9076437672385918910476) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 84626873552489231146975240) (lf 981874339165716504) (lf 16375513138) (lf 84626873552489231146975240)) (node (lf 137451571470490) (lf 8855274910680699322396) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626341195803) (lf 141303619682324) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711701987074490430) (lf 9224047654872394416142) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 86441664369572614550798350) (lf 954857689941966892) (lf 9076861042636729712710) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 8855247897879028072492) (lf 2105533) (lf 2105533)) (node (lf 1876131) (lf 17248927854) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 9003083042754686468110) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92919001391241) (lf 3391821) (lf 130851950936086) (lf 92919001391241)) (node (lf 105015105872015) (lf 1144027565989544014) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534087) (lf 9372081006510169096264) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507191877809) (lf 9127100424) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 82208726765350394861289480) (lf 3506557) (lf 16375513124) (lf 82208726765350394861289480)) (node (lf 101717107859607) (lf 8855274908481676066840) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 141296773791758) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827377979499) (lf 1062926485121433612) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 50029725442059) (lf 927831143905607708) (lf 129755928952906) (lf 50029725442059)) (node (lf 16980091067) (lf 6862945487022662680606) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 1125988427595989014) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 1107963581577854990) (lf 2105593) (lf 2105593))) (node (node (lf 1318945) (lf 1080959579020197934) (lf 1318945) (lf 1318945)) (node (lf 1459212463857246274) (lf 8855364991469339918380) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 131956697792680) (lf 141300800766020) (lf 131956697792680) (lf 131956697792680)) (node (lf 3522847) (lf 909811792090447892) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42333143932939) (lf 3473761) (lf 9224443976037650251798) (lf 42333143932939)) (node (lf 3288702993) (lf 1144050655733727352) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967695) (lf 9372081016405773746266) (lf 131405666967695) (lf 131405666967695)) (node (lf 1675407239156768820) (lf 111059801817096) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7674638256168252850312) (lf 711647910458277904) (lf 1062958370958917668) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 7822131141761518780444) (lf 3825639449) (lf 3825639449)) (node (lf 1827015) (lf 141296774184974) (lf 1827015) (lf 1827015)) (node (lf 1144052860663513306) (lf 1098955282677383180) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 120407194820755) (lf 918823944785068062) (lf 129749620391986) (lf 120407194820755)) (node (lf 4228243487) (lf 7527109338470707314718) (lf 4228243487) (lf 4228243487)) (node (lf 1827035) (lf 141300800765988) (lf 1827035) (lf 1827035)) (node (lf 3514795) (lf 130851414065166) (lf 3514795) (lf 3514795))) (node (node (lf 1315075283132653602) (lf 1144013272338382900) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 114912455614601) (lf 9298086850338686091310) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 1107996566926999585) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457325) (lf 557076) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112711552835717) (lf 3375473) (lf 108861986488346) (lf 112711552835717)) (node (lf 11289668611578937106466) (lf 7379481334988652527632) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 8781650092016033906830) (lf 725162012505718792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298262528114529304756) (lf 8781559980984648679432) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 152834129723415) (lf 1144003925214478352) (lf 130853024677926) (lf 152834129723415)) (node (lf 1531963) (lf 7379481341585722294300) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 91270269943828) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245805) (lf 1071934784021889038) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736230924) (lf 900812295390167080) (lf 1108019656671526962) (lf 85837127663781805736230924)) (node (lf 516145) (lf 9298140884738121613342) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 409633) (lf 1056857) (lf 1056857)) (node (lf 3490065) (lf 1107963581578117134) (lf 3490065) (lf 3490065))) (node (node (lf 22542605918217) (lf 954865386523361338) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 9298077846437966217268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1135039063399170220) (lf 76974940848136) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3473723) (lf 129749620391956) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 9463472261) (lf 3342663) (lf 1098960780235407382) (lf 9463472261)) (node (lf 103365905588364) (lf 981896879892283468) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724082829) (lf 9298086856935755857978) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788145326) (lf 6124994647185017716744) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 113810124972175) (lf 3506553) (lf 9224434971037418749978) (lf 113810124972175)) (node (lf 134153036562613) (lf 7379409281792660979736) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027399313) (lf 9395511308) (lf 14027399313) (lf 14027399313)) (node (lf 13872528070710259515448) (lf 76969169551372) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715094462601) (lf 1144003925751349272) (lf 13556596804) (lf 101715094462601)) (node (lf 4094124077) (lf 8043681221830785957916) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 88520752660502) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388927) (lf 8707556835206096961550) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 122606218076311) (lf 1135001675037114412) (lf 9003083075740035301450) (lf 122606218076311)) (node (lf 1450145) (lf 7600896322462261133356) (lf 1450145) (lf 1450145)) (node (lf 2007269) (lf 16510099574) (lf 2007269) (lf 2007269)) (node (lf 3277083) (lf 9224470993237368012814) (lf 3277083) (lf 3277083)))) (node (node (node (lf 756688309946753156) (lf 3408207) (lf 82467935895574) (lf 756688309946753156)) (node (lf 855780697969049742) (lf 1135023665269669972) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232104534031) (lf 9298113888429124780108) (lf 52232104534031) (lf 52232104534031)) (node (lf 16577896691) (lf 1071931485487136776) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849055752) (lf 3441023) (lf 108856349179940) (lf 82209907429036952849055752)) (node (lf 135801968320663) (lf 9298239960631389061144) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262711230532) (lf 88520215789582) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727731871803) (lf 8707610877302113878028) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738740763) (lf 1080953531236483100) (lf 137452510462026) (lf 50031738740763)) (node (lf 12684992669) (lf 8043555122140730982430) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 17248239642) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 7305658328797149446158) (lf 3195139) (lf 3195139))) (node (node (lf 270353) (lf 1144009971319988270) (lf 270353) (lf 270353)) (node (lf 179225227747394) (lf 9150666019036560490540) (lf 179225227747394) (lf 179225227747394)) (node (lf 8255283307) (lf 137449758998596) (lf 8255283307) (lf 8255283307)) (node (lf 3260709) (lf 294932) (lf 3260709) (lf 3260709)))) (node (node (node (lf 42334217707533) (lf 3162467) (lf 10335059994) (lf 42334217707533)) (node (lf 7583703057) (lf 6420151563962208682000) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491851) (lf 9372081032898448162936) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104664576181) (lf 135249057988616) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269907) (lf 783705504496336912) (lf 1071967769371164708) (lf 1269907)) (node (lf 8120639513) (lf 9297870667660967264284) (lf 8120639513) (lf 8120639513)) (node (lf 1630359) (lf 1062927586042937358) (lf 1630359) (lf 1630359)) (node (lf 1144052310303523002) (lf 8781713105571002810380) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 981886983952629915) (lf 981874339568369694) (lf 137447141310514) (lf 981886983952629915)) (node (lf 12819325103) (lf 8855274911780210950174) (lf 12819325103) (lf 12819325103)) (node (lf 1827023) (lf 141303619682340) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 78069889384462) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 918834390481076278) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270217) (lf 7379517383576880857140) (lf 14564270217) (lf 14564270217)) (node (lf 13429788191944845393964) (lf 1157559260491448428) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3457327) (lf 15972810772) (lf 3457327) (lf 3457327)))) (node (node (node (lf 918828892453732493) (lf 3482023) (lf 134150754304026) (lf 918828892453732493)) (node (lf 1482805) (lf 7600959357463881646096) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 10805641224) (lf 7583965263) (lf 7583965263)) (node (lf 205617131094135) (lf 9224434961141814099976) (lf 205617131094135) (lf 205617131094135))) (node (node (lf 100615985504407) (lf 756694357796782104) (lf 91264028917798) (lf 100615985504407)) (node (lf 67624193450035) (lf 7527082315773431414812) (lf 67624193450035) (lf 67624193450035)) (node (lf 2040025) (lf 2105364) (lf 2040025) (lf 2040025)) (node (lf 1153060609606975724) (lf 5682272792713718054926) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 846764701413228684) (lf 1080956280485314600) (lf 1098987168514752580) (lf 846764701413228684)) (node (lf 466993) (lf 8043618178033072422952) (lf 466993) (lf 466993)) (node (lf 1827033) (lf 1318980) (lf 1827033) (lf 1827033)) (node (lf 3277077) (lf 9002902898769591320590) (lf 3277077) (lf 3277077))) (node (node (lf 11879653543) (lf 1116994973108994106) (lf 11879653543) (lf 11879653543)) (node (lf 120410416455883) (lf 8855392017465150701620) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929839) (lf 5682236760618164142088) (lf 62129856929839) (lf 62129856929839)) (node (lf 3408193) (lf 1098987168514752532) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 40133852274697) (lf 3490121) (lf 747680006079299606) (lf 40133852274697)) (node (lf 1062952877965025420) (lf 1135019264605519907) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114362968260748) (lf 8855419042361449857082) (lf 114362968260748) (lf 114362968260748)) (node (lf 111225898279995991998988336) (lf 9076473698983914684424) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 113260302041231) (lf 3244411) (lf 91264028819492) (lf 113260302041231)) (node (lf 34638307680279) (lf 7379472332187444281368) (lf 34638307680279) (lf 34638307680279)) (node (lf 1745043) (lf 88520081833996) (lf 1745043) (lf 1745043)) (node (lf 16712130805) (lf 82472767504396) (lf 16712130805) (lf 16712130805))) (node (node (lf 972878685320454294) (lf 774708756574732316) (lf 16509747268) (lf 972878685320454294)) (node (lf 4094074909) (lf 8043708243428550230044) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 10805755926) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881518900173848766) (lf 747675606019506190) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 105014031999119) (lf 819750800632234030) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 9150422824656682041388) (lf 565315) (lf 565315)) (node (lf 16711983273) (lf 17249026170) (lf 16711983273) (lf 16711983273)) (node (lf 3440925) (lf 10066509844) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900812294652559497) (lf 3473749) (lf 1098960780235522070) (lf 900812294652559497)) (node (lf 8781505959783715618958) (lf 1144034163059310682) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100948774286038799349235726) (lf 9298276018015710412876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023667) (lf 91268592222216) (lf 2023667) (lf 2023667))) (node (node (lf 114908697059465) (lf 95668450910254) (lf 134148203626532) (lf 114908697059465)) (node (lf 1107986675685179542) (lf 6346391615862070296604) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16443449557) (lf 9529729038) (lf 16443449557) (lf 16443449557)) (node (lf 13946306041455445884986) (lf 111060070252556) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 10404369013426501148682) (lf 756694358199435294) (lf 137454792163436) (lf 10404369013426501148682)) (node (lf 1564735) (lf 6862999530218191224862) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1098966830100152346) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 9002758783581515202574) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 900818886352986164) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 7822230230848925761582) (lf 1646665) (lf 1646665)) (node (lf 8255266891) (lf 1157554859894734918) (lf 8255266891) (lf 8255266891)) (node (lf 3227943) (lf 129749620129812) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9887797121271134789642) (lf 3309923) (lf 1062934181702828058) (lf 9887797121271134789642)) (node (lf 16174686383) (lf 6862891436130552741904) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 1319041) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641074869) (lf 1098953083654127624) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801187861) (lf 900809545336029200) (lf 1099009158747635748) (lf 46732801187861)) (node (lf 16711622839) (lf 8043537106642709839900) (lf 16711622839) (lf 16711622839)) (node (lf 16577716375) (lf 1098956383061966862) (lf 16577716375) (lf 16577716375)) (node (lf 68727732019293) (lf 78067741655054) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15944730714125) (lf 1134996726899245086) (lf 1062960569982206002) (lf 15944730714125)) (node (lf 12819292319) (lf 7600959365160463040542) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 11141390374) (lf 14966972575) (lf 14966972575)) (node (lf 3293453) (lf 1071934784022134798) (lf 3293453) (lf 3293453))) (node (node (lf 1324087980348203042) (lf 1080963977066709046) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829174317131) (lf 7822257255745224917044) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507057627309) (lf 1157559260625666158) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309875) (lf 4563812372) (lf 3309875) (lf 3309875)))) (node (node (node (lf 25840603766799) (lf 3277173) (lf 909811792090644506) (lf 25840603766799)) (node (lf 29140480991253) (lf 9298059812248247402512) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448785) (lf 88519813398536) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672243) (lf 639588114242846732) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12282224791) (lf 810731500307120152) (lf 8781559997477323096102) (lf 12282224791)) (node (lf 94905178124558541550665754) (lf 6863008536317934354460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 10805084180) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 675618012786769934) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870935) (lf 1144006672785104936) (lf 1099008059235991620) (lf 34636696870935)) (node (lf 1564861) (lf 8855392010868080934952) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 17248600134) (lf 1777873) (lf 1777873)) (node (lf 3211543) (lf 8781559984283183562766) (lf 3211543) (lf 3211543))) (node (node (lf 11879653513) (lf 1144016570873266234) (lf 11879653513) (lf 11879653513)) (node (lf 14631420107) (lf 9372026952319524274228) (lf 14631420107) (lf 14631420107)) (node (lf 69826438324271) (lf 7305550239107557474312) (lf 69826438324271) (lf 69826438324271)) (node (lf 3522881) (lf 1108016358136594452) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1188989886728896521) (lf 3244363) (lf 10066886678) (lf 1188989886728896521)) (node (lf 91277957943850287122137102) (lf 981897979403911246) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 9298239979323086733370) (lf 1695823) (lf 1695823)) (node (lf 132507192107217) (lf 7453178234893030866952) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1187857) (lf 3391869) (lf 13288128548) (lf 1187857)) (node (lf 65424633159703) (lf 7379508360984463310872) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990803) (lf 1098966829160628236) (lf 1990803) (lf 1990803)) (node (lf 16712114361) (lf 8781343810401557757964) (lf 16712114361) (lf 16712114361))) (node (node (lf 17044376608779) (lf 837759151358033948) (lf 130855172161606) (lf 17044376608779)) (node (lf 8389107741) (lf 9150566931048665137180) (lf 8389107741) (lf 8389107741)) (node (lf 16846119067) (lf 88520752922646) (lf 16846119067) (lf 16846119067)) (node (lf 1056889) (lf 909805195020763150) (lf 1056889) (lf 1056889))) (node (node (lf 8191075032088930599054) (lf 927837191689322542) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953868503918762827842) (lf 8855355984270085161004) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 16174882985) (lf 141303753916466) (lf 16174882985) (lf 16174882985)) (node (lf 3408159) (lf 84664811470868) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1812062219) (lf 3318163) (lf 8781559988681230073878) (lf 1812062219)) (node (lf 3288719401) (lf 1135039055815114819) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967755) (lf 9372081009808703979598) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867061) (lf 9076545756577952743432) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114910844559497) (lf 139648916504643) (lf 134148203773988) (lf 114910844559497)) (node (lf 3825655849) (lf 6862900449926877265948) (lf 3825655849) (lf 3825655849)) (node (lf 1777815) (lf 78068681285646) (lf 1777815) (lf 1777815)) (node (lf 140204713140443) (lf 135249326424076) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 102814874558611) (lf 810737553727979550) (lf 135256305746036) (lf 102814874558611)) (node (lf 8523341883) (lf 9297969747952281223198) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 17247387684) (lf 6376087583) (lf 6376087583)) (node (lf 3326211) (lf 9530015758) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 981883685752750132) (lf 417827) (lf 417827)) (node (lf 12101460469257547055112) (lf 9297996778346138517550) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 59930564993069) (lf 1157554860163170378) (lf 59930564993069) (lf 59930564993069)) (node (lf 3424553) (lf 1071947978161569812) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112710479126669) (lf 3211631) (lf 8781397861293667696666) (lf 112710479126669)) (node (lf 11879653521) (lf 6862900443329807499280) (lf 11879653521) (lf 11879653521)) (node (lf 8191291231262545068174) (lf 725156514947497992) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298276040563618513108) (lf 1125974681821151240) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1243039680132513813) (lf 981874338628845584) (lf 11140628518) (lf 1243039680132513813)) (node (lf 12416524441) (lf 8043555121041219354652) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 141297310679060) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658419772) (lf 78069889138702) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85835946946058649289785356) (lf 783718705078321192) (lf 1099008059235991602) (lf 85835946946058649289785356)) (node (lf 17114325151) (lf 8043708244528061857822) (lf 17114325151) (lf 17114325151)) (node (lf 778321) (lf 91270270189606) (lf 778321) (lf 778321)) (node (lf 3375377) (lf 891790796243107854) (lf 3375377) (lf 3375377))) (node (node (lf 100066833784994) (lf 1144014371850010678) (lf 100066833784994) (lf 100066833784994)) (node (lf 50033081278475) (lf 7822320306140008218676) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104127393965) (lf 630578715964833800) (lf 139104127393965) (lf 139104127393965)) (node (lf 3506487) (lf 130849266090004) (lf 3506487) (lf 3506487)))) (node (node (node (lf 43432789794827) (lf 3252619) (lf 1062934181703090202) (lf 43432789794827)) (node (lf 33538661720085) (lf 5829873772398985314328) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448525) (lf 1071945231127920648) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672183) (lf 78074720927756) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 31337759301653) (lf 900803493190197272) (lf 13288128562) (lf 31337759301653)) (node (lf 104466222637210) (lf 7527109337371195686940) (lf 104466222637210) (lf 104466222637210)) (node (lf 1794139) (lf 111061479538708) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634747998) (lf 8707538820807587446798) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 52231030431771) (lf 837764099630121004) (lf 1108019656671526980) (lf 52231030431771)) (node (lf 2105535) (lf 8855220876281263800364) (lf 2105535) (lf 2105535)) (node (lf 1712289) (lf 17248632906) (lf 1712289) (lf 1712289)) (node (lf 3375385) (lf 8781713106670514438158) (lf 3375385) (lf 3375385))) (node (node (lf 26941055082509) (lf 954873083104755784) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 7600959380553625829434) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538449985582) (lf 675614712372822024) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3260741) (lf 7305604289999667413014) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 1335429) (lf 3227975) (lf 82466727821334) (lf 1335429)) (node (lf 11068532865974057410572) (lf 1144024264971190339) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939109294114947084) (lf 9298077849736501100602) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654084813006) (lf 74771354255368) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 9961593105863934074890) (lf 3424633) (lf 9002920919765170602010) (lf 9961593105863934074890)) (node (lf 134153036562613) (lf 9297861658262689251352) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948557) (lf 1157562552315494408) (lf 16174948557) (lf 16174948557)) (node (lf 2039929) (lf 76968230027276) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107210772) (lf 1080953530968047640) (lf 16509747250) (lf 84628054252200188107210772)) (node (lf 137451705688218) (lf 9150422815860589019164) (lf 137451705688218) (lf 137451705688218)) (node (lf 67626072629275) (lf 141303753916436) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578889967) (lf 693632410356760590) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 86441664369572614550765582) (lf 981879287706239020) (lf 9003083073541012045894) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 9297969755648862617644) (lf 1515697) (lf 1515697)) (node (lf 1990819) (lf 16375513121) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 9076870019049658892302) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187435657) (lf 3457357) (lf 134150485868566) (lf 110511187435657)) (node (lf 131404458746023) (lf 1144027563506122819) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556295) (lf 8855365009061525962828) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177937) (lf 74770146426888) (lf 16175177937) (lf 16175177937))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 16509747236) (lf 82209907356971112272592904)) (node (lf 135802102669479) (lf 7527172385566955733016) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995510293) (lf 725162012908371982) (lf 51132995510293) (lf 51132995510293)) (node (lf 69827377979483) (lf 1071933684510392332) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738724379) (lf 954852741669879836) (lf 130855440597066) (lf 50031738724379)) (node (lf 12685058221) (lf 7379454321087469649950) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 747686059164614682) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 1125977980355772430) (lf 2105585) (lf 2105585))) (node (node (lf 270367) (lf 1116988376039227438) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 9298086849239174463532) (lf 1630279) (lf 1630279)) (node (lf 136354744303784) (lf 141303082745924) (lf 136354744303784) (lf 136354744303784)) (node (lf 3178789) (lf 1062934181702746132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42334217674763) (lf 3490145) (lf 9076897045045469675542) (lf 42334217674763)) (node (lf 7583703085) (lf 1144052854756982908) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 9298276037806919712880) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675405039931916340) (lf 129751499767816) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674638256168252833928) (lf 756694357259911184) (lf 1071965570347876388) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 8043492070646436053020) (lf 8120639541) (lf 8120639541)) (node (lf 2023647) (lf 891801246435426318) (lf 2023647) (lf 2023647)) (node (lf 1144052860663513274) (lf 1107962482066341900) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 120409073901723) (lf 927831144039825438) (lf 130849266237490) (lf 120409073901723)) (node (lf 8523341871) (lf 7600896314765679738910) (lf 8523341871) (lf 8523341871)) (node (lf 14967070927) (lf 141303082745892) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 134149948997646) (lf 3547567) (lf 3547567))) (node (node (lf 1315079681179164706) (lf 837769597188259894) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14564270279) (lf 9298239972726016966702) (lf 14564270279) (lf 14564270279)) (node (lf 13429788193594314408012) (lf 1107996567665557578) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3522861) (lf 13288128532) (lf 3522861) (lf 3522861)))) (node (node (node (lf 774704907479523460) (lf 3408241) (lf 111061009776666) (lf 774704907479523460)) (node (lf 1378131176279400482) (lf 7379508356586416799760) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1712209) (lf 88519813136392) (lf 1712209) (lf 1712209)) (node (lf 9298276040562678857908) (lf 9076707886164538376200) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 152835740336151) (lf 1143993478645571600) (lf 134151559610406) (lf 152835740336151)) (node (lf 33539064487963) (lf 8043564128240474112028) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901657) (lf 270356) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 1098956382188765198) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186381) (lf 918826693899681832) (lf 1126035154961088562) (lf 103914386186381)) (node (lf 1056831) (lf 9371927861033094037534) (lf 1056831) (lf 1056831)) (node (lf 729121) (lf 1318962) (lf 729121) (lf 729121)) (node (lf 3522833) (lf 7453376396575170412558) (lf 3522833) (lf 3522833))) (node (node (lf 10920724719606218145800) (lf 981886984287633466) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 99740291179273090748661770) (lf 9371864822732938641460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135037413527748780) (lf 630578717978099720) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3506491) (lf 130849266237460) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 9396355205) (lf 3408201) (lf 1107967979624366102) (lf 9396355205)) (node (lf 129754989985965) (lf 1080976068271767587) (lf 129754989985965) (lf 129754989985965)) (node (lf 130305886871693) (lf 9371873833230728282170) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017433774) (lf 82472499068936) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 113811198713999) (lf 3539321) (lf 9003083049351756234778) (lf 113811198713999)) (node (lf 1499191) (lf 7600770210677578252312) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 10805673996) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950812216) (lf 891789696731086860) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119307280507017) (lf 734173611149213724) (lf 15838576708) (lf 119307280507017)) (node (lf 4094124061) (lf 7822338307344378200092) (lf 4094124061) (lf 4094124061)) (node (lf 14967070923) (lf 141297310793750) (lf 14967070923) (lf 14967070923)) (node (lf 9445881521099734106334) (lf 8781343811501069385742) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 105014032031887) (lf 1144008874291871788) (lf 9076870052035007725642) (lf 105014032031887)) (node (lf 2105521) (lf 7822257251347178405932) (lf 2105521) (lf 2105521)) (node (lf 16443613413) (lf 17248993398) (lf 16443613413) (lf 16443613413)) (node (lf 3293467) (lf 9224480000436622770190) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900803498022609028) (lf 3457359) (lf 909809593067388950) (lf 900803498022609028)) (node (lf 1071961176731410598) (lf 1144030862041055299) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028197556239) (lf 9150666036628746534988) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846332147) (lf 1098953083654012936) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724190736521) (lf 3473791) (lf 111055640870948) (lf 79724190736521)) (node (lf 855785096552431766) (lf 9372062965723380514840) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12544200349672429617172) (lf 78073982910478) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 69827243630651) (lf 9395650572) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 50031738707979) (lf 1116982328255512604) (lf 130857722298476) (lf 50031738707979)) (node (lf 16980091053) (lf 6862972508620426952734) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 88521021210650) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 7453232281387094294542) (lf 3219847) (lf 3219847))) (node (node (lf 1319071) (lf 819754099167117364) (lf 1319071) (lf 1319071)) (node (lf 179225630400578) (lf 9298276000423524368428) (lf 179225630400578) (lf 179225630400578)) (node (lf 7315742795) (lf 141304022384708) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 3355738132) (lf 3309861) (lf 3309861)))) (node (node (node (lf 42334217805837) (lf 3195235) (lf 84665751076890) (lf 42334217805837)) (node (lf 11879702701) (lf 7379382255796850196496) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 88519813898248) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104933028069) (lf 137448081276936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29139004497941) (lf 810737552788455440) (lf 1071986461069115428) (lf 29139004497941)) (node (lf 12416639157) (lf 9371657643955939688476) (lf 12416639157) (lf 12416639157)) (node (lf 2023575) (lf 1071945231530573838) (lf 2023575) (lf 2023575)) (node (lf 2072701) (lf 9003074034455920082956) (lf 2072701) (lf 2072701))) (node (node (lf 981886983818403986) (lf 981871586225709086) (lf 909835981346619442) (lf 981886983818403986)) (node (lf 12819325087) (lf 9150422816960100646942) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 137449758998564) (lf 2089183) (lf 2089183)) (node (lf 3326217) (lf 891790796242960398) (lf 3326217) (lf 3326217))) (node (node (lf 10846928735012546469922) (lf 927841589735833654) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 972891882211819656) (lf 7822239241346715402292) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104396091621) (lf 1157560360003092588) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162419) (lf 16375513108) (lf 3162419) (lf 3162419)))) (node (node (node (lf 918828892453707908) (lf 3506545) (lf 135250265948186) (lf 918828892453707908)) (node (lf 31339638579237) (lf 7822320286348798918672) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 9127862280) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537923153974) (lf 9003083039456151584776) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10671562903) (lf 774708756306296856) (lf 1071947978161668134) (lf 10671562903)) (node (lf 67624193450011) (lf 7822230220953321111580) (lf 67624193450011) (lf 67624193450011)) (node (lf 1777817) (lf 10804936724) (lf 1777817) (lf 1777817)) (node (lf 1153060609606975676) (lf 675618011847245838) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103364831715468) (lf 1116985077504344104) (lf 1126008766681628740) (lf 103364831715468)) (node (lf 1056825) (lf 7822320299542938452008) (lf 1056825) (lf 1056825)) (node (lf 1827025) (lf 2105412) (lf 1827025) (lf 1827025)) (node (lf 3293461) (lf 9076689875064563744782) (lf 3293461) (lf 3293461))) (node (node (lf 101716168335497) (lf 1135009369000722467) (lf 101716168335497) (lf 101716168335497)) (node (lf 119860593524939) (lf 9150539922645040398388) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574799) (lf 6124958618387998687240) (lf 69826572574799) (lf 69826572574799)) (node (lf 3440961) (lf 1126008766681628692) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 40134926016521) (lf 3539273) (lf 8781397859094644441110) (lf 40134926016521)) (node (lf 1433647) (lf 1135019267223158860) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 9150566947541339553850) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577380161132323012656) (lf 9224047651573859532808) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 113261375783055) (lf 3277179) (lf 1071947978161569828) (lf 113261375783055)) (node (lf 30239992635415) (lf 7527046284777389129752) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698586259) (lf 141296639967244) (lf 14698586259) (lf 14698586259)) (node (lf 16712130777) (lf 9076473701182937939980) (lf 16712130777) (lf 16712130777))) (node (node (lf 7969822190145161576584) (lf 783715955829489692) (lf 16778215492) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 8043735265026314502172) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 17248206870) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105473) (lf 9529753614) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 837765199141748782) (lf 122606218043535) (lf 122606218043535)) (node (lf 581699) (lf 9297996777246626889772) (lf 581699) (lf 581699)) (node (lf 15369576617) (lf 10805084210) (lf 15369576617) (lf 15369576617)) (node (lf 3473693) (lf 82466727706644) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006739467) (lf 3539285) (lf 1107967979624480790) (lf 1006739467)) (node (lf 1071961176664227982) (lf 1144034160575987779) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465358) (lf 9372062994310682837068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056435) (lf 747672308289945608) (lf 2056435) (lf 2056435))) (node (node (lf 114910844559503) (lf 100066497421366) (lf 108856349327396) (lf 114910844559503)) (node (lf 1107989974220062870) (lf 6420178592157042720796) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16376332501) (lf 10805690382) (lf 16376332501) (lf 16376332501)) (node (lf 13946297033705294348346) (lf 129751768203276) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 87421711769747) (lf 774708756708950046) (lf 134156391448686) (lf 87421711769747)) (node (lf 4228341815) (lf 7379508364282998194206) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 294945) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 9076545759876487626766) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 918833290969448500) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 7600896323561772761134) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 1071965573770756166) (lf 1941613) (lf 1941613)) (node (lf 3260711) (lf 130849265975316) (lf 3260711) (lf 3260711)))) (node (node (node (lf 86321394720901) (lf 3342691) (lf 1098962979258662938) (lf 86321394720901)) (node (lf 11879686313) (lf 7379400270195359711248) (lf 11879686313) (lf 11879686313)) (node (lf 131405532684431) (lf 141303619682337) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664461525) (lf 1107960283043086344) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1243022086335823893) (lf 918823943845543952) (lf 1126030756914511908) (lf 1243022086335823893)) (node (lf 12416622761) (lf 6862963500321660567580) (lf 12416622761) (lf 12416622761)) (node (lf 16577519767) (lf 1157559254183215118) (lf 16577519767) (lf 16577519767)) (node (lf 68727329366109) (lf 747675606019375118) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069845) (lf 1144003926154002462) (lf 1071967769371164722) (lf 51129237069845)) (node (lf 17114325175) (lf 8043681222930297585694) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 11141128230) (lf 17114587295) (lf 17114587295)) (node (lf 3326221) (lf 1098956382189010958) (lf 3326221) (lf 3326221))) (node (node (lf 100617059377319) (lf 1116992774085738550) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435877294091) (lf 8043618184630142189620) (lf 43435877294091) (lf 43435877294091)) (node (lf 139104127590605) (lf 1157562559160598638) (lf 139104127590605) (lf 139104127590605)) (node (lf 3326259) (lf 108856349179924) (lf 3326259) (lf 3326259)))) (node (node (node (lf 43432789811215) (lf 3309941) (lf 1062934181702942746) (lf 43432789811215)) (node (lf 64324987412517) (lf 8855355968876922372112) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965257) (lf 141296371531784) (lf 7583965257) (lf 7583965257)) (node (lf 16712130803) (lf 5682236762817187397644) (lf 16712130803) (lf 16712130803))) (node (node (lf 819742003801809042) (lf 819744752580083736) (lf 9003083055948826001446) (lf 819742003801809042)) (node (lf 11585104751533025091610) (lf 7379517370382741323804) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885001) (lf 8657600532) (lf 16711885001) (lf 16711885001)) (node (lf 69827243729007) (lf 675618013994729486) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882915351) (lf 783720904101576748) (lf 1126029657402867780) (lf 52228882915351)) (node (lf 1564857) (lf 9372062974519473537064) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 13556596769) (lf 2105561) (lf 2105561)) (node (lf 3277079) (lf 9002920913168100835342) (lf 3277079) (lf 3277079))) (node (node (lf 12416524425) (lf 1144016568389754938) (lf 12416524425) (lf 12416524425)) (node (lf 1679437) (lf 9372080995515052818484) (lf 1679437) (lf 1679437)) (node (lf 61030076637231) (lf 8707502788712033533960) (lf 61030076637231) (lf 61030076637231)) (node (lf 3547567) (lf 1126034055449444372) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1188989886728962057) (lf 3293515) (lf 108861718052886) (lf 1188989886728962057)) (node (lf 97318524477583) (lf 1080977171206242382) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523139655) (lf 9372080998813587701818) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192107185) (lf 8781343808202534502408) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9346855575561) (lf 3416479) (lf 13556596772) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 7822230218754297856024) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309248147) (lf 1157559254048997388) (lf 16309248147) (lf 16309248147)) (node (lf 16711884985) (lf 9002704739286475030540) (lf 16711884985) (lf 16711884985))) (node (node (lf 32437673631771) (lf 837755297094647836) (lf 134153707094086) (lf 32437673631771)) (node (lf 12685107381) (lf 9298140883638609985564) (lf 12685107381) (lf 12685107381)) (node (lf 138003407790235) (lf 1157555956185153558) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 1062927584633061390) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843104918) (lf 927837185984978990) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953868503918762827842) (lf 9150503889449974857772) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 16711753897) (lf 141304022384690) (lf 16711753897) (lf 16711753897)) (node (lf 3440927) (lf 10334978068) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5033287691) (lf 3375457) (lf 9224281846451064619030) (lf 5033287691)) (node (lf 3288719377) (lf 1144046257687216240) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 9298239993616737894484) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528305913909) (lf 9127215112) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6493974569610265067656) (lf 734170311808974864) (lf 135247849619492) (lf 6493974569610265067656)) (node (lf 3825655833) (lf 7379409283991684235292) (lf 3825655833) (lf 3825655833)) (node (lf 16577667271) (lf 88520215904270) (lf 16577667271) (lf 16577667271)) (node (lf 140204713140411) (lf 137448349712396) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 120407060603027) (lf 819744752982736926) (lf 137455329034356) (lf 120407060603027)) (node (lf 4228309039) (lf 6863008537417445982238) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 10805084196) (lf 8523604047) (lf 8523604047)) (node (lf 3350935) (lf 108861181181966) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 1080962877555081268) (lf 1368227) (lf 1368227)) (node (lf 12101460473106039095304) (lf 9371783754641110941742) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 68727060930637) (lf 1157555959674814538) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506473) (lf 1098969576328445972) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112711552868493) (lf 3244399) (lf 9076545766473557393434) (lf 112711552868493)) (node (lf 16174686377) (lf 7379409277394614468624) (lf 16174686377) (lf 16174686377)) (node (lf 8781587041621250719886) (lf 630578723279699976) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9298276040563618513076) (lf 8707754990291166740488) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 1080953530431176720) (lf 108862791794726) (lf 1237015)) (node (lf 16711622825) (lf 9297933718055750565916) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 88521021014036) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 891790796242714638) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 810740302842593320) (lf 1108015258624950322) (lf 85837127537679366701088780)) (node (lf 9371806279240076607646) (lf 8043735266125826129950) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 761945) (lf 891803996489564198) (lf 761945) (lf 761945)) (node (lf 3408145) (lf 909805195021025294) (lf 3408145) (lf 3408145))) (node (node (lf 100067236438178) (lf 900822190994817082) (lf 100067236438178) (lf 100067236438178)) (node (lf 58829174300683) (lf 8043681235024925491252) (lf 58829174300683) (lf 58829174300683)) (node (lf 1135039063399366860) (lf 5534653800828964536328) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3522871) (lf 134148203626516) (lf 3522871) (lf 3522871)))) (node (node (node (lf 43433863536651) (lf 3277175) (lf 1071941381092048922) (lf 43433863536651)) (node (lf 64324987297813) (lf 6862891440528599253016) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448521) (lf 1098966828892192776) (lf 14027448521) (lf 14027448521)) (node (lf 16712130743) (lf 639588116256112652) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759301641) (lf 918823944382414872) (lf 13556596786) (lf 31337759301641)) (node (lf 137451705696443) (lf 7600896313666168111132) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626206978123) (lf 141300800765972) (lf 67626206978123) (lf 67626206978123)) (node (lf 115457138711704186634747966) (lf 8781325797102559870990) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52228882882575) (lf 900814494413422636) (lf 1126034055449444420) (lf 52228882882575)) (node (lf 1548473) (lf 9297942734051098345516) (lf 1548473) (lf 1548473)) (node (lf 1153043564894748832) (lf 15839010924) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3408153) (lf 9003074035555431710734) (lf 3408153) (lf 3408153))) (node (node (lf 33538124849165) (lf 981894680869027912) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710733) (lf 8043681238323460374586) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735759) (lf 74769206771720) (lf 140203907735759) (lf 140203907735759)) (node (lf 3293509) (lf 7453178242589612261398) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 1335443) (lf 3260743) (lf 1062931982679572502) (lf 1335443)) (node (lf 130304007577741) (lf 927853684363739212) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 8043708259921224646714) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654084812974) (lf 1098953083653881864) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 9961593105864873598986) (lf 3449251) (lf 9224281848650087874586) (lf 9961593105864873598986)) (node (lf 16376070325) (lf 6420178589958019465240) (lf 16376070325) (lf 16376070325)) (node (lf 14027432081) (lf 88520081440780) (lf 14027432081) (lf 14027432081)) (node (lf 66528440393817) (lf 747674506507747340) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 84628054252200188107210760) (lf 1116982327987077144) (lf 16778215474) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 9297996768450533867548) (lf 1548349) (lf 1548349)) (node (lf 12765696389844770185290) (lf 137449758998548) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140204578824383) (lf 84671925010446) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 87421577519247) (lf 1080958479508570156) (lf 9076897071433748742214) (lf 87421577519247)) (node (lf 1515681) (lf 7527091331768779194412) (lf 1515681) (lf 1515681)) (node (lf 16242213026) (lf 16375881844) (lf 16242213026) (lf 16242213026)) (node (lf 3195163) (lf 9224443971639603740686) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110512261177481) (lf 3490125) (lf 135249997512726) (lf 110512261177481)) (node (lf 131403384938639) (lf 1080980469741125716) (lf 131403384938639) (lf 131403384938639)) (node (lf 43435743043599) (lf 9298086866831360507980) (lf 43435743043599) (lf 43435743043599)) (node (lf 16174948529) (lf 74771354386440) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907429036952849072140) (lf 3359103) (lf 16778215460) (lf 82209907429036952849072140)) (node (lf 105015642742935) (lf 8855355973274968883224) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327672045589) (lf 1157507577135939598) (lf 64327672045589) (lf 64327672045589)) (node (lf 69827377979451) (lf 1098955282677268492) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 32437673615371) (lf 981874339434151964) (lf 134153975529546) (lf 32437673615371)) (node (lf 12685058205) (lf 8043537107742221467678) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 10335035418) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 91268994875406) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 1135002774548742190) (lf 270365) (lf 270365)) (node (lf 1468216364308684866) (lf 8855392013067104190508) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 136355549610152) (lf 141303216980036) (lf 136355549610152) (lf 136355549610152)) (node (lf 3195173) (lf 1071941381091704852) (lf 3195173) (lf 3195173)))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 9224470997635414523926) (lf 24740957921293)) (node (lf 3288670225) (lf 1144052852273938499) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 9372063014101892137072) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675407238955171892) (lf 130851011411976) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10403111059) (lf 774708755769425936) (lf 1098987168514752548) (lf 10403111059)) (node (lf 3825541145) (lf 8855148809891132719132) (lf 3825541145) (lf 3825541145)) (node (lf 1826967) (lf 909815644944941070) (lf 1826967) (lf 1826967)) (node (lf 1144052860663316666) (lf 909804095509397516) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 837756402579759250) (lf 927828389891956766) (lf 134148203774002) (lf 837756402579759250)) (node (lf 8523341855) (lf 7822257243650597011486) (lf 8523341855) (lf 8523341855)) (node (lf 17114587355) (lf 141303216980004) (lf 17114587355) (lf 17114587355)) (node (lf 3178761) (lf 135249460641806) (lf 3178761) (lf 3178761))) (node (node (lf 1315079681447600162) (lf 837769590745808950) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 13490512009) (lf 9372080992216517935150) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314407980) (lf 1157562556744679498) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359023) (lf 13556596756) (lf 3359023) (lf 3359023)))) (node (node (node (lf 918820095555379332) (lf 3441009) (lf 129752707727386) (lf 918820095555379332)) (node (lf 1378133375302656034) (lf 7822230214356251344912) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5436465229) (lf 747686057956655112) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 8781713103371979554824) (lf 2023543) (lf 2023543))) (node (node (lf 152835740385303) (lf 734172511369134104) (lf 135251071254566) (lf 152835740385303)) (node (lf 67624059232307) (lf 6862999529118679597084) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777877) (lf 1318932) (lf 1777877) (lf 1777877)) (node (lf 139105067180221) (lf 1107963581577723918) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 87971467575436) (lf 927833893154439208) (lf 909835981346619460) (lf 87971467575436)) (node (lf 499769) (lf 9372080983420424912926) (lf 499769) (lf 499769)) (node (lf 1056849) (lf 2105394) (lf 1056849) (lf 1056849)) (node (lf 3178773) (lf 8707754993589701623822) (lf 3178773) (lf 3178773))) (node (node (lf 10920724719606218129416) (lf 981886979388497978) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 99740291233316286277107722) (lf 7822347327737772490804) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1957999) (lf 8707493781512778776584) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 134148203773972) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1122313) (lf 3424585) (lf 1125982378402283542) (lf 1122313)) (node (lf 129754184654988) (lf 1080976071694614604) (lf 129754184654988) (lf 129754184654988)) (node (lf 130306155323533) (lf 8043735281518988918842) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 675614714251886600) (lf 1974385) (lf 1974385))) (node (node (lf 113811198828687) (lf 3187075) (lf 9224443978236673507354) (lf 113811198828687)) (node (lf 31339772796967) (lf 8043492068447412797464) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855378520966094717072) (lf 9396297740) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13872528070710259286072) (lf 1062926485121302540) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 828750302635278472) (lf 711654507528044572) (lf 15972810820) (lf 828750302635278472)) (node (lf 8389107771) (lf 8043699236229295472668) (lf 8389107771) (lf 8389107771)) (node (lf 16846151899) (lf 1157516373765963798) (lf 16846151899) (lf 16846151899)) (node (lf 9445881521099733975230) (lf 9002704740385986658318) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122606218076303) (lf 1144008871808360492) (lf 9224480052113669275756) (lf 122606218076303)) (node (lf 2105505) (lf 8043618180232095678508) (lf 2105505) (lf 2105505)) (node (lf 16175112361) (lf 16778215457) (lf 16175112361) (lf 16175112361)) (node (lf 3375389) (lf 82465788182548) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900812294115631236) (lf 3539279) (lf 1062931982679687190) (lf 900812294115631236)) (node (lf 1071953480082833550) (lf 1080983768276009050) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61028197523471) (lf 9298239989218691383372) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007283) (lf 1107960283042971656) (lf 2007283) (lf 2007283))) (node (node (lf 114908697059469) (lf 3506559) (lf 129749620244516) (lf 114908697059469)) (node (lf 1107989974287311014) (lf 9372080980121890029592) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12544308438262711230484) (lf 141296773922830) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69827243499579) (lf 9395798028) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10404224882845128286218) (lf 1134996726765027356) (lf 134156257230956) (lf 10404224882845128286218)) (node (lf 16980091037) (lf 7379481342685233922078) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 88521021358106) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 8707610878401625505806) (lf 3227907) (lf 3227907))) (node (node (lf 1319069) (lf 837768497676632116) (lf 1319069) (lf 1319069)) (node (lf 13893181639) (lf 9372080991117006307372) (lf 13893181639) (lf 13893181639)) (node (lf 8255299691) (lf 1157536168196784198) (lf 8255299691) (lf 8255299691)) (node (lf 3326245) (lf 4563697684) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9887797112474236461066) (lf 3228003) (lf 84666959036442) (lf 9887797112474236461066)) (node (lf 11879702697) (lf 7600743184681767469072) (lf 11879702697) (lf 11879702697)) (node (lf 131405532717199) (lf 88520082333708) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028053) (lf 1062924286098292744) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46731190542357) (lf 819744752043212816) (lf 1099008059235991588) (lf 46731190542357)) (node (lf 12416639145) (lf 6862945485923151052828) (lf 12416639145) (lf 12416639145)) (node (lf 16577716423) (lf 1157555955648282638) (lf 16577716423) (lf 16577716423)) (node (lf 68727732084845) (lf 675618010907705358) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 981886983952621714) (lf 1080953531370700830) (lf 1071965570347876402) (lf 981886983952621714)) (node (lf 17114325179) (lf 9297996769550045495326) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 141304022384676) (lf 1826975) (lf 1826975)) (node (lf 3178765) (lf 909805195020877838) (lf 3178765) (lf 3178765))) (node (node (lf 1324083581899038754) (lf 954863187500105782) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1663051) (lf 8043600170231632674868) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 1126029660020228204) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195187) (lf 16509747220) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1171471) (lf 3539313) (lf 137449289236506) (lf 1171471)) (node (lf 33538661834789) (lf 8043681215233716191248) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 17248092168) (lf 5436448841) (lf 5436448841)) (node (lf 205616728432694) (lf 9224443968341068857352) (lf 205616728432694) (lf 205616728432694))) (node (node (lf 12282175639) (lf 783715955561054232) (lf 891803990382641190) (lf 12282175639)) (node (lf 67623924949019) (lf 8043591149838238384156) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368585) (lf 17247387668) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606910140) (lf 6124994650483552600078) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1302559) (lf 1134999476013858856) (lf 1107996566926999620) (lf 1302559)) (node (lf 1056817) (lf 8855355982071061905448) (lf 1056817) (lf 1056817)) (node (lf 2105567) (lf 13288128545) (lf 2105567) (lf 2105567)) (node (lf 3326229) (lf 9224263827654508593166) (lf 3326229) (lf 3326229))) (node (node (lf 12416524455) (lf 1135009371618508858) (lf 12416524455) (lf 12416524455)) (node (lf 13826097355) (lf 9298113875234985246772) (lf 13826097355) (lf 13826097355)) (node (lf 69826572574767) (lf 78074452492296) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473729) (lf 1107996566926999572) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 40134926082057) (lf 3162443) (lf 9002758787979561713686) (lf 40134926082057)) (node (lf 61026049777679) (lf 1144026466477916236) (lf 61026049777679) (lf 61026049777679)) (node (lf 129756131049612) (lf 9298140900131284402234) (lf 129756131049612) (lf 129756131049612)) (node (lf 13577380161132188794928) (lf 693629111821877256) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 927837191354318991) (lf 3309947) (lf 409636) (lf 927837191354318991)) (node (lf 65424633258023) (lf 9297933715856727310360) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990875) (lf 891801246301208588) (lf 1990875) (lf 1990875)) (node (lf 16712130745) (lf 693631310845132812) (lf 16712130745) (lf 16712130745))) (node (node (lf 972878685320454280) (lf 810737553593761820) (lf 111063962566726) (lf 972878685320454280)) (node (lf 4094009373) (lf 9298113862040845713436) (lf 4094009373) (lf 4094009373)) (node (lf 16846119115) (lf 88520752775190) (lf 16846119115) (lf 16846119115)) (node (lf 1056895) (lf 78068681310222) (lf 1056895) (lf 1056895))) (node (node (lf 122608365592719) (lf 900815593925050414) (lf 122608365592719) (lf 122608365592719)) (node (lf 614467) (lf 9371783753541599313964) (lf 614467) (lf 614467)) (node (lf 16712081609) (lf 141303082745906) (lf 16712081609) (lf 16712081609)) (node (lf 3490077) (lf 1098960780235292692) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1812045835) (lf 3359067) (lf 1125982378402398230) (lf 1812045835)) (node (lf 1450033) (lf 1117024659922944112) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 9372081008709192351820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 7305658325498614562824) (lf 2007157) (lf 2007157))) (node (node (lf 97316510998665) (lf 102265520676922) (lf 129749620391972) (lf 97316510998665)) (node (lf 1515577) (lf 6641539521041959993372) (lf 1515577) (lf 1515577)) (node (lf 1777863) (lf 9530515470) (lf 1777863) (lf 1777863)) (node (lf 13946306040904549089338) (lf 130851279847436) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 102815008792731) (lf 783715955963707422) (lf 135255903092846) (lf 102815008792731)) (node (lf 4228341807) (lf 7822230222052832739358) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 1318948) (lf 6376087631) (lf 6376087631)) (node (lf 3293443) (lf 9224119712466432475150) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 927840490224205876) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 8043618181331607306286) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478797) (lf 1157555959406379078) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309863) (lf 11140382740) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112709673787525) (lf 3178861) (lf 91269800181786) (lf 112709673787525)) (node (lf 11879686289) (lf 7822122127965194256400) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491791) (lf 134151224172660) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104664461493) (lf 1071931485487398920) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1243039678521868309) (lf 927831143100301328) (lf 1126035154961088548) (lf 1243039678521868309)) (node (lf 12416622745) (lf 7527046286976412385308) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568620961942) (lf 1107974028549603342) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 68727329366077) (lf 9529622542) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537051025421) (lf 1144001175226966046) (lf 1107996566926999602) (lf 33537051025421)) (node (lf 12819226783) (lf 8043699237328807100446) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 17248337958) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 1107963581577969678) (lf 3211535) (lf 3211535))) (node (node (lf 819750800968704162) (lf 1135007172595253302) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 58829040082955) (lf 8855274923874838855732) (lf 58829040082955) (lf 58829040082955)) (node (lf 139104127590573) (lf 1157562559563251828) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424565) (lf 111055640870932) (lf 3424565) (lf 3424565)))) (node (node (node (lf 43433863553039) (lf 3342709) (lf 1071941381091901466) (lf 43433863553039)) (node (lf 64324987412501) (lf 9298077826646756917264) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 891801246032773128) (lf 5436416017) (lf 5436416017)) (node (lf 136905775538359) (lf 639588115316588556) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1253401) (lf 837759151089598488) (lf 9224443984833743274022) (lf 1253401)) (node (lf 138001394393243) (lf 8043600157037493141532) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564270233) (lf 17247535124) (lf 14564270233) (lf 14564270233)) (node (lf 69827243663455) (lf 7305586271203111387150) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 34636696870927) (lf 810742501865848876) (lf 1099009158747635780) (lf 34636696870927)) (node (lf 1564849) (lf 9372080988917983051816) (lf 1564849) (lf 1564849)) (node (lf 1777825) (lf 13557309514) (lf 1777825) (lf 1777825)) (node (lf 3293463) (lf 9076707889463073259534) (lf 3293463) (lf 3293463))) (node (node (lf 828759099802173576) (lf 918844286085726280) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 51132458688581) (lf 8043618185729653817398) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826438094895) (lf 8781289765007005958152) (lf 69826438094895) (lf 69826438094895)) (node (lf 3178821) (lf 6125012669280108625942) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 92918464454789) (lf 3342667) (lf 111060741341206) (lf 92918464454789)) (node (lf 131403519221927) (lf 1117005968225271886) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028331806795) (lf 8855355999663247949896) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194321) (lf 9002704737087451774984) (lf 16175194321) (lf 16175194321))) (node (node (lf 26939175854089) (lf 3441021) (lf 15838576676) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 7379535382582227583000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133055538430098) (lf 1157562552583929868) (lf 133055538430098) (lf 133055538430098)) (node (lf 9445854497302812229816) (lf 9395535884) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50029859676187) (lf 900809546141335580) (lf 135253218738246) (lf 50029859676187)) (node (lf 12685107373) (lf 9371927859933582409756) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331803290) (lf 1157559254720086038) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105599) (lf 1071934784022020110) (lf 2105599) (lf 2105599))) (node (node (lf 8191210140627843104910) (lf 954858789453594670) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1459208065542299714) (lf 9298077842039919706156) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 136355549839560) (lf 141300532297796) (lf 136355549839560) (lf 136355549839560)) (node (lf 3473695) (lf 84665750994964) (lf 3473695) (lf 3473695)))) (node (node (node (lf 5033385995) (lf 3408225) (lf 9224434968838395494422) (lf 5033385995)) (node (lf 7583703087) (lf 1144046255204073539) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 9372081013107238862932) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329169461) (lf 9127362568) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674566190327676371080) (lf 734172510832263184) (lf 137447141310500) (lf 7674566190327676371080)) (node (lf 8120639543) (lf 7526983236581629083676) (lf 8120639543) (lf 8120639543)) (node (lf 14564253847) (lf 78073983025166) (lf 14564253847) (lf 14564253847)) (node (lf 139105067032763) (lf 909804095509250060) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073885339) (lf 837759151492251678) (lf 137455463252086) (lf 120409073885339)) (node (lf 4228309023) (lf 8043600158137004769310) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 17247535140) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 111060204470286) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 1116991674574110772) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101460473106039078920) (lf 7600959373956556062766) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 68727060930605) (lf 1098989370558283850) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522857) (lf 1107976775717404692) (lf 3522857) (lf 3522857)))) (node (node (node (lf 95118293049477) (lf 3285391) (lf 10335174682) (lf 95118293049477)) (node (lf 16174686353) (lf 8043492064049366286352) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 88519813005320) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298276040563618382004) (lf 8781541966586139164680) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 30238650343447) (lf 1116982327450206224) (lf 111061815083046) (lf 30238650343447)) (node (lf 16711622809) (lf 6715398554930970476572) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 10804822036) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672121417788) (lf 909805195020632078) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 819747502097350696) (lf 1126029657402867762) (lf 85837127663781805736280084)) (node (lf 516157) (lf 8855419026968287068190) (lf 516157) (lf 516157)) (node (lf 761937) (lf 1157560355305472038) (lf 761937) (lf 761937)) (node (lf 3440913) (lf 1062927584633323534) (lf 3440913) (lf 3440913))) (node (node (lf 1384489) (lf 918836589504331834) (lf 1384489) (lf 1384489)) (node (lf 58829979607051) (lf 7822338320538517733428) (lf 58829979607051) (lf 58829979607051)) (node (lf 1135039063399366828) (lf 630578717038575624) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3359035) (lf 135247849472020) (lf 3359035) (lf 3359035)))) (node (node (node (lf 43433863667727) (lf 3309943) (lf 1098962979258925082) (lf 43433863667727)) (node (lf 93091568025198314593222676) (lf 7379400274593406222360) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948559) (lf 1157559253780561928) (lf 16174948559) (lf 16174948559)) (node (lf 17114783987) (lf 8707502790911056789516) (lf 17114783987) (lf 17114783987))) (node (node (lf 48929945346057) (lf 927831143637172248) (lf 15838576690) (lf 48929945346057)) (node (lf 1126004373065261210) (lf 7822257242551085383708) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 51133398212635) (lf 141303082745876) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711704186634616894) (lf 9002686725987477143566) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86440483642843358226989070) (lf 918828892922937388) (lf 8707773038774536716358) (lf 86440483642843358226989070)) (node (lf 1548465) (lf 6862999537914772619308) (lf 1548465) (lf 1548465)) (node (lf 194620672196642) (lf 17248911468) (lf 194620672196642) (lf 194620672196642)) (node (lf 3424537) (lf 9076861011850404134926) (lf 3424537) (lf 3424537))) (node (node (lf 59927477723173) (lf 1080973872671359048) (lf 59927477723173) (lf 59927477723173)) (node (lf 59929625468997) (lf 8855337977568157040698) (lf 59929625468997) (lf 59929625468997)) (node (lf 140203907735727) (lf 747672307484491784) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342661) (lf 9076491721079005593622) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p41971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe6a6b3c44907e51e8e6958d9305de359a3a2c7450f45326664c83fb1b494aae16492a9a40a185a953c125023a2d923c8c1a70f214a9626e81a70596033c3c8c1090f22057a951c2c5034e13940668104a3ab06a429980cd252136660d491d498930dc408387ed0eff221c3bf4c478af20e3c1c6808d01852fce392871f0e4231243918c4707120e0c1408bf30c764a7c6cc52a18fda0dc209ac38f070604d40b4529f8e461c84317858b0cb948ae392871f0af248ac305529d8352042405587dd8efe221c3af42a1911a0a843a287dc8fb322a43ec529b8aea0e3c1c4800b022d4a661c783890aea044a94bc88b252b211c3c1529381de483a948c31b02c5498e31d9262a51f0b14348528d8e4a1c8c0ef85a6a51715a4053874110854a26941883ca50f15a43b0c77f110e21023a0c7410ec14a16431928391521e628eac1090f22058a6cdc6710f9e21e644888789b2f0bbc8df4d3b836e06ec69d4d5f8ad21a4439f88409a8b1c8438f8725189215e41c7838d070603141098a79175e012c2e08c98986b1c9439185a69863366c8ea8d5e97cb1c9439185790aea0f342cf4ba1986a1c7c3928c310e4230dc5f285bf24e22e825f2cc351b2e351438f927717ca09cc67f52818746496c0e2527f8e4a1c8c0f885a0a3471d143b243a7874e468c2bf527d8e461c84317865ca4f7222434852798fee0e8a425c84b0afd47162bf91c507c930d661a8d890e4a1c842c685dca4ef0e241c18280986b1c8c38f8c350e4230dc1c483830c6e18ec1458be48f231e4444e877ca4eb1d0443452738016084a938c38d07060832408c8890ccb21ac408465f8cca160432f526f8b12167a936c00b00111efe3a287bea4d7162c25a5269818e0022933d1b11001499612584790c2d498e18a86e0a4c30c6c29986910dc2497e441889b913a226a92ec63909ba14ac34884af1062220a1cdc39b0ffe1ebc0e3525b8f5a1ff641d87fca4b3163492bc62f0b0d1e163a28784a4ab18ec6cccd4b1a0609cc6cc5253873e1fde2bf87f724a3223c425524f871e0e0c0b6524d872e00f41f2524b8e421772924c2fd029d47ce0c381488e8f223c3a347b98f7247cc1d5524781960022922c27d038d490e38f85510af9490619e82b906e148be916922ea47f09540fb4adda47e0c3c1858adca47f2b5418c8b06a47b120c1e6523ba42e058a915c56f0e3e48aa91cc13b001148de1939235835e05a2422c569108a12c2919c5690dfe229c41e5231835e04f40b45193835e0c841a4839099bf0e141ba9192950f01dc03a8a86992b18b42c34c93992632541c84bbf99c2337c1c84a9987d6116a546ca8d00e62a625a9c7eb06e12cbe5a9807700ea2cba5a9cb5300e62efa917c1dd03ed488e9118370a45b06f40fb522b8c0e11827dfc2951f7d2ab638b871b155948a63a28848a3c307541564b758e2e1c6c5ba4773a3c21dca39fc73f1109485e2b48791113a20fa0add21702b51f0644e87c0908b20fc418c89d10611d0e3a188450ad1489e2b5845a904f211c413522586e2482c911c7e9114f22a4453522191221dca3c4c87b0f1134fe69f8d3d0721353e17790f89a9b0954192820a8faf35346a7839084ff09fc3c988870fad487e3188586a43b0c94141521b8b12161a90cc32504aa0e42087c1b1021d485e3cb83710e861fc290acd671aca0e42909cd531aae0e42908c5ad1f9133ae6738ceb072104560d884f70229483e0d88114833306b41a68198912f20ec44b520d8f6621ec3ac47df91521f7a381c7170a7a1c0a905c7170e05482644e8790a40f1c7430a920586e221a443587ee8b8f1c6438e85c6a40721ec4494829915220a242bc88f10ad48063d881cea3ff21342bf51fd81c21ed63da877590be1dd25e0c7250e421c7c61d85ef18712dee3908b7b178147ee2bc800923f3002c20c4809907620228fbc72f0f111cf639e87b8a3eb1ee41d691f38e7a202a396c72d072a200c1d6478782e204cc04387870eaf22443ab51d983720a5c8ec91d2a3e30e540dc87250e46167c2d083b303be0ea40e787d1901220ec3db47358fa21cd4399c733000147be392871f0c09206e43d881aa3db00dc8f5c3a30e531fdc39487278e4e00028f4c7f7111e1f328e9c1b923a5479e2d4857e8f5f1cf43d751e587120e0c14251ab800246ac0e34767911e1d9a0e9c1b903a51ec62bf87b1112221320e9c21703a5478e390871f0c6a46ee8dd86c4a3c322443e751df83720a5c8dfc57f237e09a28eec5750969476e0a980daa3b3074c8ebd1970f9d475614a8d20a3a70a5c134485190a215fa8e8c7cd239f223c3d251cda39246fc2bf51cb850219728e4c27504cd1d3e447874ea38f0e5c2d68730a38b466c40d51c384ee47062bf8267237f21448dec85f0fa11cbe43d872ea35b02b404a4b7b8e4a1c848d68b7aa3770e0c1bd82faa37320ec40e473187ce206c39891b78e5e00028dad19f103546ce8d08818a363223c3fb51af872e15fa8d6c7250e4217042e18bc4a34b074c5bed1a50f612dee5be85bd16f51ce62bf88530e6f1ce439b8000a3571e944478726a353054c02951a7875a200c8d2c72d0e571cac00051a3909a46864488802a33346646b9519f8e624676427857ea33721ec4275199884a35ea8cbc8910f6146560dc81d284c706ec1314265837609928c9c1bd0455) (q (ReplayFast.packedGroup 6 0x3026dec51907e536de390871f0a2e1b0a43ec85f10f9071e0db81c6912b217c44a4daf9b5e36f46db4d579aae085c6c151af8d9e04d26d7c42d085e36ba6dec4271b7909a60dd82689007224440183a9872a0ea26cfc3950726367a8d3c1c70f4b15fc92887a4a33f06dc9404c418e4a1c845f98c410d4e304a7eac5a910a1365e1ca83ad0bf2356668f8804909f16bc36791e70d6a480c4274d45872a47d48ca4d1f90f6217268cc5bd1741213642691e691271adc8cf88929a1f06ec8df4ce1a536493a618c1bb1b2d30366708d0f18620a646ac4c0998fe1c9438f8c090bde3032686c395234d33fe013809299c330c414b829b1a31336e3d881d099ab1bd42fd4ccf830e026242dc89110b5215642a857e99471abc355813497532e3c3538ba898ff17dc2f88bf298c3213c8d74c4b837248025ccc07500ee2cc2535cba10e4a1c8461285ed173216fc6134759965e29aa397c171010e000439787589887069c06782c7021130fe0098243008e4a7261dc6490caa161a61bc71d0492185a611c257018130760a7854f03412fd6246825f01852f1e19786ee953311ec54c4baf890615f230ac71d0c292dde0d880ed03412d9e24580c0964319643764aaf8e420b64328869e82db06bc0b64a7986361b7a442d2830ef521a607782d102d120562b684148fd713a42a5847d0af91ee61cc846f080d1e662b4928903091d8e18a87190472170c92087eb0ec51e0e0d580490a62058a3b2c1a7062e011c0b147638e3214ac31f86e08ec309d413e8fd48c1700048fb812e8ac30b2c272817d8ad21d84082416989da044a09ac60b0ec605f403787210e3e29145f9838f07061d9400780ad001229e42b081ab049611e40548b210eb605a491c8135027a22a408c8c1d16ce310c3cc83390a76060a3b2d2b507120e0c38f87210aea12d461f872318961d9438f8721071e0e242ba8117155e4ad425a8c3f0ec629141c18c7f1a06033c07c8b211a3e49a40b4476380161e0a305c7210e3e493c5908561a56a1c8438f857507120e0c25a8c3f0ac2034c3b144a78f7207420bed2b502fa129c66a417d82fa182c1e38783a56a1c8438f838f0aea0e241c1828b022e129c25a8bf5155e340c0688c3e8c17182c5f987210e3e308c23a8723189613840be83a5077a204c423888b256a1c541c483830516129c9478bf48c171c8438f8c23071e15e41c6800f018629e404e860a8ecb18f43b1c28517e9182e38f8721071e0e242ba8117155e4ad43918c4b17e6004c3b28c7f0f0631820bec60b02fa15e4390871f17ca162420c8d45186d182e390871f0c162c842bc838d071e05f4061876314f11d962728479049606ac00980ab077e1d943fa88148ec71c7c390838f071215d408b8aaf256a15e41e684b5184630fc00980cf18c1182e390871f148a182c004806100be336c5d7460b871e0e0c06581688ac34ad4390871f07120e0c681828b19c22fd413a8cee82fb1c8438f8723189605f495b817d1946158438f8721178e29e40d5800f0c16211c3b180a9015630ec434886b11121c8c6258715199e2ddc0148aaf09ca221261dc04117e61c8438f87150af2185430b8c3b0b6a4ae46cf4ccf83be010439287230e421c7c2bc838d070616842c48419042630dc0258bae8c171c7c3908bc714f205f42b08ca3001e1c8c6258bf30e2a1ef443686150bce182c0e481f116ee0b240f24bc782fa003c95a87210e3e1c8c625838f0af20e340608027004a01045bb8aaf059213945e38ccf187e336c5d78059164232bc18991e517e9336e38f8721186e4ad45f9872503f217042f18dcb1b4a1e0c67f4ccfa56a47725e3c7210e3e1c8c62584e500824ad42ba805d00b62ebc5908317178e32be067852d1b31158600792b50e421c7c3918c4b17e60e3c2bc8575071a15842af847908e229e461b80c1004e009402e805b00822ddc5578baf16420b2418b8d99019e2f1a651cbf30e421c7c124824b16ee009c53c4c3b8e421c7c2bc856f0bce10bc2308c3a8f074ad4390871f0aea12a45e3417d8e3e1c840be8aaf0e46312c61184e117e611d495a87250e2a0e241c185a703e2008c1458a7917ea092c162860b0bce1854434886b094e49ea305c5790ade0e341bd860a82fb05f406e87210e3e1c8c6258c2309c2003c38a81a90596041c3c188471116221634884a7a56a1c8438f8723189615d41c48383051612d45fa863d187d05f638f872125322abc611800f02fa1c8438f92b50aea0e241c1828b17ea129c68180d1178d05f638f872125322abc2b7837b071e06845b38c23001e4ad46a58d0d02fa32ba253c7210e3e15bc1bd838f03422d9c13e8cdb194605f60be81a50e421c7c3918c4b09c22fcc23a92b50e2a15d42b782cb09ae199c34788851116221c42388410f0615a408484a7178f12d461f460b88c208cc390871f18762fcc5e385f10e421c7c61d8725178e182c03b8ccea57f21b495ec8470ec54aee1258479014d4ad6390871f256a49dc5fa52b98802106461b52b785920b2c5bb8029155d4ad62c5826b24f94ace0fc806ca56318ac957c58b0b0d4a46299929118321b82956c1a90596139408292970d214a9e299831b0dc2057c60cc8a30f2f211c3cb4b1f8726494a584c62b0b0d1fae44d87ea959b306458f8b0902562b3260cd2a716a2047c60c439b836e) (ReplayFast.packedGroup 6 0xfe498b5357894213ec24f5355851a076a9a9c0530ea246da9a8c29703a14d3e0649030a69b0d3417d534b853607429a4c29b1de54d1e18e82faa68b0a6413453438a361b2a996c39726594d0631686590d914cfe14b8264a67b077c0e7533b89e6044a99cc2590c514cde0b780e6a66b11fc1d85333878e4b5a911d2230e014cc6304825f0129308e2438c22a65f12a491d532da36e4c1440d9218a3d347a41d1532b8c6a127c25b930ea6531b2c36183230de14c9e29083a2a64b002c018532385a61a7a98dd31b00cd4c8621f931f87820ec215ac39f24b6070a159c2b506ea0aca98ec1df18954c6e195820ca63308548ca531787ce13ec24f84a107454c561e083c5098615f2953c29b232a19c410a92a6a4330ecc90c4e0f852e383a989c5a30b3e0b7434f531183ea1a7a987c50f0af94c3636486f106e61c4a985c85710954c260f781d8a60f46c41cf53058e520e7a981c80907590a8e0f782a303b531861f2881b18c14c0623f8628a5ff20241d552fd843e4bee0f581d8a5f305240d7857ca5ef1a7c2d352f58c5a4aba979c29925b14bc61cf80510eaa1ffa977c2cb0fe54bb60f181c2a5d710941d652e985364652973d22101cd4b963d08370a5c7106c0b78098a5c31cfc45547e58f421f9296fc82d107d47161cb83f923894b76275869ea5b71f845a952d984ea099296bc0ad005d4b5614681df03b54b4e21383e523660eb2968c0f901ca1dd439952cf8e6e4b363e98264a59707740ec818d25930b3c15852c7a4ea1852960c2f725814b1631686cb0d921c1c3728390a58709dc13252c185f20e4295dc6b90b0d4ae6197816c9107220c44d86dca56f21043e652b5813a0142956c4271a194aae1db83aaa54f1bcc3065219a4320ec2952c28d03b94a6611381d8a5230cb4378528f84e649ea944c1df00614a0604e91b70ea2014293fc27524f709948e881c6a4cb47fc931c8790cdd49863a188ae8b8b1b3430785c4a4bb1f2c39d523b87f20e8a90cc41b07c9478613287738ee603928e1c3fd07c932be13487d5103d310e1fc839e987f109c1d64c1d8c262a3693a883e950f032c60e4a7984924aaa454c1a72475056e0d3815a913b06ec8e1489188ee30fa2b0c1a90ac1223e0d39290910f1c64930487b89be32ba439c52d254921c60d392a690d71c6492e485f950e2a3242cc4df1885214e38d92ac8f7314a43dc48478e3229e241dc71b24c5204e16a92188feb0b3c8f043a387260e8a348c71b0d211a3e38d868e8d171c6c3454161834e05820afc1a702bd05760d3815c82c7069c0b146ff8e2e1bfa380c7170e011bee38b86fa8dfb1c5c37e40a38356028a052c1ab01490e761c9839c87430e4c1d0439f87260e7a346c71b0d191b6e38c86da838706dc0e143ab872a0eaa0e2c1b7038907060db81c0815706ac05540a78356029a308c71d0c21185e38e8616821306a4084410583520412081c1a90205041e0d481068dbb1c6436e46e18e321b8236cc7190db11b7e38c86de87cb0e5c1f243e7872e0f9a1f1c39707c50f861cb83e087d30e5c1f446138e3a184a3e2c7f50f891f9e42388128f43211c3d040018fce00023eac7e70fa91de63f387788edf1f9c3b747558fce1d523a6c7e70e991e3641d878c8eef20ec3bb476d90761db23a9c83b0ea51d2e41d874a905b21ac416482590d620923e5c86b0f951f0e43587c2901f221c4074839913a20e2411c89d10451f8644e87e0906f22a441b484990be21ca3c5c85f0f151dae42f876a908721ec42c475190f61d423a4c8910e91210644788708aff214c2bf4569909215a241fc8430ad120f642085688fe320fc2b447ef907a15a21b8c7f106e11cee3f7837080031cec0004181834a06020c1c1a5030505fe0d2817e815306ac05451c983764722133c1bb04cd07460dc81d0839b06e40e641cf8372073a1d6c395075906160d2818488c716bc2314c3788ea30da5bbc54f16ed2a662a28a9896431c845904bc78e422f1a611c1b318452d9e0d98b6682d306c40b4524583564aea91fc71d24c948f60db924489df13bc91e522985aa48fa90ec483082531fe16a921c978331fc5e040c58366031205fc1b3017d02f60d980bc818706cc06140c1836603020b3c1af02cd05ae0d7816a834306b40d0419d835a0672314c7250c51045e0d88116822306c408841138362044a0ecc1bd03b11bc639086f083b706f40ed41dd837a07720ebc1bd03ad1c4e38f87128d3f1c8c34f419b835a066a0cfc1ad033d1c4638f87108e1f1c7c387470d8e3e1c32377c7210ddd1bb639086ec8dd71c843754bf583662fd2434c1b110d11fb60f283710fda1eee44387ba8fe70dc42b492290fe51fa63f48370a4a30dc43fa87f2a337061c0494dd5815a01a26e4c0c7030e053a6a3c0ad012521762d985ab2245118e2d4913288bb15fc8cd885c846b118c2b6845c845f08bc1bb82349a031c846ea8d471b92369c6e98d010d9e12a413e8beea49f0fe48e34dbb8b6216a46dd4be5a4fe2f9266ac5af19a9225e1ca88968f8f22a43e35241a3421e9a44bc1b9094d207635b88971039224e2d786f511254806248865aa3cf06ec8f351f7801649a28fad1a10f9d479e13a81c0a3cb1c8c38f8683051a35128eec7250e4615e42ba85a70b4216248fd83cc8e5f00ec39751bf871e15e41c680c30016))) (q (ReplayFast.packedGroup 6 0x10a49cd83af184910a62bc8301249610441c683830b7a0ebc1068a6a883f46d41f042c98af20c04925841114764e746c187250e46162c2d383b3174a2f5c2bc83012496104420f84291b761c941c6838907060dec1648d3f07f2283458f42c98af20c049258411072e36ec392871505922dbc5b983f917f51c560db871507f22c7a38ac5810e421c7c6d486cf1b5a124436142c9a4961c941c68383059230a42e1820d174d0b261cb87250e461c542958bfb07f230b45cb82c909ba31546af4bff8e7e20f25fdc1b71b522e5c31f85c3234d2e963928721026a17b49cd8c2e9477360c20d8ba306021c943908ba5026a17b451d83b10766368c2c58dc117f630f42548cfc97f70c046a18da3036e492c6c18dbb18412f5e2f68d18974b0c046a18da3249606dc9ce8d831b761c94391858b1b82169c1d98b1f0b860e4c0db885510961ebc8d881c70c7e0e825d1c3011b0646641c1838d2496083418085790ade11649ce87250e422e8c5d28c390b8210446134ba387060e34925820d060215e42b78459273a360c5d185c317ad2e8e1c1838d2496083418085790ade11649ce8d830e4a2e8c2de8bd7882229aa22ec45d19a92f164288bc3a37a09925dac3011af52e5e3928723185a18e46144b938e4a1c8c390838d070630cc61685bf041a2e725c6d24b24e1224e31d8892971748c40044b89826a1c943908bc517852a8e5f985bd026927b62c58dd68f6306e43d881d28603492c1808d7e8f0f0e5439c438f875a2e2c40043018b06492c2bc878702de0c0428c80cb150e052420c8061248d0c061c787871b6e0e0c1bd83011546364c69589ed0b1636224f6c3830e421b3c4f889ed109e047c91a8b06954736dc3d14893a39e071a3c3c7871a56224c6db838306f6146406592489127224c2c085750ade0dec0ce8519019649ac24f47879b6e224c1bd81190ade06746c9837b07060c0439087a3169e162c3678d88871f2a8c5c484fb071e2a1c20d88931b6e2e4c0378d83088e48ac10a87a31a2a34ac01d878697130e3c1f84a878a320fc21c7caa311261604391871f0aea15bc1fa83eb1712032c24f84a1071e01bc224844f171a135c6d38683051a2a1c0b783a325ce1fe2543c579249610642c18149172e053a1c7c57924962a8c1f580cb0832224c2c1838f0ade0dec0d08a8702922e5e030923897132a8c1f588931b6e1c8438f856f07060dec0ce83010f462e4c6c98d2b1a2a05c45c44b95a71a181c6c14b939b062a8c2278cb8971b34742278ca6971746c41d14b8996922d3c5a8c6a516a12a8e6db838306f636f41808dbd1b6e1e8c5518b8d112615bc1bd8dbd033a47bc92587250e3e15e42ba838d171235cc1188d6d01260fbc20c80ad079a31bc1db8b8b17fd2e269258b891afd2e466c99373235e36225c4caa3099236dc6c68d9324961c7c37a8bf3026a16fc9388b96954747bc6c148939b6e0e341c1837b0192224c8f78dbd09960c045c487a3154608c46c18b8d98122ed2551d1ef0b06160492587230e421c7c2bc8575071a0e241c1837b07de00248fd84192536015c1e68281012a08b42c591dd096a0754680868315462e2c63c85bf026a17b46054b8b97f617b46004b899b6e224c6de91ef0b160e0c1c6924b041a0dec18087250e461c8438f83890f460a0c5c58b9717222e4c5ca8b7f0bda374a449c0c90b06002426584cd019215d4935838306f636dc17e858124961c943918721071a0e2424f84fb0a320fac3d1858b0506083469d8893171a2dfc5c88b9317122e5431e85bd1b95224e1c1838d249608346cf87212756364c94d923500d646fc2278d01154630144498dcc95471c945f98c1115462f5c0688d04980b17042df8c0498f3492c6d98da5076e31e29dac02b0b2a00b29d9c20d00c94ec62d68c60a6ff1b5c3f94803884e200c9264c2189424dfa60fc7250e42307c2df8c20a63b4c7401753af837a161a932c29924c94eb633386fea75735fc69c820119214ea63638d92a74f492c2bc8410a74b05b40a34dc79b8e0fe46d64c1b85fa306a9d1c00b248d4e863198586a73f1bd4335539da49635fa985d30b0b954e6e1fc8d6ca733132c68a526f822600b2925d24b07661c94391926ea72f09f40e2524ba4960fd42c487250e4616840ef87210bbe07e46b69395856a34e2925c7250b12492a398c3970e614e4e2c68586a7230ea46b95373a6e6360a9c7d36f0c254e36392871f071a0dec116822b089e18126dbc6351b6d4e2e0b88086a7131c9438f84470c094e1e3d781c6a70b0fd41cf46b7912a1ada9c1c217039d4e0601d8736a6ff1fdc1d0537d935217b44d140f181e206729bdc89b0fe14de691f92bf24894dde0a3805501212f162f68bc4977306e48ce4bb5976a1c9438f8bb917794dd614a8d0ea56b00d495a5281806a4a029b9cd930dea36325dcc5ed1771341668486f51a0917a62f4857ea6e31e9c8cb81d09b5f2df40e84d579b5e355a401c8031031355e6ab91f0a6df49d4456536d881a0fba9b5d26707514c1e1d493071001374e31d8dd2a6d3180c3895367835620fc41e87410efe02a41b58108a6cb094c3144cc386ae067a660ccc1198615f29b1c6350a36032c24f53618766168a9afc09901260944062466f8d0a19ba952c21525494d7621283e48eab1d5440f535b8dba4d6644d8b52a62f) (q (ReplayFast.packedGroup 6 0x1c8c390838d0706017c2ba8a6b188a17041068bac94d74e742ba805f24961c94391838d070616f42e1820d175527b62a08347246515e61a387008aeb15e4925841100be4e749258b92883f29dc1d1405f9af64e742d689ed072e0b24392872300be18d46ce81bb0afe1ff42cf83b31b5a107c1cf405f80be0b2409dc0050b0d017e02f813b16e614248f1456f961e2d5c08e8c028a13032c28d8148886f2acc5958125165104ee5b987210e3e10dc363850902760022284c7210e3e1614361413b870604ec91a443787062e2c390871f07060dec2c286c5027e0bea02fc0dd13da1c8438f856f06f6067402f813702724ea2214c5850d8605143624141815a00b202fc14100be03742b7837b033a492c2bc84110852032c925872100122e344c5806d275510a62ba838901ba044c2bc924b0822017c390842915520b24390838d07120e0c1bd8437177e49dc93e8be319de09d468144378e420e241c180cd05022f8a214c57507120374089939d1af6492c3928721071a0e0c1fc842919ee002c63a80f9155617041068a968283017c06e856f06f606749ce89ed1af6492c39085790aea0e2449784111622107c1fc8429028200240898cf700162a1407c8c7480bf10dc18c831b16e22bac02f93a713da492c1c683830a12107c1068ad68a130b24391872107120e0c54a443781ba15bc1bd819d14d60b24391872107120e0c21b8b71274e2bac02f8509152b18b48e545098c6e2a5408c89ed083e2c3c29c85250dba226441b8508952b0b2439187210c5e480202fc0dd0ade0dec0ce8b6f274e4e744f687250e421c7c1c18ce1026e04e40b686c70016017c684841f190a03e455385bf15292bae06e856f06f60674390871f16e62bac09b81390d8d2bae9d39255273a1c941c4838305162bc42de8aea96e727b46c94b7181ba15bc1bd80cb03392dbe9ce87250e461c7c1c4837b00122e340de8585055a1a0c60689790b7e274a0a0c7210e3e050c0a086c6886f03742b7837b033a10dc9258579082a14cc08c939d13da0e341c1821316de1b74451879702c235ec01c939d0b5a0e5c69d873896df1c941c483830c6e18ec1458b6f1706170c5f04b6f8b7a16fc5c044378a66054406e856f06f6067408c8a6b13da01040b0878f0f2e20a445186dd0c6e18e431d80dd0ade0dec0d08893074a492c2bc8b8d082201bc392857507120e0c035808b096a0a2c5f38beb0a7a11ac2f6843696b305849228b1f8e821e52535c57924964e742088a6a81f703ec3f94a6b95462e824f6cd6d0e461c94164859f273a15e49258411076635ec2d983970e420fe453589ec94ef06dc3fb4a6b8e461c9416485a11af64e741fc86cf1b12077c1cb87210c5e4a7c32d826b0942467c69c4a61859613943478a138c2a49d44444a0d8372336a4f6ca1324a5224e4f68383071a492c106889303920b246bd87250e4615e41c4806f14d6168450681f7001e104438a842927562de45308ba1173608fc2f7847914eb185495f80a894d7224c10a8a6b0e3e224c0e4838d06f608b4392841b0c0929ae16491f11ae5283616487250e460e341c485a10b3e009c0fb49ed9126072416485790ade116c8f78d731aae32e2449c38d07120e0c1bd921305922f92253c1b90536129a40bc29504c90c0660b811d16390b2618082c91af51f5e01d938a810b1d5c042441fa496371c6e842c9883e35b42bc8301249610443eb8d7f0e4a1c7c16486070c0a205c005929b188e31bc44989ed0b7e2a9c53a80130022307c2ca8b6e93db1c7c39282c90c0a181c62385790602492c2088721155229dc0098011183e16545b8489398de0e0c1c6924b041a298454a801300224e5240bc8170b06491a40bc7d7249635fc40b8d2b1b2600fc2828d39036e471a3ebd24b273635fa20fd39d19220ff41bd871f0e4a0b24302841b0b021f5c1c18389071a1c8490a86c303764e742d684fb072e107a40bc71f0e4216048dd47d78852492c1c1838d04260c042bc84150e3e1c94164860508361c8c390838906f627b45068dd10fae327c2d6803904020f945cf8b9d1126205a506d24b07060e3410993ab0602492c2bc84150e4228345cf49ed93da16cc925871f0e4a0b24302841b0b16372c6a58da9193a00e410083e5102e473c8d881c3073e0ecc9464a0d8d9e35fa214c38d07120e0c1bd842907fa324c1fc8429a4963262164c4290b2a0b22214c301085235ea38ac00b1ba910a66c18383071a492c106939d0af20c04208858b1ada0fe453583b11b120fe41c1838d249608342bc830108220e5c16481df0e461c842148b9f173a283469c44298af20c042b7845f249610445d08383071a083416485810e461c8438f837b275610a42f787150b7e2dec116808f011a07545ac806b00d21a0c5fc8ce1000619a407a8aa901be3482535c5790ade11648cc8a6a885315e4180924b0822162c1c48383051610a251dd1cf0389283631d8639233d1e960db87a503891c563918721186616fc5ce44298e4a1c8c3908c2f185a18ec5f042c9a73a0b249cd939d141a0b242e08d8324960c046dd8d43036e162c6d18dc1072621543d7923d19f90b2621482c917461c8461a8715075e309a506c7210e4a10a41648c3917461c8c39283af0b4d1c5618093a688530b245d1939d1b060c0492587250e4615e42088bb50b4e) (ReplayFast.packedGroup 6 0x2c1e68a4d02692a7e0d981ad035e01ac1f58092953729b401d85191a5129ce1db813494db29b40d68379035e0e040658509173d29c6139826694db35dc01f8d2894cb1a4c32e4a558d9e4c2a526cd71076e31aa09ac577036606b40d781b1026a29545268a5d19ce033c0668a6d14ca12d432986590c6e29c453982cb09ca0c6c299849114de047c0b0879315271cfc3484a9183be1692545c77f254129fe2a08347030526ce1c3838107160de46754135826a339a47dc31b0db904d66b58d37191a002c63581b1035a26cc54581af14fe323409a811b00e20e1c1c08a9f07421fe43ff87490ede007406c8247062606fc5498063154a14c42398161163e029a09ac00300162a440d881af14fe23ec5d18a9b01a604d254dc387070206c454d4a91836223ec5d18c731a7a2a4417187370fa61c9c3a3801d03be078c6ad81db051a36541398262953f034c54dc28115352a460d881ad151606bc53f8147153e047469749b3991a002c0018bb115a231cc07c8d1b152226cc1398d94936706c40d680f5051a2e8c1c383811b2a0a044d992ce9523000c0d881ad15a232340058c7301f2346c07a8011176215dc2b8838703660e042bd8a911b2a0a041398b3516d201c40ea809119812b8e2c586930b492b460018c8d00162b440088c6a95a32ec41c381ad035e0e2c0d88b25157a2b440fb8ae303aa03d457a80df1a252b8e0d781ad157a2ec41c381b3070202445718073197a0a041398ae897630e1c0d981ad035e0e2c0d88c6501f2004468580f517622af456881f703aa02446558ae2976306c40d68c6501f2342c07a8011070e06cc1c580cd19c22da459a81f703aa02445d88cab80e632aa670c38707020a0266dc73504d12db68d891cf074203440e24b25819e03345354a9180060e1c0d681af071606c46ad8c731a7a07dc67981e315a22c94548811b019e34bc5b68491029130b60f68c2d006530862408c209973160419283290bc9329e1c98736894f0e4c1db84a69947061c06393a4993f0f1c1d842119da605c47cd420f841e0dfc1084c9d87f64bc264cc031005613a42458304992316c49ae4c85849611e430a4c7986ae15542ff87128fbb0b2c27281070fba02a263ac2cb0d1931be2aa81a098ab47fc43c8670988f0e4c1cb9166833306641a684c7033d31161aa854d18831a043894b2186522c8261ec44907dd30e622783ee986b12a41d080d918671dbc3ff4c2f854e0772616c2d103b530966128c2d085a10bc8a64c2da2aa109c8a74c2986b615540cf4c27876e4c1a612cf531e9a10947a74c2184a202340604c1f86b22f0260dc6c718231b2c31686f0981b1544605c3550e1d30261d88bbb8a862eea602c54f198530069bd86dc97f7089c0ee41d783be075a3e1c7c30fc52fe623d845e97e7008c08b4be5836e06ec84b4be38aa21c425f0c74d0ffd2f5e1db839e978315449b44bbf81f200725dec1f103b12eee2748724976b0c8409f9234975f0d4c0798bad8a9e06825d5c5530aaa18325d3c255063e0c0a5d2c4a907412e8e0dd8d64974334940a98ce2973f0bf40a34b9d8a9e066a5cdc0e7075a1de63bc880a972f139c5cac54b06092e4e8d083aa87d316cc28283e8972306e414a8dae8e2b02b40058715171b019c195923497171814046860697134c8c33b921a970719f499145658aba158c2b286a706764d6a5c0c33505722d4a5bdc7c104092de6162863b0d192dce2a683550d021c3a5b8c32d0bb61bba5b7c25f01892cae27c8112965316542c34af18dde2bae97a86f09567002c0b64aab8c96161a554c5830b412a9e28b83f09547186454a8a9786b2181254ac6190c112a16036806704ae030a53bc6190bc107be0f782a503b5017e02f93149463017c96249f180be4be2409c05f26551fae02f930e8e53017c960472580be2eba391c05f0fd515f602f88128723017c8c9430580be15f2181c05f07210a26181837306090a1e144837d050d04d639483a080bf017c6db8134859346f48e44135a49635fc69d82c900be04d49c48d9e8593364c2d582c90e4a1c8c2cf83b323fe468402f813523de106c9c493908f47106c1f9472187ea106c1f74135826a18cc9258d7f026a18bc5c8471f86022d8a1cdc11f160d0e3601a8736826b492c09a8d7e87132eec5de86a5176d0dee3fe8874826b04d41bd4383a6de18521bdc05f05921c9438f8587037a2e5209acd930f4604d436786a517e62a8c2df82c90e4a1c8c3908d890cb619742cf84a104d60ecc6b68393073634e209acd930f46328c392872107060dec09a83890bde306a1c4c5e7026a4dcc16487250e460e341bd8a31045a27c420d83890b3d28c62f3813514624dca1c4c5e7071a0e241c1837b045a484c4f891e5075e35ca518cd930f46328c16487250e461c8438f838306f61a0c17e8bbb03aa16824f8cbc117111e8e2f38d930e461c7c1c6838907060dec17e8a770d9e04d49b992150d0606ec4f887a3146206ec6c985ab00be21542bf873d10122a1428c8c40950b0a3409a82c90e4a1c8c1c6838907060dec2f785ed0b42167c0ef83b3039a0ea49098d7303aa0ebc5c44a3180be1c8428c8a3093e31b3c39089f1109d29de1c182c90e461c841c491cb1b1129ae1d0925b0389224e1c9873880bf224c02f93988aeb25bc4b585bf12b1017e9ce924b0e4a)))) (q (q (ReplayFast.packedGroup 6 0x92c5988b5f0c52166c2f386010bfe2d545ad8acd183611dc29e86ef0e022ea493047838dba2d8a1cec285023a06b41ce8b39151e06cc52f81a318220c34950877f06e24af46ce8b550b362d7c3cb9251106a22944a6812117460e046d186f10c6e19645ae852d09610e760d18285023a304418692a10efe2a3c066839d021112c60678783260a12c26d1c285023a0a7c0d681af07020e2c5d48b63108e367e2df820d086d367600984771b2b04246c9c153015530460d6871d0e362d7c2cc8b60873b06b4142811d12960e041ce871915e22d8a1cec285035a04744a68ba3151e06cc52f812100021ffc0098b55019a252c186829f034606bc1b887970f0615bc608839d1b5616562ca8d8d8c6a161a608c57b0a5a058c58ec04108311b56008824715160422142c1af050a1b5458e4b1b98221bba36ac1af07021bbc378892725e90e262b88379256234e2142c1ad035e2b1419c81b314b22a3c2bd86cd061e0e2458d82cb09ca1b543638285048608f41258adb15ca2c642ff9338850b13941658719035e0e1c0d1838124a2223434886370c760a145774d7f8c621b2236ac1af035a0a7c2b883791b9e35fc3878acd035a06bc56285410e3206cc52c81a31b1a2c64125847924a21fcc44686d50d2136360d681af158a150438c81b314b2068c2bd838b0c52179c38088ab115e22c439f92510d2208f436a8ae50e8618042368b129aff1c640d781b314b20a7c0d681a30af6199c3478881111a229c9288243047a092c56d8ae516324ce42ff85e70dfa2b321c4c6cd151e0e243638d7e9b13194c58a4d7f853e373c0d781b314b206b46bf8b190b7a16fc2b78adb1b06320c0098011161616745694d83836615ec0d88d830b3a47e40154d8383660e041c581b124e600b26bfc1af036629640d885990b2e2b4c6bdc0330022320a1c4c6cd0aee15c41c383790cf21c3c34f862d0d910a7e2b883790d420e243878679053d1b4e0d681af1af50a7e1c483810d421bbc0d681af053e1b4c6bdc12b024a1aac56546d38d4215c41bc870f0cce1c440d981af15be1b4c53e811f14a611e42368b030bfa2bf2369c6d3111135ce0d981ad14b6092c5a54adf835a06bc5a6811f16090e6e0d681af073529f60d981ad14b611e42368b4b0bfa2d12444c1ad035e06c453e811f15111b4e281850103461a8a1d3d24502a60412174c1b3034606bc0d88b01163a2c6c52c8a8316320ba4176871905961394125847924a22234437868d0d9e184a14fc6a10ae20de41c4870f0cce1c441c086ef035a06bc1d382ef05d20bb4369829f0fb32c6c08e8b60853f2a3c33381b3034606bc38d82cb09ca1a3c4408889111a1f6493a92511ae61a8c6bd811d0a7e05d452c8b13053e08f4301868115bd35ee2f381b3035a297c642823d16be17fc5984d738bce06cc0d68d73023a297c642846d16be17f45ad4d738bce06cc0d78a59190a11b458c85fd16251b4e1c086a10dde06b40d78ba9163a1b4c6be4ba9823a14cc5b14a8f835a06bc0d88a8f023a2a0a351c71b059613945ff868e874f179c0d981ad034606bc0d88b4914d2305c5808aa1182a1c6429982cb09ca1a3c444888b24ea321460985fd180e14fc236874287130e0435086ef036606b40d181af0af606c456687171aae352c5a48a69182e2c0455085410a6635cc1d382430496091c11e8ba918262dac1c493390b32166c3008c1517fa301c272801308ee01d441f93670e82054c05243a7835e2c041c086a10dde305c299831b035a2d242a0834703622a840d98a690e2e068c6bd837124a222346bf8c13074e30542cb8bfd08ee138c3f943a7835e2c041c086a10dde305c29986a3035a2d242a081b1154206cc53489e70e2e2e8c0d184e50e861a4423b846d0d9e2ff41d38c07075e36c26bfc1a324a221bc0d98c8514d135ee0d68b490a8206c455081b314d21c5c0d182c705962dac60a8599182611e42ce861517fa21b427187429ae70e0435086ef035a06bc5668d571a962c0460b831b169215041a381b314d21c5c2bd838b0bce18a460985ef049611e41c481b1154206cc53481ad1692068c1c58379045a08c40378d5b17ee07545b58011058e35b60548d5f8e821cea6adc0df057a4b940c24d57835a06bc35786a70e3d352e0d681af0d4a0e6e1cd8b4e9a8706f40ed85870b261a0a40ec5b1007e0bbc28283e90dea207269fcd2110160ea269ec4e7060934ee1c58381035e06cc9d9421184223e3a3c4c789026134e697a870e9a5f03cc2a7819c9a57030499280c29a4b00ec0004d2183720002155c2ab17f534760db923d04fa15fc2dcc5b90c8d346e19282809a3318ac9c94d15865a342e126820a9a1318c43654d0587e211ec1f94d0388122a1a680c62d0dc61b2267ecb7709da03b41ba811299ef1ccc3b591bd01b604941334cf3841e25fa677c00323e533ae2aa870e99c700fc21292eb23660fa25cbc47b0c6a2e5c24f4ce18b52212a20fc393083d33062a283f08fcb0ce417a87e5030532ae001806698e708040e14bb1845a02425cfc7050c092da61c0837905f92cd61d98a90964b15ec2c3858908312bd60d981ad01252ba60d981ad0892024a568c3b300592a9636784a904fa191a54fc1e305692a6e54d8cb514da15dc0d981af070215ec1c585191a5200dc6468d6b153e08342068067187a) (q (ReplayFast.packedGroup 6 0x25c49f817b035e12c434381230d1314e46288acc871306b404b893f035e0e0438b8719159a2d3c1c486f08d0f06b404b893f035e05ec44484e31682314456686870b2e35cc0d68b4b096206cc52d838b06f216745918011058e02ac3af92bd0f7621b40f286150392179c2f7822d16591a1e0d681b314b606bc55d857b0082012420c8b42896306b40d98a5b042711e423b8b4b0b2e2d02091c17b035a06bc04b8abb0a4e06cc52d888903461d0c3f885691146482441891a30f0a048c5a585990b2e2c8c5a08247058e3672091c17b035a06bc04b8abb0246149c0d98a5b11120a7c1c0857b0496084c31b86f10736211c2de8b43050a2ccc58e91d4850b0e1c1c0828a842706b40d98a5b035e2aec4a08ba3070223ec5a786f10c9e19445a38b3305860c4c6ce84b0812f0e0404b8b1b036606bc0bd811f14a60a145818479049606b404b8acd0e2e084c29d8889053e068c1cd86c70a4a373c2df85bd15aa2bec3438adf059613943f987430dae222c3484687836606bc5298d831906004c0088af90b3a2b3a1cec3830e010a160d681af012e2b3438b8213036605ec08f8a53123614ec444829f0af60e2c0d886290bce1584380839b0d8e22ac45788b10a4a373c39f828515be16642cb8d7b159d0a160d981af14a6068c16584e50d221d0c36b846d24a22bf411e860115c1025e10981b3035e05ec08f8a53123614ec14f8577070e06b40d1857b07160a1458186291b4617f42b08ae115fa025c1ce839b047a01cc2368cc919b21c6438292f519ae1a7c6688adf0d0e1a249bf4285835e05ec08f891b13da0a146288ade850b179c0d981af023e294c23c824b0e3a14ec44481a309ca0e7414249ed82f6047c2b883790e26199c4f68adf073a05ec44484e5059606cc0d7811f14a611e4125871d042614ec0d1838107161fcc3a1888b0d1a18dc378820d15b927b60d7811f123631421cec1af12360e042928521160e2bfc180cc3b0de10a163a1886d0c29084e0d981af02f6047c529891d123604a4444829f174606b41b1834702ee05cc1a1833f159a2b845798da30cf62c0c56f84790fba004439b8acf0f6e07540e68da51ac21c146d4417b835a06bc1428b4902f6304c109834706862b346d18bb6842706bc1428b01035a2d244f2857b071605ec60986290ac20c0418d85330bce06c45508213182a1394165839d036629a414f81a313da2b342a08701115e22c43a1925108da08f46038601176d27b62bd838b0c5206cc53481ad1692068c6d185fd176e301c11e853f08da1fca2bcc5410af1220e44186908ac30e04578417b83620a145508213182a1394165839d035e2c040d98a69035a2d240d1838107160e9c18086f102f6055418b820d171d05ee4f281ad169206bc1a38389159905560bd847904961fcc1b8815502b24af494a924502e204120bdc24b02f50e9e12584e505960c6c2b0817b82f605e40ba8371257a4a541d34561863614cc23c824b09ca0b2c3f9856902ee05cc8d1924502a61582109c39d050a27940d88aa1035e2c040d98a69035a2d2414f8577070e068c1c08da704260b1c15e82c316d62fdc5ea85990cf6304c56684790a822bac378869f0b3a0c043338bfd0a66138c4f64aeb83622a840d78b01035a2d240d186370ca6194460783010a5a137c600439d850a27940d68b49053e06bc1c0871918b22bac1804213850a36b46d3839d03622a840d78b01036629a40d68b49053e068c1c0838b06e22d4c95e92951ada226c5fe8d9316d6004442c8c0f16c21bc418085970a66211c60984790b7e02ac5c780410425364e1428dad1b4e0e746c94dad93ca06b45a481af068e0cfc566867b17ed369e0d78285160206b45a4838106260c6c5ea8da70601364e0d88aa1035e2c040d98a6903460dc46b6859d17f935b694a92bd09c636725b0c6370c9e0c0429986dc873b06cc534824704962dac2cc8c12850b0a7c0d981ad034606bc5478285023a0c3452f894b073a15642b1855d09be138c2728b5d16aa2d846088c51159a1e0c69c9251048e092c593859b16bd34e60d682c70b3a2c9a3c1c577070e06b445888a50dfe199c34f86370c9e1e0a628c5770ae20e1c1bc86791a721a7a608c1ad129606bc19a833b167e2e6633d8acc873b06b4142811d129606cc52f830d151e0a7c1c381a3035e0e041ce8b270022091c1638c11159a2e645af871d08f21b5419a8b3f0cf62d84628929d015603343af8b390e7e1a4431b828a98a306b40d78381071601040238213086d1b56163824700220dc436a92bd1b252e660d981ad14be068c2bd838b0c5217f46d18b5b012e2cc42368b99066e31446b64c11951e0b1c0d981ad023a297c1238011061a068c2bd838b0e2e0cec36a925106e2054c45892bd0156156c23c870116be179c314439d835a0a1408e8a8f053e30441ce82bd05960b0c59f8b61167216645af867d0df1369e32886f08df306b40d7811d129619ec56681b314be11e4186857703462abc9918ba916c61b1c31b8dd90dba228445192750e861be4642467b8aee15c41bc867b1a724c8a1cec285023a06b414f81af073a0cdc19a833b16622cfc56681d51b4a369c6d4c38706f20aba6d3c7051b2136961c583790459368e2bd838b0bfe18a21cec285023a30440d981ad14be0a7c0d181af070215ec1c5839d047a) (ReplayFast.packedGroup 6 0xe040e0871f0f2a091c1258b6b182616643ec863b13cd1e560e0871f0a6606cc53481ad1692025c2da85710af60a1460985d3180611cc02487950e822094053840500de01cc03a83cf176e301c300845e8f2b06cc534809703821c7c1428c130ba6300c02481b115420e1c1c0879523aa279e1458bd4850b14cc38c8157036629a40d88aa1035a2d244f2814b012e16d40d181af074e11e43ec8dad247e21b44379275257a49445a782bd16d62bc42ce867b17fa2b342718541107d07060ab81b314d206c455080970ba2176c6098c03009214c40e0879502c60a140668bd4838306cc53484790496025c2da85710af61d044129275248a1014309806f085a0f3c2f3845f180d055e0a581ad1692046c0d98a6903622a8404b8369062e055c189831b171e2f5460b85d11826279c00881c116d618dc63f49e7836629a423c80970b6a192e05592bd10da185a0e0cbd5036629a40d88aa113ca279c5d1801100262dac5fe87370f5a0704594864b1a912c26370847326f52ade125847925512a360d781b314b22c040a580970486092c56d85d1163119260d881af150619243258b1515de034467648358ae20de4584870e8f0b173c6a546d988f22a3491f40a1835a06bc0a580971a022adc257811f127e2c7456685390e2e06cc52d8527111218dc0d1864f0ca22d1c59984df019e0b0c05044af82962adc44480971a0218dc2da81b3035a068c0d7891b14a62aec58e853b159a1c5c36c864f0ca22bfc573852109be0b0c06880a19a0e141467d84af0caa20d44188c870f0a1fc405081088db306b40d78abb068e14ec0d98a53111206c41cd8d4b0a4a1b6444c88a1114e49d437f87010cce179c91f8b030b32165c5968ace956f025c6808637029616d40d981ad035e06c4092812b14a2243453d8b1d159a1abc29c833b156e2b2c18786db1132228445392750dfe1c0433385e7247e2b1c2cc8597165a2ac255bc1ad036206bc53d864f0ca22b0c55b80d11a0d2c660d681af163204745af4a6f835a06bc0a5857106f21c3c5668a8f012e06cc0d886190b32165c0198b51163e004400b8a6e96a306b40d78ad3023a2c9a59ecb0916792d3e00882c70156055c9284b3d836629a40d88aa1012e18642cc859716d62cb60198011163f320c64086f518f52c762b883791a321c3a3ecc14b0fb2305238fc14b035a06bc38f4b1b86761bfa583d1d703a12bce8ed87670e4d1f660d681af0fb12bc60a581ad035e2fdc59e811f15e52bae04b86c90d9606f42eac5d525752ae636486c70c622f02555c5890c32486c52a86b90bb9295630c860693db113c1f949418cd235123ddc24b0c251b7660c81608d0f092c23c8c1c8cff139497746578dea19c232ac40d07e1164658f80aa826b0f3409a45658b161a4c2cf45618b161a4c2d04389858621ea180c5ab14a90a7e10a809082f705ec35586a716c905ee5a88b48829706b40d7814b1a51025e0d681af029634a40d981ad035e0a7c0bd8097025604945288389158e092c23c85610aca179c1808acd06760e72180c5650bce15840d7817b012e04ac0d981ad024a29441c48ac708f21c7448681a307021934642886d0e8614942908acb06022b0a2b2c561035e05ec04b812b036606b40928a5107122b1c23c824b0e3a06c453d890d053e15dc1c383810aca1bc45658525061e1954566833b0cae138c2728abd15921a7c2c886750b0d195e0d681b1035e29ec2bb81a30fde1fcc45382bd05961bfc55c8ac90cce4c8a32ac1af02f6025c09581ad024a0e043788acb061e14942b081b314a20e2456384790e3a0a7c0d1838b0c9a1fc444d8d9f0dbd19360d781ad036229ec48684e518a22b222b2c561035e05ec04b812b036606b40928a5107122b1c23c824b0e3a06c453d890d053e068c31b864d1596149418786dd11461d0c26f84e515862b243298c51156e2b3416185648c9b0e043778561035e05ec04b812b035a04941c48ac7183606bc0d683810dde18b40d98a5108f206c453d890d0ae2068c1bc87130cce161c61d864d15862b2429086a28ac305ec04b812b035e06b409281b114f624342b8838106f214e456685610e261c44340867f1572161c36486f10caa195c5618ab701a209846764561835e05ec04b8125025606b448683810ac20c3c1848acb156e1bc432b8aaa8ac3025c0bd812b024a06b40d78539159a14dc5608603156a0cdc2f381b114f624346288ac9059606cc5288389158e11e412581a3240d0e260bd8097024a04ac0d681af0af60e2c31483890a7214dc56685fd15810e260bd8097025604943438389035a06bc486857b071618a42b08acb061e149438c81b314a206c453d829f0aee0e1c0d1874311461b7431b87bb157a004c4a08ac90b321a7c0198c830e0a1b1a4a0c637035a06bc2bb8639096a2b0a3ddc637035a06bc486856115960e1c1c08597159218ec36bc28b156d1a1e0d681b1035e29ec27184e5157a165c5644389812e06b40bd812b024a06bc486857b071618a42b08acb061e1c642f381b314a206c453d829f0346156c236847715822af41c486010b2e2b3455a8ac9067608f41659222896316b439c41238f0a468c6ca4097812e06b40bd888902462b7c27282cb035e2aec293893f053e15841cd831b110618dc31d828516650e262bd838b0bfa18a2091c389035a))) (q (ReplayFast.packedGroup 6 0xba417682851602025c2da85e70c0215e49c78b1886c306bc0d6814b0e3e0ba4297856f01462b140d98a590ae20de41b08b1306da01cc572860317823694388863115d50db605181af06c22c4c38f82e90a562c540d6814b0a5e15bc2ab8b01061e1c641428ac5067206c454181b314b2249c0d18d5b15ee19ec3ec82cb0e761d04054800f00262c2c1d784ee86c306bc051871f05d214ac58a81ad029614bc2b7855716020c3c38c8285158a0ce40d88a830366296449381a300ea356c57b867b0fb20b2c39d8741105a02a4053800f00260104585921d09de0f3c1d2843285db1c7c0d681af01462c04493814b012e15c41bc86a10d4e1b44566870f1a32361a174c1af01462c0438f830f0e320a140d68ac5067206c454181b314b2249c0a581a305da1a9c5668157162601d429f8d5b0cfe2bdc33d87d882af1a842b88379035a06bc0a5871f01462c043538acd0e1e199c38885e7124e025c0ab82e90ce6486a176c1af01462c041878719050a06b4562833903622a0c493814b012e16d42bb838703461b7c44c88a3114a229c92882bd05960b0c57b87d915de19ec56685410dfe1d0c33384df1b121a7a142c1af01462c040d68ac5067206c454181b314b2052c04b85b50346159c2af847308f211b42b78b191626174c2e7871f15ba055c36f88a524a20b1c1658ad302f716643ec4157829615c40d681af06f21a843538155959a17f438840a38296025c2da8ba3036606b40aa8a8f023a297c4a6817b050a055c1b082ed066e30443ec84e506da1c7c5d48847113e2284452877f0e820e9c0848123020e054c236872f01450e9e0a58155023a06b40d98a5f151e05ec142815706c2025c2da82ed06da2ea438f8847114635b45aa88a124ea0044593859b247e2c621b6c14b02aa2a3c08e817b050a055c60887d909ca06b40d7833b159a0cdc59881b314be0c3404b85b50ae2068c2bd836d163211e41d384370bb62d5c02485310aba21b495e88270e86029c202842b00de0f3c5ad860308bd15760d981ad14be11e430b455983aa08b21d3c479008e08143e088650c2d0db60d681b314be06bc2e785d116ae01ac0248c8c850b06cc0d6814b02aa047452f8097035e1c7438c8b1916c6173c2e88b5700d60124627417b836606b40a58155023a297c04b8571035e0de4121823d049610dc5988b190ba205ec2ff81c18e2235fc389417b836606b40a58155023a297c1258b19012e06bc12184370ba21c7c363817b1b21055e0d6814b02aa04744a5830d151e068c0d7838102ae15642ae84df09ca138c5ae87d916aa314469c8acd24a21e0c3508d570c9e1bb20abc1ad0296055408e894b151e06bc0ab82bd05960b0c59f87d9167219ec56681590d8e355c33e8a6f0df22c620acc57707022abc3288d090dd9055e0d981ad0296055408e8a5f061a2a3c04b85b5034606bc39d8b5306e249d46b681570daa05640e087f3175214c42b785cf156e2c620e0c14b02aa04740d68b2716aa025c2da81c10c26166c58c41c180de06b40a58155023a15c42bd85e708622d6c1d7846082b3068c0aa830d16a6055c92888a50e7649d43a081b3035a052c08e8a5f012e16d42b881af06f205640538557008e012421b856f0bb6174c38f8b190dbe1eec350817b0bce1c420abc1b3035a052c0aa811d14be0c3404b85b5035e11cc23c856f1632174c21b804716f505560a58097036606b40d181af036227945a48aa114d2055c0e0828506da1f6438d84e5074e16346808835159a0d1c0aa85631825056639d87f30e82056405343a783622a841b687d909ca1c6c1428157036629a40d68b4913ca052c0d181af0702165460983a7049611e40aa8c17068e05dc0b986ed159a1f7435c801100262dac5948bfc8b2b06b45a489e50296025c2b881af06f216541a38343159a2edc2ff87958e221c4c318921a8b2b06c4550836d0fb2139414281c102ae06cc53480970346158e38d85b5110e1a4460b888d0ba249441218b8e86db0a140e08157036629a40d88aa10296025c2da81a31b5a0db462b8ab7182616642cb8b6b0066004463e436d829636b414281c102ae06cc53481b1154206b45a489e5012e16d40d181af0b1a340441a8acd0e2e0db4609824b02aa49442ae84df114a303c370864f182d0db60d681af0296025c2c689e51a0220d459e8acc850b07040ab81b314d206c455081ad169227940a580970b6a068c0d7836d057a0b2c1618af10fb22f5433d8acd0a820a1432886530e3e303c29984df019e1b8444788a3008e01243a18b8f0ade11e42e98c12850b06c455082cb0fb20af457889e5012e15dc5c441c183622a844f280970aee18dc0e082bd05962bc45c487d8838318dc0d88aa10aee07040678794838306cc53481c1171e090c0ab81b11542052c0d182850ac6157427287650fb21e5c6d68370850b0e0431b8285182e1bb40d98a6903822e3c023824303622a844f2889117fa279c2af929d002216545b549e7836629a40d88aa103822e3c4488bfd008e090c0ab81ad1692052c0d187651b321e4c3cb80110efe2dac082859d02e61f6438d8370850b0a144f387d8963f15dc25a4285836629a40e08b8f04860a14609871902ae06c4550814b034636b42cc859716d62ff41638d6d06e1279e31b85770c721e5625a8c0e838318dc0d98a69070e) (q (ReplayFast.packedGroup 6 0x2a245a680a10b3a16645a08213169635cc271871d247e21b46b68743057a14e45cc8af08143028c0a58053023e06b40928b4d03622a2449f81b314b6149c04b85b5035e2c8c00881590c6e1634680883501422b341cd8d4b06361b8444f877f10b22d1c3298b33019a341a0acc14b0146014c09281b1035a047c54481b314b600441238b4d127e15dc1c3869f04260564055804100922d0c33a8b2482b306b40d98a5b0aee06c454480110ebe1dfc42c8157896a2d1a029c0a30296025c2da81b3035e05ec257815902ae014c4448a5302ee079c23c84771606165c57c41e7836606bc5298acf0022091c11980a882ef06cc0d78a53159e004412382c7035a2aec1c385b503460e04037817100ea05dc57e828516061c7491f8ab710da21bc94a87bf0206079c13d828b85162b9a142c571036615ec0d885970c3200cc23084d518c508ce0d981af14a62b3c0088247035a2aec29d8577034606c495e91a310da185c581859700662be462684e30ad2148425a8afe80a70e1c05184af02b2199c0a58097036606b40d78381036204ac528890d14f60a1455882c7048e00440298ac70b2e18640198abd18f631f4271847705ca1ef40f381e5046602a43af877f021209f436b4233839206b40d7838b06f201bc10b823315690b960d781b3035a294423b81b114f6138c2b8857b257a1f9c05483bd00de0e9421784611581014e0d681b1035e052c051812b14f606cc5288011048e0b1c487812d012e16d45d181a30e3a11e491f886310da21bc45392bd0f7e02ac0f38733236e1dac3a880530c9a2b343578b1a80a74a5416387430212148c29091db037e014a0abc14b014605ec04b85b5035a06bc0ab859d05d204ac48682e485d32e8c0d981ad034606bc4448a53123a2aec5818af9025214ec38e8479247e138c009886d0fce1d0c1df85230a4247aa172c0a30296025c2da8ba3036606b40d181af036204b40958a51121e29ec5638abd0e3a11e491f84e3002621b493a87e7077e00043ff8285107e148c99342858146052c0d681af0d1105ee0d681af15be04ac5644159814615dc1c384af0d3d055e0d781570b322c120abc0a3029606b40d7812b0b322b22051c14b036606bc0518b0114b20564123824b15a62c640bd80a302b2052c0d78b01036629641258b19050a091c569823d15ca0dac0d68ac503622a0c1bc84e502ae041c06e80df0fea2bda0abc0a302b22a3438f81af036629641218adb012e052c580824b1632174c587852f08e60da41b781ad158a16d40d1877d0efe226c41e86df0a7e055c589417982e205e49438106850b06bc0d98a59048e2b4c0d88a830026166c5854159835a06bc0518ac503622a0c0d98a591602249c0a5838707020ba41b0806f02e201cc03a8ae5162613bc176836705ca0c2457781590fb2139414281070022004c5698b0b051619245944285812e06bc05182e916020bb40a5830b15b6174458c82850b6a1e0493a861685db06b40d7814b01460ba41b0806f158a06cc52c807315ca01d458984ef159a1c5c1b6817902e22c0419c81b1150615dc1c381a3074e15743ec82ed0fd24a84453877f0dfe041c33384df0d3e193c58a455d89ca0b2c62444ef87160de43018230874f0db40d780a3035a2b140d98a5906c201cc572814b02f201bc1748b01067206c45418927034600440098ad3161616743ec871b05961fa495088a70e7e0e9c2ae84ef159915760d7838b06f21bfc38086690bce2bdc0ea823286db06bc05181ad158a052c1748b01024e24a4493809717460e041b6436185d206bc0518b01029606b456281271252249c04b8ba307020d841b6c6a10dda163441a8acd0d5a1ce21b0c1af01462c040a581ad158a049c0d88a83036629644948ba306c2004439b87ad06da0c2c0e18d3686db06c40d780a315060ba40d98a5906c200445698013161616743ec82cb0e362c040d68ac50672249c0d1837125421e8439f83a706da13be35c8b2886db06bc0518b01035a2b1419c81b11506052c1c381a306f22b346848541030a356c06e836c874f06c40d780a315062b4c585859d0fb20b2c27283810dda18dc348436185d20a140d780a3160206b456283390366296404b8577070e068c05492bd06c20e9c3ec869f05da2abc6808aef18b20c241b843a7835e06cc0518a59050a06b456281b115060e1c1bc87dd01ba037c1b6c2b115ed0d860d781b30146296414280a90eb6229c95e8b01035a2b1419c81b11506052c33383610fb21f7406f817515ee1bfc3408acc86c30ba40d780a3160206b45628339124e025c0d182ed06c20dc4185830915b62bbc2eb81590ce6161a1b0c1af01462c04493814b012e06b438e871718b22c6456686b90b9a161a176c1b1035e028c5418927057a0b0c57b8aef0cf60562174c285035e028c580814b035a2b1409383390366296438f82e90aae14bc1768361159a1b1c1b684ef01521d6c1d388a7275913be0d881af150606cc52c89291746004c215d3051b550e9e17482ed035e028c580871f061e1c640d68ac5067206c454180970b6a15dc1c381a30eba4af444d83710db60b2c31b869f0fb10db61b086c7035a06bc0a582e905da028c56281b314b215c42bd806f02e201d46918b1306da132c230436d814606bc0d68ac50366296403a8b1300e62b940a58361159a) (ReplayFast.packedGroup 6 0x1b7c4509275038206bc0d981ad14a2179c2fe87bb158d048e0d681af0296055456680a3014204ac0928097121a06cc52881230d7217542c38abf0bae10dc035804b1919048e1c0812282af06b40d78125025624341c086a10da6048e58e86ec80a706b40d7814b02aa2b3402980a3014204940d8812b14f613940d98a510e36025c2da857103460de40ab835f066e2ad40bc812315961b7c451874308f211b45638ac10bfe2ae43884123812e014c38d814b01460284092812b035a06c40d78a7b09ca055c1af8155159a05e40bb87c506c606cc52885b50346048c41f927502b22afc0bd84370ba248fc563417b809608120acc5b5035a06bc2e78159158d05e60d681af121a0e0429285230a422b2c55f8ac30baa30ec3764159835e06cc0d6923f14a1055e0d681af0296055456680530146028409281b1025629ec272890d0366294438d80970b6a15c41bc815710de056421b830b048605dc2af85250a462b2c55f85cf158e184c2f385d50e2105de45285b5035a068c0d785690dbe048c5654159835e06cc0d68a51034605642b4847308f22afc2e98ac682b306b40d7817682af014c0a580a3014204940d681b1035e04ac53d82cb0366294438d80970346056421b815702ef14942918acb0bb62afa0abc14b035e06b405180a10256068c029871b024a06cc52881b114f60b2c0ac843702aa2b34272890d012e16d42b8837902ae2b2c2e885d7158e1a1c2f392bb0e210566185824324a1055e029814b0146028409281ad036206bc0958a7b059613940d98a510e36025c2da81a3061e1b7c92888a30496090c3a18ac7086e11cc2e98abe82ab014c0a580a3014204940d681b1035e04ac53d82cb09ca06cc528871b012e16d40d186af0a720cec0aa8acb0a4a0c3c36f88a3114a1d0c928847308f2090c55f8ac70ba610da0aac0a10676028c029814b024a06b40d881af025629ec16581b314a21c6c04b85b5034605542918abf0b9e176c563843706162ada0aac0970296028c05081250256048c19d85390d5e014c0d681b1035e29ec272890f025a1c6c5d181a30fde229c41b87010a0e16c439c4123835e06cc0d68a5108e611e455f85cf158d028605181ad0296025c050858d0246047c49f92568247025c0508d010296028c4448ba3036606b40d78a53123a2aec094812300260554291850108550556051814b035a06bc55d81b314a6222404b80a10b1a340448d8835159a0d1c29d863700a60b2c272871b034605540ab888b111a1d0c928847308f22bec58185d30b9e2b720abc2cb09ca1a420aac1af0366294c0a580a31112048c0098af900222b3c125859b1605048e0d681af0296025c050858d1a02246c41a8acd01462aec29d81b314a618dc02988890596139438d85b5034605540ac8b0302460da41218ad50ba6174457d8b090735048e0d781a3111206cc52981ad157614ec0ac8b03068e055c23981230f0a2bea0acc24b08f2055a0aac14b012e028468080a30a023642050c14b01460554050811f035e148458f8afe82ab06cc0d780a30296028408f8a5302aa2c0c29d80531112139438d80970b6a068c36c4155836606bc051814b0142047c529853b00a6222416584e50e36025c2b881ad03460de40bb8155159e05e42b487432346228c0f38ad50486056457d85cf02f60e6c56e86a10d4a1fcc56683430e2217fc57041e782ee06bc2da8387070217441cd883b051505660d981af14a6090c02580ab002605620bdc1770b6a06bc2e985cf15ba1b7c1cd41798146052c050811f035e055456781b314a611dc0acc59b15f1055604b814b0146047c0bb81b3035e294c29d805311120b2c272871b0ae206b40d1837902b211cc2368afb15fa173c1cd81790d421a940aa4179823e06bc0d98a530346222429d817702b211cc57d85cf0736174c56e8011048e16d409186df02e6227c3bf810682ef06bc29285230736173c57d41598022091c0abc1790ad2468c0544123836606bc52985b50346157c2398afb0ba6173c56e839b24a2229436f40a180a6052c05188890596025c2bb81b3035a06bc52d8abb01422c8c008812303ce11cc23c8b431696174c21b8317008e21ec0ab4123835a028459181b314b6014c051814b012e15c41bc812308e611e453e8b4316961c4c38885cf1afd048e44481ad0366296c0088247035e2aec293893f0596139438d85b503460e0409188a50ad2140c423839b0dda1ae490d40a1835a24fc0d98a5b0296025c0d780a11ae6090c21b85d3168611cc0ac81e68143028c0d681af1576149c0d98a5b00a6052c44482cb09ca1c6c04b85b503460284566853902f605dc5a041e78296028c0d681af159a079c29c8abb0a4e014c44484e50e36025c2da81a307021d0c451884707361bb431a86ca83cf0e0435086ed1a9505de0d681b314b6068c2cd817682f7004c23b81230ad1028605181ad035e2aec293893f0366296c029814b1112139438d80970b6a068c050815902ef1b645a541598ae20de40ac40a18296028c0298097035a156c49f85b50ae20de405086171696056630c8794814306b429b8b450a0606bc55d8527127e222416584e50b6a15c41c0837910ca219c44d873f108e1a3c1cd86670dda17545e08aab0e25014e051814b012e16d40d981ad034606bc0d88053023e149c0928a5b127e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c78d81b90b6215fc3fe858924763c7213cc6751e2a216413c8f430b5216bc1ff840d154e3d221ffc58119923e0436c851707e6341425b924284f3216420f83f507e20fbc286843904f2334440742799e4e216452883931772480c2c4841f07ea0fbc21c83f10a1a13ec5538393036e21448de827919920c1426484bf1efe3bec9798f5084f3107c1c981b70afe1ff41d0846f10a2212441e83ff04ea09f413c8ee90d9e1ac432087170dea1bdc270868f19762ffa528cccd083e0fd41f883ef0a1a10e4407485994a2296442c85a90b5e16247c048599f0e16ac42c4a598b021b6428b83f31a0a15442304a51836e0e4c2bf841f0ffa0fd41d083f107de2a1c2868461090216245288f6b076e29646fc4a51883e0fd41c981b70afe1ff41d08a8714a23d9c1db8df514b3002c529cb8d00d1294620f83f507de106c1c981b70afe202441e8275075a3d32448c3b7074121662c48f7a8f0b1eb40e247358d9e0bbc35a46759e8a3c5433a8a530f0a224448787810dae1284254873509963b3a39ac5811dbe0e4c39a849f09f629442c4885894a30a6c0db83930b0621442bf885510fa46e439e92a70b12106c52883f907c1294e78a86750f9129460db873d1112074478581e3274637d2444c03f00011f2679f88710b123d0233ac8910cea1b5c22383f307de30243cbccd10952328236bcf6b09523b7233ac8911e2a1e1433a46d58a8e181233aca5114a619d47b584470dae0fcc1f78f7d0a2e0fd47c585ab083d19d633a86d5088e1b5c26583f307de0fd41d187f9232e21e49538efb0b56243236accc50daa3bdc0648589111e1e5a36accc501ba0a6c3e484930daa0fc41f98655172e1e5a36ac5170da91f261598761179919d64a681b70bce0e4c2bf8855083e1ff43d783f507420fc41f7846f0a1a111c662830509b219d477b88991be6078c44446758e7a06dc14d92e90cea07441a281e303c21f22529c94d19ae3db422383f30a1a203e25b83048f9308641de880f0f9129466588f2b1463111c4f3c3f318120fba448cf150f0a20d4448485990b23b7a39ac1b701963b6476f8ed1102e00fc39a494d8876102c1f749298e8e20041d5491d81923b3a487cf8909523b9a448c589112123ee9b583a0912322447a2489981922472448c89111321f1244fc1b7072609943e787d323421ff439b83ad07aa0e8a44cc899113e23ec343887f121e3bec064891d1bea249e1db83a124ce0eaa48ec58324d9243e2c0829b0ce21bcc36c86da91f716ac1c986870f5a21d468e88fb0ff246841d6841b07e6145c774490d8a2e3c0a47dc3a30b6e09d476c489f836e0e4c343857e91330e4c7bf889f0b563e3455383f507461ffc3fd87fd11323b9a44fc89f107922964388f3e91473ddc4388f7e913f09f477348919e6622442c48f2e91230e4c4388f2d112216ac79b8aa707ea0e8c3ff87fb0ffa3b5444cc7af10923472448c83d04fa3b52447c517154e2e5c1f9438f87261a1c2bf85ab1e4a145c55383f307ea106c1c7468790121ff434347818f023cca444d3971db920d676b84a91e89205e13a88168f0b16247a28785106a3c9c3e284a91dbe3d0425481b7072616b442891bd099a3b6413a88171de121c62d6886587f2107a42cc5ad1dc1211e14a867a8b7709d42dcc83d0b6e0e8c3ff87fb0f5e21242dc81c68b6f16ec2db81c70fb2191a41ec1b70726214442a841f10921ebc32385c3038d20d61c98f131e363c740dc85ad0afe1ff43c1923a8feb0fa442a47e784fa3b5a3e2c1b71e7e1f147a047dd8b663d223ecc8490f551f161c985ad0f830fe493c47bd9e9e0fe47a847bb8f7616cc2d58f708f773de42d68f808f0b1e142648f3c8f2f3dbc2d58f668f0b160437c8f450b123c545f286db0f0a12a476b478587261b843c283ee8f2b12a476c478588364c0c2bf478389523b4a3c0c4a91da91cee1db81e314d51c7e5dd83f28df31c1436c46e187ea103420f86db9e9216ac7a040a38b060fbc051806a8db3145c32a93288daf111c9b646d59e923cf42d5844726da3d02369c25304551b4628b86548d7312a413e839310a2215420f876b0f5e0fd4351c0db247a1a260a892b28d0f0e8c39083ac8cff06a46ad467b83762f1233ac39318a919360dd92648c930e4c982455d835215722ebc1ab156d17560d586868b9b00e464e4595807a4ab22b7c1b72399159e2d691c48ac71c6c53c4155866a05522afc1a90d45156e0dd8d248aaf0c245c04507836e3f52281c1b70e6d140601e92d289df014c51844af89c6224221bc31b111d10ae1c9919e82f7092c0bd414b847e052a1f4c3951a4105060058140877f1c64438409789ca025a1d3c4790f750e6e29988fa86df139463a436d807e0fa21b5c533108d0da61a887f486cf0d4c697436186b633aa1afc35b18dd0bb61ca8c4685d313ac5c142e5891a2dba145c2df16550a1616d811284f70e8c1fa83f124763c6a119c6190b41087e0e2821384ea09cc77241e7885e085c6a241c186ee0e14156417b88f2029c95f87ba82f3087c0ee41779a3e1eca0acc4e10d1d055e126822a82ab0c2415c873a829717c430a4123870a0dfc14040a38902030c93680c0814311f41f7409785961a3a029c571035a06bc1bc80970b6a052c05180a1024a04ac0aa8acd02ae014c2ab855b0a6e2b040918acb061e) (q (ReplayFast.packedGroup 6 0x3c847698f1d1e2e3bb47918277053207ba10fc589043d09e63f38f14843f028c13c8581096e3c5410f86db0d42145c36c83ff07e634142d48447199a490a10fcbe50726214442a91bd0f5e087c0ef8a888d0f3cfc2d88f428b6f0fcc6828b948b270d2c0ee438f8ad612d217fc573096907b60f681da84f70d5c30642259e7e3cf42128f42814709e42c480a283d7187430241798b5620f2094c067065601a2051c58102f215cc2b584b909d2139c25d84ed1e2a1f9c54e812908c23d0c5f386f903d6127c13d80a3044a2f3213dc6f7114a10947b841eb8fce000c24c83f314de1904452890e825305e427384ed097212ec78a87e7153a13a42b983930b0207ac5e68129093e0894451880f05322162112c5170a321bac5ce8bef166e037c77f8efb0d9e2432094c0cb02522e7459b41eb82f2139c27684b909763c543f384e90ae60e4c1468baf166e04a405186f710b222942db40a38b02127c3f38baf166e145c28c8b730dd62fc45f780a305620df417f923517a62bb4353811d1e21028e1b98377041a48d437080a282532a745ed8be50006032c24c864125fa2fa40618a67002637a46f88deb025233da0bcc39317ca07ac0bc82250fce3d0c13d84d701920a8c34f838f03b607740ef81f1038a10ac08b91cf07ea03d44258cc30b5216c45438f70871f1f9c7a1827b09ae03741468baf10d20a9c38984b51e862fb459b8a9d17e20b2c2728541068e06143ce873f0d221a3c37a86871ece3d447c08a590b6d09ee2b6854d0a9612d45f88be70bda17dc5f59365176508965f283931e423b4c78e8f171e3e3f542d48277109215fc32387fd0d9e48ec7928a591e3505e60f58be507263c543f3827b071e135c06482a302f2076c0ee81df03e208940e28117239e03d442581ad19861b6c18182f702ca146c0a6438f8a9a152c302858f03b509ee146827b01920a8c26387e70b0212d424f8a7d0dee216452f8bdf071e0c1430f8beb0b2616de44f8f708b2721c42e0928f1dbd0e3e6638871199109ee14687e70b02135c2b685430a9612d41f9849f10b2104434441ef8726099433d87d30b5616b43fe8f251e36145c13d41eb83de164c1c785b70b02076c0ee8d4303d60d6411846f99dfe3bec343c5a9107916de3f38667051a2ebc43482e90d0216dc5f283930b0212d424f8b37153a2fb45f880970a820d1c44088a725061bfc0c186a10b5e04642bf867b14d21a1c7a6438f97ca0e4c78c8f1d1e3e16a42bf880925d60e3c78d459397ca0e4c2f386f90fce16dc2c94a7d8a2e2534375830517de334466486cf19b124761ab81a08b2716040ed81df0b26071434191cf0e0a1b6c42545b78fce2ebc43484b50d022cdc54e8bf10a822a320f7c4cd17ca0e4c0658499092607bc5ce81690b6e24743f38be9166e2a745508a7d179a296406f880e954314ec33382e90d022a345f68bf1012e0d1c44088a725061bfc0c185af02521ce248ec3931e3a09ec78f87fd0b5215fa2dbc4cd03de05a40658b9d092612640018be50bce1be43f38be9166e2a7429d8a8d03b62f340ef80df08563bfc48e8efb0b6e1ae2546c66705d21a045f68bf1012e0d1c970920a8df33c7437c8f1694f30ebc53c8a8c951313245444a8f84a2030a544c4b703b64c8c0ec835109960ac41c28a8d07620f0454447e78fce3b941398f54951b0ebc2d3847f0c0218a210fc1c5043e1f9c7aa4a898996130c1828cd719a232949798cbc950707143decbc30f551a2600187bd14de036c344927a94fb16040ed81dd0b261a0c2628a7b86b21c4253cc2530b4d22363a2888c8f7b1dac3b687fb0fa60e8c13287bc94df3b8476c88991dbd29ae0a3851e94d3150c28f4a5f87ea10ac20881df0ae6187c24192f690eb082410383028df33c842c08ed304ee1be478d923b0ffe1fec3ea884904ca191c322828d0d9e1a143ca8f248df33b4c79082770b021be479286cf0c8e21d443b87fd0faa09ec133851905de3c1252dc7af0faa1b5a44cd23b07f21ffc44c842a94a309d436b490f81f237d244cc7d50da121667a788711ea1203e77c88711df51f2695b86468f2b1c1434147818f5a1f4c36bc1c50da3077c9aa82648ceb0f1c64f81f1087207640ed936505d2169a320c1f1006109e61c9867504f212843688641036e1b5c7998f831eea16c4428857f10aa21f440492eb1ed613242658f891dfe0a6c44486571e1e4d8c7c546d789521e0436b84a9036e0e4c42891bd0992132c4878ecf25e63b6236bc4a90dae1e0677185b11dbd1b5e25481b707263b8c2bf88091dba4bac76f46d18c821e0436b87c90f2a12a47c185a90b5e3df43688f8a8f2b1e5477185170b52195477047c9836e0e4c2c087c91f06214443e84c909963e2477f829b0ce2195c37986d91f151f260db83930b0212a4771885110fa13242658ee71d9e0a6c33886570de61b6477446d78f02296436b879509523e0c2d78f8a8f2b3b8c2d78ee88daf29640db83930dae3e0c7c588510afe21f44048f6b0f2e0eb41d5841b076e0fcc1f78df90a1a102c44c83051dfe12e448787838536195a36bc393036e12843cb84a90afe20242c08783123a127c2868795060a102c36b83ee8f2b12ec76746d788360eb436b4783872606dc42891bd102e1e52320c7831e4109e633a82790f92190237bcf6510e23d9a320c3931e26) (ReplayFast.packedGroup 6 0x2ac43b687fd0e6e00dc0218f9c9563162455840438952036c02183a296372c6c2c4813d16263b045728e8a963716245898275027a3ad45708e88956309d43e9881715612c66065905e962b032c7ce4b1396262c540db83950b16032c2c490791fba456c01b8153080208049a94b158b16162458981b7072a032c7e6827320d600dc8d58201225d2c4e09e858b1d712c3e7e0827d22052c2e13e915a95e700dc0db827d15e52c2620091ea960b4064063905e960710048f64b01806e000257fc20124792bde3b387cc95e304f47574aed84ee476a437d1d104cd1efe1398e9083cb07943df886e959f09d41398fcc957700dc39b4ab18f5a1e040e38a79a1c2080475446d18b1641aa041c757010504f6368813d21f11e36099878d0fa51dde3e982668da329e40dd813d0b160e5488880cb0192418480d8fc301d209dc71f80f90c821db43bb873701aa046c0714641a1321f4c368864094f304f42c581bb2222032c064906120363f0c84c8a9d14be1f4c320c81721b504f632080c9027a162c7e09019220603a484b8abb1c7919065f280cb027a162c1ca8fc12206417c254803b153a47ac39987ad07ea1dac35190968b7329e41f9413d8b1616e409e80e907ea032c0648641159e400c7d58e2304ee2ac2567c27503760e545678aed09520e8c3ff91b10ede1f5406d8af723912bb613a8e0117ae1ffc3fe87d50f022bfa567ce191ff22ac47ce4641a146000c7e690251c9209cc57845b9959e032c06485b9019606ec1ca904b1f5600ec54e84a904ee1f4c8f5826707ea0bbc55390a68b73190413a81bb072a16e401d8a9d0e661eb43e9876b15da2bfe7db88171f2516e67ce84a90b722bee2c490668c8309d40dd80030f021db43fe8a9d1f3a12a455b83a101b238641d980f70c812b3e2c590a30192032c2c58acf03763f34835902521ca09cc57d4acf8196162c0dd8fcd159e41aa57ed37115b92bee14a8a9d25992be610b872e95ef04843934af1876e03e45eb87f90ffe1d243b787af003203540e3809b02a207e40324aef8f6e4652576c4a915ce47aa575c5a90e712b9e1fa86a295cb12a413e85b895c312a42dc4179895209f40bc4adf8a3a0fca56ec27303892b6e14a8ad583c62b4e9b881c4959f2a7452f4acd80761ce2561d06f0b56419a560c1df013600ba55ec5ab18612a761ca938094fb162c2c4917294bf09cc3c048fb8b164442368c7d30f5a42642c5827322221b449cb408782e2021a44ec58b1fcd21ee07b80e4810f1d5c9108086909f0c3443d4087810e4a94073484d8b52440224ad36b17ad04f62c58a5f072a03a424a8e3f109a2f942c4813d228e45cc0658aa720fe3f9c561917c827b16241f7844f07e213ec5f280cb154e0a1c09e86eb011a022c4278275113a23ec83d91750b5e2af247dc5a9109619ec8e7828d038a07740f190da913b45e48b88ac120f9213e5f291452286452c7e990710b521b3c427827d0e72049c59d484d892a0e541f7844f21722b2485d90a90b52032c553904f1f5e42fc177889c8e6b12a47d5449587de106c1ca8589092a1cd41db83a911f620043a391cf14fa21341f7841b076e0ea44008747101223ec1ca8be5027a026c046801b0032077c0ec8a9d1f7a03e40649016953b12a42bf85a91f7121361f7844f027a026c046801b03be076487a84a91f751cd61f7844f17ca1cd44268acd07de04f40468a9d1c0e39a40658aa704e6387c5608e70953b000c54e86b9019237ea566c5a90b5e2a9c7354a9d84ea000c35c867b051a0a540ee8dfe909b394c72785a9153a380a39acbe51cda394473380cb154e09d470e8ac11cdd12561f7844f07e213ec1ca84950e6a0edc1f7841b075220048d8874723420e545f2813d0136006442680f9156e0324805484d909a3eca565d0b309523eb239acbe51c5a38947148fd501962a9c2d488951c2e1cd47184abb84fa2ac607c8ab0892b434c85890cd154e12541438fb521aa1bac13b84a915752b262c490b694fb000c0f192ed14fa006a15ac02d00560ecc0ef82b494bf162c52f4ac78532366a562c00307e20fbc09e848101862a141bf9230958709cc560c2ef0b56470209ec003027a294a55ec2ef0add03a606580e8957316a433d413d80060fc409e806681d3297c056871501d22ae40d88abd07e6113427686d8957b0fac53c4abb8d9e2fba074c0ad0e2a2ae40d880e9021a024c22686d89573000c9da47858a061e1255bc3b717492abe0568003155d2ad61db83a895630edc61a4aaf82820a16142802e955709f425480d9154330cc1d14a9d836e000c35c4a8d876e23ea544c3b703c603e45448bd694f302b453c854901252a265f0801c94fb07e404d80688d47000c13e86a294f302b48d6809314df0d5c0ce4a6784ae083252fc0a31e7529662a2851e921f00fc783490d993e07c40ec81db05d229e2452c6d9060a10e41f747f78b5a1fda451c25904be01a244fc4450db1216600183c7006120f6192820c8fbb1f7479f4835835e06cc032437b86f62a92407c4e709691f9e18e82828f533cfc2d68f408b97071c2e588430f51028e143883501451f1640583aa8df30f2401746f7882201b2370c34906051b6620583048d13077496481d88b270a6477843ff83e2076a10fc3490b25028e2c480a283df0c8491a40a38146132c264821f0f8a))) (q (ReplayFast.packedGroup 6 0x12c2573c58b1e892ac60db83930e56488414a817101cd23ee5588b3d1562144c5768b3302322b9c2248b55172a163458988fb0b6244d2589cb6116252e56589851302322bb45998ab115ce2d5422483930f822d2e5d4912296272ac45894ae79e8216347a24ab18a262bb45998b4502322e545588ae716aa2d845a0c5ad16812b9e5ca8ab115ce3cfa558c5b50726111c5588b4a972b2e545db803f1f8d2ede0db8b631f8d2e562248ed696d706dc6534b6187261f02599c1b7072600ec0b887270e56473c5998b1315ba077c59b8b3da1c216348724b33807606dc1c98727239e1cac0b88b3315ba077c5a28b3783b60a349734b33914a00ec7e385b5036e0e4c2238aeb1f95297e0db873714bd2bb60288b3e88a7114c2208304957300fc2d683f916d51cd61fc85ad007e4cb2289c5130196417c59b82950e6a16b45768273072619ea39ac05116660a541c9873515da09cc55c858b1a6628c48464b338b16420a58fc7ad15b91d4690c839e8a272c7c06587510a26032c7ce8ae720bd1f0613987c095cf09cc1c98b3c914b06dc2d683f916c1144e58f80cb0a2616348354513a0be2b9c5998393114a00d42899064956309cc5db45139f3a111c558827307262edc13983931a623a6c3e085ab211e12dc2894b33966641cc2248f0896672cac1c9906504e611247858ca914622edc7864b2b9666112476848a5836e1cdc4528a5f20e634b45ca8a3115d641da452cb2b16662bac66e88a4976f16a43e0478d8f1a09a25d9c37704192ea62d8912c912706dc4494ba397ca00025ccc51d07e12e5683c858d20e911762d7845c971f162c8358aab272e03dc07c81df10b238625c6c27d272e03640ef80f701f221647214b89814639d25c1c05121f52e060518e7a96f70e4c200803523d52d7e2d68fc6914b28c47d3451396be144c4524b6f8e221a0a5b5c1b726592d961c991ea96c70fe42d6932c82671e2c0994b61807a4cb25afc3f3113e0fc25aec22b0c112d6e1a8822a88932ba42244b5780a2426a5aac22717f611541b3809896a300ec5754b4f9a6e112478a4b4d852a074a5a5cd8108923d0a5a3c2ef22412d162c590e4888f000c2238a3107de15ec69d8418967f162c88e4ae780a2418a3c3c3eb18111c7e14c86568c8308049404449987a112438f83b083872f943c34051838601443208589215d070e5a38b3f00a2070c320839515fe162425481b7019641d401f8af30e661c9c8f58ec10ed6473c57341c38c82070a09ec0c9200901463208b4517ca014485680cb027a41325a4c34d03392d1e32090f8968b190459f81b7027a2c6259fc64100a243f235cc0c92005190635c90990c821ae44234b3d8b5a1f060dd88550cf61ebc3e04a7d81923e4a423c0c92035190659e8b3f108e1ae40dd839514fa2d1401f87370c812d1635c88470b12032c83d4b238b123f8a131c7ad0fa6071496a826291f72c8c891484783760e5447d8275167e16b442388550cf61ebc1468b4515ba22240ef81db163d2d1659f85ad072a06ec42a88891629211e1ca8846968707c494c4b418b52449247dc6b911f52cfe35c805122152cf635c8fc2906719944194b3b834e06a406a4b39812e4a5c0834b3781961d4239ac0cb0e692cce0658fa29657032c7d24b27a13e16348514b1d81924082558c0cb20cd1ae62c48b27163a1ae45588b2b09522ccc59b80c9200d2cde01f827703760e5444487370e4e21dc3e987670c8e1914132826701b6036414c82ef012e497c1b54b338196414a558cb27163a1ae40dd8395165a12a406580c915f6408401f872723d61cdc3b391cf07ea1a8c5584b318e7e025a596c58b225d2cae2c590ce964f1ae40288b1a963b1ae458e4b238b1a449a58ec5891f912c6e2c49122962716242c58ff09597162c85146b983761ae4565813d807e04f2584c81f19212b862008aa19542476a565cacb00a2427413a8ae11f8d1d4e3a987ac9597014425847c1a5aa2b72368d32f1f391ae60dd8051072a1ae436880cb20a23a5c2d680390e711b4635c80cb0da21f047ce84a910e11f0613a805116111b463688acb0072162c74e46d180a2419235cc1bb00a20e5435c80cb20a216b42c590551f3612a43e046b981961b4406581bb00a2000c83285ad0d723e72584cae11f452bb62c58fa89597014439a81bb02791cd62c590848963162c893413d872a12c2028c73500a204f456580371d3d2b2e065805120951cd639a805121311cd639a8be500a204f41ca8ea10b12162c8578acb16111cd62c48be516260e5439387670196014439a90531f66162c86784a915d91cd65f28b13072a00043ff805108020e8c2c5873500a2428a589c051027a3a7a57fc5890b16456a028cb130192032c57f8051072a406c7fc8b231f252c4e06480510b16409257fc13d00a20324749489d95fe3f02028c051113a43e2560c553033922760658051036e04f41ca8ac1113a2ac439b8af1806e418244ec89d04e606dc53e8201235600dc2c5907e9583014457847518b12162c8444051836e0e545898b1b163a032c028876d0ffa1cdc01b80431f3d01461ca87ad163200dc5918051038716247ec4051836e0e5439391b1236e1d440018401040219245eb805103860ecc5608e02808709f40214b2389522bca58fc0cb20ad2c765898275163606dc09e83950196) (q (ReplayFast.packedGroup 6 0x18ac5324c1b8dc6179260bc6190b3d2ee68d0919707522ee40e74c15a2ae45749b68ec48fbf1f7c17a4c138d0a169206bc1a70352035a608c1a503520382607c5b321f9301e2428c0098071694600c25d0c512ffe2278a9497fb3e1c2d88f78960309dc7d5489587262c0235ac62b0d26196a135d1bd112a099c13586b497ef16ac88c4bf1a2422fbe2d9911697db44842d7911a97d71b8c2ee46b18dea1ac25f4c5b323212f9e01e80351d7d2f862d885b322c12f7e01c8e9897ab096c0614bd38a9a1c325e2c5b122012f0e2d99028978318642d14bb983be4d825dbc749177d2aee1c98aba972b0b3c1574b8f86b61c4a589c5af16252e36371866297130a5c0e94b7d96fa074a5c1c0f901c92e0687485af21c52dae2d78e4c95ef2bdc1324b63a25616bc8924b6190ba44ca368c1bb0da12d5e1779132966706ec5994b55800e487a5a8c5af20512d3e5a785b30b5e40ea5a7d03d0b62410a59ec25710792cde2a687108ea316b43ff881f0ea1229614c88a48f7b1ef456e4b3394b62152595c03b02e22c643994133807605c40998732964f1a4c2b285a504ba4c0258ec65b06520a0258cc77501cd2c4e4288b0590fa195a581c03d1e4d2bb63158aec95ff16ac89c4aed8d261982573cbe1177d2b8614585a4959b0004003849b8936161a3a8c3f9007e1d42562c34f0e252ae622a82270c112ac60dc8acc954316b489548a59ffe0a5482e426b8d9a09aa3e0c3b327091cd617790a684d709ac3314447852a4692000c0c9000104f613b90c6800304f40008051203904f639a80c9088e000409e8589205d04f622380011a2e04f40db83930f8240b42248a311de62d449a747c1957204f6000844702791cd6223800116091ae65f28d24888f0324223800101963fe2351c3590c062f8a223c5890192111c0009020888f111c01f81bb16c5111e22380010b122c72223c447000229f2223c7350d4616d40008393088e1ae445285a90f8223ee06490108d471cd42da81bb00020e4c22386b904e622942d488550cf6156c14b86a2914b032481146b980021ae239ac0010192407a351c0c9089213247804121872606e48f5408787262c0a000c6a30002032c39a904b1f56427c59390970b1a12a413b8287114a021c01f8be5072633dc09048a58e6a032c000904b1f562c9c84b829511f51cd64528735010d2296452873597ca032c00087352095229606580010726229247dcbe5072612a413b92c30f9e1f4c910876d0e6e036c08d80e6914b2f948258d37213a425c5a78a310076428439b87b71699227e14a92ce90230a6c7ef46d1852a336a043c08700024242043c6a300021b4478a800117ca032c1c9904b213a34dc01d89e70e56106c04346d1889242721dec68f10220ef2351c00116ad19d613b867a8963103c182404384fa12a436840018cea010c25886a3007e000445246d187f62a82351c89f0da219d402184b115621a8c000c4a907262bcc00046a395ce2baa000c4a904fa06dc1c980030e6e000439391eb0f5a1ffc3b383f5272e0e8406c86a303be0ecc07b80f911f52ac676c84491fad227e33a8043096206dc1c98d2500761ffc44f88a5036e0e4c39387670e6e1eb4001827d09522bcc9cb91eb074203640ef81e307ea0ecc07b86a311f700c46f2489f913e22960218fc0913f06dc1c9867500761c9c3b387370f5a1cac69287ff02e2010c258800304fa12a49cb83a101b2077c1d980f701f22cdc0188e348da3010c5c146759632010e2588637036e0e4c02186750da2227c40b87d3114a1cda44fc6d10962010c33a8637113e229601d8037007e2e042248b1a913f12c40218275036e0e4c39b87810b124382368c04301962bea33ac0510593162488c41218932124c5f440e98952476a021c4b104ea18dc0db8393000603a433a8043052a205c93f87d30f9a080439b91cf1702071422481df03c6048401f8eb32666390a090c0cb1f3a41941fc8b8e808712c433a80e90c6e09d406580430da200dc01f8b810892437c7e3878109521db45c680db0f56048416446d181d206dc5b180e90cea1b4413a81b70726437c39b87808da30e4c2248ed714be3c9a021c67501d216d413a88fb0eda1ff45b580430da218dc595889f0952144a021c637079e112459580431711227e70d890d20b119d607481b70726229433a88170f9e1f4c8cb8737169a00ec06590691a5228c4832467581d2229413a81b7072619d401d87370fa61e0497984c921cd19d603786370b6a09d41c980cb156200d482b8d2920ca3a6425b89e7088e227c33a8ac4956306dc39b88fb8f02415a289c0f901b103a613a8637036e0e4c028851311f60a5440b927f0fa61f341008737239e3ac40e280cb03c6418c720803f01d2445a47dc51304ea18dc02888fb21ba1e047e2876d0ffa12a491d8ae101b2445c75880f901d2390247dc05111f5144e13a81b70726014455887370a261f4c40b4ab1807623ee06590628a2706dc02887370f024372258c4b115fe144c2588ab111f62bae01f90fc91f723ec0db8b63156212c487e4ab191f62ac42588ae788923ce2558cab109622bfa558c8fb0962229487e88fb0b6a06dc1c98513007612c42238aeb220123ee5c184b18a2623ec5768ab1007e00ec258844915cd2ac65768ab115ce11245898b2d8b122cb2589c1b716c6) (ReplayFast.packedGroup 6 0x2f948ff472f97ca1cba5b2cbe51a19182e5f2860a965f10bc1d6413397ca04ca54fc3b70c9129ae1fa864894c7052417d464997ca192215acd5d18ce0ad4658406380c60e2c1c0820a94bb2da4029473797ca1cda3accbe516c90ad621783b7056917662bd857108c215dc1e681b3035a36d463d8ccd076e2cbc15a8a6300fe297215ac1b3035a1d62031c06307020e2c106840d1aed018e2bd83cf0822176415a806293e313ec1718052856b4ebc1e782b50d5315c40d681af07020de4354863505fa29aa354c5770ae206b41c0857b06f2014c4f882fa856b0e041bc86a880c715ec1e7841300c610442e985d907ea34dc0fc838707020e2c1bc82b503ee484c6359361153d0ad60fc82b48d53032c24e82fb00a50ad60d981b105690a86150868e8c8f2f943ff87fb0ffa1f54424857f04ce1aa43234d5585b605a23bcc7790755354e27a932283d307a410e81d89a9b096c0624a8b9e5a3cc42128f2a8207069406f82bd1516040a6a5c19f06e648d26a4c37506e60a026a1c3290dd934fe29e8717049617b49124d3b85ae044a3f8c3d10a461fc441cc8390a1534e69b787009a6706f41564d3191ee0022697c32b041534b624384129a4b095c1054d2392920022690c93f0011347602d816a9a2f497c3484d09890e016c20a4ca7891a329a683c32705011d56195830304aa095c01543e787ce1d540274af795ee358c67282731a692bde1468d6319ca06a40d38af701a933de193816c81af1d9c06b4cdd85a23372676c2d1252533ae1a181828dc30b343704cdd89da4a4a66dd0f720b614148794cd188fe18049b24cc987d6147a663c5d326710bc63f082f095830244560809499770c2416087e8994f097c0604b6d8e8e078c5b6801c993b18bc24f4b9384ca2e4c3e74c8386a2094c1814c17822e03d24fec589182d1f662c486190c9b17842ee832d0dd909ae27385b6814327f424880a0836b139c2a18304814327f42a18c9d037a354c1358305036a2eec05041b5837a42442c180071aa6436c66890d913fa09ac28c9057111e43a417782670f9a473c0e281df237a32742a18305072606d42d188510c3e2e02135c1bd2122160c2c290db072627f466884fb0fb235446aa90d9036a437c65390570a3643a42d9864d21ba47fc42888550cf6468413587af066a0eac17381c7038a0edc12082bb0fd919360de90df13fa329c82b851b21d216cc6a98c9d0a860c1486d839321b2132c2648c832022439c342864c994f06f486f89fd0a86046401f851f037a160c2c28d5321b632744fe84fb0fb206d43f58ca7249e4382653c5430c4a1b8c2ef86630bba2eec2588d4d0b45328650a8cf30b7e283a64ec5850b061f6427586610cb60ca453cc28109d23252538c03907f60f9a4fec1bd1f6e06f466490e9212243641398ca719420fc486f87d913fa0b8c9a08d01136a43841fc90da93fb27f43b687d3037a424453890d893fb06f484890d904e6329c25080db13fa21bc3ec8ca7037a424486c827302a2328464e8659038e06f484880050b0607e403685e514f132760de8cc921d2424486c8273197632841f890df0fb2161400285830cba26d437190e107fa32724fec15113fa001c0de82e3024a331a664c1bd212243641398ca70942336c3b591bd01b633241334cdb837a32841f890df0b660e5c0da885093fb06f486d81bd13fa43a43ec8ca7212243647db8273137619646508a0b09420fc486f858307f243842f281f9064a346c0e383750f5a0bf43b689e501b633260a88cc893fb1f6465381bd212243647db8273137619646508a0b07e2437c6a98585000a160c9a086c3063a0a0416b82d50966240c2a68c9912d2436c1828e3307f2005c87089fd0912177265dc585000e127c0de8ca10fb243648488653197632f44da4cbb8fb2194c65d81bd1f6e06f465083f121be354c86c909104e626ec1e88723136d32ee0de8ca107e2437c3ec8d5321b242442c280070b06436c275849f1976193c3298fb707f209cc87089bb0bba0f444db854b08fe0c1266cc5a519af167c12e922c99a306f486c8cbd212133260de90d9000e0b8c1778cc7829a415a662c31d050132f61398fb6994332841fa8cbb8fb206f486c90910b0a001c0028583093e12847db90db04e60e8c21587ff03be1dbc06c80f7006238cc00b89b11953194c2d24ca187ea06f46a983b3090613a41828ca70942436c1d187f92342130c6504ca78b0a001c24f4ca58a9a1b2a650c3ab21b91f660de90db050e1f640de90d92122439413a880f137132760e392b31d511f660de87d921c932562c182d505b21692621c20112f91fde3fb8c429923160c98947d989523eda321c7d90c85320e2c183c1266a167a5bed10f042e436a0dcc1b9006a2df263fc217220131d601a8e9e912f0edc0f188968c8309cc76b41b7836e190233fc33f0cfd31be1ca873691130e5c44445d58e3a17522ebc71d0bad318e1ca8d3e98b3000c9bb4c57837a487a21bc719086d29962c58a648d6b162c35a4ba98b5a2ea262ac1bd2745243e01e890e829711ac0a542338b1208ca628c00b25ad313e2d69316989b311c5414c4985ae0a0a623c2731f89145628a83f2987b18b42c693ae98770c7c17d44478dc61b0a0ddc1bb088d30d62c68c94986700ec7934c31837a4bd244fc1bb113d30760de800894cb)))) (q (q (ReplayFast.packedGroup 6 0x285c35391331d7a08048534aa180e6245254dc9ef13d618e44f14a81924a0e644904a739d3208048334a6d805248b2535c983009a282252ec047009225fa52bc583041e177412c820a949b003c08347f18a6e119c3f84a31800a019c59e806c93ef448c1fd910c93e3282c4ef86ab226524be49785c31241279e1a69346936706f47cb8fbd052a3f72447c24b0151043e16b810e910b001c028858690eb052419082fc90bb0a543dad1950f6a039a3d8c5af0f6120d619792349027204c7128e2d04ee37f2409c8131ca609f4701481384ea09cc70347eb8c6a486a3e8c85d15422d823cbc9cd00111e1e0e787558fa20eb23a9c47d09122e7a3a8c9f70b0d014e0298c8284d7014c13545b780a616da0dac05303691b8602986e08e53014c69e472580a61d52258c05309611c8e02987868db3014c4f3445380a6114a354c053111d176602986d88afb014c518457b80a621d22bbc053181115c60298c98894b014c5dd44a380a62e5a1f2c053174d017e029805e8747014c409438b80a61faa1c3c0530e510e06029872486f3014c391430580a6490a181c0530af90ad602983048407014c18141b391121d420d8d3030afd06be0c7935e835b0e8c0d1d1b1109504d63a992b4825f109c92640878e6e1f4c9a2406396822d2a029c1a31b5206b403181a3010e0e041bc82fb07620fac0294063826a021c6b5806307260fd44d985770ae215ec0978419008236c46c18835035e29cc6ad8c5f09520f9463e41af936615dc2b88cf918ee35041f281ae825f04bc6b841ad826a35ac04383f51b6504be69481351ad60e4c0d981b117461ffc0d68203056a0e1c1d9803303e206cc0d88885026a35ac1c98ba310161ffc1c383b30066077c39591971b160eb420d8af5269632c45d0812e870f35ac9c28086856b021c09a8d6b07ea06cc0d884a3000a36aa101c5890aee0e1c2bd838b079a080c15a92b10d2635b215ac577136615c426b4203910a35ac1c981350e6e1f4c15a8203076e320463e8c6525e631c215ac08707ea068c09a8d29110a35ac1c987590af615dc1e68589070e0e041c58379094606f491682fb0b46014c30c83eb15ea08c43cb85d9085e2be415a44a38346021c2068633164906b66b581a3010e10341fa81ad18b619220d6cd6b0726068c043840d17461ffc1fa89b30aee15c40d68005190e358464d83e5a562135a0d6c0871ad60fd40d981b115a20e7a09acd29007632d46b581a3035a360c0438063106a2ba45268134835f35ac04383f5110a03e45398aab1b7106b601b8c8c834729b46b581a3010e0fd456c41a39b0e15ec04384130946068c0d681af028e0e041bc83e505f9128e52e8d8707cb15ec0438d6b00c6104c6d88dae840735ac5358086834706cc0d780031a2505d62d5857e825f2214399878b025d021e6b58087154e2a6a043c087153634a40d681af0a1104be0b8812f13e21e2207dc4a11ab5021e6c48a9b0d52295c60d86a9110a0e4c01b87270e9e225440f81ad034606bc0d88c531aee339c6be83fb02a6021c2d68ad7157e013c54084a3094a0f94121820302ea05cc23680fa94af1aa46c4803714ae0fec6c38ad99ac2339a52bc577096a00dc0d981af19f636fc649815309522b6452b4c1b8b1a306a6c4c1b3035e362464641338a0a04ca6b2c39317451e260b8878918d52a6e1c0837905fa06b40d78db7028e0e041bc82fd1aca29740298a9b09f622140d981ad1ad63644694839305de04cc65a8ae91ae2024c6ddc41b16c936de1c0837905fa12640294db583be08546cc4da9819636a26d5cdb30059360e0058dab1b0536ce1d986489b63001441a4daf8c5a15ec2c3858d082136b63d788549b5306b40d78da895b3012c56c4dab80c620d26d4c5190291344e3548064910b26cc689417f910a05fa6d3c275150536968cb8b68999b0fe46664da3807216b48e1411b82361cda6d0c0370e6d367e3a38726826b01042bb857b026936760f181c49b3746543e883aa9b330e5469b81ce9b0706cc0d7800b00cd34de39b87b695df1cdc57749b393663592539c5770af60e941e68a729367132c6b88d8315360e5406481ad036203d41468d37136609cc6cac7372599364e115860c9b131aa40354d8387020de402982fb035a06bc06481488f7b09cc3de47c5872a1f126c0c72d0f9d35fe0f18784992f325c8e44d6da45a169264bc7370fa51f165d187c4992736fc67d8d611b41316e1c3838107160de462d8c97076e324a655c3a91746202a354c3810716082c6b686a9036606bc65546a99ada0e2c1c0820b036606bc35480669af707dc2d146a98d520e2c1c0820d000a486a6b9c427075129762b8851f14b935b60318d6a9ac30e4c2548d5a97cb48f4254925b07450e365f2838c8fef2f943fb4af997ca2be244acbe511292c4e5f28b1295772f9455d47f597ca1fd2595cbe51655021e5f2808696f72f945bd4d5d97ca46aa54ecbe51539356e5f291ea98df2f94637488997ca2222180cbe50601355e5f2930a8e732f9439c459597ca1652670cbe519c134365f293b088bb2f9422e473197ca1cc22f4cbe50bd133365f2932c98c32f94630456797ca159a63dcbe525a11cae5f2872a8e4f2f943934c6b97ca46da399cbe50e6521565f2885490a32f94428484b97ca212a633cbe5233915fe5f2857e96d3) (q (ReplayFast.packedGroup 6 0x34a600988c49a2f09cc14b8e089a270bbc7264cfb8022005c4694cf98a9a1b0a427c95d1362245c4dc8017109d10de066843699cf09847e04cb592b606fc4ba4cb1852a0a5c7cc4c9b92be005c4e44c9381a203344924c6391360ad25cac8eb039623ba427c8f1109e26ba5b6c1cb01412b864bc805912310d560de82cf06a92066276861f056920560de8b948abf1c7412487e8894718f4162868c87ab001c144834b10e90a7e3698604821f0e5c5b491a10fea0f541d440fb81f60ecc14f911f09d20de43e28039007a00fc75d8f4720da128c15a84c70a9e351c08744a386f215b4245919b09ad0a7e261829f084712dc15a429f8786132c08740fb81f6106c88290a501423f3c211855f223e128c01c803d007e3aec7a3906d015a31440ef8afd052a409c0c3829f0f0d157e2af842301f600e401e8ebb1e8e0e2c0a08d5518a1157e21190a51f9e44141398397000a160c39391cf038a077c01884cb15c1108e85280a1072e392c0f1810f08463d1c01e872b0abe465c88f9383097e0f7c89b4423884603ea3a8c2150f0d157e05080fb0836157c6314423821e0e2c88f8e4b1f9e106c211455f876e444a211c0a1214a0eb4889880107c70edc5b6438b897e114a087ce4b214a44147e78273014206f41599027052a03e44d6810f11e903ee88290a501420ec488f80fb0bce10941c58fcf04e626dc091841d0a1e266c1f18217139a3d1c0e58ccf012a259c16a8423015a48b2211d06d1f9e3aec0b381531245107609181bd1a9208b207dc3b1223e165407d43f784e63f3a1f1c38b214a028400281bd06a603ac15782cf12ce00c41fb435586aa0aba1c5d105014206f420e40fba26e3d1c07d809307160f8a20ec2b3204e0a544e643e393f2206410a80a10762447c85283e30f0e02cc1fbc1e31c950e2e7a380fb012644dc1d8911f0b0a160c20e84230716121c05980af2226392c75d83b707f61d421c5c38b0762447c15a911309da13ac1f188f914020eac40091b1073e0fdc2af43e3a14a0ec488f838b22260ad41e783b71932392c8988411015a2e8475d40fb9e8e44dc40c8229042a0e2c1d8911f01120f8c40a870f0c0a444c05080fb072e001464983cf193618642084c9b8b0a160c3a883f90c3244c21f1c3b1223e44dc40c8089042a16142c1911319360f8c30d848522620fe43a843e38142160c24783f5073e1fe48cb83e3039d326e0b780a1220a00141db885d1c96409c076802c99270edc98e8e4a903318343048099012a0d84383848d102b0e2c36fc2b50aef139c25d93630339128e07d8c8287170ec488f838b084a109c89b8f47094608545d5809889470e2c1d8911f084a109c7a39137014242941e7854d0c0a128c0e781df03c6392c30c8c5122623aec40a8ba0894703ec1cb8da487170ec488f80fb0716128a287c0a11336026410b8f46894744dc05084a31336085c7a3854f0131128e89b83b1223e085405085831b2e1e1c30783e383be168a1c5c54d0c1a085488280a11a8a0a54263902681f716cc89f80fb0a1e028425185b1226e15dc1d8911f0b5a44c41c580fb09f616cc89f83cf0b061b7c15a861b0c0a182435d82150bba0fd42588ebb00720f8c5dc88188dbf0ec488f89f90b0606f488986df152a186455185a3191b093c1154c87850e26da2bbc4a3071603ec2d691310b6244dc2d9913f079e15142bb83a5190e32342b9845b22261b7e0028583076e392c30c89fd09f200b40a08b8b1a5a1b7a646c583056a186c23d8c8c8aef128c2d89137223e12dc1ef44a3871603ec2d691310b6244dc2d9913f0766321c88f83790b0615dc251438b81f616b489885b1226e16cc89f858308360e2c88f85770762128e2a184e909460ad236fc6bb0bb90e2e1ee841b01f616b489885b1226e16cc89f83971926429405080050b061cac8cb8c990716186c30286090d7608542ee81cf0dbe121c0ef802f1c95326627589fc992744dc274850f0b060e2c1c084a38c36177435d860487bf0ec41ecc54b087e0ad207dc5b1226e1614003849f09ce03ec1ec83df09462d9488f44a3a20a02840de84cb09860acc81382b5052a10fc4e640fba20a02840de80fb223e132c1599027052a274207dd113072e128c1e983dd0b0a001c07d849e894716cc89f80070b0a127c27385ad226216c489b8583190e286c1d9854b09460ad430d8c8d8bba1b8c6484c87875220048d88c8707ae0e7c8894c8798c60282641c3970e71226e2c280070a86127a36fc1e31b3111ce239852f014e1b7c44d875c9903034c06888e698fb001420583ef18ef12040334b97972e25da638ca41145618f44e04b1d8b0a160c14382d716393196003800513ca047c6904c5f8b06120c242859e98b709549164c5386460bf260cd0af219e09dc7d94c0993e617dc4ca4bbb86c20d6c266819c94cf0014107831f14cd2e9e2fe8be2974316d410083fd19e52e5e4c180d31225299e533806690cb219487c4b61a1f244541779060969700140368ec91d9a12a4747488789be0b2c31c88869683095459ec31f04152c962e9820e90770b1441d863b1a2d174619685d1161709641064af988e2185a57acaf504e62c2a57acfd904ea3fc2574c46707a210d256cc1bd049a08b2539ca7320952b5e60c839a95a3450c1fd9152957f3abc1fc8eb2955729cc74b4aa793be) (ReplayFast.packedGroup 6 0xfb40d58039007a0f6c6458cb3015a236c93643ed834e06ac0d285191aea00e401e8c8b196602b493688c1027222fa1f3c1a90356069401b803b007e322c6598d75015a49b446088bd07de0fcc2a484ed0bb104c66728d630352069c69a827301aa1cb43b440d78ece339469a8b3b04e6358a027c0d7009e3b54659404f826231a43e283b3009e322c1ca8c5103be34d439b8ce5163e358a06bc13118d22bdc3e283ff1aa20ecc06b8d75009e322c20d8427196646b46da8c5081af0e5406b83e71a2104c66b48395035206ac1db8f0e81af03243548d8f072a12ec6b1860b1a4e14642db404f9ad20e540d381ab034a035c69387330e4e2d943c5874f083604c402784fb07ea0fec1f68d7487cf06a40d28f0481af0e5406b84a11e21035e0658d69072a4d8c6c783e7193a361467284a901ad0f9e0d381ab09f614646ba83fb0b660f9a788c0d719c93b561ca81ab034a3b52787cd9f0031182e0d381a505de182a786c74f009d035e06b87269e1700dc00480cb1a4d39be6778e6f1b913c262c1805100112a3e2408a8e925306a40d583b712520062782c72b2442038a77dc7470ee121ee910887a985f088c6174b9385322e4a401c5ad100534361fc8d0c9def121c2f04d599ab20eb2774c3fd0a013b962b992269dbb0934106936d04153b662a48cc29dab020c39547e18b5e15fa179c30904c2155c3f082f29da3090418883709d9315cc2094ec586960f92370c31d0dc13afe2a2847b05693a7627a869e9d3709cc36b4e9786e60dfc1154e91875a47d49a24e8f89720ad273ac5531b7939c60a781491cdf0c840b64a8f811a2a3a736c24f03ee0dd41154e6b859a0abc1b982829c5b38b40e74e69852e225a72ac3c90059172e20082010b95394e0a48dcf029939462d9913c9c9f0dfc1c2828290070fe440143a990121ff41d48721073d34362138d0c90831914420884a9c7746c48dc8c4e9c63160428c8e2f84d6127a716c077003538a605980929b9b145c24f476586b63732075c0eb034116463b280470b2119ae38286068a0f19ac43e850682fb06a429680cf02f90b1631e82c4986f022c1af41e5986e00540f24e258a720d0433486ff25c21a3a0b0c53306360582710c33f0a7e061270fc37306fe08c270eccb11b4a3e4270dc3590e1d385e2ee8d150bc1321653f92851909383e01f8e09806e3aca703c1e31bf70a5c57e4df989d20ad26fac34907c937ce19182029be311dc27180130586033494e4deb990a4afc447484589b60e6442242c5858a1a426ecc64f05fd375e19c81829bab173c3144dd38c9e1a7a6e8c549033d137606f82bd020d128e26e84a28f3314fc3cc42df85be13e49074dcf869a06826e6c555033933be67792689b9713e416f869e9b8f19e496e488f88f2223a6e0d09b223208047584dbf89da0ad22f1c3f50b860e642f18ec89b73085c7a44db78c3218126c3d321096e130c15a4d4189023532563cac726891ade35b8850978316245e042dd9b0e0b7267dccfb1a8222f26d2c2991f7d1a7687a827521d91a6e6d28e0f1c2509261248241130d0b7616e869d056a1a6c6d9c4b5113536c64cd8a1d0bde288a6d7cc2504c230226d5c3f3143634f46124da9800e153c07a4da5837a35ac14d8e549b3327340e5899a972b2e5447a4a75837a0e141ba8095012608b42aa86048d2f0c2418a89ee89fb22bc3d08a7e85bb1a5c16e858314ea13f46b8c48d0b4513f616f82d905ba326c6b88a7505a626b427e81bd070a0dd46cc8d97045929d616f82d905ba326c6b882d3135a119427e848b091223344de824714ea366646689b7037a264404a81cb00ee37b253ac1bd070a0dd466f822d00de179c53a4c9b800a00ac24580308d2f13f416e82d305be326c34b80a103c6425c14b90a49b2f160c30f85a29b2323bc00888c8993723d464d80110916233a6c5c9d326f2233a6c4c61f0c111fbe30f860489fb1a6c00281bd05ba0b6416982df070a0dd44ae84fd0d2e13ac6c389671b1215b43f78571045a1c4c4ad89710bee34a67158d291ca1362616e8d870d2e1a6c27584fd05be0b644ae82d3056a36242cb896b12ce23ac4af8007037a15342a789710c0a03d449985ed01be40c480a82971aed362600280311025361e27582dd1b07160c6ad847d1afb11fc2d14d718d36204a694c2751cd913f634b82dd05be23ac27e8d7112ce15b434e82d912ba0b4c4af869b0b0606f41c283750fde08b4389895b12e217dc6be85a312c612346944d7d92b6259c0de848b09060f04462809507de01dc6128f31052e3e123f7c56d11d606a44af800706fa0dd42f393210c3e182426b896b1922337c07a871d0916061c46282fb049632144b0927502a913f634e869705ba0b7c1698d5b12ce0ad429a88eb12be001c0de838506ea153c2a6854301ea24cc4b8896901be0cfc27e89630b2e25ac30285ed208240c414b901489fb1c5c4998967001e06a42c181bd0766138c00984690b4623145fa806f01320614116879f25061e842f3882d0fde22bc2bc84fd086935de81a900d04ea41126b8c48108fa23146b6c01312c535ae14c82951c75356e2a582b49a8f27e424588d69a83005447c4aa792fe2a9c50a4d3d93a226ec13089e4886f160c2ee895d12de25944b589110b7a27dc21b4d179a7a0a5c68b8e2e9a7b06f471082731bfd))) (q (ReplayFast.packedGroup 6 0x4cc27efc21701412e366408b8d11e13f7607d918c9adb33ec4628d6d11d53f662c185a49faf26fc47889c11372221c48b40d391e2240447380d312113f562c285830dc619723f8c9d513a2272c38d87f113993efe48288ed0b7e24227b8cf7112c9324e16e82b7124a28ac51485330c76220a640cc81192624027dec37d06ea161436286c3028a0bea662c5850d8a0d346624fb99f4e20d2662c585037a1b143618145198a4d3404a837f04593ed62d18fb38b0a0f9412a86c5065a080a5d9c37317653ec66b48eb6930b06f41178fa500de0fbc759842511ae287450385c126f12486490898512fd3eb62c28fa702d61b9419086c49f53316c2d14beb8b062faa37dd125000a019c75b8fa90df60fec7d690b91fca45dc13e88cc8df7285c507853d0df53eb61fd804921723f948bb827d122d3ea649188d70092281a7d3c585027204dc3654fa5837a023c1174f29837a0d5c79446fb87061bea04bc2cb012d3e6e4b688c511d625944b484e51f353e8e00386bb0d7a05327bac91312ee03344764f7192d617044ac4a5d8b8630624c2c92114ba244a179cf711ebe0fec73f41a78916167a092c98712f2244c4bd88c712ee261438e824b066a069c09282f29417282c51785c11d69248649080471ee9248645f804b12413e7e467826111a13e6e0d587f09ed7235c0d58f6a9f3308d450e89d313d226f41308c249eff161409c8f7e9eeb297446a45c38b863dd26f3c1bd1d563a8c0f18de694bb297402688c69f2f160c7cac4830b453e46463801311d93e3e0de825b004607da11ec0ab049608f44d14f8b837a094c1164f89812a0d7a7c3c04102f53e0602585c102f53dfe09b86c89eeb261c2de898a9edb0b6c7534a13891a3db22abca130d210bc617885c113be120c4ee42f18616092c0d5833504c20bc42ab48e1917e05844704f6f849a09546c48f6788fa365a795c9cb141e277c7b389b49143187c2b985830d3e32442d08f2b08fa093c304439b82c20e6c52e88a1258e23727b6c4811ea202243044f6b939a28744f089b71ecf1c747b2c33505e53d460de848104a218227a7c741105a49d4053843507fa0e9a6afc2911abd3d360f18dea9e6f2ba429192de9e67110c04a848d0c113cbe2218221016a0252795c61f0b0606f42d0859f079207da714c1bd049e07dc714822a9e53093c1164f259e4a24dc03b88c09e4b01fc03a88c89c2306f480a900903c63842791c5830b453c76002848d091200ba78cc5830b3d3c4e00287070406188c05d860908fa00ba788c22b049e3a9a58fc0a1163e408a787c09109020262634c719137e26e449d89b10c7231a2785c52b0a5e2822782c58308f611fc2ee425184a208aa76ac1bd045a08bc12880929d930ad4761c4e90b493a9e2c185a509122aa263fc0a118fe3ce2742c0a1052e409a71ccff7052e3ffa3efc7df0fd104f609e827304ea3faa09ec13d1f6138de0de93491e5137b616a87e69b6b12343024db1852a0282374c1bd0dd1363e0de843b087a08ba6c2c1e31e6135d603f85f71e85344603f8f42947304fc68845c38b82170c51c4c1995ea30626b4cdb11ac74df42fb85f11479354630f8d509ab33dec74084011ec135460de866b173e08ac2a28d3588860ad2693cc3b063e04fc52b857b14cd344619082fa98cb3194092811d1295339638e871b146d2c7658e8660998311846608234998f0d641a586c4998b15241a68145033d2b162a68ac49973072c2f88f3099671b242a386c48dd30d2415746b586b60262316c4470dc618b436286e90d6a163432d82d90a3a0e1c1038ec898c337b471c842f1c6d293e2a0884494971b8c2c6862d0cb61ba416c8d1b0d6929262a182b490bf217c5278a4900fe292a615c0371d251ad660d858d0dc6177c242862d0cb61ba416c86b518560ad42a38cc50d8930ae2c686e30c5a13ac32d46b585b2111c680834f063a048c1014105848a11d430b4097812e139494b8104836310bc2d781b08b8b1ad42e285648f931f2413342a9872632aa152c2a9054a080a5ecc7bf04ee09d47424bad890a331a5c2c2d726752dfe1c983b7084a32aa58bc0ad15812c4601c83fb18c129be55b925b272d156612783510ab1105637184148f67356466a45f9885e4e0c10b87b31a3e17e21dfc09314de025218ac35717590c3e1878b8506162f62187c319062a0c3c5bf427f85860c4c066827f02bd034e31f80d3077d2c3658b8b0d0a5614b45884b0d962e2c342998c2a962f14a42978531162d32660448c048ca30ca43284c8b8b9e1042634c1a510892e3606680cf13712dae6588f9496770eac404872c908b11bc29488448fb71c5c911429d8e861fcc3ed826f0539209629484db107e20943dc4b1f842e3bc23dfcea70f7e3b0a57bc2611d592b5e35f86ee8ca30b64328828282c32b5c0b0492989d23262398c0390e6121de24282b48f171dbc43b47718072320a3b4c0070d511ba6316858d1719197e374865b1972197a223c62d088d1cb61ca857e8c172dac72345918d060d3c59b43ed848616421edc47d0916024a098c43d07dd035e0278d6f099634440d481a501c6035c3b8404f809e31a44948d68809f013c098841b07b6000c00380cb01923c2c6938c8b007600fc65985b91ae90f9e28683f287b704c420d804f07ce349c1ed8dbd1ae90f6e20d83e71a4e) (q (ReplayFast.packedGroup 6 0x7dc066823702c10bc671e8ddf04e6376a103c311058606f44e4891f11a60334121816199123f04743829102b5025e08c8125000a00b481681bd0d42081c202843719ae09741be82d5041614bc0b08a0111f2272448f88d31362011c0668fc1012e3a1a0b0d02d024a1a8408c8207080a10dc002802d19ae0b5412e837d041614bc0b0890711be24b417889bf048637c20b0d02d024a001401686a10232081c202843719ae0adc16a825d06fa082c29784af1ffe1c6c27086dd106e22f480288f104863d9447b8145120638944858fa302c218ec4844837802622fc46680cd1f82028404bc295052e025a257c8f5119e24644d680cd095d1b760508e3d09c21c6c7ff8659117a239c23b83168cb30a5414b8b388a5f001401681bd12f226244be8f7512ee23b47c88dfd1bfe380c13a829510a510de002802d1ffe25b44af896311d62314488871b0596004c23b831712b210dc1074317837a0c5c1218047015637846af8de4886f16d42e885d312de2594297831b06d6012436e4405824a160c54842f191be24b4024804714222c944c442079e3204962a780070b0613a415a8489090610dc1038405106e04940a682f10bc22d0475342f1a07a04940c48837040e0de42a784e9056a120c244820f12420bc43048eb7209a35a2178c54f09d20ad481e8125030e062421b81bd1e21049641b8405040e153c27482b5091210dc6728659207a03b41bc848307de11941d9902d0b0a160c350883d269a1b243658c2900de025470b8d15124204947598a0b099a26145c785e7131a3cac55f89cb05e226d241ec54f09d20ad41bf837d107a48b47534837840e20860b38ff702d910161038659207a03b42a784e9056a120c2448583080a1aec2ee88210272059a410c20f124212446404405840e10dc32c854f09d20ad4241848906f216142c18605198a10142f08cf706fe1bc42488660880b0de42a784e9056a12243028cc5040e0cb410583771fe2146c0cf42078a9e13a415a8483091200142c18067104217747dc80050a9e13a415a848300d2208410384890b0617742da80670656010421b8ce50cb240f40768fff08ca0de481686a106b61af435d820305c210140cf806f012a3ca42f388371e5605ec51b8905143a36ac5074f2b9ffe237c45e88d711aa36ae27285371e6d26364c2817b11ae0f4446a4985943a0f44507483791b605ec517440586b603b47ff83ef0a9e06f408c818702ae182438984d51b563e642858f2b1ed60f44202450b847e092c46444059e563dac29185370a161012410c0050a9e13a415a848300d2019c195903d09120de45d9820d1fe209340cf8609209a3e9a285c50b106e208221bd03d06f2153c27482b509061224002843700ce01a419586fb176608347f8824d033e18248288fa68df70b745f58575899a4b7221bc2dd0cb20de42a784e9056a120c1f7848908ca160c35084370bba2fac2f08e170dce4b746e3820b0c1202546b4866706ee08dc0cf8fa70df510de81e83790a9e13a415a84830912083c2ba837f086e181466286f11f5a248475b8d69099623844c28dc091c326044c385ed131910de2ba837f06ee083c16e8659207a03b41bc854f09d20ad424183ef09121a8433c8dc720a218dc3048f2f07921674661904302324d8c6e9816d124210dc6f1801111c115d610782dd0cb240f407683790a9e13a415a848307de12240de883d245a33dc1ad8dc720a2080c31b86090dca3a5c821818702ce248421b8de70aea378a67bc20f0a9e13a415a848309120de4302903b198a35a475b89211f4e0cbc0b5457585ba153c81e80ed107a48b4107837909d20ad424183ef09120d6c6e382030dca15d48214659a07a03b41bc854f09d20ad424183ef091200142c1865905ba19442ee8d1b00d2048c67b8921107a48b46f190431d6a15d62ba85c3208120f627483c90569196641e83790a9e13a415a84890b0a160c7d8860506b60a1c32c865b09224d1c9a046598a9e13a415a883d06f212247d88605050e1614003865920a71aec24f4fb186f23ec420e80949f63153c6a4819e907b40f40c3818906f2153c27482b50906122400281bd050e048c5f5822b107a18240348cf712423ec4214904d899a1c4a7d8c6091f463ec2821c20f11da23ac47e9045117940f681e837f070a0a04002854f09d20ad4241903d06f20ddc0d08ff100d2160c24485e11fc60254794819d070a0dfc821904d241e41447d3842912421bc43278c819d122e366408b8d122d414633c8712a09b00140b48570a08b012c55f8de6a08713a481e83790a9e0ddc0d08fe3012a3ca475382b4a07b153c27482b5207a0f0426b5041802223520b0c90902c2239a81ec54f09d20ad41bc85850ea640ec04a819b06be373c9a1503b837a0d5c116502d8a9e06f40798baf06a60704159902d06f213a415a8753091608b404a502d81e606f41598353055a0b3c7cdc67d1fb12dd64b38b751f35409622083b084f71d9413d819c8ec304f48a887612155335e2c18cd6a02f003c00b801312ba233412d922ca01727344c985f713b53f967f28606a01316142c1828705021b9432d43ed923225e44e489cf119e11dc067852d00260fb2802c8e711da011c45e49b38c7a26ca7ffc1ab035222f27fbc32f1efd3fc612b824d01293f962c285d104b20e1c3624fe38442) (ReplayFast.packedGroup 6 0x2fe15a84ed017d06662bb80b5012e153c00381991efe10a4729835b06be0ad450984cd171d0d7e05a85770332001c2a78f7f0976394a0ccc0b503320d7c04b854f0c5a123436ec4bb056918b62a7819906b6025c05a82510c1241442c1835f171e13040d382b4833315dc2a785850d96066415a8097091a122c2c1862d070e194e16e859e8c5b160c246848b04b6168a0ccc097016a1614365834d04a22ddc2a780050ae6066405fc0c1017e096c2b84251837a09420ccc5771f4e001405a85850d960d345bb84e70a9e15cc6e784c109d613641f98119205a06f4350860d0c5a2a1403681990ae217441818d69171a3f6c7f982971f7518b630684e70ae6322c208862d1ad20a1c2574577816a153c2c2819f18520d343654575971a3f0229bc32d1a49066647a81a90fe102d605a854f03320d6c2bb4199816a13a42c184eb0b3e025c0cc80ad016a139c2c280070a6e37346964537833200142a780b509da15c404b808b011218342b980b103ea18a42c285830a6e1b1436185e5069a349a29bc097011602d427381990162022430685730c52292c27680050a9e15c40fa8287015a20845c6858509d640b434181bd0dce080c0c98fcb20160b9670e8fc08333025c04580890c1a02d427480050b0615cc2758f1904be0b942d28cd71f7a3ee42e88dd500d902d604b854f056a122c24680b501660662297c64f095f2e347e54125a0a2167a04bc125012e03b46aa84ae8a4f3a8c76082751d9912be2768005005e0442052c0a526f21d744ff8a27141e208c3dc4437919a4de44de415f8852057a0b0c67909ad057e2a785850eca2d2436240978a9e161404b8161064e10dc16e84eb02be194415a89e70d8a0d6c8288c291e5e080a21bc005024a00b40b083ed8b06325466c439b837a39e473e82971d0505861cd93630a9e1ca417f80970a9e0584394832f024a193c0b6800507da317c03443ed8b0617442cf439b812e20d40b0c097024a0014016854f0b0a160c0de8f7f02c2139c15a880f0cba0b740f786c506b630a48288f2f03ee365a0b0c005005a16142c181bd0cc648d40f7837f06fa1b140fb8160812f0494002802d0a9e160c04b806700ca0c5c12c85d3090a083415a837d09d6316c2d24317862e0954791415585ba3ea2066c5850b06196c1434097819a0a1c0668125000a00b40aa8583012e19442d240978a9e025c06689e7024a001401681550b0a160c36286c906b630a4791920109d6414415a85ff1e650c5e002839a828b160c0de8144819b033418b8005024a0e6e01681998b0606f478c814585ba35ea066c0970a9e16142c180cd09ce0ad423f8491096a051432e86e5269a1b2c3b28c29099a31e404a41458a9e139c15a847f0922161432786c90d860d340cc90510bfe0252066c14503f2153c2c28583171a03343308e8909d621dc49040cd819a05140fc902d024a0fb415e8005171a3f0418b802d0b0a06f41cd837306ea0d341ad81f70d8a1bc42e7892117b2213a1cdcb8d028a07e42a7839b056a1214202c9211d110e6e2a78576862f025c2a78377033e0c5c129809508fe1b7a18bc09706fe4d342a78377033e06741c28005028a07e4092802d0b0a0c5c5398f1909d60ad48128f2f1b82414436286f10c9e2e3474480371c023f0c1b5c3b70f890c5e0f28575040f0014016815b8b0633620a2c097024a153c103820f028a056c1bb8259033e3fc42bb82f1856a11ec7828f1917d60c5a103c0cd024a0014016897d12263e4410381550b060a1c70080cf1952260a103cf751c0107962c186e31496306c2ef84e710ed056e0928005005a153c2c281bd041e05141058b3d06e60df437381f70d8a1b240ad81619b8e3f620adcfd5149641446cb81b4819b025c0928005005a3ffc816854f037a1a8447a88f9117a239c06688ed041e16d40a288f105720c4c0ad820b167a0df437388f703ee242419a88eb0e320dac123935882b708dc12a824d04b223ac5ca81e51209051619281230415033647c88bd08ee239c002802d1ffe011c066815511d633ec15d814482ab06f416a812303ed033645e88e7008e090c47c8477000a00b47ff88f105e233ec47580cd245a0dd41be82dd033e4d34483806f11ee1c6c053874102a903361bf934d15ee23da04bc125000a00b4816854f037a046404b82dd09d60ad40af80cd11ea22f447388f105720c4c0b081f90486011c1788cfb11d616640fb824f120a23bc38e833d02b6175c5c68dd91f7d05860668005024a025c0af802d11da058410784290dc60c5a066c005024a025c0af802d205a03340b08429040e1a4c18bc2dd000a00b42c182c30ba23ea2161c005005a25f44bb8f911025081e27582dd1ba64d8a0b0c54f09d60ad423282dd023204940038583037a1a841ad8dc720a23e8c31b85e71b2e187c62d81f70bbe1aa4489898b046e105c1cd415f850e194c9b140cd8a9e13ac15a846505ba00140168fff019a26c44d68917119a405c15e8047028b317418b40cd85ba0464002802d02c2033448f804711a503362a784eb056a07e4490847b090a0c4416184651ffe12bc27180cd0026011c71e80a11a2e248c4958291052e19e469f8930819b0c4408c88bf11ba235c066871d1f823e7c0a288db0a4e14dc90b815e82c30c441618005005a06f410384af05e2005c00988c5117e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4e5868a810626058c649879307321cfc162c2c51421194e2c18bf502a9190e2c1865318b509b61d88def04da3cf41db8f3a84db27fc2f889f88333057c00285830332139c27584ed09d200b413685a50b3e316c5d6837d00ce18b69b1923484db09b40cc45d78b0a06f40ab8cc70e0e1744302426d89d20014276802d09d6160c2d2823d89d213ac2c18c5b1252167c1be8b0a833307e404b8583037a066436685d1065a08f42e9826d042a09340ab820d15461b8c20d837907be168c2cf81df0d0a175c050878721f6190c88e426d8c12181c3358379060a324423d8f6f17d6083211ec0970d7609b411e82151fbe024478a423d84da06642e885830c5a0de42cf832d0b46095410682dd18b6003c2da854b056a11ec23281df0836057c02081bd047a08bc22985d7a1360be63c380a084db1aec0cc85d10b0618b41bc859f065a168c12a820d0dc60ba416e8dc702be15ec199800518b6003c2da854b056a11ec03384650ca21a140ef86cd008207e404b81bd05f2190c35f823d1d8a08bc03784371b1609b4130826f1f3e175c4f4423d934623244cc850b15f24afc11e46bf842a3f7c0488f4485f3161435f82f90d951afe20d8097037a1afc1ae8215045e114c050878721f51aee0cc85d10b0618b41bc859f065a168c12a820d0dc60ba416e8dc7000a16d40af854b056a11ec033857b0ca2077c20d8041012e06f435d806f1e1e114c21b821521421a7436f8787229d1b7e13a91348d77025c0de822f06ba0be617c81ee8c8709d432191e68c5b066419685d1012e06f4049822f062a18b46b48f1f1e623d4c35d8bb3041a4a441c282550ac20abc7c28297119e274c7a6895e8d77025c0de8093045e0c540cc85d10c5a35a47a98f1f02be01042da86e31f0609d414384368c5b06642e885830a9a0ad4316848f0b3e176c5d990508c5b066435d85b70a9a0ad435e8097037a024c1178315065a17440af80410792120c36f8375188218b236fc54d18b62aa46e3905117d62eca316c3c107920ecc0de838505ba083475385b524523e649bc8613919a351c7cf8c248ba7024c22b8d348b9b15e437e89510cd224f20ccc15f000a14dc15a8199090a228c033832b0963189410641998a6e0ad40af80970b0606f40cc8bb309620c9423d809302ae182462f82dd20a23ed2258c15f0a6e06645d9800500ce0cac1068255096212fc8288aa8897f16143618a390d8912c604b815f0a6e06640028067065608341268255070a2ecc15a8007037a1824303866b087e3c4c1578429982e135a0ccc583096217720afc0970b0a06f4107815f0ba6176c29b8429097e066415a8f05012618246638156897f066425f432589d20c922bbc47b08c212f625e82b48853083c0af85db085214de2c2854319f110a60cc842902be083c2ed8325000a12fc29b802f0aee2cf41c281168aef1614362811702220dd48264537841e057c2ed85d30b0a160c5a0825519661b141058373024912fe107815f0bb6161412b8487167a12fa214c15f041e176c0cc83250b0a0014214802d0062121c5a084bf99660ad2214c15f041e176c19285d30b0605560aa8f18864b161424184a519f20ad20ccc20f02be174c0cc415f841e025c2c2815f0ba2096452b8b3d1a5e0dcc1be832519661b1425f8429091a329c15a80990bfa14c625c8712897f17fc56c44298b0a1b143648cb30922292c6e384290c321c4a214c0050972133415a8169091200b45c68cd71ada38020afc20f012e161400385830bba0cb4105837702be150c2a686cb05f64ae40a443159e4a251446b807313350bc600380f5012206f470882f108523c7a178cf2510be251406f89cc82bf057c15a819989d613a478c415f841e2fac2c185dd065a082c7278255046e0ddc04b8e170a6e02442da81f908ca15cc0af8c3b02d6066418a84bf0a3a14c417888c11192237446681a506723f7c38e85cc85e3025c79285b503560bc419c8073122a26444d183130582175a178c0970d42253c49d89450e3a0de41788f6519da24f2298c577035614c44a7893712761c747ef83370b9b0b0418492050c2515de460811d117d14c608e8aa08a3b24fc4688073132912fe10785831c2e3c5412a83850b0606f46f781e31d4e168c7b78f311b8e0de46b44315926623144ad896512d625744b0891100e60c2408e853100922d620ccc0050df1057e232820f17d6160c2ee832d0416393c12a8385046e025c70b853703f21a845cc815f1fca3c8c1bc8d69062a0f241bc83b3012206f4753819905d210a479289b71b321a72214cd851bed0c566b48933118a259c4ad897112ca25ac2a0857900fe3d3c45641999c56432c85c8ea51e3e02742e6415f812e001c35e86bb029d02d610785370bb9025e0af8097016a0c540cc851b0a9e329c5ce8c99033e30a424880ed0c120dcc1ba8d6902ce0a042574315816a066404b854f000a0c5415a8487085201b409c8d4a8853025c2a78315056a121c245848d016a10a45ce819f17661bec78c44298a36066218ac1990a360c520aec77d252a4824445815d122e24b41628924862b02d418a415f816a025c2a78481056a057c18ac4bb1739057e002854f012e02d424080bf056a066428e813908be3b9425f8c3702be0c5430385d1191601b20ccc0970a9e1614003819909020ad41afc4e7093d) (q (ReplayFast.packedGroup 6 0x25d449b899b132626444ad89a3034a0cfc29f82b90622157c9418182827b3c5c63f8cb5132104960358adf012e02640af8315058a049463f8653126e266c1d8833f0332153429b80bd099e0c8c378832505fe16d409e87e7070e058c12f82b91ac6069a09ec097013231fc18a81990a9a26a405e8937067e266c1c282b705ba2d9c0d389a5008210b43348c14824b025c162812504c207ba092c097058a0c54035809902be049449b899b132a0cfc09e832505fe069c15b82b90fce058a192c15f12ea08dc1208245070e256c4d181f517e904f604b899b132a0c5456f842f085a04f429b81990762445a09ec097062a026435e8d6917ea327c143813d02c50bfe4ba831103dd069e04b89370a7e069435087db1352153456286bd0d8219e40cc89a7134226944cb87190a4a11a427087f2824b025c162806b02be3f7c19e8125034e24d411c82ff16da24ca17fc15f012e24d418a86a104b60e1c15b82dd05b60b544a888e902c61c6c0d484e506221fa495088a70e7e17344aa8ac50d7a199c5bc8952834f3f7c04b82c5062a01ac04c815f0b0601fc4c082ff064a0e1c16e8aa903ea069c06143259fbe0c540de825b1c9e259c0b181cb037e425217fc097000e160c0de8bf504be0e1c16e81f50b4a259c01281cb01ea23fc06f9014824b0c9449f406b812e02642c1806b017a049417f8315058a12345fa825f194e066415a862926da0ec427384eb0ca616940fa900902c6098449f8995064b01fc4f042ff812e026479c806b012e02647a182ff064a24dc4c9826113223c1c08e923712290c967a28f1504ea0dc419285f5190d0dc600383970d523cfa192c0a11e2a19ec42581cb239e2b7476b42ff916e26544f085f51e8a15bc78a412580d6025c04c815f024a0bfc34b85d71e860c941b8899b139a098405089b703960b544b34697812e026479c45d780d6049417f80970132057c7a1832506e225144e682611e0e26dc08e8283064e248a1b8cce50bae253c51b898713a6268c0d2853f067e0afc185823906e202843d082950309175e2f889930af709841c4c28713210c964f489950be2278217fc09701320b746e382579ad23d0a092c06b017a025c2c183150332049412b82dd1b8e0d742d1825b0405095e03580bd012e0c540cc8f1883df0a1c0b1412580d602f404b8315033216142c1837303de0ca409286c483df0df41bf806b017a025c18a81990b0a001c2c18f191b8e05143628d690d96168c248832f004603d412b419989d2122c15a40bd8b0a150c652406b812e02640af80050b0602f40cc806b03de35a41a7905105f60dfc190806d05162d9c2cf428b800a01b404c828a83df026400281ef00da329c145c315124239ea035c199017a1da404b815f0ada15ac2a685371ad2402c19182fb06ea0ddc17f85970d3e1664269828b01320ec43298005014200c46958295246a01ac4908d6d1bb90bfe6b4900b0b0a1a0c0f78099000a01b4653831512420e6a0ccc0bd0332153429b8d690646173c3784199817a1da404b80990b0a001c0de8199056a139c27584ed09d203d41d8865305fe402c341838905f60dd43f3923506490e260de831d06420c965c68e1c85ff12e45624199890a35a41a7905118bd02f600386a9017a066404b80991e860c5424382ff0a6e0ad420984e709da016c27580cd095d0bfe04c83b10ca63d0c850832305f60dd43f3816304ea46142ca918a82c726444db807f127502f60cc80970132057c0028583017a0bfc37885e103de01b4653816285ff025c04c8199017a0bec1ba87e7069e057c2c286c3092207bc0028583000e01b412b8eb701ea24847c78ca70b4502f60af8097000e00142c1837f06fa0c74190806d1d6e24840608ca7017a0bfc12b80f50046168a12bc169095d06660af809704ae0dfc1918321064a066212bc09702be0bec1bb84e9246a066424184b518c5066604c800500da2d9c0b1c31512423a020afc58502be066402e805902c613a4245825686270a5c14c9014858b24f44e6807f1325058e0af8199062602e402e858300b216140b1859f09d6095e15a85430a9a14dc3658a670dc636ca0b1c15f03320c4c05680b900ba160c12b85d10a6e0ad427585a503ea175c16286290b6a15ec0b184b71981058e0af8199062602e429b82b509da139c2758059019a3f5c5c684d9015a003c02e804103f2025c2c28007037a0ec41f781631bea0d3c34180f51f260e246d28653984a31fc4cd438993aa2b844e788f5110e275a0b1c0cd171a160c2c28661161a1a5c0b142c582be066418980ad0bae160c05c85d10a6e0ad427585a503ea13b402c84e7019a2e342c2866100ba2c3426c800f0082025c4948bb31616299c7d983070bfa058c4db893b136a270429f8c6882c70b140b18faf1fa609d47f342c591f2247c1c489fa82c72a040b1878f0f264a0c39f82c51292267c50c89e300fe14fc08e8dd6858b0e6416245d7837a08bc30085d686270c4c3298c5b0c860dd41be82dd1f1627f4585465382be06641898a8f0bae02bc2c185a30b4a174427585370569175e0de85d7045d0c4e0cc83130ca51aee4b3807f12650c4e0af819900b2017412b8041012e160c3508f0f0132152c15a84eb0b4a13b427384eb09b206f462d9229047a190c5c685d10c522c342da8fd71f860c4c500883b1405) (ReplayFast.packedGroup 6 0x252c2918ae907a220e44154311834a0d941a3833f1446290c51989db08ce3cdc16884e51215069e09284e906f2011c2f3815f012e160c0de82b50332119424183db09121d4c2f086050c121c1c74b8cdf0de20abc96e81a714ba250c4bf89cb1422283c50a8965034a0cfc18885bf0ac5069e49d8977119a26f44db89b500ea3e0209ec63f18e10496023813d06fe069c35e861d0de214dc09246bd834e011c34b8125824a0ad234bc54b0a9a181225fc975062226420d3c56d0ae612fa09ec047027a13b40d3837306fa117c15a81170d0300140178f1d05c302cc7a841a7827a13b402381a704061c1c34082b50a960b82340c0470e0e186c1a5867f8c0e11fc306461b808e057c2c285830d8a1bc430d860508f617822fbc5850f29179604b80070a861792170c0bd028b0d2c306413d828a04f4170820308be049425f45d789d6169225fc0471b2e0ad222fc537064602f21c7c32f097d0b8616e82e0828b0e3c0028031028a2aa21c7c0470e0e0dcc09e8585071e1a0c275861f17820ad43788536871f0dd496e8fd885d311fc78c413d8b060ba42d240478b06011c174813d059e117c1c785371d910e3e09e8047059e0ba42c185d70b4a06641c7889a8beb26dc2fb89908bcb298c05e45d7827a0df43788047059e0ba42eb85cf1551175e04b813d070a06f41ba822d0122011c16782d1000a00ac22f837d188a0ba42c186a10b4a0de42748315056a150c05e82fb02322dd46f78f150a63078c050445f827a011c16782e91d4d103e207806883df142417d413d808e31140de813d06ee07bc0e0413d88be1614023820306921b1437886cb017a04f40af85310a3648d2298c2e90b06124429884a50b9e167a298c869037a2e3429882b50b9b12ec2bdc4b9056515c62a081848a63160c002806d00d6101222fc047037a0dcc69981ef899a0aba09ec585037a393c1668e6b0dc20a0c34083290d89011e023854b000a057c09e81ef00d2120415a806d08be0dcc1978531097d117e0f780470a9600140af813d00d2120415a84e70c5a01b21c4c1bd011a08ba0f7c15f008e04f40f7845f071115be49d8977122e26ec08f8aaa88bf308449085830a960a1c202880f171a13b415a845f08fe363c4dc85e116962afc4da445f97b21efc13e8ea0871307bc0238379027a152c0af8097000e0e2415a84e709d613b407a8287171a3a247e1845f14d613541cc804d12f9135614389b5139626cc508445f9502247a1c4c583090211fc78789210bc23adc1098975134626642e08c190711084e7ef8e7a83df04f4023837902be025c2c1821303de3504192809108be335c9168dc70b320ddc1bf84bf0bc21bc222fc54b06f2160c1be82dd02d6167c5cc847f08bd0c960de824f03ee0dd411641ef842604f4023815f0b0a00142c181bd064a11fc2f081f309aa07bc11644d58426001402383790b06057c09e8325090200b416d847f0ae6324404b809102d2135411a8b9902cd157e100912c874724d403988c686e325d4464804b13310c962a58379056a13ac276802d04b6167c31492b90bc90c660178571090236fa109c0470a960de42c1821305ff13ac6be82b48427011c1bc8fd883df0dcc3788cc6834f0b747ec413d808e025c003847b034e04f40b3841307d639c209ec1a7008e152c23d82b509da13ac1bc80050b06016c0168cd9012e06f41ba8385176204f20d3c04706f2152c23d82b5000e04940d386a90825069e2a5847b056a13ac273837902be001c002858300ca096c2cf8629081a0e8c22c413d8a9616145fc857707d610343899328824b13ac7ec404782be025c2c28583037a011c1178ed501260dcc1ba837706960d646638283017a1b2c378819900d60ad40da84eb0a3648d40928dd50b3d049615a84ed171a001c07a858509d61a0c0cc81bd1f82387449e89cd135a276c4e489cf13aa272c0d2853f0e2e18f4422406b891a3bda023c15f012e02640358119024a04f40d38975126e266c4c988c9034a0cfc29f846d0486060c3cf92830e82029c023891505fe0c644c8831105721fa46698cbf04ea32b20d3c13d024a01ac56f8119012e02640af86a118fe3c540f781a705ee084c62489b7127626b44bb88cd034a0cfc29f823908da33ac3cf92830e82029c0fe80a1196e0a3c3f4421385c6026478a8f4518fe07bc343800701ea0c920d3c0991e2a07bc63f8119000e051c10981a7063203d46d88ef0834f26bc4db893b034e25da18cc327189104f6092806b15be046404b809902be1a8409e80bd03320ec4329837106323c521b8c9930af6265218cc199076207bc10980a10d0e072c17687a4842724f44bc89cd138a069e29f830b0fc904f604b809900d62b7c09286870232001c17182f7027a0adc16e8213034e312407a8f15063231fc7a28325864a22d433d4325813231fc7788687037a0a5479683970add0c6604b809905ff001c07a8937132623bc06f8ef08427025c04c81251e2a04f416e812500d6025c04c815f03de25d449b899b13260c944d28cb5062214fc38d82db0cfe23ba0f7c21318fd069e04b815f132226dc49d89ad12ee26fc0d2833f0a7e08e438d8ceb0f3e4a0c3e587e90632270410c86bd0bee270a09ec12500d6046404b809902be06f43f3838704b6097c09e81a71e8a3c5413a89bd136e26b465c895c834f))) (q (ReplayFast.packedGroup 6 0x4942b685350a96150c2a6899b088e26a41a38c01134635a4122846b073904960af806512ea01340238097056a079478781250916121c24684811332268c4cd83b10b8207be11281ef230210b48bf41ef885e109c8c441259e1e24dc0928bf90906266c0d3c31507620892092c8c9116625d40ef800500d22664081c04b1d6e030602581bd157e39fc75580711a6e4e0a032c04d03be011c0af80970b0a00142c181bd045e093c192822d06e60dd41ac834b198e02f436586e3056a0f6c81280b30126106c9808b271d7e167c03480c0809b077c04b8585009a019420d854b0cfe0ad43628623090211fc23d8607042a337c1bc800502be01a402386e503ca160c1ef859f0aca03066e9865102da248417c8dc1172e3a32032c04d0bce025c350860d0c0a093c2cc87ef056a14d42a180bd08be0514202834b05f6080c03785d3023207d41888d4d00b6069a026c097000e06f42a687070e0a0d5415a804d049e307c1158e2907b6409416d80f509ad01362a682b51b12025c2a682b51e1e011c0af81e50e0a0d543838007000a0de42fe848108f610ec21f806909ae03d416d804d04061b9406089210a12040c7448eb31b820194360831d0ade165473b82731cf9019604b8509008e057c277849100c9040e4bc897507460e6a060c0470642059c28d84ee809b001c04b8355009a03d2032caab01823ad403285c3128503064ee89e313de178c4ef4065823a24bc75a404d85b607cc08b4047808e0134032854d0e0a040c1c280c080cb01940268125008e025c30d860d0a9619fa032c04d024a011c04b824f00ca040c30d81450cfd040e0268125008e025c2a687070e0a081a032c125049e01340238097020648d40f780650a9a1c1c103c4fd05690196092824f020648d40f780650232013402385e7012e1a8430d867f176a0e1c20285350a9614dc34b806f0de2173c1b241ef809a049402387050c360e1c16e82cf0bed040e026804706fa117c1038705018101360268287024a011c00281bd09ce13b42748b8d02061c1c145802d04b607bc11580ad26c6059a0f7c15f009a0a1c27384ed0662025c0d4828b001e2e340f783070c590cc64bb88ed01a2260a0d4c1a5035223a2145c4ed024a013414384e7171a13a42758cd706fa18b20f7c04702061c140928707102a13b42758287012e07bc49d89ad137e23c44c8833f01be1c6c11c855c83df001c04b84ed008e040c38281250e0e205407a804d050e139c5c684e909d613640028813005a1aa425b936302ce20d458b805b0ac63b940f788f51212240447e876311dd07be0688949139e27ec50c899f14560cfc06f846900fe3c2c3cc4103809a0a1c27384ed171a081c316404d809a040c1038125008e025c0f7861b0cfe14dc34b86190de1081e1b9838e83df139c316804c820701340928047012e1534383870502060e141be84fd056a139c3164103808e1c14032812506aa1c1c2a6804d02be025c2c180c109ce13b42748cd7050e081c00782030b3e0c1c19785ff0ac6040c7e6813d827a31c431c89be8207260c4a489cf1202267c19f82390205030645082b480cb0b7496e404d8b0a001c145804d0d820d7c198404d851604940238097028a19fc032834b009a0b3c26a8814809b019404b815f008e04941458ded0c3a051433f84e9009a0d2c12884eb040e139c00386a90a120bec1be922d028234b40f785be80cb025c14580c106ea0192060c0470c1a0304227809702be04941458ded0c3a051433f84e9009a13ac10384e7245a050469685bf03de1ba41a484d5898234ca0f7c585000e03d434184d48183011c306809702be04941458ded0c3a051433f84e9000a15cc02684eb040e1614060806d03de0dcc49486f10d7907be002815f024a025c023828b028a19fc274861d09d6081c2b98ded009a0304036860d0b0a07bc101832312521af636182c387d610420f7c09700cb0df40f7404d89d213ac27385730b0a001c0028065005a0b0c66b82cf125203d43418419009a1354504467f856a188c33f8405837a1012311c4431b6a174a30ec28b024a011c04b81bd09da0b6c1988bf30ba6051440c8607080b0d2c64641458a96117c0a285e486630494023815f012e15343838705080a0ad2145c28b0c36161436586c5017a011c0af84910ed20cc230dc5850d9602f40928047012e0ad430d837306fe354427e4331800a15cc27584b7097212ec198861d0826322c5c580648c3b06f4159828709aa18744f144d5800a01b40de82b3050e13540268979131226cc4bb404d837a0acc1438fc11c3a26b448c804d17b118764dc8ce7139d16fe002806d13062494504804d1d110cc62b981bd08b6183474b89290de10a2e04b80bd024a011c0af85830e0e1c1420282b509d613a42cf80bd012e057c02381250e0e1c1420282b509ce13ac274800709da0a1c10383310bfa17fc354809903ea24a4061841105150cc6023870702be1614003820320a60cc2103c38504b6081a202c00509fa188c127825b0c12019423d840489fb15cc40a8007037a228416d80f509fa0f7c26b4125850e04922b1c7190e36290227ec37909d2066415a809309122d721b2c311034f250c50b84fd0af10496023812506f2069c2a6853708be36dc378431186ca0c440c1879f0f4220b4457870114462ba45194365928a) (q (ReplayFast.packedGroup 6 0x48ec1cf84a10766171229bc047186903c61a980f088e7090c02584728a1f14e438045099d323ab41778ebc8a0f17b438145019a720e9a0eac24f03aa07da27ec6930b1615842d28489079905f626f817c89df0e54655445f80761e2222ac3970fed0ba623e82e8885308d43294411882238e20d8c395036110561608ed0835f15b40d74133872e04ca208c0dd114904f6250813c87fb163432f43df8b5e1ac21d1c55517750e761a38570873712146ea40eb86a603aa1c7c6351b990e0e2788dd286cb1514664435788aa0ec21aac32315ad0cc60658e30862315545c7404f809e35ba17dc3950fe90be6349862b0b16196c1948aec85e7153434142ed841e095498d42498916009c5ea4245853243c2103c4eb056907961398f1e82bf089c04c40bd84024bb205bc35706a203d2053c0050b0600b41c486010b3d025e0078013002e2a3c66b88c480cb06a447488f912022ab44858a4f11f9013615e82cb13a9011e026804709d6160c2c284e70cc2196c3728a78809b011c0af8097000a0134053820700ca07941f78c1b016e123478e848900d20ec41228dc1017a07bc4fb8eb31bce109c4b341ef940e250c03a88d4817b37041f780bd040207bc84e4245926a260403a88c6817b0fbc6e08abf1d66109c50340b7808e057c0f28c1b00ca081c053806f012e0ad405e8237016e0c5412f8628846f06f417641e580ca121452482b50b6e322c29b4065840e029c0378065009a057c04b81bd0d42079415a854d0d2e08bc4ad89371336268c6b489a9049211ac1c1857883cb08dc1e482070ada0794053806f0c0a1c1c0de8b9f012e030466f82af000e4c842144237837a081c2b681e5173e029c03780970182337c3028707055e013400383b10d0210a2103c04d1b0507be2d68ee8814f01346c180a6828b160c6be40a7812e051405381e50a9a02f40f7809906963b520f7c1bd045e095a0f2c065009a011c0af80970b060ad40f28f950b0607bc1ed85a283df0fbc0de822f12ea266c4cc89a30b8207bc1d883c303320892053c14500ca0134023815f012e06f405382b503ca123478e848501260fbc1178224814f05140328047012e15b429a85430a9a14dc05e845f0b6e111c9b28629126e02644cd89a906ee08dc12f834705f6232408c846d03061e7c3a080a7008210541034145808e025c0de824505e6121415a8a490a9a02f40a280b70b6e111c1a58d0904a6174c11542f3848a01342c186971f2a0ad2122c04d012e160c12285d305e61a5c0cc85a285e7025c12280990452174c7f185e70d4212342ff82b50a6a150c05e845f05f6080c08c82dd06c909160de8245056a02f434b80b705db0d2c3694245808e057c60d83ef000a0bb430286090e0e094412242ed87de0014246824580d2081a112c00500d2256c4ba8999208a2322032c04702be025c002821500ca089404c8245016e182415a81e5091a121403483ef040d091604b8215044a02640328245056a150c2a685b705da095c2a680470a86111c22f80050c520ddc451816d0bc90bb6023844708210a2e1408660848b025c10a822501320194026804702be160c2b681e5048a12147ca4245800a0fbc10380690172122c246826d1e8508960328215008e057c04b8007000a152c15a81e51e1e120423d8069044a1aa40824225800a11ec240815f00d2025c78780470a96079421d82079e2a3cfc7a08ba11cf5019610a804d012e019405b82b51ece0306304848d062902de2a5854d0c1901960d38fdf009a011c0af8097000a019415a81e5016e120423d80690746157c75b40b7842a160c18a848b1ae1019605081a71fbe0854023815f012e152c2a1854d017a111c35d81cb03c60b147238065126a01fc4c04065862a157c75b81bf02c602dc370404d808e057c04b804d00ca0854060856d0a96150c2a680990b6e111c0318c011ad23d0c18a825b0186009c1d89125225a446c2138a1d1302170428040c1800e1aa406041a79fbe4282060c09700ca085415a8f0f008e057c0f2804d000a0304240847b00d204141d18fdf1d6e157c85041059e2a0414109810312fe0bcc1fe84011eb9040e1008f408183030404b8065042a0ad4787804702be0794026800502060ecc0cc8483062a01a478a8105042617c44c08d470096281a082cf7b1ee62e8475b41038182025c0328215056a3c3c023815f03ca01341d88103020a07bc2e08225042a0c5403f84871285041604b815f008e013403282b503ca03040818215020a0c547ef8487140e17048964105812e057c023804d00ca0ad40f280c1020608547878105090e281c2e08f40820b013404b8065042a0ad47878f150762011c0af81e50182040c176823f0c1e119424788d7082e010405392bd10da27e411f860f042a160c2cf8565020a185434285ef0a0e143a081c3b1042a3c3c49a897d130201fc2f88f731ef63da40818487118e3d84092c3b71bd5040e4bf83f91ec1030604b8065042a0ad4787804702be079402681df000a1da409281030b3611fc24683b1062a01a478a80c112fe0bcc6ac821317423cfa060c2ed044a251450388d701823562081c2151e1e077c002894f130e22e450781a7090201a408188dc834f287403f931f0449049610a8f0f17f212142418487034e2872032c0070d52025c032893702be25d402680470d42) (ReplayFast.packedGroup 6 0x150c02d90970dc20fbc25284190c1a266c4d486a7134e2dc44ba841d09d60ad436185d9090a0e4c6b1861a883b160c2cf85cf0af1106600a86fb0a861b8484b805b0a4a011c2c186c107de129438382b509d606f42d281df083210341c985ab1896436220cc5830df6150c15a84eb094a167c2fd8585092210640b385b51252173c20e865b0cca3f5a383c047076201741f781bd0ae6102c2048485090e1c1c284820f072618141db8201130e231c11788e100de37aa02dc6fb0dc2149402380070a8e1244360872307de016c70d84ad0cf2317a02dc6e10df614940238547000a1b0439183ef0746026449b905f1e72047418a8915090e016c05f4723808e12441b286a306f21c664cc899f0732265a383c0470d8617641c98509041e310a37dc6e10de316140038e2e8dcb011c52c46e1802a43e42928c0f20be2bac6b288548dbf278451186a71441199658790968ab311e41f783f30a1a1762292c047220d136e3198e2e872f06f492c4393a1fe2d5c833424d8e7200561cb8393002a442a106c24d045a0dcc1064015802a0fbc26d86df087212dc36244db802a0fc2256c6331d1e143424f44ab9c3e0bf224cc2ef04cd11e621e849887733cfc10b90de875f123404a439587de0fc421d86c48493011c6c640c5841a04a41074015872e0e4c00a910a803f096c2438057003e0312118cfe91fda1b3c7f5405d849243ea019c08b005900561c986df0afa443c00a8707072600cc37a911480671b7c1c984c9222500561c98395002a4424383857d09922f4a00ac4ad0ab21c1c1c983951176263c5b88a47002a28fc5d6857d22da1b3c8b5862f255d00561c9839522121c8c3838559131e2dc45238719046225cc2568393072a359c51a805d0a4a23940d5847907e60ebc502826b002a28b41dc84db101a1994418883f095614ec36789571cb633f401945598dbe12b437083931d5e130c2ac46e187261b82256c393095a4432370c2012131156625b85d884932d1c831423184621b7c2658393203508c636f84c90726444c3838393222a037437282310492156426b85430b6d156611882490e0e12b41c9839509d213ac2c78559037a161c317916b22820a64370455981ba0e4c1ca90ef053615642c382b3116915661ca839322d218bc375916b05661b3c4ec424984ba1b94256857d0b364c041d842318df61b7c26184b70e0e2f4c372823108720ad2118c6e5089203743838dbd173a08c43a08249076108c61c9824f0ab208c4117821f16c227d44e382990de11d063b187410dea28fc2f88a248e830e4c83e87411ec11d8e1c9899d119626ac49c86f500ea3d823aec37503ed126e000849a8df71bec372475397063bec5df474182e2251c461807712711c4e9948ac5261912f626784bc8e0f011c37286a90002363237dc393072a15f488446e3808e4bd2256c6e30dbe1b9426186c3095a1bec1f746fd881229242db46fb88721b12378d14b0dea4512373c0470fd51b961cb839322151b8e25b86de8dc30e4c1ca85a503be369c85a46df87260e5488446d3952a186470b46cd8b5a320a30ec81f0c391b2e3878d928d8b143415a46c388120ad2360cd4f20c11afe1c981a3073d040e73d81031e291af61d884d10701155e27085568d770b2c08346b18b6621522dfc3970b7d19fe07b80f48cbf032c3544653842e2d3490687d68c73011c90f42a1866a0afc150462d876e0aa2315c0010b0231ac5d1881b0c3b1ffc627461b84023ada30ac54f01da06722fdc4ed149117de1a58df28bcb13ac2f1c4871491171616d8023241d170600f802311e200220eac53f0305017602e8c22830314fc0c04135859e0752073c401040204d4639407d8b1229da03dc40d187101e61ca80790f6a039c5cd877500fa1cca03cc39500f2202c1d6807f00f62bba03cc73d07d201e48ca45218b024ca2256cd050569126622682b489272edc3d3401d9b3e00721ddc0370bc50916176802e83ff0e5c01e8a5e81cb0a5c072417384e621bc56e411b97f64a6414681df0f7903fe6d68adc81fb16b4028c03f190500060288001108d0146000805121f1039658392d881c30a5c56a40d5872e16b442a40518002014488480d50196162c0008581000e038459483c701ca13241d7811b0db209d496c87cf244238fc5c18fa11fc20e5c01f8d9481cb0a3414a829903b6132487840e18002132407082992225038606a80010b161324070811b04ea124c24c828701964b643e79221048a2c8c7028fa119ea33c407280e724fe2a0c07e80ff002e05cc12081ff16a62f745ed88310a4212b2122d2d90f9e48840008b831c7d046e72c917b1fce03e414c827323c103862498499099203542c5828701ba1624000890d0566046c2e2800f0002014413a8bcd179e2f2c07084db0a4212b441983ba82370a5412240e1a5b217043de40d58b160a1c065800100a2000c85a90bb209e3ebc13b85f721260a5496187cf0fa648848cb80d50992179407290bd1c4e03dc944934a81ab1db47d780dd078a0f1c713811101f223cc070811b01a917de000858b21763ebc02890b50b12243471385e581f2132485e82990ee64b0a2f1c2011ab917162c5800100a245ac7f382730f7a09942e0c1df0f9e21ec42c45bf807a1cda2c6c8610bf515e62d28c070b3d15c6601859e8adf2df479d455d87f2)))) (q (q (ReplayFast.packedGroup 6 0x11c1f580c105de44ac7a48427085a2d1c1c084ed26420ad2060c3eb024613b410882b50226014c09180471e0e4194213842d00ba0e041d884cb0786030466f811487d7011c089851f07ce286c029805b0b0a001c24f906f008e001c00286af0d56288c5108b7316421e5c13089b687cf286c0298123025608444a2411380a6048c02d804707de044c1f38dbf08161024107850907262604100873514e5047e1f58f4882270fcc09181130a1a36fa089c3f307de014c0918047037a15b42b9840b090a102424183b100ba044c1178cdf1db2181470d83591c521a04266920e8227044c10780530c1225d41c0842f0205044e1078053042a18241c0842f0be2040c4c340538246011c14489e100a60fbc1f98113132a17ec27686fd0816121c10788d112f601dc081411380a60fcc1f780470512278409181bd045e3a5c76e897b0226181424285fa8227001c0238289000a3b64690854706b2094427688d10bb21b0c03a810280a70ff40038047051200142528d2113c2048c4f284ed00a6153415a8113132a01fc08f870d0cf20ee41e88c5f13bd0ee60de83b91ee5047e2768d890569044e2a6804719be386c1ac86791c523a9a029c12309da011c14489e513c2001c00284a51a4214fc0de89f308220d1c1178cdf00a6179c4e28181115e1e8408f81128303011c14489e50b0a001c380920b0d4a199c33489ef13d60e0c24f411f81ba06f474b8347008e0a240c0811f08bd1296091821181da2e72091c0470512001c0028123042215d42f1829f0c1a12944f08d21181217944f29139224a141483445e5808e152428f429f800e06f411780b7053d129610885e30246129430683808bc7011c0038c290af32dcc07a44a580b6011c050857905de44ac7a48db9094915d6108812300b6011c003816f01ea0ff45b980530c1a10441c0857505de15e68328f071fbe12922bac0a1008e41bc6dc812b13411296216899a80a706f41178e9719be014c3024411808e0a244f089950c1a302468842118246011c1448007000a0844698841107fa2792208c007008e0a245ce80051a422784208899500fe3d2478385051e7d104627d8007008e0a245ce80051a4206f474b825f138a037c252805b037a3ff42088eeb084e13247fd44a598ca117e91a891a84232e74091805b008e084420c845f04be028414a89cd127a04ac8328f0720de109c357805d13b6130c2648e1a84bf06f412f445f88322e7402d804701420a5422f82ef0d5e3c1c1628b730c1a26a47ef906888bf106402d80a1052a2e7402381bd22563d2483782c502560acc4a284c9084e017220cc05b008e3fe4177902884232e7409182111de20ff450d894b00ea236c20c807f134110660de822f08322a5c128441999be06f474b805b008e0a2412980530456352469e43fd808e29a2108c123008e29a410843eb85de3c1a1c0c05b008e41a4177913884bf07045ad4211973a011c0de8a1b1206252c06f89d103822dcc5ad8a330c1a35d44d041679ad20c546fb412387e60fbc2c1850d04220ad41c085d9090a121c0b384910b46001401680470b0606f4736859f1b120b749168377024637443888b8d062a35a4771421189d20fbc02385850b06084425984eb0cc2196c19486ef0502173c16a8f2284230a1c1f9850d0976066c274857307de011c0de8491097213ac1088b8d02ce48d4206837306fe1b2c3148f18842306f4159828700b6387449e89ad159e0842067c3f300b6011c1448007000a06f469880cf050e26bc24884b913c60acc0688e1d1389033e2b9805b008e0a242c280070b0606f425984ad13c613ac159865b138a20d470e80cf1235016e02d82150df61b842a1849104be0fac1fe8099012a121c2f185fb097606741b983751a3a0a042ba43fd8dc21bec12f83eb00b6011c2a18491042a001c63f86090c1a12142fd84ad0e1e0dcc1ba82810bc9097e370825f18721bec2a1805b094a0ad427683ef06f2106424880050b06167c2d2862107fa0fb411e80c300d2059c2ba43fd802a1b8437d85430922016c25282b50976097c61c83ef06f210644fe800509da13ec01680bf07fa054482f901908be3ce2292c9e301a226ba1feca310ae9097e37086fb008e150c248800700b6129425681bd056a12ec15984b709da0fbc1bc8419042a0a242c18cc117a6149412f86290b4a15e4045835d0c362c5c0fa816704060ff414385748c371b8437d805b0a8610641f783790b06149410a84a5056a12ec25b8cc104be16942768491037a0fb40fb837d0bcb48d42ba4579800a06f4560802d0eb9097e1bb825f1581149637086fb00b60fbc1bc84191e3112961f78131087631fa20cc54309d60ad420c8395026231fa20cc54309d60ad410a83eb0bca121404a860918fd016e37d86e1008e0a2402d8543094a0fbc29284eb0dfa176420c452580b6011c14486fb0dc212941f789eb0a4a317c52445258df6011c2a1828900b626540de84b90976386c15989f3138a19a488244a5808e0a2402d86fb0a8612444f18007132a1b840de841b06ca1a8c1bc8d8f13be27cc4ee82b5095a0e6425b84eb21d645048a4894113d51066107897b212e43fc1008eac80b71bec3708525008e150c24886c100b60d941bc87191b1e0ad427684eb071300142c1859f0b4a180419283890059016e29286fb008e) (q (ReplayFast.packedGroup 6 0x25c246848b0166033e19285a2812f011c144809713c2014c4ca8a7b13e601240378007000a0efc04988d103263ca40768f8b12c234c44f480110bda37aa04bc071056a1194023828900a6265453d89f30e2e01240378007000a11e41bc848108fe11ec7d2851f13ba23444f489df1a4227940d5824b0a46150404b88f7019e4a2c92284e10eb627ac94182dd073a03740b440cf93be160c0de80410096385c106897a812f06ac27180130ad2468c4474071808e0a24029899509da13ac2748389008e001c27684bb0b0a139c24f80cf0a3d014e0298049042a0d9c05b81bd0b99014e10a8049008e0a2403888f709da014c05b854f0c2a0ad41ad8096816f02647878d5a80a7011c144807111ee271410a804900b60a540e5805312c203b416d8f8f012101c60238289138a0854024805b000e03dc05b80f51b52064c59b84bb056a01c404b8297099a03ee07d9128816f011c14489c500b636c40294097808e0a244f98215009206f4038851f13ca336c60485ef13c211fc4f44071826210f4243809480a7012402d804720463fe481490031d0a16bc26484b9203a406c6718893203e15646154049808e0a240038005037a012405b8b9d023e34c46908123138a037c029822f0229014e024804705120014003811f1a6202dc5ce8d210246271406f805306f227742a580710b0a06f421d82b509d6044c4ca8cdf0d46029c04b86830d36382a089c0470512047c029854b00e210ec15a84e713c613ac1bc80050092001c69880b7173a348409189c501be277402d81bd0226409c378829706ca404c1cc89de822727ac2f385850cce1a0c2fe89e9047e044a091c049008e0a240028007023e34c4029837913ba138c05b8b9d1a42152c03881bd16e6097c159867d13e6265433389eb068a150416581230bce10ec90582b51156139c39f89e30d1a128c31b8a9b1a8626ba091c11f008e0a2405b825f132a06f4159805306f227742a580710aee0fc44ef84910ade0e644f1411f816e1064038805300b6011c0de80a1052a047c091822f0702085c0f3899300ba0acc21c84bc8247047c05b841900b6028414a8071008e15f403c805c823f016c023811e822b2c7c4ca411388ea298205bc053016e0de42c18d7d022502de029854b0092001c08a80f5033e0ddc1ba8379016e0014917802d09021b7208ac05306f201240028113090211fc01684cd1e460b3c91683771029044e029854b0db903063aa81d0816f01c40248053000e06f41178cdf1b1e02dc225819f056a03d426082ae80e301240298071018215b466181150226028208accdf000e06f405b80f5055e19f4174411380a606f4038822f018210fc23e8481042a012420d805b008e0a2412f8115052a27146a2805c80e301c4060c0530a96108c22d407180a601242b6857300e2178c06083d902c2044a08ac005005a011c14480070832383469889dd00262342089c2e900a50306038856d00a6011c11a84c90e1901c6029847f0c0e08d437284c9037a132c15980710902016c02382890142044c20c80c1052a41bc08a89d08227181c4ca851d13e627a42f78f4281830284029841b00b6011c17783810832194c7a440718092014c240800508fa00b423f856d0b0606f40cf837506ee35ea024c0530092154c076819a809300540248053008e044c09180a11e0e41bc0608481087610e483490630b5e085c49b88c90afe01c463740c181821bc2091c11300a6160c0de822f1b1e180422582b509ee13e42cf4113808e0a2402981230226012478382110a39048e024812284274c0c3964123808e2d840239065209641bc2d9890f1125044e02981bd045e044c10981230142011c029847d00ba06f4117821508361e1c0ef8d968427114421f8dbe822b016c0238585000e1abc355904b148a127c59083eb1385044e0de822f0bce014c30080470d463a5c3728289000e00142c18d2113ca27cc4f4853b068e045410983f50a4611c4089821111a214041d386a510da27bc41386ef080e010470b4213808e0a241098052822b011c1448053000e001469081150427277c23d8122822b011c14480530422045446842118902048e2a58dbe822b011c14481bd1d2e08bc029860113d2044c37289e50a460fd435189f3068e14ec2f38cdf0092161400384ed093e0f641bc89dd0baa14041da84e10d4a42044f589ef0fb215941c14113808e16d42de86ef13dd03062a28dbe8093014c02d8047051213b42a582b508fe044c27d851f1b1e10ec21c811513d2265402480c1034e3c52060c27301823f2c00a85af0bde1ada024c0530876363c23d8481008e0a2446889df135e265491b891b18fa01241098eb6822b0054050805b00a6106c023858305de0e0402e8f491fbe00ec5dc872a8227014c2c2800709da152c15a847b008e0a24682849f0422319408a811302462c8491b82d71a363c1448d8913125e0e4a091c9af127604ac4dd411580b6011c1448735214e427428289e48227016c023828904e6030417789e50a0a3f1a060c0471fa1014e02d804700a6044c08a80c10e6a0bbc1f385e5128a04744919237136e09cc7e840c1822a0304091904b00b6226c1f589b7098e2e121f5c2731f3904560298047022a0174089805b07d63c1c213906487d7011c177912b084e3d2208ac4c30183044c029812300b6) (ReplayFast.packedGroup 6 0x9e04b80490b06009c1298f8b20760dcc1ba83510126123415a84eb1d86025c05080530092016c00383251f1e003c07a80ad083205ac14a891911ea275449e84e7061a047443989ce804f025c02485830326024c0c283250166009c0ccc2b509d6167a0c2c04900e2014c0c283808327012403880530702025c794818582b20606050805300b6011c2c1812303c616842d184f5056a0f2402c415992d625c42f68966812f014c024809702b20264304854f070201c46b4412380a6016c023812282b3005420d815900a601240238585000e152c0c2805d03021b9424f84e7075a0ad405b91a108860e8c1c081930bd62da20c9c015075a20240ac85e913510606029804702b2025c024858308f21bc4274836516c2060438c84f10b3d06060298049089e0e0421e84790142016c0238007037a17bc0c084ad09762f4c20c82b3052a276a0c0c4910de1056604b80530092011c0c0819308f21bc4274836513fe283c5b08399144e12cc14381591379064e00a8053008e06040c2805d0a96106c04b89a30092161400386e5093e139c1d682b5016e468422183a3070228f42f98b68830b01240c1c4b708a5060604b8053009202643048a1d0a9e0e040388d6282b3014c02d8047159e048e39a904a823f0ca406641138bea270a04bc0530092025c20c811502261b7204bc049022a044c15a8053008e1614003811f0836025c02e844909ce1b9424f411f8142016c14a80dd00a6012404c827b0eca06741c083532015025e050805b0092045408982b5012e160c08f81df1d85047e14a80c0822701242a7854b0131025e029804900b60b7404b83810226047c0cb81950aaa154c69984191b62402a08fc049040e045623f83ae8227012427580b6812f012479980970132115c103409780923ccc5d5820680b3344c70c40538092011c144805300b2044c384811f1e660ad404b89e90bfa02642608764812f011c1448059022a014c08987090092047c79982b509ce278c26c89c5132a0cf4333806f00b6001c002860f047e182422786e513ca028414a81cb12c2048c468808b04b6348429d8185012e1e7416e82d50e7e27ac25189ae8247014c024811f00b2044c3848f33056a1c2c04d84c11581047e023828900a6044c30189e10bfe27a4235871d00b21c2408a89c50cce179c024806f000e001433c89eb057e047c6908093034a14fc19f819913ba05642708881111620a49418743086a060c1e784ff0a3e279208fc0470746044e0238289022a271402c866700a6179c0248585000e00144f986830e2e044c1a082dd132a08841148203060e047c0448615011e234469889e10c0a1c0c2cc89611ffe0af4458824724a1047e023828913e6044c4ca81150b0a016434184eb138a0d0433380530bce0124037805b000e001469085d30a82023490589e1115e1e8405082951c41045602c866700a6179c024806f008e0a240038005037a047c1b1811513d62dcc1b389f31a42044c2a08995241608a445588af0f420e7406e82ad05a22cc4698411f808e0a2408f8b7313e5047e02c866700a6179c024806f00b6011c1448007000a06f438b8113132a08a408a89eb06ce34840d28541068e482c45588af114e1cfc3d0839d01ba0ab415b82d1059a1fa469889af04e20dba08ac67d00b1044e379805300920854799860d00a6012422b82b509720166023828900b2044c1b389c48227011c144805906c227cc02981130c1a012422786e513ca14e44ca8bab1e660ad426c83450c0e179c02d80a1052e0a3c0e5920b12c222ac2cc873f0d1e27aa089c0590092023c0448113077e1b74023828900b20d844f98049011e278404488d108da06ac29e80530c0a1c5c2f3806f091212144ee83ef13be17944f28f3709c603b447b41138a9e0166023828900b227cc089854d1c35044e023828900b227cc00380051a42014c024805b132a02640488f0f089e115c2fe83050dca302c38789e909b227944e2837506ee08fc29d8db1012f011c14489c5132a0d0c02985e7009201bc02d8007000a06143ce879f0efe1f2c10d828f039625847c7922f149a34c202cc047051201240de809702262714159805901323c3c029804908ae1b7202cc007008e0a240028d21009201bc0de80970226271415980dd073a1e743bf87a1068e1c5c0d2805306a20884157881501de0df416e82cd12c234c44f589af09ca1aec20a92a3002225ec48d88d100b2082a089c007008e0a240028d21068e150437980530bce0124037805b053219a41ce89eb0f4213ac16e88af0c460ad42a18180812f001c0238289000a34841a3854100a6179c024806f00b606f490588af0f420e7406e82b31b622712038c0470e2229ec35a405380b6011c1448053132a01c42a5854f1daa0d444e28db10142011c14480710a9a27cc024806f000e00142a78d21073a1e84457879f105a1e7439f879b1046152c02989951daa0ddc2b689e1012e17b44f486290b6a0d444e2871706e60d1c0d2854313ca14d402d8297051e1bfc35289ef0dda0e6c31b89df0d16119c1e8852313d610cc20187990b2e0ed44ee4097808e0a24029899500e2152c2a78ed506a227141ba854d13e6001c0028d21068e150c4f2856b0b6e14d4024806f00b606f40c08cdb115e0a543d0839c80e3011c1448053132a01242c18071056a))) (q (ReplayFast.packedGroup 6 0x4542cc82b50d0613b42fe8ba7006605042c8810786e64e9202ec54b0b06066405b805d000a15cc240926e816f02a402e8049042a01bc2c180050a96009c023810709d619e415a80b708fe11ec240818d1e4648bc62d869306fe178403482830dda0bf45538a5d119a0c3c4e085c3135e270c4bb86a708e5041e02e815a815301742c1854b02460ad427580a919b1033e0de869b019e38d2068c165040502a62a58123056a13b4275805d0092085402380050b0600cc2cf80a901a20d7407cc5fd0e1903461b982b509da0504007834f05020ad427384ed09d6136403780270232011c2c280070b0619840b686ed02922e3428c841300ca013408480f90ef602249418a7f13b502a62a58123056a13b4002803100ba07cc0a08033001e139c27584d900de009c02380070e1e080c18380a9063a0c8c1908149171a14642098b0d01a20196480813d00c903460138119009a03e43c88089123102a602e854b02460ad42768005006207cc10180470e1e0504019800f09ce13ac26c8049042a01bc0138119000e053c0a38725064e0cbc0c1851908b2104c52a8aa70152013407c808913aa26b44e780d113ad03e6003800512a224ec691895301a3034443540a9800a00b4018800711ee23e447a89010b820e6413090f880bb012410a854b004e001c002837506fa0b7402d805d01f2048c15a84ed006605049d2405d820e0b7402e80a9120e23d402d88f706ea152c02385850b061c3c091890b056a19a427389011fb20b54478866104c218f48b140a985ba160c05485a48247152c2b9844109ad041e16e83750092085407cc54b008e16143418be31e663a3a067c1bd0d3635ac70540a980b60b741be8375009208542a580470b0a160c16a859f022a2e9c15a868309b2139c33086ed014202a434d80ad012e03e480c40ad996220445b540a986fa011c2c182dd0b0a1984376805b056e27544e289ad13b6273c4eb83090c7a1a9c2958882812f011c2928097135a270c4e08295052e1a9c824409784c203444e7404980920282045c05b069234ca044c33f01be05fc26e40498092152c20d80050f0e077c18c841b00921e1c0ef8d450112265c2a5858300ba23bc0458481011b175c15a408b802e138c15d806f119211dc12380a90ebe1dfc08382951c790226024854b0836011c2c280050b061a8c04680a11a8a1e1c14681df005e017467d869b05fe1a0a02eccdd0a96011c2c284ed05be483c15a845309ae0dd42218b6e80930124050405b808e0dd41be82fc809306f402482b30cfa0ba40de82b30a963a3a02cc54b0b0613b4029c2b508fe167a024c1830a96012427682b508f211fc2408015008e2fc4002931d0b060b7c2cf4049830640742a58049056a110c23f848100a60a5487d4053800a00b42c180cf132501260c1901d09d6139c024838913250126024808d011623bc06f8936809316140028583005a0fb41c489910cc21d82013c047000a06f402d804900a6028404b8215004e106c046808908320a540568d4500ba114c22084bd09da0acc01688cf139223d40098058815b0de40134089804e0de40248097004e023420d8123042a02840298047000a0e2c02e878703be078c0178058804f025c2c181bd004e022405683510256134c40a8127055d04ae04b80ad06a202242c18d3306d2049e16e85a4815b0284029804701120ec402e80270a6a025c10a804900de016c0568419052a27342a6854310ba276c1f989d106721abc0958dd7210e1e8421288af0a1d02b626380268113009c09180a100a6012402d8047076602240f1805916c202b41468295083206546d48025012502b60508097042a46543db87fd0742128444d4089804e025c0248089015a0da409a819519fd02b60448127015a07d402c40ad824e028402d80530112025c12780ad004e36a420c8295042a07343db874b076601242cd801b013629d2093c0530112025c12780ad004e36a420c80a100b60a5410a83b3008e48b464f8180815b0b6c5364089804e0284029804900de016c4b380ad024e179c2a789330672022414a82971c421e84457854d0e0625c2044c02701120ecc2b58097042a0284029804712be05ac20c86bd0303366c02e416b812e08540508053008e06f406e82b3039a133c3db92ff00b9049e013809700a60e0476a8f8b0aaa0562056c967004e025c0508053009201bc02d837306ea08a41a8819706b20e044af893302b2098414a8297051e38844ae879d0b2e0a0c39f896d0c6e1a2a044c96507de259c029805b008e02b41778089225502b6832808987a20ff44b4405980a6016c0238058804f025c0248027045208540508053008e02240ef80ad056a1fbc990870f00ba073c3db88090cf2187c2c1859f07660eaa056c08903be025c0248027045213a405685ff0b3205ac40a804700a6025c10a80a1076201740e787b71012009c2f384e707561e1c25d801508d202840298047012e0854024806f00b616140038419052a217424f89db0a7e147c1e781bb086a049c417874514fd05ae2c2868309820da2056c0470b0618142cf86950e1d02262c1808905ba3a9c7644089812e012401382290442014c02380050b06080c0b58089015a0ad430f8d97090604a470b820f072606047b8416b8092009c049811d015a0ad208ec48b1b2d02b627585831d85) (q (ReplayFast.packedGroup 6 0x24644bc8469009a1c6c29e863d0ec214b40be827f10e606fc2538fe681a73f3c5c68089823e0a0416a8fd880ff0224032407580ca0304029807f00ea02262a7872880ff03cc6994075808e16142c1837d059a198437640658182034c0298027008e16140038583037a051c19786ed01de0ad4394866100ca0b3426a82ae80cb160c0238007004e034c0a3832f0dda161433084ed09d2136431b8bc70066019403a8123025601fc50f8669144501fe01981bd011201bc03f8107045607ac117412b92a219a44aa4089866a009c08c81d5111a0222091c9eb0cd227ca044c0270232048c4838089001e0fb2091c2bf0d2101d60238007004e034c0a3832f0dda18dc0198119139a23d44ea89c513b624f429e804d00ea375c549879c80eb24f401989cd00de01d41628251119d019600380f50b0a1a0c023802701a6051c19786ed035200cc31b8bc7014201944e688f513aa27144ed89cf139214f438d836f067611a4440888b0e86229c29485071396173c4e9406580ca4412077c0c10a860342069c04718a503460138047000e05240a7832f05f9030602980c101a203bc15a812301a5049e2c98e368247009c0038547069e053a069c37706ea0dcc013800702460d2406941238066009c2c28007037a36a41798543029e17dc14080990c1a03e40838c7f0156387414b8299200240541398112815700cc04c89ad20160b14055410793522694334899281f302a407d40ef808e0dcc37684b3008e0dcc376837500a616142c1828a81a3009c0c8804706e61bb41ba80530b0a160c394828a8183011c1b986ed00a6030406882b481a714440a740d186ea0344263933a81a3011c1b986ed0b0a160c58e40c18b0a160c2798b1c8157079477140a98066145401340a59cd23d82039c4251621014e029864f0d32318a029c027008e001c376832f0646051c0a68549040d00ce029807301a6081c0558379006600140398053014a194416e80470b0606f423f847b090202a42f0802d12421bac377864f06fe2e340fb8d6d1bb502ae1bc8033000a01cc05280d30b06174406082b5090200b40aa40a580e6034c02980a501563c1410340ab80e6034c029820f040e02a6039800508f631da052c0a91e0a0292054c07301a6081c02940a580e6001423f847b090201a4083407380e60de401980050a96014c27582b5090200b423f82dd0b0606f41bf8d7a80e70de401980050a96014c27582b5090200b423d847f0b0605b40aa80688067014c27c8033004e011c00380050b06152c07682b508fe11ec240807300ce051c0528f050bc20c8c05440a5806603b4013800700e605240a3805309f2152c15a847b0902299c1aa8921000a152c15a847b0902019c23f80f880e7014c27c854b056a120423d847f006603b40138585000e160c091814f00e60594195832f064e012424885e10cc63ad460c804a80e7014c27c854b056a120423d82dd000a01cc0b68069048a045a039c05305ba0a040b6805309f2152c15a847f08f603442da803301da048c240846501de0b740208117001e01cc46988d911aa23347cf839921f101ce02381ab00e61a8c052824b0c9502965138a3d13fe253c50787170a822092039c0a50156253c03989a28247014c27c854b056a11fc01980ed004e011c190813f05fa16dc1ea834f0c0e3c3c2658234821325e44bd897f04c22b42025c8cd12ee012c4da40ab8a16185c43692bd104e02ac46988d90f72235207cc20f01f1041e49080f980923ad2069c033004e001c0c585450291034623d847f00a6011c2c18f050c9e1932053c13d014e26e2029c053018312ec01940bf90ea053a029c3790b06152c02940b786ee0dfc17e40a9967a0ddc17e40a7827a31c431d8a2881173f348818273214500ce019847d0116356a046c1e31c25022e274803280db00546254065852a409a02ec5e100d21bbc02cc0491c8900ce2c1854b006602340a280339aaa00ca024c5830bc2170c6504033809200cc2c180050a96009c0238007037a016415a847f08f612040168e6d0c86167c03482dd245e0ddc1bf81a105fa4e9202cc4e709d613642b980490066160c002854b004e04640238585000e016466b800f005a167c05f804100ba06841b982810cc21bb40328e53171a022c0368b0d161605742da80b701a501962c28027000e04e424f405d808e152c25c858309d6016466b859f01f200140198573005a02fc02081f3014e003c27380490b0a001c02e80a906e60a0433086ed00ca2ed424f406589ce13ac26c80270232001c0a48b8d01162c34032815d016f013408440a9804e001c002820307ca0c840a4806d011712dc54c405d804e001c0a3835d01a1016627585730066160c002854b004e001c1ba838506fa016c0d0814f028e05b40fa80c30b3e016430c823d058601a202cc5730a960162009c99711de004c4644059896e1182024c1df0066160c002854b0836009c0238585000e06f41468baf0566070433e808b059e053c0a3866703ee003c2cf847f056a12f40da84d909da2a64230802d13fa2f1c32d8d07014203043b089b10b8226fc4da846f05960ef2019c027000e00140de80490566070433e808b00b2017416781f71a6600cc0a0810680bb06f40248f9b056501262a58005016e0c6405b80a9009208542a58027008e1614003800500ba) (ReplayFast.packedGroup 6 0x364472f84271cc50046019807711fe259c0088e4680a702240198027233600ac01181bd045e02946b48025062e0f0424183ef08520f241d98585000a316c018830304aa0bb42ce837d00b60b3c2da820b1f321a0c3098041226e05ec0508107052e01dc4e64025806602240de8027233608bc0528d69004600940028053005a391a029c02b0066160c1d9848307820f241f785e11cbe395c6fb8e631006399a018c02b000a0dd41bb8e55245900960de80890066009c8cd822f1ad23d0c0198089037a009c8cd822f1ad2009400781df004600ac2b98047000a014c04586bd18be0b740fb837f0062029c207840b0dde44e488d9125084e1b7a053c053034e011c2c180a70bbe1944376864f02da12ba053ceb70abe0274463408b834e06f4002858300d2178475b856f01ce44b2029c1bd045e00ac00280131192120c04e80691d6d009604481bd0066009c8cd822f004600ac2b68047000a160c0128d6d005e120c03485e102060c540c487111ad23adc2af809d034e2322012c0230056326c04481bd0066009c8cd822f00a60624012816680a706f4117802b0ada00cc02387111ad2391a017c8ed118e00444ac40258046011c0038578804700ac019800501da022c085802309061214243802f004a181430483591c5100960158023090e03b40198093037a08bc18a8485014d008e076808b00a600cc01581bd00460f6c0128097045e0c54053c257014b00ac2b68047099a1c3204bc033004e011c0038005037a18143048e9706b20bf40ab814700d205b2011c0330056123c0118f2280a700cc1f7802b000a06f478e848d0126187c312822f05da0c540348052811703b404584cd0056121404b848d091215cc676861f00660fbc04983b1008e06f4117842917a60c5478a80a500660fbc1d881bd045e10a4805807f13361c6454582971ec501fe01983b1037a0ee479e8def00fe15ba04bc491005615cc0138007014d022e04481bd011608bc0768033005602a424383150ae61af4241856d012e176437e820f020625d44be88c7130e09b479e81250add02a601983ef012d029e0a7805b022d025e04481bd011608bc0768033008e132c266842917a635a404b83151e2a02967988df71ed202947c240978056160c2458f1905ba3e3c2d1408b81da00ac0198027199e466c76a804d015e0dcc6514089805615b401980470c0a18241ac84cd0e1d01fe21283b713f101d61078fdf0bf237044ba4065805602ec00281f30df1014e081810512e900ae01584ed056a131c0158007004e13b415a854f0a86053c02d8168809b00c4019834b20763b52015c05300ea00ac2cc8065009a081a032c1bd00a60b740158075006207dc0198c9f0b32009c00384050c1213ac03282b507e6153c2a68429029235a41908391050236a403f4031808e02da015c053040e00140158031006601d402982dd0b0613143748da90b46022411b8bf51ada033c4e688cf132601dc6f7408980ea00cc0138047031e026428883d4809b00cc0138047031e024c04c834b07aa3b542a38b8a8057013402984f500560f32026c0530056165c27a82b500ea00cc0138047000e06f426784d10a9e150c2a6869705660f540a48d6901320c8417e837701860c541788efd1266257c06f88ea80570014015805309ea0ad403a8033004e011c0de8c9f0b2e01340c7809901620d2c1ea86d504590136029859709ea0ad4054807505ba00cc02381bd009a0bf41a7834d06920d2c3028d691b5210a4140807f81560c4c2628fdc809b0134002858306fe0c8418f8b670bbe1bda03ac007004e01d40a7807f0a9e0ad203fc4eb00a501d60138511040e014a032c543040d014e032804d004e16142c180530272152415a807f0cba01d203fc06500a6152415a804d050e12cc066405380ca153c029407589ce029c5c68fcc80cb013401380470b0a001c2c180650292053c1ea805b0642341c17e865d069e0d2434180f500ea03e4029c053056901d6019860d013206f40838c7f0156049c14b8163034e3f7c34e40658a860ad425d8543056a01940de857a80cb01340da80650a860ad403a800701ea160c2c2865b050e029c01983b1097200cc0238e1b22760264050807f206645447aa829b00f101fe0508287052e022c4d64075800e03d42c185850cb60a1c05384d90ac600cc01386831b7a01d403f80a12276440c14b809711e901fe2c286830b06196c1438047014202b44ea89d7138a276c4d6863b0d4e3fd203ac287004e06f4171813f171a01d402082e5006627344eb89db1392246418d85330a7a11a445440759f2601d400a80a11f8e3f0401c86d080eb0a1c0de8e871d162f6405689ac80cb150c6fc40538b0a001c1af404d8182013402982b5008e12e438740538aaa151c068404d8b0a014c03a868300ca153c03f8033056a13a401384ed0112061c14f80dd009a034c1f780fa81a700cc032854f056a13b4013805300ea01fc2748089030e0a7c306841c809b00cc30681bd020e31fc2b7804d052e0282026c033008e273447a89d513b6273c4e4900b08d2013438d853d02fa0e6448c89cb065e2f1c2ed85cf0dda25e44e986370472155a044c5850d06009c003849f0272034c050808900660ec42c28683004e046402385830cc22e3437680ad060e0cb44e688f513aa276c4e789c9135a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c170802a804700cc012801300560f242474007804a00cc1f780070026008c0158583037a0f2424780b90166014c0358eb5045e2afc4cc402580660fbc0038013004600ac002848d1e3a187c312807105da26640348abf1d69001e011802b00820094003848d0c3e1894038820f06e10096009802b00ca029400885730ada00cc242848718be009404a8093207605843024025805612140098065006606f4017801300560f240028487005a12140328041004600442b9856d0066011c4d18609004e0ccc1b9820b1a76264425f80311ad2009438683150aca09e2018c023119206ac2858013001e00ac2b68465006637ac9038315057203ac4c94027806600ac2428609090e008c46489a30026003c008856d008e068438883151ad237aa003c0310082004c011802b0066160c0de80071332385c01380bb016600ba013c041041e00cc013804712422f1c50a8049012604dc09c89f0809333cc0118999002200ac2b68033123a07bc08140318082004c0118011005615b401980470b0606f41fa83ef0062014c107848f0bba385c1e1832d012a1824214820b06ee07040d0871113260c546b49023052a3cc2018c58307ea1784003803307de27da017c22f152e08aa003c04100260044015856d004e011c00385b5041e01243778bc706460dcc490814701660682009c02b005e187c009402f8026179c008802b0ada11940198027008e00142c181bd0c12181470d8667005e39b41b4824f014201bc916837d05ba016c16a8c5f0b3e122c1ed8fff00620104034806705da04e42da804b009a18440bd8867117a2cc446f404d99ca00ac2328033120a287451b8dab145d012e507817b11a900c601585830b3e122c0198c5f07de199c23280470416385c377804914ca00c402589f7021223f450788d51422090c53040318a4e10da017c0130056047401580110ae60444009802f006200cc3048011005615b448e8d6d0906025a018c1bd0066004c302860906b200bc0ab8e970056011c00285831e46120c02e402f805600cc0178f9707dd00be01780330056004c79780470ada18243028e1b06b200142c180311ada120c2b085a105ba080c09486d3041e1bac0248de7124227dc1938c19136900c60158f23090600ac0098f2f008e15b401986090c0a386c1ac80050b0615842d082dd040604a4369820f0dd60162017c02b00263cbc03780330c12179c4b588c51bd623144b5802b0b0635b424189651f0200bc03b85b51f0e385a009c02b0ada00cc0138047000a160c0de80130062168c245848307de01d4117804d14f6024c0c6903b15b20dfc03485e10dde012455389f71d96379c0ac4075806600ac2c180130062168c2458ea70142029401180110ae615b44ad8d910116391a018c013014200ac1928031091602a2018c02313460044015856d0066009c08c80470062232404a81a10e2224dc18a8d69190a26a2009c0a1014a008c0158033008e00140de860f0912123424286250c4e01c41f787d1133602540098e4718c201dc112806912ea077c03a810280ef00140624071805612340198027037a08bc7c5818d0125009600880331f1235a2011c02300560854019809501663ccc2b68071022a028403b4023842a00ac0198d89004a028403f8e47014a008c0d380a70a620222053c0a1002200ac2b68033014e02a418a8031034102a60158583091a096c2cf82dd2459029e01585830b4612346b64089802200ac2b680330916120c18a83ef034200c4044402380fe008a052c02b00664c7a03fc025006608540158d890ada011c03f8d690e1a1c441ba8377245a19e4753407f9fbe0094019821500563624244848507de01fa050c011005615cc90782df1ed9009601982150056362400283c9014212342428f1d0c4a00b41f781df05da03dc03480251fbe0412050c033193e00ac1e482151b1200442b9856d0b06168c2cf80a10b8a058403b40a18b0600ac1e485a303be167c0198c9f042a00442b9856d000a00b407b8025011705846b44025806608540158d890022008c18a816f2046028401982150056362463f829523fa0742011c033042a00ac6c48f42802300ac012861f006600ac012848507de009c246919b00460014244802d037a08bc008808b1ada02943128627018a0892052cfdf1bdd022e0088033004e00ac012848d233612141f78489076206f41178429014a008c002802d04ba48b416782d500b6402c08982611b5e2782008c033004e00ac012848d233612141f78489076206f41178429014a008c002802d0b06011c2c2808b00d200442cc825d245a0b3c16a862506fa016c75b86ef154e012c32e8d591f3e027469440118066009c0158025091a466c0de822f090a0fbc0118005091200b41d88d6d1bee397c7318011084e235a045c02b004a12342428005011604a4312820e811700ac01282590961022600888c4804b008c04480a5004a01de019802b090e122c2c181bd0b46167c12d82dd03ee02cc05c822f1ad2014c0358047225a01243288bc70a5e1baa029c02b090e160c05a402581120294011802b08ca00cc0138047037a3ffc8cd822f1ad2009418b848307820f241f7842900a63d0c18a80110312235c46288c911c622f446e814b047614f41a282c710c6481c45383070e020bf417388d0802300cc008899b12b6) (q (ReplayFast.packedGroup 6 0x47212fc3fb0eb212849b1425d84ae02f40e5825b006a05743d68273038e080458d82078c72081a12dceaf1d6600f431a81970dce3ad205ece8904ba05743d680bd04b509760e58fc71c0200d412e85951f890976075881f193e106c6d1825b8dce3f2212bc2571e7109662d693630942219212bc6e704a600f436690fe84ab3404562844684a7072c87e40438422010a128c11d0f5107ae0e58f3e8087094c0f58251007e022c02186e71ebe16b43964043807e18d40cb86e30dce3b847be82490086028c75a425384a200fc0f582531eb63b6c7a5827302b6132c77a425384a207ac79e86e703663d02128c1cb03d63cfa125c197222108fe71f81971c8907ae125823f03d509165968248847f00ec122823f045618d401d823d049908fe01d8105237a04a431a84cb099a08fc37386e315ea4cfc8c1424f84e605aa125c1eb0396092c26686e3007604148de901f102e449a125c03b040f3f1c1039128848f2e2489441eb83d6072c01d90fd048b109c5b24243823a43fa11ec5ad023a40820f5c1cb007603ac11e863521f6132c37384c9048618740f54243a2620734810423f8c3a442211ed1170996132480f81cd225108e62d680b0816b077c05a4237a2162b947e342358dc6449a117c5b1112508b6100840123523f1a115c295028908a6085806102e9089639084ee8443426c2be90a0843b0edc1d4421b8c6a2212108c0010491083606486a88417106c3a8420784e607e614b816a83ef18d444286a883eb205c88841f38a2e36ec1f941ef83c62ad41db8e2c83d7444c0e6901a83cf00dc01d8e7a818309d406041e5801a00220eac03b005504ae254812a83a709d40b541cd853605120e5c24900021aa20e0c30b0fbd02a614c80a8837b085c66a40ad87f600e40564195832a2ad20ddcacf009506e613a8032836f069483541b5843a4bea0d6c1f1177a24341e38c9f0b1633442d141ab86ae2ae42cd9298835316b466641a781161f4a03bd05f03463e7203ac07720c2412c83284c90c66047403a40a18b1e19aa03ac07501f2215c07787fd0c66419c831855d014241ac5728b14834b03fc3d780fb237a29420d1c2730095025e01e824c80ef418403b80712096066404b906c825f18bc0cb4097a0ca025c0d2906f20c6419c39683f901da20243fe91b910b62f5c09781a31c323c1c5a19068834b4194837809720c61cb400a80ed10121ebc42d905f034641a41cb906b04ea07140ef805d03b5068e2128cd5156a08545de8e18834310945b2407780ee41b20cfc08b10fd0226566819680a718bc0294077a09601c4832809700ee022414c905e833b498c076419b807a065a0ccc01120ad06568d080ec8327022c3bb40a984e600ca008c01120c1028605581948023064c05480a1002102b61f48b088143419482584c920c618cc05680ed01f203cc8cb91b110ae206c83383f917ae13340ca800101423fe414a905e832b01fc0ca419781d618720cace1900263a620c9c011032316240c14015802a1ac2002c0050935007600a801c831300543c24185802a0eea0c1c005274106060028e6e82ff00149c9417d802a1f82043c015010d05ee00a87b082eb0014677416b802a36520b4c01502e9059e00a8c9682c700543234161802a36820aec0150719056e00a889e82b300549ba4157802a06e20aac0151625052e00a86d0828b00545954141802a2ac209fc015036d04f600a86748273005435c4137802a2af209ac0151ab904ae00a8af2825300542ad4127802a0c02092c0151aad048e00a8ce0824300545c8411f800a47da08ec0052435045e00a845c822b00149234113802a140a088c01518f5042e0029268821300543954107802a1c9a082c0150e6503fe00a885481f7005442840f9802a212a079c01518cd03be00a857e81db00545b440eb802a2e8a073c0150e5d0026002800881bf005468740d3802a477a067c3fb02410336002858681530334008904b019e092457d906520c216b43189063000a0004835905f04ea01fc01680a91d31034600a862a819f132400840cd808e0042062c4e50cb1030e0ef8c12818300546bf40bb97824c444fe403190f200c205bca95181a2952008c01120d902d60fc8bc10f8201f2058c3f9025d02b62d985ad211502ae1db845480cb077c03240a5842a0292045c0150e6d0046008808a815349b470c408b8116415a053c21503be029652a82330de61a14336408b81164192050d06320ce07441fc81df03c60e7c0978e1907663c1c2d18c510c1e29cc2e4408ba096022c04480978b6641ba045c29720bd022600a905f07d619ea03fc3fb0e624d5c20f407789963fe2018c66f006101c6830904b0dce1b8c0384011a0da004482b40758b5a419a008d06520961b9c371905f20ce41ac14b8011237a4b62038d06720d62b947ce406b83c6016a034cc0501e9019e582880680cb0f1c5e0405d9782354c119405b802a283202cc015080206b2029c005255d013600a81a3156d012e00a8b32809300540f180fe808f00149584033802a19ea018d1a1232e0eac59a81d0805f0054420402da55649046ce402b802a34dc0e9402783060ec2012c1d926ca1582011c4b30959004e002926c802300542d68850800f3464002c0130056001c2418005090e00b400885730509001e0118033004a001c304860506b2) (ReplayFast.packedGroup 6 0xa5c0aa402b802a03f40158be1012e3d4c7ab8f5905360552015c01501fa0f3c01580650b662ff2032c1ad01f900ae14a803d0056056c850827517d2093200ac0152032005407e80651e023bfc7768f03052e09d42d9803280cb06a400a80fd007a029c14b80a50b66403c823827501c22b4c0328e14814b03fc076805b0e7a21e40ef80a52329029e8068d77016a40e200ac1a901fa04840f58f571eb216cc00a80ed0e7a21e405341eb8352048407e803d049a16cc8b285bf0f6e21fc053c29b25d2029c9a5412181fa06a41e781210fba06b614a81ac824303f401e85bf0f6e0a54090919503be08545e0823314aa2a541e2869f08a20dd43874117a0623bcc81b9035085a085c08b41a984f607ac0d484cb1de506a601e84cb205e06a4815427b899207ac07e827b052e09f407e827b052e025c2d685b3231d09ee0f5827b079e1eec13f8f21027a3b4a13fc0fb237a132c96c8efe84fb132c780427b83d6025c2d685b3099640fa0f5c4c903d509e604b85ad0b66457a0f5c0fd04f20a540f54279879e1f4404b81ad1e7108fe01c803d1cf508be0d18ece840b0a640a241b3901e4d8a0d6c0331e8a09d478a419b8b66441a0ccc5b321d1065e31780cc826718bc0bf411188360db207ec133033203f4088819721f218d40444197807a3ce2088c0cf01fb03f437383cf09960e94810811100ea406c01f84cb0dce06a481041118c6a032c102819b203503f637383cf01fa044403a909f03664262088c6350196427c78a819b213103f611783cf0dce06b408880fd00e904469b184c90942044401e8f3b1dae09cc44c4111819618d40cb823f22260a640888fc2845f1b9c0d684c91e823914898803d053204447e4419982661b9c31a83cf04f2066401f90e121b608bc7934279a6c6128487090db1e4e0fe401e875884e300fc5ef426f80022d52129c2b90539031615f80c4833f0bbc657836c8267132c0cf8f27033e43a4264819f079e09bc129807505de04cc80842538196094a127c299049d094e01e901121ce424486d829902d609d4872862f02fe094a137c19f21b109b613e84a901b508be09c8acd0c39067e6c384c9045e425c85090a71e2a429401e84cb2006067c38f422f879e08bc3438f3904b3068c76b422f8996096401e9139045e445212cc03d099216cc44990f92226443c80d82990cae044c43f4253832e438211ec29902a908b62d890a084170a3433f41eb853644120e0c51b0301041e6fd8fc681cb497410c40d58b62443a067c6e721fd00b6108802c80bf2b3c01940459b9608ca021cf0d020d00b6072805f26c6139c250851b0232010c03781cb008a033c06a81c103c607ac0168295112e2bf47e1402da03600b47c941eb830e042c0ba818100aa0244105809283830e9406b86a11c7e380463681c11c9613343738e0d1c8a0a542dd8afd1c92077c27e41c183d60a5c0e040d58086017c28d93630026060400781cb01ca011431a823d0086017c28d93630026060407281cb008a033c06b81190d420a5406a80391d12323c0e0c273038209941ee8d8081ab31bc3e9822d01a908f680d825f047a08d601c820e819f128487c80cf0026249c71e40cf89423ab401c80ce808b12848858fc721fa09cc39d8e4300263acc0c0901f052a09cc0ad928f04ca01148f440e581ca08d4021805f01ca094c9b184a104b2009c0f191091f8a09cc21583f904c31b9c88c4259a6c6128471f86e710e2391211ac0430026098402f825322123ac401c823484a71b9c12c90fe840f0f741eb8c26838309cc07c80fb0066473c8de8291051e2b740e3826703c20702068c5b100e5017e02f81cb00ea072c88586e701a1035680d80d521f1034601f86cd2219017e02f81cb00ea034401f8635032e0dac103803f045b004c31a81970dce094c75a83fb04921d6459684a92421081e08e8e4481a3017c0e5807501a2081c5758e431f8e00b6139802c840f0dac72140d180263824083874f21fa03442c4820681a33acc1169122816b03ac3ff8135016a062202fc04301a2009e02f802681a3072c03a80e52212092401f80d1059109861e3802684a7083c0cb8eb4846b18d4124811d05922cfc6e0861d04ea4e1a107c0eb103e0fec53893570eb10396129820f0396445c72181e3099244a40728234841f072c88582530396072488b84cb0dce004c80f912309923acc1078417052a0acc1008401170d097e70680131d2509763fe88908087072c0218075019602f2128c0351d6507d601e80351d8d07ae14b808b03f21edc3e9826f26a246548e981e1049a0cdc17a85b104321f2c3f140bd83d602f479d82570396010c03a81f504ba18d49b184a11dae09cc39d8def023e3bc414a8251006507d60fa8f3d1dae004c26482731bde03847a3425d9cf600e412f42059e7a132c77841f59cf61b9c01c8635032e3d020f5c1eb017b072c12b80bd22163f0c01e827304c1035637181f4817b02f412b804304ba00f402086a10b7e1f4c102827301a90816102803d01d6202c0fc8c3f1f9e13247e242058dc62b3a06ac0eb026a06240b5826701aa0784148830b040a1f0c17a425d839602f412b825d04e6004c721802d01c2445c264912884bb072c7e3425b9af24b6a05ec1cb04b6072c0218075017a095c139825d007a097c130c0eb03f20354889910d0c62))) (q (ReplayFast.packedGroup 6 0x400c84b80cb20960bbc0a290a50c66221200cc0192141008601081b2815b202c55a4019815a006205ec11d213d02b6354909d0b62109431a9099023a427c14585671c4600e40098e9e803309fc00c90a7212e426405e909102b64274056816c82b7400c14a80ed02b2488417182ef209614640ad40bd817a425a0b6c28f213102f684c80bd16760ecc1db8e2307fe07c4571828d02d33eac09e90a2817b02f480140ad802602b474f4019a14e00640d88f14803305a4266909d084a425c8539099214a207403a80190026034474f40198216425c85390991c4610941db8b7f156a00e44008805100e3a7c3a38d1f237a335410a801882d3429c84b82891e2a05b48488169099a42920b4cb8902ee05a20b6c2891e2a429c84c827f085e05b401d84cd214a1bd41498013177a3a7c10a8abb0b190a4e3168e2282db0a2478a827f02da0a4c71183ff177a0a9c2554293885e0a4a0b6d04b0a323c54217814d0526388c0098bbd1c3e05b2149c19521310a26149822984520a22149d04b04fe4264126803705233a7c009828f9c460a2e1db8b3a84f70edc13d42898a32061c73842298a3208a4543428787fe0b4c5de81f1185a16942d380b30b124d92142c42f16c9082e20d83f5184d00660c3809118b2026c1718019041609a204ec49109ae153c0a44085813a021408441bd80723a7a0b4c42f03790586853904b02c205a2082c03702090a0e3618394850316ac84f427fa14e16bc8504023929a136c01186c48427106c109427d88f21b0c1f7427b875203ba13cc76f0a2509563de8fd084a700e4744423da5720c44363423b8072224a117c1a31d1108660ce824c811b09cc04641eb8b5a438200ac03f002907862d890e283ab44a401c8eba81870ecc06141bf80723aa20d6cb190209067601c8eae818703fc39e829b2696030c0ce41a7952a386c6db4123824638ec077417f805642720bdce51224d0576016909680a3014403a40278dda177a001c0270005056e99b814e82af44f49618fd082ab068c7e741458dea2b1a09cd1d92225037601a8e9880db00d475440218a360952008c2ef034e474a001cd8700423ce4010910104560044010806d00061aa488385af01fe027e09c905e8023008400890fc80db14646de8d0500d9008601086d9087201b622284228043008400891248043008478a8021045601b404f8145099209f414b815501b9051606e814509963bba0a2c5af099608ba06ec0030d52132c781409f8022132c77c406d804208ac001806d0d52027c14a80dd01cf16bc7a440dd8c8200ca04fc06d004208ac26480030d52027c79a8f8d0b5e0372071c2750d9e172a06ec4c90431027e14c815500061aa47a4406d804213240088f77053201b40ad8f790b5e00cc1398ede80db004434381a31dbd0086115802100da132c801406d800601b4264809f017b08f4852409f8d52429a036c011213900861158003004202f404f84c901ba132c0bd82970b5e03bc001806d0026057474a40dd899640a204fc0210456000c05e809f052a055c0e484c9035a075475e8519001608ea04fc0210456000c05e81c9099200440df40218042027c2659010813f0084265809f0b5e068c7c9409f8456027c26580030d520084814409f80420044265901e804308ac26480110042437c8738299013e16bc65e8032813f000c030c6a921d100861158021013e018411e85af099207ac83680dd0c5e069489d40dd86624eba030c4c9227e038c06e800303c200d475e906f0a322a1c26180611ca5038e01d81e0813f08ac01084c90022027c2d7823d03463fba04fc01122550086264800300221aa425b802100ea4d8c0bf80630103068c7e34021807605c409480e7028a04243ff841b08621084146829905261d5c91083b103b607748b78dc51b86038c1d981df004208541d0839f03123994040852909be027c129426380760bbc043414b80760bbc0a5421784e61262046c267237a03ea036c5af042e05ec03682970119091e2d7889283ab41bc89f90e9052e075211dd13f21d2393414b81e300b6055c23186551d79058e254816284570014004421983463b9a0c9c27300760bbc0c941eb80760bbc0458263010e0fda0f0c105237a4bcc1268463072e44f20dfcb6301fe1cf486f8247224906b614a817a835304e407f417f987a12d20adcf2d005a3c6a073c145254a039a07ec5ad2219005617785050f19004600880fd002a00b478a40e584760cdc18482c101c90056008803d049203f401680150d9a2b2200ac0110dce00f407e84cb005a18d400a80fd0022092437383cf0dc60004016863502b606cc03a415b807a04e4115861d215d04862d99114822f16c42d99138814f16cc89f40a58b5a16cc86840118992004200ac089200d00460088f39002a0044317817f04f100460538015022e3c5407e84cb0c5e18dc05280ed10f2004477e8f031e021bd414b8670802303fc07e81c9079e0a54126888900d600cc01c801104e6032c6f480131ce5045e0538f15002a029c265862f02fe0f3c3dd85e701fa03cc07688432442465c7788295182207448ca80df0066078419b8219037e1f1c65d85c71995029e00a862f0c6e025c052c5ad165a0332015c5b3214d005600a81910351005626580fd002a00ac08b83cf002a00ac5a780fd012e3bf47808f0300cb) (q (ReplayFast.packedGroup 6 0x8400a84cd00aa40a494c81df1c9a44541db80671fa1015602a8015004201fc0ec8081002618cc10c807700e608ba03fc055002a00840158145004a06ea03bc2351d6d015602a8015079e07640284055802a0154153406789262b7202ac015004200ac0a2805183463f0c1458e008057136c28684b904f9005600c801f00a200ac0658075214e2fec1468014805700840288055002606f401586331d3e083c84c4055803200843198055213202f400c80512532077c1fc8e23076e2f5c5738faa80ab0084155900280a303c400c402180ce0844001802121f601545a1805080ab0084033863500ee38f487c80ab04850086010929903be2fec1468055000607b2010c05500ce18d403b80030042004c048911b1d6216c403f910880430154033863500ee0f3c001802100ea00fc88d910902460982010c091079e000c9b1851b022a008404780631b920b8c0468fc48123000c088405580a2089c5de806700a2092494c81df17f60a3431a8077079e015403a8091150609d401f86350dc6092c5964091807e09342d680bc80ab019c0019363022a051c047405180ce01dc02a809100a21b9c5d44051879e0142048c01300064d8c28d8115038208f4273809d05ee2aca02ac06700ee0f3c02a8075007e02440498e4706d60352049c3cf00aa0142048c077079e019c02a818b00e901561e7800326c6146c08a802100c6023c0e0817500aa084c8cd408f89ce135c04e854f0a96024c02a81ae80cf023c00190fb00ce089c5de80912532077c0478053220643e471e8a6f1f810246047909680cf02440478077220a440421287b3254a019a048d107011f023c03b83cf0006024406580c900ea02645f8911f1f8a02a480e40998132089c5fd92990d120a340ef835302be106c0cf8254813300fc05280990fa6052410b8fce814b068489c4099807e31ba048c091011e2fec1468077079e089c05b87d100a6017a048c077022e023c001822300ee023c08b80ef1012068c7e584251f8601cc55a8e8900263802047c08f0436089c05b8bfa811f01dc1e78003011e032c064828900ea02441138bfb0d120a341a9815f08361cd413487d323720db486b90c91d22403a048c0192189023e03b83cf000606c45fd828d011e01d439a82690faa029407f408f800601dc05281b117f60a341139309177a06d408a816f013202441478c59083613ec1718caf07c2427c1fc909880ef04b4373812d00ee43f40968077011e2fec1cb828d2532077c84e8da7224d023e001812d00ee0a9c14e40778dce053c03b808f04da000c00f80c90196000488390fb220243e482f8fc102fa08741d4812b1c7a0ecc756818d155d09b60478077029e007c13a80010006033424e83f30836296c0d2880b075a2fb2074cb512045023e03b814f011e03a400f829f000603e4077876721f643e482f821d1c7a004c0c7cead1f82054c13640e9829e01dc0478275003e000c0c7828704ea007c02585af221e41a424c87d30eda087472380131d6e03a47e5418f84ea007c001804b17da09d488a906f14b6202c0c7936d0026106c55a8e4c831f445475e812b1fa101de0c7807700020334317910280ef063c0a7801f00020334317823700ed063e0c7813322050a7e14f9100831f063c0a742a5a27e16bc89b418f811e007c099818f046f44f42d79134831f03fc3ea913d20d6085c7e6408f84521464047414f803e086a096c2a5025a43f40a7929903be2fec14682a51b4e0a94096909c829f0a940968003053a08dc891412d8c6e007c156801f028a053c0c790ff000603cc90180ef0196441c87d91052202417c36786f518de0f7c09686b2831f000c0d880cb04ea051407f87d5055d053e15890ff003e0ac40a280f301de03b4901880910f2441c88291010d9e1bd41ef86b309f60b8c0a7905f025a09320a7d105220e007c880800321f608a4198814f031e0eac9cf83b309ae1a142b985708563007c00181b104ea007c0a2804a855f068c7e884991f390a960299127003e0a94156c6350a2e0fcc2268712854b000c00f82a5220605140d18fcc854b0064863429d803243020aac7d10006445c1458e4281e3427400fc0f1003d052610b82ef268a29f20a2c463029101de0aa80cb00ee068c14e8a7d028a3f2a151c2892195094e06a910a8407094c7e341ed989a426a0b2c2f7070e0a940f64147836a061c1518c2f070e080c0a38165001908f60a6823d029d05be113816e8143028462b4225876e089454f416f830e4b2a088c289218900561778269002a1f4c0b791b90222057a153c1d90101050e62690fa81e3089c5fd89ed089e02640a18bab01e1007e00f8c1c8337066c87e429f8b5e441a0ecc11716c5024604c80911a8207620d6cb6525c606b214ecfd10346441a149c7791705052657f912c811f052404783f2803f113c113801f18710a1e5f6804a8447068c7e2418d977a088c1ff81f107960a1c2d28695056100960f88ae307920092047c18d011e1a2210fc5af20dd007e04a801f03b105260a781490642087c17e428f829e0e440a442898bce086a0d4c1a92095048e2d88122843700640d9c003213506c600c909a831700fc0d04177819200220b6c0cb0a32136a0a2c2ef028900761db801c80cf019c9754085806a02120adc461031639c200cc0190436006485090a70192) (ReplayFast.packedGroup 6 0x427204bc5ad213d01de88685ab2229013e75a85ab1d7900ae0158f39009e01dc033809680ef01dc01586db04b1025e03b802b0096096203bc02b1e7218d408e802b03961ea437180a08097039c7a1402b809e025c03380770012013c04b804b015200ac37380b1013900ae62a80cb074a045419885191b7a340c09d80511ce239d401584608153025c027806700ee012c0548096813b027444940a98dce0a7c067889280ef43e4025c097009e019c02580970012013c07880770dce0764449407781b631bc12980ee8097013c025809700cf0e5c08e802b83e20ffc01586770465012e04b8009009e01dc1d280350172019c744865f04e601fc0254077801201dc06a8fcb0152091c5678c311fa1035613980a998de1e0203bc0970012013c03b8035015102e60058c5526da1954206850d08c202e452940779f863abc62a865520c2145c03b40a9850a443a04bc0a90012013c04b80b121fe03ac40f80a5a1f208e487e4097a1fe43e404b800b18aa3c24067824918de02643964097814a032c44280cf0c5e31bc04b40a581aa026405240d5871e12845bd8eac819f00ec82f40b1807603545f340a98012013c06780a901e202c463787ad0fa6294444982450fa102c605480f118de03ac3d687d3103e1b5c1398b5f01623f1a078c03b007a00d403a8c551d6502a606d80a90499036e01d81f501ab315403a40cf809e0024067803b006a03548338c551d69035601d80d5001631540098f09110a09243178ac3036d035601a80670196197c28c8ebd00a216ac0dd40cf801231bc3d687d30dae02de0298ace815303f488540a5849a00d4756409d97c2027204bc7ad012d028e5e290fc814306947a2408b83ce3c1a033c1e701b9013e0278f39014200240338427007a013c04540a1809e43e2033c009009e019c71e90f9012243f204ed1550b5e456204cd1070b5643fa04bd10321fe2274756404f80a6013a049c6930c5e196c17c86ee811f0cc40664085a27e16ac898407f9d7a16bc75b404f809e01fc7a28f3f034a16cc7a486e70f51013e004859500ce01fc00480851c86442c027912b1f8e09d40b18ab6809f0e949b1804f09420972046c37b156d021603f9126809f1a8413a81190f5a1f4c0e381c523924b64120833506160aec17a804f04b501fe033800900fe197c28c808d0caa37bc79d86db010a1ff4396408d81960792042c3b7011a0e7a03fc519011e01fc04286550122197c7268e450b56084c6de40858cbe0214048c3b71b7a2a1c20d83f50929021613a83a5039239340278de318da00d409a818902d631bc0fd81fd05761f4c8e482eb0fd901fe04785190cbe01fc32a9115010a443203fc2751c7e1e8c03f408f8a32444472483f304162a1a046c3f5150d01fe03f8eae810b16ac0d2407f806a02140b58189042a0a340eb406780ce417c033807f1e71022e3168e3c80ff00240338e3d21f200ec1b5406780ce01fc783407d80fa177410486ec80ff019c03f8c311e9202041cb86da810303fc3ea82171dad01fe00480671bde3d1413a8f3b00fe3d2424c87d30ffa2adc76b407f80fe39ec0c286e71e8101fe051824880cf014c0338e1900124184835827514b61ffc55b8f9c80cf0024029806680ef064c88a4067953a1f4c3d68acf0dad01561e982a8801300240d940178a320142004c00321f6000c0048f3c802b12e427e4009802a000c0048bf1012e445a004c0031f8a00241cb8003002a005a028c26b1939005e890827317ee012a004c015000600240288017081a2a1c8314017a242005c62a9062802f447483191090a32032c13a801705c6053488c8fc502a212a4552878b01b5005e00b84a91f89005e13a91c90f921f4c11886cf0eda1ff40b98ba501b2005c72e4051802a000c5a3803b02ce4472004c0031d62014c0018009006a0ffc14681d3223900260018eb10006014401a8e4102264424004911902fa446c62380b480a3000c00a9120805707c402e83fe802b0054012c00321f500560d980150002000c79e80cb01923f14831901d0076093c62b911e802b06cc35480031e7a3f140ff91168013100409f4007804200241378007004200240e590fd002a009402880ce804b43f401c8054801300843198885000e0084266800917f64a6400f9019051a077c0cd80251d5a004c71e8fc121f20edc3a940258042001c00f90fd0c6600e410790f88013001c004802b17c200947564051800e440475690f9084a004c1fc8c271c7900ae0048039000e0152004c009000e00ac87f8ead109a009687c8013051638f2004c041000e00ac87f800900a200847e08025001900ae010802b21f9009610085b521f210045f28025220501560d0910080a3425c003c021000e09bc0108007002a00640e5805100ea015401f801518de1eb43e981a11d363f2a02ac021000e072c00a8067003101460108007002a00649b184b900a214dc25a405183960054031805500260142039d2eb0756391c1db910e80cf3f1c13986e700c6012a02ac1150a3618cc00681e902ca053495c86c8802b089c0509298800f0084319888500aa089c5de8067002a001c2d98050800f008400a80552532077c5fd828d003e442c5418275224e001c0aa406780ce004c02a929903be2fec146801f004200548958ebd0072022c3d687d318e6055c003913280cf)))) (q (q (ReplayFast.packedGroup 6 0x4001809117d900c6018865f053e00c41e785e7011e000404890f8809f011400440318062028a025c1e121bd00c60cd8031212e00b486c804585560082018c257033500a60cc90de803700a4025857d009e006c05390dc8037006c0188076803700040258029076e015461c83f5043a0e7c3db87f90e92072c0258029089e013c00080450142078c0e7801b042a026c04a405580aa00a40e5809880ab015401481cb0db50156000802900a602440e5804f000201140758ac300760304050404f8096007c014404b8052072c0a24045a1d216ac8704031839600a6031802900621ea40d580da805300a40f5802921bd00c6037800880570edc02a8a9e80531f4401680968017043405d802900890006000800b02ba00040058027805a072c08b909c80170004005800317e205fc3e881d90b12014c0c1817b00a2066c13a802b016a0a5c56980672256077c064823300ba039c6e5837506fa0b6407a82fd17920d843568bd08017000c00080cd001605143058bed0b12060c152802700d2032c28c8dbd1a06005c14f8655046e00ac074809d02b500ae14b881700621f3a013c1450b12060c152800317da046401380e9039a012c043803700fe103438a4027828a16240c182a5053e04f403f8037019a07e413980828017002c00081c900a6009c4948282803b12ec141400b820a014c00580010006029c07880eb0db60424561816d150e026404283f500f20074015813d1ac200d402741098db6014c07580cd0212013c095802a8213000c05380eb027a007454e87d3102e0262082c053019a002c4f6844f00c214640788ac301d600ac095804f027a16e2066c27f0022018405040a797ee0532041cfcb0b5e3f42005c0a901ee000488a8e3f00ee426400580cb02da146400b90f9222627b432a911104ea03740fc400b9f864184066800b00f64db4206813d14a63cec20d901b0136029c0b880830211033684c90611d5e04148de821721f1009e03086190b1214340668655004d01862c4818313da1434089401f803e0022000c061039601840008009003e000c0038bec80c3000403080030b620024003909b223643ec08d8fc481b7001c06d40618002010e0018007222d00060878e330242010c7938061000223ec065818321b2415c10290e680c3054487085ab00c105462be90dd00863c9c0a883f5150e415c54e87d3023a18bc31a90e521d2436424c82771f6d05460a89011002615f486e80431e4e01b463787d30b12014c0c190e521ce4364979801082a3010c79390db027a01b432483b3099a27f402984eb0175010e61c89ed089e0fd428c85170a1a3edc82b90e90b56438403d8ea902a6051c82b8037077e026c021414793da143425d827c8243437c2d690e10dce0662087d0e30b5243842d890df1702197c28b90570caa3aa401b800303e64372072c0b501ca09341e7803f037a051c03a40e5a132388c1db810f0d7d037e076919701be00cc0729194822f18d405a8117005a221484c82350521045e3508003029902d605a802d079e025c37380b5879e1f440908003022e16cc1e7912102fe3f4413980b5040e00fc01c8e4d00ea051c75e414f889614520a6d09b005a44820a4c03d21bd051e0658012815f061c26384bb056a02bc2e940b38302061c28884bb056a02cc2e94087853631bc04381ac827b0324009404d89420132062d1a1255501362138a8c805f09dc25480f9027a00bc0268767018a036209fcaeb20bd04ee83680371d7504de5788eae826b13347a3412d9d7a00dc8374123833a442a03ec11d089e27b45ff8db7042a151c70d867300f904567e885b31f8d044e22781a682230edc5c940fd8a3227b207bc1212215023e04790fa81e339342d58e4481d744f42d5912e81cf2f0474e823281bb3abc01a8f3a81b744642d6911681ab00fc84e40cf806e0bea066ca950aa22952013ce971a16009a063ce0f04e2419205ec23f04a23cfa047d0fd0afa4402045c08f011502c60df90de813b031c114408f80760372003c007001100860108008810f1edc98c401180223c5203ed33d04650046001909b0022072c04e401180fa028484c8087002218cc06683310351021e0088633017a427203ec1910023426406780a1214a033c0588019212e429c0bf808f0b0218bc03e8c750022412c0438a8680fb1864206807c80f30a5c03c408787ea021a047c08f214e00ec00840cf819e02c2061c0c31675033e84b90a7214a0a5c067862f02d1033e84c80bd213a047484f8137011f023c82540bd884e00f42b380bc8163002484840ad80064422054d10f0b5e4452053c03b20c101a610f906880cf2f0c80f4051814e44a2015cfc90b563f4200ed0290b564082004c0090056425a004c02b1e2a00ac00e80092132427401e80eb084e006440f80ad0472388c033909e803b00ac00e8a8707ea032c28c8051213201a462a8087a1463a7c7d580351ac101a6004802b003a2a1c1fa8dbd083642646138e22803b002401580b1003a412c31980cd153a1f4c39a826716022b2a00ec02b2132412c01580b1001200ec54e87350fa609a414681dd03b60ffc0ef8087019201a407b801d1c45021e39a803b0152403c04390d6815302a485240b1801200ac058809c81731c1429040b183ee0022054c2632005025e04b909c81430a04853409d8b2a) (q (ReplayFast.packedGroup 6 0xa600390db0052003c00c8007005a15bc0198b61099a04e2019c029001e047c06e804e8053033c009800f009e048c04e8136801f003c00380148047008c00440158366020c007c04b00520a5400781b300060052007c029009e00a400781cb009600cc02d8b6100f1016e14a8519009a01460608fc28067003c0518032809b00444f68018806700a4007804b03960a540268051006604b2028c1cb009a004c028404d809a429a028c1cb052a03047e880d3010e3862019c0d300650136069904a8053003c025802921223aa4049804d21c2014c872809921b5013608e80530c66439405490e68053004c719800f003a021c86d400f801e000c86e80032136012c14a801581823f12007c0150052003c0098e328053014400ac00f0096005406482950182004c70040158096005406380910191005614a804d0191003e02580ef00b600240078015052a03940f181d10f6e20240394015801e000c86d90e3076e109455a88011f6e1d1c0148bbf21ce077c00a405b809603b403590e501523edc02d90da80d70a5403580c88097012c80f80b5012e3834043901a812f000c80e804b203e400c80d804501463fe40098c2a8127072c874404ba03602d40039011079e03b404a8096801b042c05780b30019002600480ed0096436c87c901b01963f0a025c0ef001203b4048800301e6012c86e901d1f8a09cc56d80131c81012e07985e700963edc13986e3202218bc31b8003168a047487083f9002638cc0538bd701261ffc2508278809701040258295012f3e4c02480e28097035c0608ce90096165404b40f38c5e40647e090d9048603c600190fb07f2004c5448e3c812318bc07880f301223ab2079c0f301223aa2079c0911d12032c74940f18006436c8848123009d0026001800917f64a64003828d03be050c84d40efa1fa031e84e901f0006445c00390df052a03047e3403f809e0214063803f0026390a076c0032122032484d40eb8006446402790e08147010c8d080a31b7903a614b80c080df2aec03e4037806e473c100840100b2071c31f806e81430a5c0254005800a0282073c005025d02fe00280be8047001401140e3800a097a06fc0050959004e002801281b7001424f40d9800a03d2048c005012100ce1f580328107000c0418fc481a70bbc03c40cf800e436a066ca3b006d032e14a80c081934274072909681870a5c02e40c184e600ca05cc297006502d6001901c816304a402a40a985320172013c039004d029e86e90d92022439c719811121b5028e20d83ac814301543ea86a921d2085c848409b80da31ba00fc51b003d000600087708133000407140978002037a04ac001047500be000802e8123000411a408f8002030a043c00104f50216000828a810700040d1405980020162024c001009101ae000806a81030004398407f800229c203ec0010e5901e6000815880ef00040a0406f80020492019c001006501a600080fa80cf000407940638002034a02fc0010329017600081b880b712a413a8ab70ffe1fec3b787d51092144c06c826704ca191408082a080ab000407f4051800202c4126404f80020bea026c00100bd012e000805a808b00044494043800203b201bc00101f100c600080ee80373ce40008011003602047a4402b8002033a014c2990525009e00081c280370024108801a803f02e40c1401b8002093400d86a916063cb200dc02d0021005e1268001802e00041e7801b00061b9c5f8401d8006437200bc0010056001c0144001800600740e58017000100760218000802f001c00f8bec8003009c00e8003002e43740008017044a436a014c01721b5009e00b90df0396005c5c0802720ae00a403680fd1e4d00a6014801a804f005c00d8037186601ec754401da1be005e0138031005a045400b8045006200b40138ed71f8a020c7e18001006208743db802d00fa006a00bc027003a3e4c018802d0002009c7e88fc102962b6c7ce8acf162a005a022c031005a009c2be808280633eac013c0310512009c116827f0396432a013c031008a05fc0139096808b0044144801b000201ec4f68c3904423a7c1fa9099153e00dc28c904a806300c400081e3005a007457e8add1c0e0a543d591bd2052409c033821702da3fe2018c00321f600c400081e321f229bc88140318266006a00ec0310096011400e804f21bd007600e8031009641947e3910b00024274016912b009a000c5f7404da13a00b489583e30f9a085c87e404b8b66000c026804b00a200ae0158207000101460a690dc805700ac000404d8062006c37380f68097013c022c031008a012c02185b1006200740008075007e094c001836b2235011601881c9008a013405a8be0809b00c4151802d03b10116025802d043500c6018804509760e52022c0010036003c206800d02ed00c6106803100062fb2018c20d015200041068031043a1edc266800904fe2e040f181d1053e0a5c1524031841a007400d80010152000c5f683b700620fd4206839f0ffe01a444a807e80630fc409884bb0d8900a62068a86803b00c402e801d008a0134014800103c602d4266810700a101360008031003a017401390db21be012c02a8f2700064374026936280bb13340104055815e0702022c01102fe427401385b121220114850401d8cbe007402a80a8803b006c0a7801c80ab) (ReplayFast.packedGroup 5 0x142668023003e004c025802b21ca43a400e909121c23edc719808d21b500ae00780052032425c87e90f921fe03c47e04021899a18cc007813f005643e200cc00b003243e401990fd0042021c71e402180260082019c00b00320084880800521fe0fe42128c27002638f2018c0071d31009e00290e121b6001c75440218016006400ac00521fe43e40038eac8017002c00190dd004200540124021804a133400740158006447c010909a800f0054200806f0082009c27d8033000e00dc01d8519006100ee06490de806710040404031800a01c4539812720dd009e00a8027006e013484e4015802a128402c401580de01f48dc805320d600c401d80db2206428c0198014807713ec28c807f224d00c689e936320d500ae00290ff011243f200ac007212202648728b45032d00160028015004a000c86e909b0b1200840c1911e8043000c0748fc4802b0014005c0030042133400a4005800e002c00280ed0022003c0a380188017425c002c6e7000a00ec883800b22021624034887d005640643c18183220900ae01d86e70016440487c9107005643f467180d1084a417c756805f023e38f2015c03b21f204cc034876b2206028c01e905e801700ec002811d0c664414317858121f200c440480550e7a1d3404790190056417c05190fd00163ce40f78d731c7a0ecc25d80ba801700ec002802b20be1b9c08e8633220a160487c808f203218bc0218187008a031405f8dc91c7a0d2400580d8805700ec002805507d200ac03b8aeb1d5a01ec79c403b800a00ec08e862f0c664444061911280770474019c62f00660a5c074805d1f9900ce319862f227600bc7e74005800e436486d8005006602147194033806200cc009803b01363c9a019c0130065012e0018021099a001c00ac01521f5011624b811c807b021c71e8013031d00ee0e58060805300b4025812d002d00660028019005200ec01e802d008603140228e4d001e0194023c4cd1c9501160278013008a080c02d802f01d200e475c80471d7501160078013005a0274022804b0259016e0278fc7005e03a4893804703a901160078013013a0112025c0550faa00ac10b8e88808b003c7ce80e9099a04ea01ec005003200a4007803b0086031472380131d6e00ac04a9069013a449201dc005003200a4027800f008a3d0c01e803b006a44948348eb7010e047c7234045808a00c44048b2e808b003c76b80e902690016014800721c60064002803321be1094009805f1c6500ce86f80951d51001600780331e4e027482b80051f6d00ce0198e33002601b40224033885e017a014c00721b600a400c8e3f03c6003c26680a12225))) (q (ReplayFast.packedGroup 4 0xc88c8001000a3d0400290ff000a443400780b1002e021483380351c8a047c75a400d8012012c00290e121b600340e5805321d243940bc8fb6801b012c86d80011e4e000c86e800521c2437c0a48d0c80130044000c0090042003474f80010396007c0b040018012003474f8001213900360118015001e00840048019001a00740189060803b007400c8023002a003c00680090051005600480148047000c884800300123ac40108053006e4472010c009000a3ad40019119009644340379067003e448c01c80ea803f03f400c401d8096002400e804b004d002600f80210096002486f8013000a438471980ab21b5007e025801d0013008400f80130006002431b8023004a1d8405c911e804b004c00f8021001218dc011804b004a03b4567911301c238fa012c009002600840118043005e03147004023800a43f401290ff1c7a02ac87c4009801200ac01190f88057008400480c90159008e0048023052e0142011c01f2225002600980210012007c00c80050006008c012802b001a01d401690c101aa039c861402d800600b45a38063223d00ae7f590c7230e381c73040098032003c00491028047008400c800d007e01d2010c01913da2534362850d089e146461c822b00ae12ec1df401f803e00644f6894d0922037a00fc0210032) (q (ReplayFast.packedGroup 2 0x60058001001e001c004811f002e028c05e40098002005c009808a800f0024007800d000e38040748046800f003400481e3016e0332002c009001a0004002801b1e723c1c00780070206047c76b80491bdd001e0048003001a002c00080550f5e3ce4007801b1e0e4bb46f7811f1cf6001c79d4003800a) (ReplayFast.packedGroup 0 0xb00aa000400180050146027a001c0050016000c033881b014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41971 : (runProg 6 (evenMask 217) (s41971,get4 s41971 0) p41971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h98 h105 h107 h110 h115 h116 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s41971 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3642,(R Z7307 u82 82),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1114,Z4578,Z1114,Z1114⟩,⟨Z1943,Z5716,Z1943,Z1943⟩,⟨Z2823,(R (R (R Z6752 u21 21) u74 74) u85 85),Z2823,Z2823⟩⟩,⟨⟨(R Z321 u3 3),Z3858,Z7456,(R Z321 u3 3)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4912,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2065 112),Z6022,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u107 Z3044 107),Z6897,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z580,Z4094,(R (R (R Z7639 u21 21) u85 85) u89 89),Z580⟩,⟨(R Z1516 u85 85),Z5143,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2305,(R Z6220 u74 74),Z2305,Z2305⟩,⟨Z3235,Z7066,Z3235,Z3235⟩⟩,⟨⟨Z747,Z4338,Z7787,Z747⟩,⟨(R u96 Z1650 96),Z5434,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2508 113),(R (R Z6478 u21 21) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3436,Z7166,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z183,Z3671,(R (R Z7338 u21 21) u85 85),Z183⟩,⟨Z1184,Z4642,Z1184,Z1184⟩,⟨Z1987,Z5759,Z1987,Z1987⟩,⟨(R u116 Z2873 116),(R Z6793 u82 82),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z366,Z3877,(R (R (R Z7508 u21 21) u82 82) u85 85),Z366⟩,⟨Z1385,Z5007,Z1385,Z1385⟩,⟨Z2136,(R Z6102 u74 74),Z2136,Z2136⟩,⟨Z3105,(R (R Z6948 u82 82) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z626,Z4154,(R (R Z7659 u21 21) u85 85),Z626⟩,⟨(R u96 Z1548 96),Z5192,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),Z6288,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7092 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z775,Z4402,Z775,Z775⟩,⟨(R (R Z1736 u2 2) u50 50),Z5480,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z6538 u98 98),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3465,(R (R Z7192 u74 74) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z247,Z3760,Z7393,Z247⟩,⟨(R u32 Z1212 32),Z4722,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2010,Z5864,Z2010,Z2010⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6820 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z403,Z3982,(R Z7531 u82 82),Z403⟩,⟨(R u32 Z1424 32),Z5065,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u107 Z2225 107),(R Z6130 u98 98),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3147,(R Z6987 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z656,Z4211,(R (R Z7688 u89 89) u98 98),Z656⟩,⟨(R u32 Z1579 32),Z5258,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),(R Z6366 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,(R (R Z7113 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R Z905 u50 50),Z4462,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u116 Z1850 116),Z5557,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2750,Z6620,Z2750,Z2750⟩,⟨Z3528,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z291,Z3824,(R (R (R Z7424 u21 21) u85 85) u98 98),Z291⟩,⟨Z1255,Z4804,Z1255,Z1255⟩,⟨Z2028,(R Z5964 u74 74),Z2028,Z2028⟩,⟨Z2996,Z6853,Z2996,Z2996⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4042,(R (R Z7573 u21 21) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨Z1463,Z5104,Z1463,Z1463⟩,⟨(R u48 Z2259 48),(R (R Z6180 u74 74) u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3184,(R Z7048 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z695,Z4270,(R Z7729 u89 89),Z695⟩,⟨(R u32 Z1628 32),Z5304,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2465 48),Z6446,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3395,(R Z7133 u98 98),Z3395,Z3395⟩⟩,⟨⟨Z990,Z4522,Z990,Z990⟩,⟨Z1892,Z5621,Z1892,Z1892⟩,⟨(R Z2783 u117 117),Z6718,(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3591,(R (R Z7249 u74 74) u98 98),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3649,(R Z7316 u82 82),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z1141,Z4594,Z1141,Z1141⟩,⟨Z1953,Z5728,Z1953,Z1953⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6762 u74 74),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z334,Z3862,Z7480,Z334⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4926,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2073 112),(R Z6035 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3056,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z591,Z4114,(R (R (R Z7643 u21 21) u85 85) u98 98),Z591⟩,⟨(R u32 Z1520 32),Z5147,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2318 u41 41),(R Z6232 u74 74),(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3254,(R Z7071 u89 89),Z3254,Z3254⟩⟩,⟨⟨Z762,Z4358,Z7808,Z762⟩,⟨(R u96 Z1654 96),Z5455,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z6484 u21 21) u85 85),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3445,Z7170,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z187,Z3680,(R (R Z7342 u21 21) u85 85),Z187⟩,⟨Z1194,Z4662,Z1194,Z1194⟩,⟨Z1991,Z5798,Z1991,Z1991⟩,⟨Z2890,(R Z6801 u82 82),Z2890,Z2890⟩⟩,⟨⟨Z378,Z3881,(R (R (R Z7512 u82 82) u89 89) u98 98),Z378⟩,⟨Z1404,Z5027,Z1404,Z1404⟩,⟨Z2156,Z6110,Z2156,Z2156⟩,⟨Z3114,(R (R Z6959 u21 21) u85 85),Z3114,Z3114⟩⟩,⟨⟨Z633,Z4171,(R (R Z7665 u21 21) u85 85),Z633⟩,⟨(R u96 Z1558 96),Z5211,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3318,(R Z7096 u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4418,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5501,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u49 Z2682 49),(R Z6560 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3491,(R Z7199 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z262,Z3764,Z7397,Z262⟩,⟨(R u32 Z1219 32),Z4734,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,Z5871,Z2016,Z2016⟩,⟨Z2978,(R (R Z6826 u21 21) u85 85),Z2978,Z2978⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z3994,(R Z7538 u82 82),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u32 Z1431 32),Z5070,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u107 (R u105 Z2229 105) 107),Z6150,(R u107 (R u105 Z2229 105) 107),(R u107 (R u105 Z2229 105) 107)⟩,⟨(R Z3156 u117 117),(R Z6996 u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z666 u69 69),Z4226,(R (R Z7695 u89 89) u98 98),(R Z666 u69 69)⟩,⟨(R u96 Z1599 96),Z5263,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),(R Z6390 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3352,(R (R Z7117 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z936,Z4474,Z936,Z936⟩,⟨(R u116 Z1863 116),Z5587,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2757 u50 50),Z6676,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3539,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3829,(R (R Z7430 u21 21) u85 85),(R Z296 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4854,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2035 48),(R (R Z5981 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3006,Z6875,Z3006,Z3006⟩⟩,⟨⟨Z539,Z4054,(R (R Z7577 u21 21) u85 85),Z539⟩,⟨Z1476,Z5117,Z1476,Z1476⟩,⟨(R u112 (R u107 Z2273 107) 112),(R (R (R Z6187 u21 21) u74 74) u85 85),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3202,(R Z7052 u74 74),Z3202,Z3202⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4294,(R Z7736 u98 98),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1633 32),Z5342,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3413,Z7141,Z3413,Z3413⟩⟩,⟨⟨Z1021,Z4538,Z1021,Z1021⟩,⟨Z1897,Z5633,Z1897,Z1897⟩,⟨Z2789,(R Z6731 u74 74),Z2789,Z2789⟩,⟨Z3614,(R Z7260 u74 74),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3656,(R (R Z7320 u21 21) u85 85),Z158⟩,⟨(R (R Z1146 u82 82) u85 85),Z4610,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z1971 u98 98) u110 110),Z5734,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R Z2861 u52 52),Z6775,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3868,(R (R (R Z7489 u21 21) u82 82) u85 85),(R (R Z347 u67 67) u69 69)⟩,⟨Z1371,Z4942,Z1371,Z1371⟩,⟨(R u107 (R u105 Z2110 105) 107),(R (R Z6056 u21 21) u85 85),(R u107 (R u105 Z2110 105) 107),(R u107 (R u105 Z2110 105) 107)⟩,⟨(R Z3078 u52 52),(R Z6914 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z613 u74 74),Z4126,(R (R (R Z7649 u21 21) u85 85) u98 98),(R Z613 u74 74)⟩,⟨(R u32 Z1530 32),Z5163,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2334 105),(R (R Z6245 u21 21) u85 85),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3261,Z7081,Z3261,Z3261⟩⟩,⟨⟨Z766,Z4370,Z7850,Z766⟩,⟨(R u96 Z1658 96),Z5460,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2668 116),(R (R Z6490 u21 21) u85 85),(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3452,(R Z7175 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3708,(R Z7349 u89 89),(R Z191 u67 67)⟩,⟨(R Z1198 u85 85),Z4703,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1997,Z5813,Z1997,Z1997⟩,⟨(R u113 Z2930 113),(R Z6805 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z385,Z3886,(R (R Z7518 u82 82) u89 89),Z385⟩,⟨(R Z1409 u89 89),Z5057,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2162,Z6118,Z2162,Z2162⟩,⟨(R Z3126 u57 57),(R (R Z6973 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4186,(R (R Z7680 u21 21) u85 85),(R Z640 u9 9)⟩,⟨Z1570,Z5230,Z1570,Z1570⟩,⟨(R u48 Z2363 48),Z6334,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3322,Z7103,Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4430,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5511,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2693 49),Z6582,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3500,(R (R Z7206 u74 74) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3771,(R Z7403 u82 82),(R Z270 u2 2)⟩,⟨(R u96 Z1235 96),Z4751,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2020,Z5883,Z2020,Z2020⟩,⟨Z2985,(R Z6835 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z475,Z4006,(R Z7560 u82 82),Z475⟩,⟨(R u96 Z1445 96),Z5078,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u107 Z2233 107),Z6158,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3164,(R Z7038 u74 74),Z3164,Z3164⟩⟩,⟨⟨Z671,Z4242,(R Z7702 u89 89),Z671⟩,⟨(R u96 Z1603 96),Z5267,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2435 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3375,(R Z7123 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4494,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1873,Z5597,Z1873,Z1873⟩,⟨Z2775,Z6688,Z2775,Z2775⟩,⟨Z3559,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z302,Z3842,(R (R Z7434 u89 89) u98 98),Z302⟩,⟨Z1314,Z4865,Z1314,Z1314⟩,⟨(R u48 Z2044 48),(R Z5986 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z3025 u43 43) u51 51) u57 57),Z6882,(R (R (R Z3025 u43 43) u51 51) u57 57),(R (R (R Z3025 u43 43) u51 51) u57 57)⟩⟩,⟨⟨Z550,Z4070,(R Z7595 u98 98),Z550⟩,⟨(R Z1488 u21 21),Z5123,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2280 112),(R (R Z6193 u74 74) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3210 u110 110),(R (R Z7056 u21 21) u85 85),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z735,Z4310,(R Z7759 u98 98),Z735⟩,⟨(R u32 Z1642 32),Z5388,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2476 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3422,Z7147,Z3422,Z3422⟩⟩,⟨⟨(R u116 Z1025 116),Z4547,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5637,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2797,(R Z6737 u89 89),Z2797,Z2797⟩,⟨Z3618,(R Z7284 u74 74),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3663,(R (R (R Z7332 u21 21) u85 85) u89 89),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1172 u21 21),Z4622,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z1976 u98 98) u110 110),Z5746,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u116 Z2867 116),(R (R Z6781 u21 21) u85 85),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3873,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨Z1376,Z4971,Z1376,Z1376⟩,⟨(R u107 (R u105 Z2122 105) 107),Z6084,(R u107 (R u105 Z2122 105) 107),(R u107 (R u105 Z2122 105) 107)⟩,⟨(R u116 Z3092 116),(R (R Z6934 u21 21) u85 85),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z618,Z4142,(R (R Z7655 u21 21) u85 85),Z618⟩,⟨(R u32 Z1534 32),Z5183,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u105 Z2339 105),(R Z6252 u89 89),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7086 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z771,Z4386,Z771,Z771⟩,⟨Z1723,Z5473,Z1723,Z1723⟩,⟨(R u116 Z2672 116),(R Z6524 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3460,(R Z7186 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3735,(R Z7360 u98 98),(R u1 Z201 1)⟩,⟨(R u32 Z1203 32),Z4714,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2004,Z5833,Z2004,Z2004⟩,⟨Z2958,Z6814,Z2958,Z2958⟩⟩,⟨⟨Z392,Z3959,(R (R Z7527 u82 82) u98 98),Z392⟩,⟨(R u32 Z1414 32),Z5061,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u107 (R u105 Z2218 105) 107),(R (R Z6124 u21 21) u85 85),(R u107 (R u105 Z2218 105) 107),(R u107 (R u105 Z2218 105) 107)⟩,⟨Z3132,(R (R Z6979 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨Z648,Z4199,(R (R Z7684 u21 21) u85 85),Z648⟩,⟨(R u32 Z1575 32),Z5242,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3326,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4442,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1841 u52 52),Z5538,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2743,Z6590,Z2743,Z2743⟩,⟨Z3506,(R Z7222 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z287,Z3813,Z7415,Z287⟩,⟨(R u96 Z1242 96),Z4763,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2024,Z5951,Z2024,Z2024⟩,⟨Z2991,(R Z6845 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4022,(R (R (R Z7567 u21 21) u85 85) u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5095,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z6166,Z2242,Z2242⟩,⟨Z3179,(R (R Z7042 u74 74) u89 89),Z3179,Z3179⟩⟩,⟨⟨Z680,Z4254,(R Z7711 u89 89),Z680⟩,⟨(R u96 Z1607 96),Z5283,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2457 48),(R Z6408 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3385,(R Z7127 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4507,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1885,Z5606,Z1885,Z1885⟩,⟨Z2779,Z6710,Z2779,Z2779⟩,⟨Z3572,(R (R Z7243 u74 74) u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z314,Z3852,(R Z7441 u89 89),Z314⟩,⟨Z1322,Z4903,Z1322,Z1322⟩,⟨(R u48 Z2050 48),Z6012,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u107 Z3031 107),Z6888,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z567,Z4082,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z567⟩,⟨Z1508,Z5138,Z1508,Z1508⟩,⟨(R u112 Z2287 112),(R Z6198 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3228,Z7060,Z3228,Z3228⟩⟩,⟨⟨Z739,Z4322,(R Z7765 u98 98),Z739⟩,⟨(R u96 Z1646 96),Z5422,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2484 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3430,Z7151,Z3430,Z3430⟩⟩,⟨⟨Z1095,Z4558,Z1095,Z1095⟩,⟨Z1930,Z5678,Z1930,Z1930⟩,⟨(R Z2810 u51 51),Z6745,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3633,(R (R Z7295 u21 21) u85 85),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R (R (R Z7308 u21 21) u82 82) u85 85),(R u65 Z21 65)⟩,⟨Z1115,Z4582,Z1115,Z1115⟩,⟨Z1945,Z5720,Z1945,Z1945⟩,⟨Z2833,(R (R Z6753 u74 74) u89 89),Z2833,Z2833⟩⟩,⟨⟨(R Z322 u3 3),Z3859,Z7458,(R Z322 u3 3)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4916,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2067 112),Z6026,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3047 u115 115),Z6899,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z586,Z4102,(R (R (R Z7640 u21 21) u85 85) u89 89),Z586⟩,⟨(R (R Z1517 u85 85) u89 89),Z5144,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2311,(R Z6224 u74 74),Z2311,Z2311⟩,⟨Z3236,Z7067,Z3236,Z3236⟩⟩,⟨⟨Z748,Z4342,Z7789,Z748⟩,⟨(R u96 Z1651 96),Z5439,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2510 113),(R (R Z6480 u21 21) u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3437,Z7167,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z184,Z3672,(R (R Z7339 u21 21) u85 85),Z184⟩,⟨Z1191,Z4646,Z1191,Z1191⟩,⟨Z1988,Z5788,Z1988,Z1988⟩,⟨Z2876,(R (R (R Z6794 u21 21) u82 82) u85 85),Z2876,Z2876⟩⟩,⟨⟨Z374,Z3878,(R (R (R Z7509 u21 21) u82 82) u85 85),Z374⟩,⟨Z1394,Z5008,Z1394,Z1394⟩,⟨Z2151,(R Z6104 u74 74),Z2151,Z2151⟩,⟨Z3107,(R Z6954 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z627,Z4158,(R (R Z7662 u21 21) u85 85),Z627⟩,⟨(R u96 Z1549 96),Z5197,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),Z6290,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7093 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z777,Z4406,Z777,Z777⟩,⟨(R (R Z1737 u2 2) u50 50),Z5484,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z6540 u98 98),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3467,(R Z7194 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z256,Z3761,Z7394,Z256⟩,⟨(R u32 Z1215 32),Z4726,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2013,Z5868,Z2013,Z2013⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6821 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z404,Z3983,(R Z7534 u82 82),Z404⟩,⟨(R u32 Z1425 32),Z5066,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u107 (R u105 Z2226 105) 107),(R Z6132 u98 98),(R u107 (R u105 Z2226 105) 107),(R u107 (R u105 Z2226 105) 107)⟩,⟨(R Z3152 u117 117),(R Z6989 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z657,Z4218,(R (R Z7692 u89 89) u98 98),Z657⟩,⟨(R u32 Z1580 32),Z5259,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 (R u107 Z2428 107) 112),(R Z6372 u82 82),(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨Z3337,(R (R Z7114 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4466,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1851,Z5564,Z1851,Z1851⟩,⟨Z2754,Z6621,Z2754,Z2754⟩,⟨Z3531,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z292,Z3826,(R (R Z7425 u21 21) u85 85),Z292⟩,⟨(R Z1275 u9 9),Z4816,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2029,Z5966,Z2029,Z2029⟩,⟨Z2997,Z6859,Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),Z4046,(R (R Z7574 u21 21) u85 85),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,⟨Z1466,Z5105,Z1466,Z1466⟩,⟨(R u48 Z2260 48),(R Z6182 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3189,(R Z7049 u74 74),Z3189,Z3189⟩⟩,⟨⟨Z697,Z4274,(R Z7730 u89 89),Z697⟩,⟨(R u32 Z1629 32),Z5305,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3397,(R Z7135 u98 98),Z3397,Z3397⟩⟩,⟨⟨Z992,Z4526,Z992,Z992⟩,⟨Z1893,Z5623,Z1893,Z1893⟩,⟨(R Z2784 u117 117),(R (R Z6719 u21 21) u85 85),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3594,(R (R Z7252 u74 74) u98 98),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3651,(R Z7317 u82 82),(R u65 Z62 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4602,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1954,Z5730,Z1954,Z1954⟩,⟨(R Z2838 u115 115),Z6766,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z335,Z3863,Z7482,Z335⟩,⟨(R (R Z1359 u74 74) u82 82),Z4927,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2074 112),(R (R Z6053 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3074 u52 52),(R (R Z6906 u74 74) u89 89),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z599,Z4118,(R (R (R Z7644 u21 21) u85 85) u98 98),Z599⟩,⟨(R u32 Z1521 32),Z5152,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,(R Z6238 u82 82),Z2319,Z2319⟩,⟨Z3255,Z7077,Z3255,Z3255⟩⟩,⟨⟨Z763,Z4362,Z7812,Z763⟩,⟨(R u96 Z1655 96),Z5456,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z6486 u21 21) u85 85),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3446,Z7171,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3682,(R (R Z7343 u89 89) u98 98),(R Z188 u67 67)⟩,⟨(R Z1195 u85 85),Z4666,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1992,Z5800,Z1992,Z1992⟩,⟨(R u113 Z2921 113),(R Z6802 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z379,Z3883,(R (R Z7513 u82 82) u89 89),Z379⟩,⟨Z1406,Z5052,Z1406,Z1406⟩,⟨(R Z2157 u41 41),(R Z6114 u82 82),(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3115,Z6966,Z3115,Z3115⟩⟩,⟨⟨Z634,Z4174,(R (R Z7666 u21 21) u85 85),Z634⟩,⟨(R u96 Z1559 96),Z5217,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3319,Z7098,Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4419,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u43 43) u51 51),Z5503,(R (R (R Z1789 u3 3) u43 43) u51 51),(R (R (R Z1789 u3 3) u43 43) u51 51)⟩,⟨(R u49 Z2686 49),(R Z6566 u98 98),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3493,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z263,Z3765,(R (R (R Z7399 u21 21) u82 82) u85 85),Z263⟩,⟨(R u32 Z1221 32),Z4737,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2017,Z5872,Z2017,Z2017⟩,⟨Z2979,(R (R Z6827 u21 21) u85 85),Z2979,Z2979⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z3995,(R Z7542 u82 82),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u32 Z1432 32),Z5071,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u107 (R u105 Z2230 105) 107),Z6151,(R u107 (R u105 Z2230 105) 107),(R u107 (R u105 Z2230 105) 107)⟩,⟨(R Z3157 u117 117),Z7027,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z668 u69 69),Z4234,(R (R Z7696 u89 89) u98 98),(R Z668 u69 69)⟩,⟨(R u96 Z1600 96),Z5264,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 (R u107 Z2432 107) 112),(R Z6392 u82 82),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨Z3357,(R (R Z7118 u89 89) u98 98),Z3357,Z3357⟩⟩,⟨⟨Z941,Z4478,Z941,Z941⟩,⟨(R u116 Z1864 116),Z5588,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2759 u50 50),Z6680,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3540,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3830,(R (R Z7431 u21 21) u85 85),(R Z297 u69 69)⟩,⟨Z1307,Z4860,Z1307,Z1307⟩,⟨(R u48 Z2038 48),(R (R Z5982 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z3020 u43 43) u51 51) u57 57),Z6877,(R (R (R Z3020 u43 43) u51 51) u57 57),(R (R (R Z3020 u43 43) u51 51) u57 57)⟩⟩,⟨⟨Z544,Z4058,(R (R Z7578 u89 89) u98 98),Z544⟩,⟨Z1479,Z5118,Z1479,Z1479⟩,⟨(R u112 (R u107 Z2274 107) 112),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨(R Z3205 u110 110),Z7053,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z721 u110 110),Z4298,(R Z7738 u98 98),(R Z721 u110 110)⟩,⟨(R u32 Z1636 32),Z5368,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3417,Z7142,Z3417,Z3417⟩⟩,⟨⟨(R u116 Z1022 116),Z4542,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1899,Z5634,Z1899,Z1899⟩,⟨Z2791,Z6733,Z2791,Z2791⟩,⟨Z3615,(R Z7262 u74 74),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3658,(R Z7322 u98 98),Z159⟩,⟨(R Z1147 u82 82),Z4613,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R Z1972 u98 98) u110 110),Z5743,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2864,Z6777,Z2864,Z2864⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3869,(R (R Z7491 u82 82) u98 98),(R (R Z348 u67 67) u69 69)⟩,⟨Z1372,Z4956,Z1372,Z1372⟩,⟨(R u107 (R u105 Z2113 105) 107),(R Z6062 u98 98),(R u107 (R u105 Z2113 105) 107),(R u107 (R u105 Z2113 105) 107)⟩,⟨(R u116 Z3080 116),(R (R Z6920 u21 21) u85 85),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z614 u74 74),Z4130,(R (R (R Z7650 u21 21) u85 85) u98 98),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),Z5167,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,(R (R Z6246 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3262,(R Z7082 u82 82),Z3262,Z3262⟩⟩,⟨⟨Z767,Z4374,Z767,Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5461,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 Z2669 116),(R (R Z6492 u21 21) u85 85),(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3454,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3712,(R Z7350 u89 89),(R Z192 u67 67)⟩,⟨Z1199,Z4706,Z1199,Z1199⟩,⟨Z1999,Z5814,Z1999,Z1999⟩,⟨(R u113 (R u105 Z2933 105) 113),(R (R Z6806 u21 21) u85 85),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨Z386,Z3919,(R (R Z7519 u82 82) u89 89),Z386⟩,⟨(R Z1410 u89 89),Z5058,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u105 Z2165 105),(R (R Z6121 u21 21) u85 85),(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨(R Z3127 u57 57),(R (R Z6974 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z4190,(R (R Z7681 u21 21) u85 85),(R Z644 u9 9)⟩,⟨Z1572,Z5236,Z1572,Z1572⟩,⟨(R u48 Z2364 48),Z6338,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3323,Z7104,Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4431,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z5514,Z1818,Z1818⟩,⟨(R u49 Z2698 49),Z6584,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3501,(R (R Z7210 u74 74) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3773,(R Z7406 u82 82),(R Z272 u2 2)⟩,⟨(R u96 Z1236 96),Z4757,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,(R (R Z5907 u21 21) u85 85),Z2021,Z2021⟩,⟨Z2988,(R Z6836 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z478,Z4010,(R Z7561 u82 82),Z478⟩,⟨(R u96 Z1446 96),Z5083,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u107 Z2234 107),Z6159,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3166,(R (R Z7039 u74 74) u82 82),Z3166,Z3166⟩⟩,⟨⟨Z676,Z4246,(R Z7707 u89 89),Z676⟩,⟨(R u96 Z1604 96),Z5269,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3378,(R Z7124 u89 89),Z3378,Z3378⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4498,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1874,Z5601,Z1874,Z1874⟩,⟨Z2776,Z6692,Z2776,Z2776⟩,⟨Z3560,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z308,Z3847,(R Z7436 u89 89),Z308⟩,⟨Z1315,Z4866,Z1315,Z1315⟩,⟨(R u48 Z2045 48),(R Z5990 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3026,(R Z6884 u74 74),Z3026,Z3026⟩⟩,⟨⟨(R u107 Z557 107),Z4071,Z7608,(R u107 Z557 107)⟩,⟨Z1489,Z5127,Z1489,Z1489⟩,⟨(R u112 Z2281 112),(R (R Z6194 u74 74) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,(R Z7057 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z736,Z4311,(R Z7760 u98 98),Z736⟩,⟨(R u96 Z1643 96),Z5399,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3424,Z7148,Z3424,Z3424⟩⟩,⟨⟨(R u116 Z1034 116),Z4550,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5649,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2802,Z6739,Z2802,Z2802⟩,⟨Z3619,(R Z7288 u74 74),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3665,(R (R (R Z7333 u21 21) u85 85) u98 98),(R (R Z164 u2 2) u3 3)⟩,⟨Z1173,Z4630,Z1173,Z1173⟩,⟨Z1977,Z5748,Z1977,Z1977⟩,⟨Z2869,Z6785,Z2869,Z2869⟩⟩,⟨⟨Z353,Z3874,(R (R (R Z7503 u21 21) u82 82) u85 85),Z353⟩,⟨Z1380,Z4981,Z1380,Z1380⟩,⟨(R u107 (R u105 Z2125 105) 107),Z6090,(R u107 (R u105 Z2125 105) 107),(R u107 (R u105 Z2125 105) 107)⟩,⟨(R u116 Z3093 116),Z6942,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z620,Z4146,(R (R Z7656 u21 21) u85 85),Z620⟩,⟨(R u32 Z1535 32),Z5184,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2340 105),(R Z6254 u98 98),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7087 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z772,Z4390,Z772,Z772⟩,⟨(R Z1733 u50 50),Z5477,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u116 Z2673 116),(R Z6528 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3462,(R (R Z7188 u74 74) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3756,Z7373,(R u1 Z205 1)⟩,⟨(R u32 Z1206 32),Z4715,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2006,Z5837,Z2006,Z2006⟩,⟨Z2959,Z6816,Z2959,Z2959⟩⟩,⟨⟨Z398,Z3971,(R (R Z7528 u82 82) u98 98),Z398⟩,⟨(R u32 Z1418 32),Z5062,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u107 (R u105 Z2219 105) 107),(R Z6125 u89 89),(R u107 (R u105 Z2219 105) 107),(R u107 (R u105 Z2219 105) 107)⟩,⟨Z3134,(R (R Z6980 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z650,Z4202,(R (R Z7685 u21 21) u85 85),Z650⟩,⟨(R u32 Z1576 32),Z5245,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),(R (R Z6360 u82 82) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3327,(R (R (R Z7108 u21 21) u85 85) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4450,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1842 u52 52),Z5540,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2744,Z6612,Z2744,Z2744⟩,⟨Z3510,(R Z7223 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z288,Z3820,Z7419,Z288⟩,⟨(R u96 Z1244 96),Z4773,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2025,Z5954,Z2025,Z2025⟩,⟨Z2993,(R Z6847 u98 98),Z2993,Z2993⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4030,(R (R (R Z7568 u21 21) u85 85) u98 98),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z5097,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),(R Z6172 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3180,(R (R Z7043 u74 74) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z692,Z4258,(R Z7724 u89 89),Z692⟩,⟨(R u96 Z1608 96),Z5287,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2458 48),(R Z6410 u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3392,(R Z7128 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4510,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1886,Z5610,Z1886,Z1886⟩,⟨Z2780,(R Z6714 u74 74),Z2780,Z2780⟩,⟨Z3578,(R (R Z7244 u74 74) u89 89),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z315,Z3854,(R Z7448 u98 98),Z315⟩,⟨Z1324,Z4904,Z1324,Z1324⟩,⟨(R u112 Z2058 112),Z6014,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3032,(R (R Z6889 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z568,Z4083,(R (R (R Z7634 u21 21) u85 85) u89 89),Z568⟩,⟨(R (R Z1513 u85 85) u89 89),Z5139,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2295,(R Z6202 u74 74),Z2295,Z2295⟩,⟨Z3232,Z7063,Z3232,Z3232⟩⟩,⟨⟨Z740,Z4326,(R Z7766 u98 98),Z740⟩,⟨(R u96 Z1647 96),Z5427,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2485 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3432,Z7163,Z3432,Z3432⟩⟩,⟨⟨Z1107,Z4562,Z1107,Z1107⟩,⟨Z1931,Z5709,Z1931,Z1931⟩,⟨(R Z2813 u51 51),(R Z6748 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3637,Z7298,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R (R Z7309 u82 82) u89 89),(R u65 Z22 65)⟩,⟨(R Z1119 u21 21),Z4587,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1948,Z5723,Z1948,Z1948⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z6754 u74 74) u98 98),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R Z323 u3 3),Z3860,Z7465,(R Z323 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4919,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2070 112),Z6028,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3052,(R (R Z6903 u74 74) u82 82),Z3052,Z3052⟩⟩,⟨⟨Z588,Z4106,(R (R (R Z7641 u21 21) u85 85) u89 89),Z588⟩,⟨(R (R Z1518 u85 85) u89 89),Z5145,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2315,(R Z6228 u74 74),Z2315,Z2315⟩,⟨Z3248,(R Z7068 u82 82),Z3248,Z3248⟩⟩,⟨⟨Z749,Z4350,Z7791,Z749⟩,⟨(R u96 Z1652 96),Z5441,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2519 113),(R (R Z6481 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3439,Z7168,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z185,Z3675,(R (R Z7340 u21 21) u85 85),Z185⟩,⟨Z1192,Z4647,Z1192,Z1192⟩,⟨Z1989,Z5792,Z1989,Z1989⟩,⟨(R u116 Z2878 116),(R (R Z6795 u82 82) u89 89),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z375,Z3879,(R (R (R Z7510 u21 21) u82 82) u85 85),Z375⟩,⟨Z1395,Z5012,Z1395,Z1395⟩,⟨Z2154,Z6106,Z2154,Z2154⟩,⟨Z3108,(R Z6955 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z628,Z4162,(R (R Z7663 u21 21) u85 85),Z628⟩,⟨(R u96 Z1556 96),Z5198,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z6298,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7094 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4410,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1765,Z5486,Z1765,Z1765⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z6552 u98 98),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3488,(R Z7197 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z257,Z3762,Z7395,Z257⟩,⟨(R u32 Z1216 32),Z4730,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,Z5869,Z2014,Z2014⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6824 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z405,Z3986,(R Z7535 u82 82),Z405⟩,⟨(R u32 Z1426 32),Z5068,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u107 (R u105 Z2227 105) 107),Z6134,(R u107 (R u105 Z2227 105) 107),(R u107 (R u105 Z2227 105) 107)⟩,⟨(R Z3153 u117 117),(R Z6990 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z660,Z4222,(R (R Z7693 u89 89) u98 98),Z660⟩,⟨(R u32 Z1581 32),Z5260,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2429 112),(R Z6384 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3339,(R (R Z7115 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4470,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u116 Z1852 116),Z5582,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2755 u50 50),Z6623,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3534,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3827,(R (R Z7426 u21 21) u85 85),(R Z294 u69 69)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4828,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2030,(R Z5974 u82 82),Z2030,Z2030⟩,⟨Z2998,Z6861,Z2998,Z2998⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u43 43),Z4047,(R (R Z7575 u21 21) u85 85),(R (R (R Z536 u3 3) u9 9) u43 43)⟩,⟨Z1472,Z5110,Z1472,Z1472⟩,⟨(R u48 Z2261 48),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3191,(R Z7050 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z705,Z4278,(R Z7732 u89 89),Z705⟩,⟨(R u32 Z1631 32),Z5306,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2467 48),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3399,Z7137,Z3399,Z3399⟩⟩,⟨⟨(R Z1014 u52 52),Z4534,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1894,Z5624,Z1894,Z1894⟩,⟨(R Z2785 u117 117),(R Z6720 u89 89),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3595,(R (R Z7253 u74 74) u98 98),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3653,(R Z7318 u82 82),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4605,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1960,Z5731,Z1960,Z1960⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z6767 u21 21) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z336,Z3864,Z7483,Z336⟩,⟨Z1360,Z4929,Z1360,Z1360⟩,⟨(R u112 Z2076 112),(R (R Z6054 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3075,(R Z6908 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z600,Z4122,(R (R (R Z7647 u21 21) u85 85) u98 98),Z600⟩,⟨(R u32 Z1522 32),Z5158,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2332 105),(R Z6240 u82 82),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3258,Z7078,Z3258,Z3258⟩⟩,⟨⟨Z764,Z4366,Z7813,Z764⟩,⟨(R u96 Z1656 96),Z5457,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2553 113),(R (R Z6488 u21 21) u85 85),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3447,Z7172,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3684,(R Z7345 u89 89),(R Z189 u67 67)⟩,⟨(R Z1196 u85 85),Z4671,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1993,Z5811,Z1993,Z1993⟩,⟨(R u113 Z2924 113),(R Z6803 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z380,Z3884,(R (R Z7514 u82 82) u89 89),Z380⟩,⟨(R Z1407 u89 89),Z5055,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2158 u41 41),(R Z6115 u82 82),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3120,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3120,Z3120⟩⟩,⟨⟨Z638,Z4178,(R (R Z7678 u21 21) u85 85),Z638⟩,⟨(R u96 Z1560 96),Z5224,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R Z6306 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,Z7099,Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4422,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u43 43) u51 51),Z5506,(R (R (R Z1791 u3 3) u43 43) u51 51),(R (R (R Z1791 u3 3) u43 43) u51 51)⟩,⟨(R u49 Z2687 49),(R Z6568 u98 98),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3495,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z267,Z3767,(R (R Z7400 u82 82) u89 89),Z267⟩,⟨(R u96 Z1229 96),Z4741,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,Z5875,Z2018,Z2018⟩,⟨Z2983,(R (R Z6828 u21 21) u85 85),Z2983,Z2983⟩⟩,⟨⟨Z471,Z3998,(R Z7557 u82 82),Z471⟩,⟨(R u96 Z1440 96),Z5072,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u107 (R u105 Z2231 105) 107),Z6154,(R u107 (R u105 Z2231 105) 107),(R u107 (R u105 Z2231 105) 107)⟩,⟨Z3158,Z7028,Z3158,Z3158⟩⟩,⟨⟨(R Z669 u69 69),Z4235,(R Z7697 u89 89),(R Z669 u69 69)⟩,⟨(R u96 Z1601 96),Z5265,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 (R u107 Z2433 107) 112),(R Z6398 u82 82),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3359,(R Z7119 u89 89),Z3359,Z3359⟩⟩,⟨⟨(R Z958 u51 51),Z4482,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1866 u98 98),Z5591,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2771,Z6684,Z2771,Z2771⟩,⟨Z3553,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3831,(R (R Z7432 u21 21) u85 85),(R Z298 u69 69)⟩,⟨Z1309,Z4861,Z1309,Z1309⟩,⟨(R u48 Z2039 48),(R (R Z5983 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6878,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u107 Z545 107),Z4062,(R Z7584 u89 89),(R u107 Z545 107)⟩,⟨Z1482,Z5120,Z1482,Z1482⟩,⟨(R u112 (R u107 Z2275 107) 112),(R (R Z6190 u74 74) u89 89),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨(R Z3207 u110 110),(R Z7054 u82 82),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4302,(R Z7740 u98 98),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1638 32),Z5375,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3418,Z7143,Z3418,Z3418⟩⟩,⟨⟨Z1023,Z4545,Z1023,Z1023⟩,⟨(R (R Z1919 u69 69) u97 97),Z5635,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2795,Z6735,Z2795,Z2795⟩,⟨Z3616,(R Z7264 u74 74),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3660,Z7328,Z160⟩,⟨Z1148,Z4614,Z1148,Z1148⟩,⟨(R Z1974 u110 110),Z5744,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2865 u52 52),Z6778,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3870,(R Z7497 u82 82),(R (R Z349 u67 67) u69 69)⟩,⟨Z1374,Z4957,Z1374,Z1374⟩,⟨(R u105 Z2116 105),(R Z6064 u98 98),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u116 Z3086 116),Z6930,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z616,Z4134,(R (R (R Z7651 u21 21) u85 85) u98 98),Z616⟩,⟨(R u32 Z1532 32),Z5173,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2336,(R (R Z6248 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3264,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z768,Z4378,Z768,Z768⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5462,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2670 116),(R (R Z6494 u89 89) u98 98),(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3455,(R (R Z7177 u74 74) u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3715,(R Z7351 u89 89),(R u1 Z195 1)⟩,⟨(R Z1200 u85 85),Z4707,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2001,Z5815,Z2001,Z2001⟩,⟨(R u113 (R u105 Z2936 105) 113),(R Z6807 u89 89),(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩⟩,⟨⟨Z389,Z3927,(R (R Z7522 u82 82) u98 98),Z389⟩,⟨(R Z1412 u89 89),Z5059,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R Z6122 u21 21) u85 85),(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z2188 u74 74) u98 98) u110 110)⟩,⟨(R Z3130 u57 57),(R (R Z6977 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z645,Z4194,(R (R Z7682 u21 21) u85 85),Z645⟩,⟨(R u32 Z1573 32),Z5237,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2401,(R (R (R Z6353 u21 21) u82 82) u85 85),Z2401,Z2401⟩,⟨Z3324,Z7105,Z3324,Z3324⟩⟩,⟨⟨Z830,Z4434,Z830,Z830⟩,⟨Z1820,Z5534,Z1820,Z1820⟩,⟨Z2734,Z6586,Z2734,Z2734⟩,⟨Z3503,(R (R Z7211 u74 74) u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z284,Z3774,(R Z7408 u82 82),Z284⟩,⟨(R u96 Z1238 96),Z4758,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2022,Z5942,Z2022,Z2022⟩,⟨Z2989,(R Z6837 u89 89),Z2989,Z2989⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4014,(R Z7563 u82 82),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5091,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u107 Z2235 107),Z6160,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3175,(R Z7040 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z678,Z4250,(R Z7708 u89 89),Z678⟩,⟨(R u96 Z1605 96),Z5272,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2437 112),(R (R Z6403 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3380,(R Z7125 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z967,Z4502,Z967,Z967⟩,⟨Z1875,Z5603,Z1875,Z1875⟩,⟨Z2777,Z6700,Z2777,Z2777⟩,⟨Z3561,(R (R Z7239 u74 74) u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z309,Z3848,(R Z7439 u89 89),Z309⟩,⟨Z1316,Z4872,Z1316,Z1316⟩,⟨(R u48 Z2047 48),(R Z5992 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u107 Z3028 107),Z6886,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z559 u67 67),Z4074,Z7627,(R Z559 u67 67)⟩,⟨(R Z1490 u21 21),Z5128,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2285 112),(R (R Z6195 u74 74) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3222,(R Z7058 u98 98),Z3222,Z3222⟩⟩,⟨⟨Z737,Z4314,(R Z7762 u98 98),Z737⟩,⟨(R u96 Z1644 96),Z5416,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3427,Z7149,Z3427,Z3427⟩⟩,⟨⟨(R u116 Z1035 116),Z4551,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1924,Z5652,Z1924,Z1924⟩,⟨Z2803,Z6743,Z2803,Z2803⟩,⟨Z3620,(R Z7291 u74 74),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3668,(R (R Z7334 u21 21) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨Z1180,Z4634,Z1180,Z1180⟩,⟨Z1978,Z5752,Z1978,Z1978⟩,⟨Z2870,Z6789,Z2870,Z2870⟩⟩,⟨⟨Z354,Z3875,(R (R (R Z7504 u21 21) u82 82) u85 85),Z354⟩,⟨Z1382,Z4984,Z1382,Z1382⟩,⟨(R u105 Z2128 105),Z6092,(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨(R u116 Z3098 116),Z6943,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z621,Z4147,(R (R Z7657 u21 21) u85 85),Z621⟩,⟨(R u96 Z1546 96),Z5185,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2341,Z6280,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7090 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z773,Z4391,Z773,Z773⟩,⟨(R Z1734 u2 2),Z5478,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u116 Z2674 116),(R Z6532 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3463,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3758,Z7376,(R u1 Z207 1)⟩,⟨(R u32 Z1209 32),Z4718,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z5848,Z2007,Z2007⟩,⟨Z2962,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z400,Z3974,(R (R Z7529 u82 82) u98 98),Z400⟩,⟨(R u32 Z1419 32),Z5063,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u107 Z2223 107),(R Z6126 u89 89),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3135,(R (R Z6981 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z651,Z4206,(R (R Z7686 u21 21) u85 85),Z651⟩,⟨(R u32 Z1577 32),Z5247,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),(R (R Z6362 u82 82) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3328,(R (R Z7109 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4454,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1843 u52 52),Z5541,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2748,Z6616,Z2748,Z2748⟩,⟨Z3514,(R Z7224 u74 74),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z289,Z3821,Z7421,Z289⟩,⟨(R u96 Z1245 96),Z4774,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2026,Z5955,Z2026,Z2026⟩,⟨Z2994,Z6851,Z2994,Z2994⟩⟩,⟨⟨Z512,Z4034,(R (R Z7569 u21 21) u85 85),Z512⟩,⟨(R u96 Z1457 96),Z5100,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R Z6174 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,(R Z7044 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z693,Z4262,(R Z7725 u89 89),Z693⟩,⟨Z1624,Z5293,Z1624,Z1624⟩,⟨(R u48 Z2461 48),Z6414,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3393,(R Z7129 u98 98),Z3393,Z3393⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4514,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1887,Z5612,Z1887,Z1887⟩,⟨(R Z2781 u117 117),Z6715,(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3579,(R (R Z7245 u74 74) u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z316,Z3855,(R Z7449 u98 98),Z316⟩,⟨Z1327,Z4910,Z1327,Z1327⟩,⟨(R u112 Z2061 112),Z6018,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u107 Z3035 107),(R Z6890 u89 89),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z573,Z4086,(R (R (R Z7635 u21 21) u85 85) u89 89),Z573⟩,⟨(R (R Z1514 u85 85) u89 89),Z5140,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2303,(R Z6204 u74 74),Z2303,Z2303⟩,⟨Z3233,Z7064,Z3233,Z3233⟩⟩,⟨⟨Z742,Z4330,(R Z7767 u98 98),Z742⟩,⟨(R u96 Z1648 96),Z5429,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6474 u21 21) u85 85),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3433,Z7164,Z3433,Z3433⟩⟩,⟨⟨Z1112,Z4570,Z1112,Z1112⟩,⟨Z1934,Z5712,Z1934,Z1934⟩,⟨Z2821,(R (R Z6750 u74 74) u82 82),Z2821,Z2821⟩,⟨Z3639,Z7299,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3647,(R Z7315 u82 82),(R u65 Z31 65)⟩,⟨Z1137,Z4590,Z1137,Z1137⟩,⟨Z1950,Z5727,Z1950,Z1950⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6761 u74 74),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R Z326 u3 3),Z3861,Z7467,(R Z326 u3 3)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4923,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2071 112),(R Z6034 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3055,(R Z6904 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z590,Z4110,(R (R (R Z7642 u21 21) u85 85) u89 89),Z590⟩,⟨Z1519,Z5146,Z1519,Z1519⟩,⟨(R Z2316 u41 41),(R Z6230 u74 74),(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3252,(R (R Z7070 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z761,Z4354,Z7794,Z761⟩,⟨(R u96 Z1653 96),Z5445,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R Z6482 u21 21) u85 85),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117)⟩,⟨Z3443,Z7169,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z186,Z3677,(R (R Z7341 u21 21) u85 85),Z186⟩,⟨Z1193,Z4658,Z1193,Z1193⟩,⟨Z1990,Z5794,Z1990,Z1990⟩,⟨(R u116 Z2885 116),(R (R Z6796 u82 82) u98 98),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z377,Z3880,(R (R (R Z7511 u21 21) u82 82) u85 85),Z377⟩,⟨Z1403,Z5025,Z1403,Z1403⟩,⟨Z2155,Z6108,Z2155,Z2155⟩,⟨Z3109,(R Z6956 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z632,Z4170,(R (R Z7664 u21 21) u85 85),Z632⟩,⟨(R u96 Z1557 96),Z5203,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3317,(R (R Z7095 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4414,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1786 u43 43) u51 51),Z5490,(R (R Z1786 u43 43) u51 51),(R (R Z1786 u43 43) u51 51)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6556 u98 98),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3489,(R Z7198 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z261,Z3763,Z7396,Z261⟩,⟨(R u32 Z1218 32),Z4731,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2015,Z5870,Z2015,Z2015⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6825 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z443 65),Z3990,(R Z7536 u82 82),(R u65 Z443 65)⟩,⟨(R u32 Z1430 32),Z5069,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u107 (R u105 Z2228 105) 107),Z6138,(R u107 (R u105 Z2228 105) 107),(R u107 (R u105 Z2228 105) 107)⟩,⟨(R Z3155 u117 117),(R Z6993 u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z665 u69 69),Z4223,(R (R Z7694 u89 89) u98 98),(R Z665 u69 69)⟩,⟨(R u32 Z1582 32),Z5261,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2430 112),(R Z6388 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3351,(R (R Z7116 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4471,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u116 Z1854 116),Z5586,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2756 u50 50),Z6628,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3536,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3828,(R (R Z7429 u21 21) u85 85),(R Z295 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4831,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2032 48),Z5978,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2999,Z6874,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),Z4050,(R (R Z7576 u21 21) u85 85),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,⟨Z1473,Z5116,Z1473,Z1473⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3193,(R Z7051 u74 74),Z3193,Z3193⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4282,(R Z7733 u98 98),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1632 32),Z5312,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2468 48),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3412,Z7140,Z3412,Z3412⟩⟩,⟨⟨(R Z1015 u52 52),Z4535,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1896,Z5625,Z1896,Z1896⟩,⟨Z2787,Z6726,Z2787,Z2787⟩,⟨Z3613,(R (R Z7254 u74 74) u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3654,(R Z7319 u82 82),Z141⟩,⟨(R (R Z1144 u82 82) u85 85),Z4606,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1966,Z5733,Z1966,Z1966⟩,⟨Z2840,(R Z6768 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z346,Z3866,Z7485,Z346⟩,⟨Z1362,Z4932,Z1362,Z1362⟩,⟨Z2079,(R (R Z6055 u21 21) u85 85),Z2079,Z2079⟩,⟨(R Z3077 u52 52),(R Z6912 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z612 u74 74),Z4123,(R (R (R Z7648 u21 21) u85 85) u98 98),(R Z612 u74 74)⟩,⟨(R u32 Z1523 32),Z5160,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 Z2333 105),Z6244,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3260,Z7079,Z3260,Z3260⟩⟩,⟨⟨Z765,Z4367,Z7848,Z765⟩,⟨(R u96 Z1657 96),Z5459,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2667 116),(R (R Z6489 u21 21) u85 85),(R u116 Z2667 116),(R u116 Z2667 116)⟩,⟨Z3451,(R (R Z7174 u74 74) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3688,(R Z7348 u89 89),(R Z190 u67 67)⟩,⟨(R Z1197 u85 85),Z4694,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1996,Z5812,Z1996,Z1996⟩,⟨(R u113 (R u105 Z2927 105) 113),(R Z6804 u82 82),(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩⟩,⟨⟨Z383,Z3885,(R (R Z7517 u82 82) u89 89),Z383⟩,⟨(R Z1408 u89 89),Z5056,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2159 u41 41),(R Z6116 u82 82),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3121,(R (R (R Z6972 u21 21) u85 85) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R Z639 u9 9),Z4182,(R (R Z7679 u21 21) u85 85),(R Z639 u9 9)⟩,⟨(R u96 Z1561 96),Z5225,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),(R Z6310 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3321,Z7102,Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4426,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u107 Z1796 107),Z5508,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u49 Z2692 49),Z6572,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3496,(R (R (R Z7205 u74 74) u82 82) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3769,(R (R Z7401 u82 82) u98 98),(R Z269 u2 2)⟩,⟨(R u96 Z1232 96),Z4743,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2019,Z5879,Z2019,Z2019⟩,⟨Z2984,(R Z6834 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z472,Z4002,(R Z7558 u82 82),Z472⟩,⟨(R u96 Z1444 96),Z5077,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u107 Z2232 107),Z6156,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3163,(R Z7037 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R Z670 u69 69),Z4238,(R Z7701 u89 89),(R Z670 u69 69)⟩,⟨(R u96 Z1602 96),Z5266,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 (R u107 Z2434 107) 112),(R Z6400 u82 82),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,⟨Z3372,(R Z7120 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4486,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨Z2774,Z6686,Z2774,Z2774⟩,⟨Z3555,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z300,Z3832,(R (R Z7433 u21 21) u85 85),Z300⟩,⟨Z1312,Z4863,Z1312,Z1312⟩,⟨(R u48 Z2041 48),(R (R Z5984 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3023 u43 43) u51 51) u57 57),Z6880,(R (R (R Z3023 u43 43) u51 51) u57 57),(R (R (R Z3023 u43 43) u51 51) u57 57)⟩⟩,⟨⟨(R u107 Z548 107),Z4066,(R Z7588 u98 98),(R u107 Z548 107)⟩,⟨Z1485,Z5122,Z1485,Z1485⟩,⟨(R u112 Z2279 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3208 u110 110),Z7055,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z724,Z4306,(R Z7746 u98 98),Z724⟩,⟨(R u32 Z1640 32),Z5386,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2475 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3420,Z7144,Z3420,Z3420⟩⟩,⟨⟨(R u116 Z1024 116),Z4546,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5636,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2796,(R (R Z6736 u21 21) u85 85),Z2796,Z2796⟩,⟨Z3617,(R Z7270 u74 74),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3661,Z7329,Z161⟩,⟨Z1167,Z4618,Z1167,Z1167⟩,⟨(R (R Z1975 u98 98) u110 110),Z5745,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R Z2866 u52 52),(R Z6779 u82 82),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z351 u67 67),Z3871,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R Z351 u67 67)⟩,⟨Z1375,Z4964,Z1375,Z1375⟩,⟨(R u107 (R u105 Z2121 105) 107),Z6066,(R u107 (R u105 Z2121 105) 107),(R u107 (R u105 Z2121 105) 107)⟩,⟨(R u116 Z3087 116),(R Z6932 u82 82),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z617 u74 74),Z4138,(R (R Z7652 u21 21) u85 85),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z5176,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2338 105),(R Z6250 u89 89),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7084 u82 82) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z770,Z4382,Z770,Z770⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5463,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 Z2671 116),(R Z6516 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3456,(R Z7185 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3733,(R Z7352 u89 89),(R u1 Z199 1)⟩,⟨Z1201,Z4710,Z1201,Z1201⟩,⟨Z2002,Z5816,Z2002,Z2002⟩,⟨Z2946,Z6809,Z2946,Z2946⟩⟩,⟨⟨Z391,Z3931,(R (R Z7526 u82 82) u98 98),Z391⟩,⟨Z1413,Z5060,Z1413,Z1413⟩,⟨(R u107 (R u105 Z2217 105) 107),(R (R Z6123 u21 21) u85 85),(R u107 (R u105 Z2217 105) 107),(R u107 (R u105 Z2217 105) 107)⟩,⟨(R Z3131 u57 57),(R (R Z6978 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z647,Z4198,(R (R Z7683 u21 21) u85 85),Z647⟩,⟨(R u32 Z1574 32),Z5240,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3325,Z7106,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4438,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,Z5537,Z1822,Z1822⟩,⟨Z2742,Z6588,Z2742,Z2742⟩,⟨Z3505,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z286,Z3810,(R (R Z7411 u21 21) u85 85),Z286⟩,⟨(R u96 Z1241 96),Z4761,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2023,Z5943,Z2023,Z2023⟩,⟨Z2990,(R Z6844 u98 98),Z2990,Z2990⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4018,(R Z7566 u82 82),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5093,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u107 Z2240 107),Z6162,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3176,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z679,Z4251,(R Z7710 u89 89),Z679⟩,⟨(R u96 Z1606 96),Z5280,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3384,(R Z7126 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R Z984 u115 115),Z4506,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1881,Z5604,Z1881,Z1881⟩,⟨Z2778,Z6708,Z2778,Z2778⟩,⟨Z3566,(R (R Z7240 u74 74) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z310,Z3849,(R Z7440 u89 89),Z310⟩,⟨Z1317,Z4874,Z1317,Z1317⟩,⟨(R u48 Z2048 48),Z5994,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3029,(R Z6887 u82 82),Z3029,Z3029⟩⟩,⟨⟨Z565,Z4078,Z7629,Z565⟩,⟨Z1502,Z5133,Z1502,Z1502⟩,⟨(R u112 Z2286 112),(R (R Z6196 u74 74) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3225,Z7059,Z3225,Z3225⟩⟩,⟨⟨Z738,Z4318,(R Z7763 u98 98),Z738⟩,⟨(R u96 Z1645 96),Z5417,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2483 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3428,Z7150,Z3428,Z3428⟩⟩,⟨⟨(R Z1036 u82 82),Z4554,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1929,Z5658,Z1929,Z1929⟩,⟨Z2807,Z6744,Z2807,Z2807⟩,⟨Z3632,Z7294,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨Z179,Z3670,(R (R Z7335 u21 21) u85 85),Z179⟩,⟨Z1181,Z4638,Z1181,Z1181⟩,⟨Z1980,Z5757,Z1980,Z1980⟩,⟨(R u116 Z2872 116),Z6790,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z359,Z3876,(R (R (R Z7507 u21 21) u82 82) u85 85),Z359⟩,⟨Z1383,Z5002,Z1383,Z1383⟩,⟨(R u105 (R Z2134 u97 97) 105),Z6100,(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨Z3101,(R (R (R Z6947 u21 21) u82 82) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z622,Z4150,(R (R Z7658 u21 21) u85 85),Z622⟩,⟨(R u96 Z1547 96),Z5186,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2345 u110 110),Z6284,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7091 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z774,Z4394,Z774,Z774⟩,⟨(R (R Z1735 u2 2) u50 50),Z5479,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z6536 u98 98),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3464,(R (R Z7191 u74 74) u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3759,Z7391,(R u1 Z212 1)⟩,⟨(R u32 Z1210 32),Z4719,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2009,Z5852,Z2009,Z2009⟩,⟨Z2965,(R (R (R Z6819 u21 21) u85 85) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z401,Z3978,(R (R Z7530 u82 82) u98 98),Z401⟩,⟨(R u32 Z1420 32),Z5064,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u107 Z2224 107),(R Z6127 u89 89),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3141,(R Z6984 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z654,Z4210,(R (R Z7687 u21 21) u85 85),Z654⟩,⟨(R u32 Z1578 32),Z5253,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),(R (R Z6364 u82 82) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,(R (R Z7110 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z894,Z4458,Z894,Z894⟩,⟨(R Z1844 u52 52),Z5543,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2749,Z6618,Z2749,Z2749⟩,⟨Z3515,(R Z7225 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z290,Z3823,(R (R (R Z7423 u21 21) u85 85) u89 89),Z290⟩,⟨(R u96 Z1247 96),Z4779,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2027,(R Z5962 u74 74),Z2027,Z2027⟩,⟨Z2995,Z6852,Z2995,Z2995⟩⟩,⟨⟨Z518,Z4038,(R (R Z7570 u21 21) u85 85),Z518⟩,⟨(R u96 Z1458 96),Z5103,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),(R (R Z6178 u74 74) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3182,(R Z7045 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z694,Z4266,(R Z7726 u89 89),Z694⟩,⟨(R u32 Z1627 32),Z5303,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2462 48),Z6444,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3394,(R Z7132 u98 98),Z3394,Z3394⟩⟩,⟨⟨Z989,Z4518,Z989,Z989⟩,⟨Z1891,Z5618,Z1891,Z1891⟩,⟨(R Z2782 u117 117),(R Z6717 u82 82),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3589,(R (R Z7246 u74 74) u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z320,Z3856,(R Z7450 u98 98),Z320⟩,⟨Z1333,Z4911,Z1333,Z1333⟩,⟨(R u112 Z2064 112),Z6020,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u107 Z3037 107),Z6896,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z574,Z4090,(R (R (R Z7638 u21 21) u85 85) u89 89),Z574⟩,⟨(R Z1515 u89 89),Z5141,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2304,(R Z6216 u74 74),Z2304,Z2304⟩,⟨Z3234,Z7065,Z3234,Z3234⟩⟩,⟨⟨Z745,Z4334,Z7771,Z745⟩,⟨(R u96 Z1649 96),Z5432,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6476 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3434,Z7165,Z3434,Z3434⟩⟩,⟨⟨Z1113,Z4574,Z1113,Z1113⟩,⟨Z1941,Z5713,Z1941,Z1941⟩,⟨Z2822,(R Z6751 u74 74),Z2822,Z2822⟩,⟨Z3641,Z7305,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41971 ok41971)
