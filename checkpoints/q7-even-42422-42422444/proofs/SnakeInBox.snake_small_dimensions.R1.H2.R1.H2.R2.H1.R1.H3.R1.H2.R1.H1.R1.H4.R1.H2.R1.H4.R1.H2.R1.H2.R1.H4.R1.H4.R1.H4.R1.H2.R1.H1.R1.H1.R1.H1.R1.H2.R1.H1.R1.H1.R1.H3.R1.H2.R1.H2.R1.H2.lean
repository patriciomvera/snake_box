import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s19832 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 9224119711366920847372) (lf 286731) (lf 286731)) (node (lf 1482921) (lf 9224317903835385970762) (lf 1482921) (lf 1482921)) (lf 15906676901) (lf 3277175)) (node (node (lf 25840603766799) (lf 7305658328797149446158) (lf 25840603766799) (lf 25840603766799)) (lf 1044953874296258696) (lf 69827109511223) (lf 927837185984806947)) (node (node (lf 1946329101) (lf 1107994367903711252) (lf 1946329101) (lf 1946329101)) (lf 16174948497) (lf 3326211) (lf 9395511308)) (node (node (lf 1044928033423917192) (lf 9224281854147646013476) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14564368537) (lf 3350935) (lf 111059801817096))) (node (node (node (lf 13355835527) (lf 8560235083095773691916) (lf 13355835527) (lf 13355835527)) (node (lf 4228341791) (lf 127557442535506) (lf 4228341791) (lf 4228341791)) (lf 9150666052579048063176) (lf 3506559)) (node (node (lf 1187857) (lf 8560199055398266290190) (lf 1187857) (lf 1187857)) (lf 1679437) (lf 13872528070710125199448) (lf 981896874993221667)) (node (node (lf 270367) (lf 16375513108) (lf 270367) (lf 270367)) (lf 7852499029) (lf 3440913) (lf 14093533217)) (node (node (lf 129753983254668) (lf 108862791794726) (lf 129753983254668) (lf 129753983254668)) (lf 1126020867820241098) (lf 3293511) (lf 9224470989938833129480))) (node (node (node (lf 6198790635083801870468) (lf 137448349712396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1630279) (lf 13429788193594314408012) (lf 963853888912646168)) (node (node (lf 1243039680132481045) (lf 129751902421006) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 44535523106831) (lf 139105067032763) (lf 1135026961187029027)) (node (node (lf 1026915284316102788) (lf 108861718052886) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 52232641372183) (lf 3162395) (lf 7453124191697502322696)) (node (node (lf 7583703057) (lf 129753513033766) (lf 7583703057) (lf 7583703057)) (lf 14832738461) (lf 3408225) (lf 909804095509004300))) (node (node (node (lf 9887652997286160605194) (lf 7453160223793056235534) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 7047028807) (lf 2007157) (lf 981871586225446942)) (node (node (lf 1253401) (lf 747687700647411732) (lf 1253401) (lf 1253401)) (lf 5436465229) (lf 140204511772894) (lf 7379517376979811090472)) (node (node (lf 26940786663461) (lf 135249997512726) (lf 26940786663461) (lf 26940786663461)) (lf 8191327264458147414166) (lf 3309863) (lf 7305649318299359805448)) (node (node (lf 1499191) (lf 9224281872839343685702) (lf 1499191) (lf 1499191)) (lf 1827033) (lf 3342697) (lf 9002686724887965515788)))) (node (node (node (node (lf 1597575) (lf 8707754992490189996044) (lf 1597575) (lf 1597575)) (node (lf 2039977) (lf 9076843030437243453514) (lf 2039977) (lf 2039977)) (lf 15638257863) (lf 3424633)) (node (node (lf 9961593097067841052682) (lf 8707610878401625505806) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 58829979623499) (lf 1684415537923153974) (lf 918833285130780707)) (node (node (lf 1286284) (lf 1098989367538040852) (lf 1286284) (lf 1286284)) (lf 185823505596499) (lf 3482023) (lf 1107962482805096460)) (node (node (lf 1523884) (lf 8707908128071660404772) (lf 1523884) (lf 1523884)) (lf 52232909905995) (lf 3473729) (lf 8707809033486695284744))) (node (node (node (lf 7305658333200028598407) (lf 9076743917160580661260) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228243487) (lf 134154512400466) (lf 4228243487) (lf 4228243487)) (lf 9150666052578913616040) (lf 711647908310794256)) (node (node (lf 114908697059469) (lf 9076707889463073259534) (lf 114908697059469) (lf 114908697059469)) (lf 7315628109) (lf 16712130777) (lf 1144026463994478627)) (node (node (lf 303139) (lf 6125057705276382412822) (lf 303139) (lf 303139)) (lf 1098999269854716114) (lf 3277077) (lf 6124949611188743929864)) (node (node (lf 1360121175547961358) (lf 111061815083046) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 6241820749) (lf 3293515) (lf 7305550241306580729868))) (node (node (node (lf 7379454317793767399556) (lf 738668406630416398) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 179226167279687) (lf 1135039063399366860) (lf 918820090991108124)) (node (node (lf 47832447000599) (lf 134149948997646) (lf 47832447000599) (lf 47832447000599)) (lf 114912858300559) (lf 138555311210682) (lf 1144050653250650147)) (node (node (lf 30239724216359) (lf 9002920917566147346454) (lf 30239724216359) (lf 30239724216359)) (lf 135804250415315) (lf 3293467) (lf 9002650693891923230728)) (node (node (lf 1491124) (lf 134151559610406) (lf 1491124) (lf 1491124)) (lf 14967070935) (lf 3514795) (lf 9395404812))) (node (node (node (lf 112709673787525) (lf 9002686725987477143566) (lf 112709673787525) (lf 112709673787525)) (lf 7047159881) (lf 68727329169461) (lf 927833887449874467)) (node (node (lf 10330573015638421438472) (lf 909818389160312852) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 5436448785) (lf 1056893) (lf 9150539916047970631720)) (node (node (lf 57727112224777) (lf 7453232293481722200100) (lf 57727112224777) (lf 57727112224777)) (lf 9076798001593970114710) (lf 3457321) (lf 8560036922513145774088)) (node (node (lf 1499303) (lf 9003056051943247773766) (lf 1499303) (lf 1499303)) (lf 1777873) (lf 3375473) (lf 7453223273088327909388)))) (node (node (node (node (lf 11074117765) (lf 9224263826554996965388) (lf 11074117765) (lf 11074117765)) (node (lf 2056379) (lf 9224434997425697816650) (lf 2056379) (lf 2056379)) (lf 15503777959) (lf 3187075)) (node (node (lf 113810124972175) (lf 7453376396575170412558) (lf 113810124972175) (lf 113810124972175)) (lf 58829979607051) (lf 1144050661371723958) (lf 1116991671687872547)) (node (node (lf 1302559) (lf 14093533204) (lf 1302559) (lf 1302559)) (lf 119860996235458) (lf 3211529) (lf 1062927586042937358)) (node (node (lf 59927477723173) (lf 9003074047650059616292) (lf 59927477723173) (lf 59927477723173)) (lf 8255135819) (lf 3195205) (lf 8707908112678497615880))) (node (node (node (lf 40134926082057) (lf 9003056020057410568204) (lf 40134926082057) (lf 40134926082057)) (node (lf 1630403) (lf 9224435013918372233320) (lf 1630403) (lf 1630403)) (lf 1941613) (lf 963849490866135056)) (node (node (lf 114358941237388) (lf 115458251046926) (lf 114358941237388) (lf 114358941237388)) (lf 130306155323595) (lf 1121531563521933528) (lf 981901280086278228)) (node (node (lf 10773132750418941878306) (lf 90170020102166) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 134155184308437) (lf 3277079) (lf 8559919828922833928200)) (node (node (lf 3288719401) (lf 8707809049979369701414) (lf 3288719401) (lf 3288719401)) (lf 14832853205) (lf 3539277) (lf 8707502790911056789516))) (node (node (node (lf 122891) (lf 945833992576466958) (lf 122891) (lf 122891)) (lf 8486466157489772093634) (lf 1135037413527748780) (lf 774706000279396382)) (node (node (lf 1252047979033067543) (lf 9224470993237368012814) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 122609439694991) (lf 114852675792889672121417788) (lf 7822176175558769311768)) (node (node (lf 1324087980348203042) (lf 8707908120375079010326) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 135804653068499) (lf 3178789) (lf 945830694041583624)) (node (node (lf 64324987297813) (lf 9224471006431507546150) (lf 64324987297813) (lf 64324987297813)) (lf 14967038159) (lf 3228003) (lf 6051207673089068548108))) (node (node (node (lf 112711552966797) (lf 7453223274187839537166) (lf 112711552966797) (lf 112711552966797)) (lf 114912455614601) (lf 1675407238955171892) (lf 918828887084204067)) (node (node (lf 3959676957) (lf 1098969576328445972) (lf 3959676957) (lf 3959676957)) (lf 14027448521) (lf 3187075) (lf 630578716837249032)) (node (node (lf 11342766245) (lf 9224119724561060380708) (lf 11342766245) (lf 11342766245)) (lf 5973286937) (lf 3440943) (lf 9076545756577952743432)) (node (node (lf 12282290327) (lf 134153707094086) (lf 12282290327) (lf 12282290327)) (lf 1892581) (lf 3178869) (lf 7305658327697637818380)))) (node (node (node (node (lf 11208302727) (lf 111060070252556) (lf 11208302727) (lf 11208302727)) (node (lf 8389107765) (lf 9076897073632771997770) (lf 8389107765) (lf 8389107765)) (lf 66527500509225) (lf 3309947)) (node (node (lf 927828394321764486) (lf 108861181181966) (lf 927828394321764486) (lf 927828394321764486)) (lf 120410416455883) (lf 2039929) (lf 1116992771199516707)) (node (node (lf 10671538318) (lf 1126027458379579412) (lf 10671538318) (lf 10671538318)) (lf 7852433491) (lf 3244301) (lf 747687700647411745)) (node (node (lf 11611185293) (lf 137449960325156) (lf 11611185293) (lf 11611185293)) (lf 138003676356819) (lf 3342661) (lf 9003074032256896827400))) (node (node (node (lf 110510650499207) (lf 9003074034455920082956) (lf 110510650499207) (lf 110510650499207)) (node (lf 178126521466952) (lf 137455329034356) (lf 178126521466952) (lf 178126521466952)) (lf 68727060930637) (lf 702645107102547992)) (node (node (lf 46731190542357) (lf 127552879132686) (lf 46731190542357) (lf 46731190542357)) (lf 130305886871693) (lf 69827243630683) (lf 1117010363385823267)) (node (node (lf 99517413499013) (lf 8560036930209727168534) (lf 99517413499013) (lf 99517413499013)) (lf 65426915254295) (lf 3424537) (lf 9076428662987640897544)) (node (node (lf 3288702993) (lf 8707908129171172032550) (lf 3288702993) (lf 3288702993)) (lf 14832804045) (lf 3277139) (lf 9224011624975863758860))) (node (node (node (lf 42334217674763) (lf 1098956382188765198) (lf 42334217674763) (lf 42334217674763)) (lf 8486466157489704943750) (lf 132507057856721) (lf 918821190502735902)) (node (node (lf 963857191877664902) (lf 891795194289242132) (lf 963857191877664902) (lf 963857191877664902)) (lf 999913480378728590) (lf 139105000128732) (lf 7822176178857304195102)) (node (node (lf 1035923583082487942) (lf 9003074039953478221846) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 135804116164759) (lf 3326245) (lf 1125974681820758024)) (node (node (lf 1482917) (lf 8707773038774536716358) (lf 1482917) (lf 1482917)) (lf 14966972575) (lf 3178857) (lf 7748308127873434304524))) (node (node (node (lf 918828892453732493) (lf 90169483231246) (lf 918828892453732493) (lf 918828892453732493)) (lf 128107132035209) (lf 1117027413064843444) (lf 1080958476085461027)) (node (node (lf 1270064574955225098) (lf 1044943972181000212) (lf 1270064574955225098) (lf 1270064574955225098)) (lf 16174948557) (lf 3252619) (lf 891789696731193356)) (node (node (lf 15637749927) (lf 9076689887159191650340) (lf 15637749927) (lf 15637749927)) (lf 16711885015) (lf 3359031) (lf 9002902895471056437256)) (node (node (lf 1499317) (lf 9224480031222948347974) (lf 1499317) (lf 1499317)) (lf 15906709733) (lf 3342709) (lf 8707610877302113878028))))) (node (node (node (node (node (lf 17314365450) (lf 7453376395475658784780) (lf 17314365450) (lf 17314365450)) (node (lf 1482905) (lf 8707908148962381332554) (lf 1482905) (lf 1482905)) (lf 16443547813) (lf 3309943)) (node (node (lf 43432789811215) (lf 7453232281387094294542) (lf 43432789811215) (lf 43432789811215)) (lf 1044953874766045320) (lf 66528440148023) (lf 963865983540641827)) (node (node (lf 4093878293) (lf 1126008766681628692) (lf 4093878293) (lf 4093878293)) (lf 1728595) (lf 3350935) (lf 9396297740)) (node (node (lf 12550791341) (lf 115459727441956) (lf 12550791341) (lf 12550791341)) (lf 16711885001) (lf 3375425) (lf 9002920909869565952008))) (node (node (node (lf 11208417415) (lf 8707809035685718540300) (lf 11208417415) (lf 11208417415)) (node (lf 4228309039) (lf 9003056058540317540434) (lf 4228309039) (lf 4228309039)) (lf 8855486620552901755048) (lf 119859854393379)) (node (node (lf 82209907429036952849072140) (lf 8707773007988211138574) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7315497035) (lf 136905775554793) (lf 1080976068271767587)) (node (node (lf 270365) (lf 16509747220) (lf 270365) (lf 270365)) (lf 7852433429) (lf 3490065) (lf 16778215457)) (node (node (lf 1433647) (lf 7748542329347709157414) (lf 1433647) (lf 1433647)) (lf 1126021967331868874) (lf 3342663) (lf 9224479997138087886856))) (node (node (node (lf 7379454313395251101828) (lf 9076897039547911536652) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 47834058006599) (lf 13429788193594314407980) (lf 981868287690563608)) (node (node (lf 1243039680132513813) (lf 9003074035555431710734) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 43435743043599) (lf 140204578660539) (lf 1144034160575987747)) (node (node (lf 1026919682362613892) (lf 8560199059796312801302) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 65427317907479) (lf 3195163) (lf 8559928836122088685576)) (node (node (lf 12550856885) (lf 9003074048749571244070) (lf 12550856885) (lf 12550856885)) (lf 16980353181) (lf 3440993) (lf 945832893064839180))) (node (node (node (lf 9887797112474236461066) (lf 8559964868217642598414) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 4899528713) (lf 68727597867093) (lf 1116979577059827742)) (node (node (lf 13745439023113) (lf 909817289648668692) (lf 13745439023113) (lf 13745439023113)) (lf 7583965263) (lf 17114808542) (lf 7822239234749645635624)) (node (node (lf 22542605918217) (lf 137449020801046) (lf 22542605918217) (lf 22542605918217)) (lf 9076798002144061571222) (lf 3326247) (lf 8560027915313891016712)) (node (node (lf 65424633159703) (lf 115462009143366) (lf 65424633159703) (lf 65424633159703)) (lf 1827025) (lf 3178861) (lf 9076473701182937939980)))) (node (node (node (node (lf 13020217476) (lf 108861046964236) (lf 13020217476) (lf 13020217476)) (node (lf 2039961) (lf 129755928952906) (lf 2039961) (lf 2039961)) (lf 15638257831) (lf 3449251)) (node (node (lf 9961593105863934074890) (lf 91268994875406) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 50032947060747) (lf 1684412239320891446) (lf 954862082686615587)) (node (node (lf 1802397) (lf 1107996566926999572) (lf 1802397) (lf 1802397)) (lf 120410953392339) (lf 3514795) (lf 747675606019481614)) (node (node (lf 1523886) (lf 127554355527716) (lf 1523886) (lf 1523886)) (lf 67626072694859) (lf 3522881) (lf 115457848393736))) (node (node (node (lf 1122313) (lf 9224317869750525509644) (lf 1122313) (lf 1122313)) (node (lf 8523341871) (lf 135254024044626) (lf 8523341871) (lf 8523341871)) (lf 8255283307) (lf 783705503086960656)) (node (node (lf 114908697059465) (lf 9224281842053018107918) (lf 114908697059465) (lf 114908697059465)) (lf 6241755149) (lf 16712114409) (lf 963883575726948387)) (node (node (lf 319523) (lf 7305649325995941199894) (lf 319523) (lf 319523)) (lf 120960776315090) (lf 3293461) (lf 7305541231908302716936)) (node (node (lf 11745419407) (lf 9002920926362240368678) (lf 11745419407) (lf 11745419407)) (lf 8389369933) (lf 3342667) (lf 7453124193896525578252))) (node (node (node (lf 1006739467) (lf 747675606019375118) (lf 1006739467) (lf 1006739467)) (lf 179226167328839) (lf 1135039063399366828) (lf 954848888546943004)) (node (node (lf 47832447049751) (lf 135249460641806) (lf 47832447049751) (lf 47832447049751)) (lf 114912858267791) (lf 2072701) (lf 1144052852273938467)) (node (node (lf 10846928735012546469922) (lf 9076707893861119770646) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 119311441748119) (lf 3326235) (lf 9224011622776840503304)) (node (node (lf 1523892) (lf 135251071254566) (lf 1523892) (lf 1523892)) (lf 14967070927) (lf 3539297) (lf 1098955282677137420))) (node (node (node (lf 95118293082253) (lf 9224047654872394416142) (lf 95118293082253) (lf 95118293082253)) (lf 7047028745) (lf 1675407239156768852) (lf 963862685005709347)) (node (node (lf 10268893321) (lf 945847186716147732) (lf 10268893321) (lf 10268893321)) (lf 5436416017) (lf 1056889) (lf 9150548923247225389096)) (node (node (lf 10920688686960707141640) (lf 7748380198661611896868) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1777753) (lf 3457325) (lf 8707610875103090622472)) (node (node (lf 1499287) (lf 9224416980828165046342) (lf 1499287) (lf 1499287)) (lf 122060556402896) (lf 3457393) (lf 7748371178268217606156)))) (node (node (node (node (lf 90169349832837) (lf 7748542315054057996300) (lf 90169349832837) (lf 90169349832837)) (node (lf 4094124077) (lf 134153975529546) (lf 4094124077) (lf 4094124077)) (lf 1108013067185733798) (lf 3219847)) (node (node (lf 113811198713999) (lf 7748524301755060109326) (lf 113811198713999) (lf 113811198713999)) (lf 12175328513094859710474) (lf 1144050661371592886) (lf 1135006070465789987)) (node (node (lf 2080563215) (lf 1062977062656868372) (lf 2080563215) (lf 2080563215)) (lf 119861130453186) (lf 3293449) (lf 9529729038)) (node (node (lf 59926403915789) (lf 9076861023945032040484) (lf 59926403915789) (lf 59926403915789)) (lf 121510733439179) (lf 3227973) (lf 127552476479496))) (node (node (node (lf 1188989886728896521) (lf 9076842996352382992396) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1663171) (lf 137454523727976) (lf 1663171) (lf 1663171)) (lf 68726792478797) (lf 981863889644052496)) (node (node (lf 114358941237384) (lf 9002956941965119864846) (lf 114358941237384) (lf 114358941237384)) (lf 114912724082829) (lf 2056315) (lf 1117009263874179107)) (node (node (lf 1315075283132653602) (lf 9076536757075279380502) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 1761367) (lf 3293463) (lf 8707493781512778776584)) (node (node (lf 3288719377) (lf 115459861659686) (lf 3288719377) (lf 3288719377)) (lf 14832853197) (lf 3162451) (lf 78074720927756))) (node (node (node (lf 5033287691) (lf 1044913185855012878) (lf 5033287691) (lf 5033287691)) (lf 7896134315035445444742) (lf 1974385) (lf 783713199668355102)) (node (node (lf 1252047979033116695) (lf 9224480000436622770190) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 122609439662223) (lf 114852675792886373586534460) (lf 9150341751067296202780)) (node (node (lf 100617059377319) (lf 127553416003606) (lf 100617059377319) (lf 100617059377319)) (lf 122609976631447) (lf 3195173) (lf 1044909887320129544)) (node (node (lf 1387141674136010772) (lf 9224480013630762303526) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 17114587351) (lf 3260771) (lf 6124994649384040972300))) (node (node (node (lf 774704907479523460) (lf 7748371179367729233934) (lf 774704907479523460) (lf 774704907479523460)) (lf 128107668906183) (lf 1135043461982748884) (lf 927836086473162787)) (node (node (lf 6107160605) (lf 1107976775717404692) (lf 6107160605) (lf 6107160605)) (lf 16174948559) (lf 3195139) (lf 630578723279699976)) (node (node (lf 92919941079177) (lf 7453376408669798318116) (lf 92919941079177) (lf 92919941079177)) (lf 8120901657) (lf 3457327) (lf 7453376393276635529224)) (node (node (lf 16577388711) (lf 135253218738246) (lf 16577388711) (lf 16577388711)) (lf 1876163) (lf 3228021) (lf 7453232280287582666764)))) (node (node (node (node (lf 13355786375) (lf 9002920912068589207564) (lf 13355786375) (lf 13355786375)) (node (lf 4094009373) (lf 9224471026222716846154) (lf 4094009373) (lf 4094009373)) (lf 1621361844068098088) (lf 3391869)) (node (node (lf 927837190414786694) (lf 9002902898769591320590) (lf 927837190414786694) (lf 927837190414786694)) (lf 113263389532354) (lf 66528440393833) (lf 1135007169977434147)) (node (node (lf 122056462221454) (lf 15838576660) (lf 122056462221454) (lf 122056462221454)) (lf 5704933397) (lf 3326221) (lf 747687706754334756)) (node (node (lf 15906218149) (lf 9224480012531250675748) (lf 15906218149) (lf 15906218149)) (lf 138003407855819) (lf 3162439) (lf 9076861008551869251592))) (node (node (node (lf 92918464454789) (lf 9076861010750892507148) (lf 92918464454789) (lf 92918464454789)) (node (lf 21743894600) (lf 137455463252086) (lf 21743894600) (lf 21743894600)) (lf 68727060930605) (lf 711652306357305368)) (node (node (lf 46732801155093) (lf 9003056021156922195982) (lf 46732801155093) (lf 46732801155093)) (lf 8707854109071898132620) (lf 13946306041455445884986) (lf 1144031961552699427)) (node (node (lf 125905692565637) (lf 8707610882799672016918) (lf 125905692565637) (lf 125905692565637)) (lf 65426781003847) (lf 3473689) (lf 9224002615577585745928)) (node (node (lf 7583703085) (lf 127554489745446) (lf 7583703085) (lf 7583703085)) (lf 16980353237) (lf 3293523) (lf 675616911396077580))) (node (node (node (lf 24740957921293) (lf 1107963581577723918) (lf 24740957921293) (lf 24740957921293)) (lf 1646665) (lf 16175169768) (lf 927828389891694622)) (node (node (lf 963870386419859607) (lf 909809593067159572) (lf 963870386419859607) (lf 963870386419859607)) (lf 999913480378695822) (lf 139105000063196) (lf 9150512888952648220702)) (node (node (lf 1035927981128999046) (lf 9076861016248450646038) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 135804653068439) (lf 3162407) (lf 7453160220494521352200)) (node (node (lf 2007221) (lf 111063962566726) (lf 2007221) (lf 2007221)) (lf 17114587295) (lf 3211625) (lf 8559964867118130970636))) (node (node (node (lf 918828892453707908) (lf 9002749776382260445198) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044953874766045382) (lf 1135041811574325428) (lf 1116987273641295907)) (node (node (lf 1270064576834273290) (lf 1062958370958917652) (lf 1270064576834273290) (lf 1270064576834273290)) (lf 14027432081) (lf 3260675) (lf 891789700690919436)) (node (node (lf 128104447402121) (lf 7748542328248197529636) (lf 128104447402121) (lf 128104447402121)) (lf 14564384921) (lf 3408183) (lf 9224263824355973709832)) (node (node (lf 1499305) (lf 8560235117180634153034) (lf 1499305) (lf 1499305)) (lf 16443580645) (lf 3162487) (lf 91268860657676))))) (node (node (node (node (node (lf 1106053) (lf 7748524300655548481548) (lf 1106053) (lf 1106053)) (node (lf 2039989) (lf 127556905664586) (lf 2039989) (lf 2039989)) (lf 1099008067021611172) (lf 3342711)) (node (node (lf 43433863553039) (lf 7748380186566983991310) (lf 43433863553039) (lf 43433863553039)) (lf 1663051) (lf 69826975031351) (lf 981880382318559267)) (node (node (lf 6241361941) (lf 1044946171204288532) (lf 6241361941) (lf 6241361941)) (lf 185823237144659) (lf 3416479) (lf 1098955282677243916)) (node (node (lf 12483674284) (lf 9076743930354720194596) (lf 12483674284) (lf 12483674284)) (lf 9150562459341049888920) (lf 3408193) (lf 9076707886164538376200))) (node (node (node (lf 13355901063) (lf 115458116829196) (lf 13355901063) (lf 13355901063)) (node (lf 4228309023) (lf 129756465823826) (lf 4228309023) (lf 4228309023)) (lf 9150634525732254580904) (lf 684626310546522128)) (node (node (lf 82209907429036952849055752) (lf 111060204470286) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 5167996941) (lf 136905775456473) (lf 1117004865827602467)) (node (node (lf 270361) (lf 16778215444) (lf 270361) (lf 270361)) (lf 134704738771155) (lf 3522833) (lf 630578715964833800)) (node (node (lf 11142112670088899641358) (lf 8560199068592405823526) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 1810525) (lf 3162443) (lf 639588114242846732))) (node (node (node (lf 7379454317793297612932) (lf 9224470992137856385036) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1468220762757857351) (lf 13429788191944845393964) (lf 1134990677302861848)) (node (node (lf 1237015) (lf 9076861011850404134926) (lf 1237015) (lf 1237015)) (lf 52232104501263) (lf 139654890217690) (lf 1135039055815114787)) (node (node (lf 1026919682631049348) (lf 8707773012386257649686) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 65426780905495) (lf 3244315) (lf 8707502788712033533960)) (node (node (lf 12483739828) (lf 9076861025044543668262) (lf 12483739828) (lf 12483739828)) (lf 6376054863) (lf 3473761) (lf 1044912086343385100))) (node (node (node (lf 9887797121271134789642) (lf 8707538820807587446798) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 57729259986953) (lf 68727597867061) (lf 1144001175226703902)) (node (node (lf 10330573015638421454868) (lf 11006148628) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 5436448841) (lf 17114775774) (lf 9150485872852442087464)) (node (node (lf 57727112241189) (lf 9224470997635414523926) (lf 57727112241189) (lf 57727112241189)) (lf 9076770979996205891734) (lf 3375401) (lf 90169080578056)) (node (node (lf 1396149973036613654) (lf 9224317901636362715206) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1810649) (lf 3244397) (lf 9224047653772882788364)))) (node (node (node (node (lf 9463472261) (lf 9002902897670079692812) (lf 9463472261) (lf 9463472261)) (node (lf 1531963) (lf 9003074068540780544074) (lf 1531963) (lf 1531963)) (lf 16577781959) (lf 3506553)) (node (node (lf 9961593105864873598986) (lf 9002758783581515202574) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 58829040082955) (lf 140204310192311) (lf 963869282075574307)) (node (node (lf 14765236364) (lf 1126010965704917012) (lf 14765236364) (lf 14765236364)) (lf 981902380739748034) (lf 3547567) (lf 747675612126429198)) (node (node (lf 1417261) (lf 9003056033251550101540) (lf 1417261) (lf 1417261)) (lf 6107586635) (lf 3547567) (lf 9002956938666584981512))) (node (node (node (lf 22541666230281) (lf 8707908114877520871436) (lf 22541666230281) (lf 22541666230281)) (node (lf 8523341855) (lf 137453047332946) (lf 8523341855) (lf 8523341855)) (lf 7315742795) (lf 927820693310300176)) (node (node (lf 114908697043081) (lf 8560235084195285319694) (lf 114908697043081) (lf 114908697043081)) (lf 7315496973) (lf 16712114393) (lf 981897974504865827)) (node (node (lf 1351717) (lf 7453223278585886048278) (lf 1351717) (lf 1351717)) (lf 134154915848402) (lf 3326229) (lf 7453115184498247565320)) (node (node (lf 11745411214) (lf 9076707902657212792870) (lf 11745411214) (lf 11745411214)) (lf 6241755165) (lf 3391821) (lf 7748272099076415275020))) (node (node (node (lf 106507) (lf 891790796242714638) (lf 106507) (lf 106507)) (lf 118211393167559) (lf 1080994217999302828) (lf 981870486713819164)) (node (node (lf 1252030385236410391) (lf 137448483930126) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 122609439695047) (lf 68727732084845) (lf 9150287705672744402968)) (node (node (lf 1324083581899038754) (lf 9224281846451064619030) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 119311441649815) (lf 3391773) (lf 747672307484491784)) (node (node (lf 1523894) (lf 137450094542886) (lf 1523894) (lf 1523894)) (lf 17114587355) (lf 3162467) (lf 1107962482066096140))) (node (node (node (lf 112711552868493) (lf 6125057700878335901710) (lf 112711552868493) (lf 112711552868493)) (lf 57729796874249) (lf 1675407239156768820) (lf 981877083783626787)) (node (node (lf 119307280507017) (lf 1062940778772611092) (lf 119307280507017) (lf 119307280507017)) (lf 7583965201) (lf 1056881) (lf 9150566937645734903848)) (node (node (lf 10920940892388331929636) (lf 91270471270436) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 5973401685) (lf 3522861) (lf 91268592222216)) (node (node (lf 2023607) (lf 129755660517446) (lf 2023607) (lf 2023607)) (lf 876579) (lf 3482023) (lf 90169349013516)))) (node (node (node (node (lf 9597689991) (lf 8560199054298754662412) (lf 9597689991) (lf 9597689991)) (node (lf 4094074925) (lf 135253487173706) (lf 4094074925) (lf 4094074925)) (lf 1908841) (lf 3244411)) (node (node (lf 113811198828687) (lf 8560181040999756775438) (lf 113811198828687) (lf 113811198828687)) (lf 12175328519691929477130) (lf 1117028512710705334) (lf 963870381587218467)) (node (node (lf 4228112399) (lf 15570108436) (lf 4228112399) (lf 4228112399)) (lf 1744981) (lf 3326217) (lf 9530515470)) (node (node (lf 11068316686594672459788) (lf 134151425392676) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 138003542139091) (lf 3260741) (lf 9003056017858387312648))) (node (node (node (lf 1188989886728962057) (lf 9224416948942327840780) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1728707) (lf 137454792163436) (lf 1728707) (lf 1728707)) (lf 68726792478765) (lf 1134986279256350736)) (node (node (lf 114358941221000) (lf 9224317870850037137422) (lf 114358941221000) (lf 114358941221000)) (lf 130306960629963) (lf 69827377979499) (lf 1135023662652096547)) (node (node (lf 1315079681179164706) (lf 9224110709665224228886) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 65426915254343) (lf 3326231) (lf 76974940848136)) (node (node (lf 7583703087) (lf 9002956955159259398182) (lf 7583703087) (lf 7583703087)) (lf 16980353243) (lf 3195219) (lf 9002650696090946486284))) (node (node (node (lf 614411) (lf 1062927584632930318) (lf 614411) (lf 614411)) (lf 8486430125394151096454) (lf 13577380161132188794928) (lf 819741997224189982)) (node (node (lf 118209782210711) (lf 738672804676943892) (lf 118209782210711) (lf 118209782210711)) (lf 8191291231262545068174) (lf 139104664527069) (lf 9298086840443081441308)) (node (node (lf 819750800968704134) (lf 9003056025554968707094) (lf 819750800968704134) (lf 819750800968704134)) (lf 135804116164807) (lf 3260709) (lf 9126969352)) (node (node (lf 1387172460931489828) (lf 7748542346939895201862) (lf 1387172460931489828) (lf 1387172460931489828)) (lf 14967038111) (lf 3309923) (lf 7305586270103599759372))) (node (node (node (lf 918820095555379332) (lf 8560027918612425900046) (lf 918820095555379332) (lf 918820095555379332)) (lf 119310502125705) (lf 1135043461982748852) (lf 963864884028997667)) (node (node (lf 6107160587) (lf 1125991174495322132) (lf 6107160587) (lf 6107160587)) (lf 14027448465) (lf 3219847) (lf 747674506507853836)) (node (node (lf 128104447402149) (lf 7748524313849688014884) (lf 128104447402149) (lf 128104447402149)) (lf 14564384981) (lf 3391797) (lf 7748524298456525225992)) (node (node (lf 16577388695) (lf 137452242026566) (lf 16577388695) (lf 16577388695)) (lf 1892547) (lf 3277173) (lf 7748380185467472363532)))) (node (node (node (node (lf 10134610055) (lf 9076707888363561631756) (lf 10134610055) (lf 10134610055)) (node (lf 8389107757) (lf 9224480033421971603530) (lf 8389107757) (lf 8389107757)) (lf 1621357445551554600) (lf 3416479)) (node (node (lf 927837191354318991) (lf 9224263827654508593166) (lf 927837191354318991) (lf 927837191354318991)) (lf 119860459299010) (lf 66528440295513) (lf 981886979388424227)) (node (node (lf 14899470486) (lf 1099008059235991572) (lf 14899470486) (lf 14899470486)) (lf 64327135158293) (lf 3211535) (lf 13556596769)) (node (node (lf 15906218125) (lf 7748524314949199642662) (lf 15906218125) (lf 15906218125)) (lf 1126021967399051474) (lf 3211591) (lf 135249057988616))) (node (node (node (lf 110510650499205) (lf 134149814779916) (lf 110510650499205) (lf 110510650499205)) (lf 21743960136) (lf 62129722466349) (lf 927825091356811288)) (node (node (lf 1243022086335823893) (lf 9076842997451894620174) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 1062970472298815628) (lf 13946297033705294348346) (lf 1080983764853276707)) (node (node (lf 810742502202318980) (lf 91269531746326) (lf 810742502202318980) (lf 810742502202318980)) (lf 47834326425623) (lf 3490073) (lf 639585915219591176)) (node (node (lf 3288670225) (lf 9003056034351061729318) (lf 3288670225) (lf 3288670225)) (lf 14832803997) (lf 3342675) (lf 747674506507747340))) (node (node (node (lf 42333143965709) (lf 1125977980355641358) (lf 42333143965709) (lf 42333143965709)) (lf 5436416071) (lf 16175169744) (lf 954849988058570782)) (node (node (lf 963870386017198214) (lf 10066509844) (lf 963870386017198214) (lf 963870386017198214)) (lf 999912930287337614) (lf 139104597410012) (lf 9298086841542593069086)) (node (node (lf 1035927981531652230) (lf 9224434968838395494422) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 135804116066455) (lf 3211559) (lf 8559964864919107715080)) (node (node (lf 16443154597) (lf 9002920943954426413126) (lf 16443154597) (lf 16443154597)) (lf 106390194915959185433296928) (lf 3260777) (lf 8707538819708075819020))) (node (node (node (lf 1171471) (lf 9076536752677232869390) (lf 1171471) (lf 1171471)) (lf 972891882211819656) (lf 2023543) (lf 1135001672419213347)) (node (node (lf 1270064576834289674) (lf 13288128532) (lf 1270064576834289674) (lf 1270064576834289674)) (lf 16174948553) (lf 3293443) (lf 945832893064945676)) (node (node (lf 11342749833) (lf 111061680865316) (lf 11342749833) (lf 11342749833)) (lf 14564368585) (lf 3424567) (lf 7748542312855034740744)) (node (node (lf 1499289) (lf 8707809069770579001418) (lf 1499289) (lf 1499289)) (lf 15638241445) (lf 3211639) (lf 9002758782482003574796))))) (node (node (node (node (node (lf 1597573) (lf 8560181039900245147660) (lf 1597573) (lf 1597573)) (node (lf 1384601) (lf 9003056054142271029322) (lf 1384601) (lf 1384601)) (lf 16577798375) (lf 3408249)) (node (node (lf 43433863667727) (lf 8560036925811680657422) (lf 43433863667727) (lf 43433863667727)) (lf 58829174317131) (lf 1684415537923154006) (lf 1135002771930857507)) (node (node (lf 85837127663781805736230924) (lf 13556596756) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 185823505580115) (lf 3449251) (lf 1107962482066202636)) (node (node (lf 1425580) (lf 9224317882944665042980) (lf 1425580) (lf 1425580)) (lf 1794139) (lf 3440961) (lf 9224281838754483224584))) (node (node (node (lf 13356032135) (lf 9002956940865608237068) (lf 13356032135) (lf 13356032135)) (node (lf 8523341879) (lf 9003074072938827055186) (lf 8523341879) (lf 8523341879)) (lf 9150666052579047833768) (lf 702640709056036880)) (node (node (lf 79724190736521) (lf 9002920913168100835342) (lf 79724190736521) (lf 79724190736521)) (lf 59928551710733) (lf 16712130793) (lf 1135019264605519907)) (node (node (lf 270353) (lf 1126034055449444372) (lf 270353) (lf 270353)) (lf 134705007206611) (lf 3178773) (lf 5534653800828964536328)) (node (node (lf 1360121175547961382) (lf 8707773021182350671910) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 6241869909) (lf 3244363) (lf 6124958620587021942796))) (node (node (node (lf 7379454317793767399558) (lf 675618010907705358) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 179225630408775) (lf 139104396091565) (lf 711654505380560924)) (node (node (lf 30238650343447) (lf 9224434964440348983310) (lf 30238650343447) (lf 30238650343447)) (lf 114912858300615) (lf 139654890217658) (lf 1135043453861691427)) (node (node (lf 1368103) (lf 111060741341206) (lf 1368103) (lf 1368103)) (lf 119311441748167) (lf 3277083) (lf 78074452492296)) (node (node (lf 12483739828) (lf 9224434977634488516646) (lf 12483739828) (lf 12483739828)) (lf 8523604047) (lf 3490145) (lf 1062926485121302540))) (node (node (node (lf 95117487743109) (lf 82472901722126) (lf 95117487743109) (lf 95117487743109)) (lf 7047094345) (lf 66528305913909) (lf 918826688060915747)) (node (node (lf 10330573015638421454856) (lf 891803990382395412) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 7583965261) (lf 1056895) (lf 9150503887250951602216)) (node (node (lf 57727112241161) (lf 7305658340891777351716) (lf 57727112241161) (lf 57727112241161)) (lf 9076798002144061472918) (lf 3424553) (lf 7453232278088559411208)) (node (node (lf 1396180759832092710) (lf 8707908146763358076998) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 1810641) (lf 3285391) (lf 6125057699778824273932)))) (node (node (node (node (lf 11074084997) (lf 9076689873965052117004) (lf 11074084997) (lf 11074084997)) (node (lf 8254906427) (lf 9076861044835752968266) (lf 8254906427) (lf 8254906427)) (lf 16577781927) (lf 3162491)) (node (node (lf 113809185431687) (lf 9224119712466432475150) (lf 113809185431687) (lf 113809185431687)) (lf 58829174300683) (lf 1144050661371723990) (lf 981883680853491747)) (node (node (lf 14765236364) (lf 1062964968028782612) (lf 14765236364) (lf 14765236364)) (lf 117661972979906) (lf 3178761) (lf 1062927584633036814)) (node (node (lf 59926672416805) (lf 129753378816036) (lf 59926672416805) (lf 59926672416805)) (lf 8255135827) (lf 3178821) (lf 9224317867551502254088))) (node (node (node (lf 40133852274697) (lf 127552744914956) (lf 40133852274697) (lf 40133852274697)) (node (lf 11806492702015303843872) (lf 9003074085033454960744) (lf 11806492702015303843872) (lf 11806492702015303843872)) (lf 8255266891) (lf 954842291477176336)) (node (node (lf 79724123619464) (lf 8707809036785230168078) (lf 79724123619464) (lf 79724123619464)) (lf 100344827939109294114947084) (lf 16712016089) (lf 1144027563506122787)) (node (node (lf 29140078370853) (lf 7748371183765775745046) (lf 29140078370853) (lf 29140078370853)) (lf 134155184283858) (lf 3211543) (lf 7748263089678137262088)) (node (node (lf 3288719405) (lf 9224281855247157641254) (lf 3288719405) (lf 3288719405)) (lf 8389369885) (lf 3457357) (lf 8559928838321111941132))) (node (node (node (lf 5033271307) (lf 909805195020632078) (lf 5033271307) (lf 5033271307)) (lf 127008023109831) (lf 1135039063399170220) (lf 1134992876326117404)) (node (node (lf 1252047977422454807) (lf 9076897040647423164430) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 113813078204559) (lf 68727732084797) (lf 7379454317788934766616)) (node (node (lf 1324087979945549858) (lf 115458787917846) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 122609976631495) (lf 3473693) (lf 891787497707831304)) (node (node (lf 1482805) (lf 9076897053841562697766) (lf 1482805) (lf 1482805)) (lf 14967070879) (lf 3195235) (lf 1125976880844013580))) (node (node (node (lf 112711552835717) (lf 7305649321597894688782) (lf 112711552835717) (lf 112711552835717)) (lf 128107132035271) (lf 1675405039931916340) (lf 810742494416699427)) (node (node (lf 118757524684936) (lf 11140382740) (lf 118757524684936) (lf 118757524684936)) (lf 14027448525) (lf 3162371) (lf 9298275998224501112872)) (node (node (lf 10920940892388331929608) (lf 9076545771971115532324) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 5973401673) (lf 3359023) (lf 9002758780282980319240)) (node (node (lf 12282290327) (lf 9003074066341757288518) (lf 12282290327) (lf 12282290327)) (lf 23757406242) (lf 3506545) (lf 9076536751577721241612)))) (node (node (node (node (lf 10134560903) (lf 8707773006888699510796) (lf 10134560903) (lf 10134560903)) (node (lf 4094074909) (lf 137452510462026) (lf 4094074909) (lf 4094074909)) (lf 66528037642281) (lf 3277179)) (node (node (lf 783713206245908614) (lf 8707754993589701623822) (lf 783713206245908614) (lf 783713206245908614)) (lf 12175328519692063694858) (lf 1144050110474928310) (lf 981884780365135907)) (node (node (lf 6375596047) (lf 1099005860212703252) (lf 6375596047) (lf 6375596047)) (lf 64327403610195) (lf 3178765) (lf 270356)) (node (node (lf 11068532865974057410572) (lf 135250937036836) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 122610245066955) (lf 3293509) (lf 129751499767816))) (node (node (node (lf 92918464454791) (lf 129751768203276) (lf 92918464454791) (lf 92918464454791)) (node (lf 5704884297) (lf 9224471044914414518380) (lf 5704884297) (lf 5704884297)) (lf 59930564993069) (lf 1143993478645309456)) (node (node (lf 29139004497941) (lf 8707908115977032499214) (lf 29139004497941) (lf 29139004497941)) (lf 121509793849485) (lf 68727732002907) (lf 981902372551442467)) (node (node (lf 1315079681447600162) (lf 7453232285785140805654) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 48934106488855) (lf 3408153) (lf 9002641686692668473352)) (node (node (lf 3288703017) (lf 9224317884044176670758) (lf 3288703017) (lf 3288703017)) (lf 14832853149) (lf 3227987) (lf 9076437672385918910476))) (node (node (node (lf 1155085) (lf 9529622542) (lf 1155085) (lf 1155085)) (lf 8486466154191170060422) (lf 13577380161131920359472) (lf 900806791724818462)) (node (node (lf 819742003801809030) (lf 747680004065902612) (lf 819742003801809030) (lf 819742003801809030)) (lf 936862535504150670) (lf 139105000128748) (lf 9298275991627431346204)) (node (node (lf 1035927981531660455) (lf 129752439291926) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 118211661586583) (lf 3309861) (lf 1107960283042840584)) (node (node (lf 1387172460931489812) (lf 8560199086184591867974) (lf 1387172460931489812) (lf 1387172460931489812)) (lf 17114587343) (lf 3342691) (lf 7453160222693544607756))) (node (node (node (lf 918828891648401540) (lf 8707601871202370748430) (lf 918828891648401540) (lf 918828891648401540)) (lf 128106595147913) (lf 1135043461982617780) (lf 981879282806915107)) (node (node (lf 1270046982769180682) (lf 909835981346619412) (lf 1270046982769180682) (lf 1270046982769180682)) (lf 14027432137) (lf 3227907) (lf 747674512614801420)) (node (node (lf 11342766217) (lf 108862657576996) (lf 11342766217) (lf 11342766217)) (lf 14564384969) (lf 3506485) (lf 108860778528776)) (node (node (lf 135801968320663) (lf 9224471024023693590598) (lf 135801968320663) (lf 135801968320663)) (lf 15436906690) (lf 3309941) (lf 8560036924712169029644)))) (node (node (node (node (lf 11208351879) (lf 9224281840953506480140) (lf 11208351879) (lf 11208351879)) (node (lf 8389107741) (lf 8707908153360427843666) (lf 8389107741) (lf 8389107741)) (lf 1621361843598065704) (lf 3383707)) (node (node (lf 927837191354310790) (lf 7748542316153569624078) (lf 927837191354310790) (lf 927837191354310790)) (lf 119860593516738) (lf 13872528070710259417176) (lf 963882476215304227)) (node (node (lf 14899470478) (lf 1108015258624950292) (lf 14899470478) (lf 14899470478)) (lf 7852466261) (lf 3244303) (lf 13557047370)) (node (node (lf 130303739076749) (lf 8707755006783841157158) (lf 130303739076749) (lf 130303739076749)) (lf 1126021967399051466) (lf 3260743) (lf 137448081276936))) (node (node (node (lf 92919001391241) (lf 135249326424076) (lf 92919001391241) (lf 92919001391241)) (lf 21743960140) (lf 68726792233005) (lf 954846689523687448)) (node (node (lf 1243039678521868309) (lf 9224416950041839468558) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 1695823) (lf 13946306040904549089338) (lf 1117012562409111587)) (node (node (lf 1026919682631073957) (lf 9002758787979561713686) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 65426781003799) (lf 3522841) (lf 6051171642093026263048)) (node (node (lf 7583703081) (lf 9076843010646034153510) (lf 7583703081) (lf 7583703081)) (lf 16980353229) (lf 3318163) (lf 891789696731086860))) (node (node (node (lf 42334217805837) (lf 6051207674188580175886) (lf 42334217805837) (lf 42334217805837)) (lf 5973286983) (lf 16175136976) (lf 963857187447529502)) (node (node (lf 963870386419851398) (lf 1125982378402168852) (lf 963870386419851398) (lf 963870386419851398)) (lf 1712209) (lf 14093889002893577273406) (lf 9371873817837565493278)) (node (node (lf 1384489) (lf 134150485868566) (lf 1384489) (lf 1384489)) (lf 9076798002144061571270) (lf 3260711) (lf 9224047651573859532808)) (node (node (lf 16443154597) (lf 9076707920249398837318) (lf 16443154597) (lf 16443154597)) (lf 1827037) (lf 3309929) (lf 82472767504396))) (node (node (node (lf 25839664226315) (lf 9224110705267177717774) (lf 25839664226315) (lf 25839664226315)) (lf 1044949476249747592) (lf 69827109511255) (lf 918829986595848227)) (node (node (lf 1286173) (lf 1098987168514752532) (lf 1286173) (lf 1286173)) (lf 14027399313) (lf 3318163) (lf 945832896219463692)) (node (node (lf 128104447385737) (lf 9076707901557701165092) (lf 128104447385737) (lf 128104447385737)) (lf 16711885013) (lf 3473719) (lf 8560199052099731406856)) (node (node (lf 2039991) (lf 115462277578826) (lf 2039991) (lf 2039991)) (lf 16443613413) (lf 3252619) (lf 9076545758776975998988))))))
set_option maxRecDepth 524288 in
private def p19832 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x722584c1df0bd52c1e1c38306960b0bec058442387fa05fc13b842296070c14580c25b0666095a57fc1d10f7909ce1ab8a6104ae0bc412b831304e60e62149ca5715de169c14944c789922ae426344dd89ba131257ec00d00892bee130823a866b097c19a824895f3068c51f4af7852a0e1c1888315047d2bd60b3814e8527096c1494399872a0e641f54af38bc61422578ca5504752bb62058aec95df13c411d4aed82f207bc0ad4aeb85f21172574c2f308b92b9e18e830495cb0fec1fb4ae383c6034a570c51b0b312b7e0b1813295bb078c51f4adb857e044404f45ef870e0c2226fc48b090e139c11385ef09bd2b66132824895af126c23745e78bce0fba538ca7106092b560718ad381a214c453d4a9b85862922310c2630491187619d833f12550a4e14982548c270c6c11f461183c20572305c5bb0aad17fe18d85e48beb17f424545f186320c122f7c50b0c4117b6151823e85270afc14945e78b760c122f2c3050bb729ac11f45bf871a0c222c6c2c304950436091810c8a430bac29044a189d212822c0c4ed0bdd041e0918106893f13ac24f44df89ce137a099c129026504d60948134826304a409840a5824e0292051c127014503a609280e881cb049407240e7824a039a268c4e909a1115627684548adb16342b640038b02000a2a5c5810a9514d62c085348a5b1604296451b8b02146a28ac5810a2915262df85488a6716fc299452b8b7e14aa289c5bf0a2516be2f685ae8ae717b42b9456b8bda15aa2bec60b0af916b630e85ac8bb3179c2fa45478bce151a294c5e70a5117562ff85e48a3317fc28c45cb8c26176a288c6130a21171630885f08b8718442ec43ef8baa0fba1eec5cb07b917062e283dc8b13170c1ee45018b820f72117c589045d000e2808002829f04ac0a7414b8256052a0a6c12b02990b561e582d48c1304a43044a61804a2a6a2e3c37d0b8d0a6e119829a861f08d4187430d846a0c3212bc23104ad094e118825284ab08c412a4311846a0c42189c23506250a76119829c82df05bc2c3c22f0b0e159e30585668b17132c264454d845e0f742a6858a8b07160c117461f814e01da16ec12b14c10b5e16e83e305ad06a60d485e90adf187c2b74ad1948a154a2b1c12b0ac52b3e106818d03112b360d5801f013d1b3e01186ce959706740c44ac98046037a037c06f00152b1e0d5801f02b92b1611983f68b9f06b40c3459d87de173c309859d158709841244ac184c2181e3038246957f07840e44a9d868a092a024c0510091185e24d848a8c03179c3004137825204da2c7c5e70c2d019e03381a08aa30fbc54e85508a4b04a429245418b1e18442a04abd9482164255dc0a101312a1e217805507220a5a0a8c12b02a11b3e0f880de8baf038c367455d8aba053a28fc5d707dd13de0958a868093044c046800309ee147a023c049000a011a290c02f0372016c2904ab9879a1392140c301016509fe13f83e905010b5617782d4956f0bdc1d983ea88af13b422b4a8185fe02c22f7c1b508a9172610180da85770f7c1f182ba81ef000c54080f68ac7158c0a745238bde17242914ab5831a01ea2b4c3fb0ad12ace2048282956310440d6429f84620b3c14f4569880e0fda29cc5ed0ad1148609280e9014a14e430585208af3187c2bc453d8b9214f2083c21f020d2abe1ee85390c16170a2fec6130bf92ab620184748bd7100c0a14525847e2a8c09a450d8a1a14922bac0190a0b003400541d58a0a15d40ea45cd953e08fa284c5cd07dd10a628485ea884f10a41f88426955700440054aa9806e002a553c00f14952a961248607847a134e52a859a8943087c1d784a109a6181c30dc61d0c352a8e2ab85978b7e165a29fc50d0a7d2a8611d8a9f87de163c54ec6110b9916e6200844a89f7000c2dc85e709f529fe2ad850f8c22143a0a8c55d02a1158e2b18a7f04912a6e1ab82588c13074409b4259846209622e3c2f704f90436086810685ab0a6416a45858b0a08ba2a6c50d0b95141e2838608821b0f742a6861d0b8101c61e080710219142e28585c707b9150e2a1852f8c2614ba4c3c987071a260254cc61d0ae92a5e07e85b78b6e15162ff8544952b102c1fb4a9387f20fda548c3bf09b92a3e119829e951b08440c5425184620942545c22f0bd617b42c44a898b6e18562ff86148bc718442f14a878aba0532542c5cf07dd2a0e2af85318bce14c22d0c5bf0b412a0627b85448a07140c2b14a7f8a06168a27ac4f50b3a092a28ec6130a3929f61ab802501bd29ee27d800294f3044406f4a77867629d61258a73861229c62ce86130b69169e2ff85a694df0134536c23f09e3163c27884ef89de000a2acc5030ab129ae52a85b294d301345264a518006294409b45278c22149a533c04d020203ea532c017001516ee2df85ba8ba70fbc18385d314c7179c2dc455d87de157430985ce94c305940a74a5f8202030a52ec5d307dd296e30885508a2f184428b44f78bfe13da521ca43052d16a62df85a894b3008400544f9852a169c27c8a5789ee000a521ca430b4d2956308858e89ff0fbc2ea84fd89fe13f40014a53803a002a528c5510c2213ba527c05503260a9c526c10100c9292e00a800a9493092c523c59d09ea13ce2798002948b184c2ce4a4389f217462e883ee9483184c2ae4a3f8256054251ec40f0921) (ReplayFast.packedGroup 6 0x291452a8c53847e2e541254c3980460e8a54dc05315352f1e0938bc684e710241394bbf8802313a290c12909f907061b8852081470704051415d977e05725cec01f187111ee201847a828b066c0a243af87922e72083c3af020d050620081408cf3104433c4c138812304a5b1c41116c52bb60118aec96230f0c26d4a7186322c4419d8a7098a30e1c1998312989f066c09f8c4d83f60722625c26b047914fe17a80b08a470eec26d43a383e2302a176c3a9055d028e17680a30a4614fa1d0c3a307be0e82624c31d0ba5130e1a2824888af07d40e4419f876a13620a0c011033e05021eec1b508ad0bae26180a5879a138a017c02f05d602941ee4aaf955e039a623ca5f0a4e13ba622c5c508e1310e15f8a429883066c0c44c1d86aa0c4a29fc1c108a9143615c829c81d310ac60e40a58a7e14340748101014930fe19d8ae6982330d42d1824691ab304446a4c3d876e042a27dc4fb060d2fa66198be89877151407c4c398356056206ac0d507aa047257ec0b115fa02ca61bc051000530d609580029867095c1788258986304a430481d107de10d621a8470952f305c1c78a96985f0a741778a8e852f16ac14b44e187b6138223dc1dd08f530b60e58c2b83f20732559c3e107c609645598252828b10040a245eb83f617aa5d3c2ef172e0c4c5d38310985308ec1438246984f0c6c1834c258a521552611c00d14953086217838b15130c1c54484bc96b32d642cf44f589ea16d25b8c1a316e10d7e06b80db004a0d7a60fc021059e026260ec4cd15e5306e52a8a5b047a02ec09a4c1983fa056a5f2c2f517c92fb61008bec980709ac24d823d1806107a60bc38f061130561db810e982709dc00d82549823044c424436984c2091a1b2c36907c20d92607c119023e0d4c1e78312981b0e3c1834c0b82b6302610081c8980f0df41ba8256980b0c14535ca6b0479300e2cb85de961f0b3c14d42fd85fa2c3c22f4c0197660bf45d64bff86f212c25fec33d06092fee296859897f30a745fbc2f517eb0f2c16d4bf380220ae40cf807697e305cc007801907fa102c5f7c14317db07e40ad4beb833206225f4c28304ad1a061ed811e8ca70ed426d462b8c56196c32986288c571a0431580870c591a0604086530d011a8e0c1817507fa1a8c0fc8b9a884710241fe800f02fe006c0a0819b08452f9e1df84da97cb024c0584be3899a126c3634be18332066c15e46af879a130c27046378d5e1994041863697bf0a6c547825504b22f0e1e48bc297bb066c200845097b70f5408f4653810a020c3294145800a0514100814097b3003c0be814297af09ac11d4b61833200445b082010289152e2a585aa975b009c5d642fd85fa117a5eac08301f11b26266805b8cfa193c02d86348d8b0d7406e46a382ea102c0a0800502b519e601382588ce319e4351867108761a9a33cc679087a10e433e46798cf210fc36246b98a2a166234cc6990d7212143644bd3803205dc0aa415d882205725e8c0e300692f3e130823c979b102c5724bcb87360c4a5e4c3d709c52f1e094812b005a161e2c3816a978b0c040588b3f08b9177630085dc97870ddc55b4bc1833a042c03c4bbf8822009c0fd8158977b0c8c11e4bbb860e14b42de4bb7803e2eda31cc10101c618e25dccbb5047d2ede0d58096976b29ac183444b889611341df84d897670bcc22f4bb184c210741238baf8b42177a5d6c41104a92eae1f8845108960be617c845e97530f5408d453581a6092c29a85a2974f0dd45d2c3d107d52e8e0028a450a2229041248035029e0ccc07081e101b92e861e7811c8907290452282490906053a5cfc0a7001a042c03a4b9d86ea0c2c1b1448d87a6123427041a18342061a5abc167083e2d5c0a74b9b87fa04fa5ccc39b05392e5e1d983b906212e561508b93857e0a6a5b8c20d031511062218441031a2dc25c8c04b09f92e3e008807a971b11c418385bb0bed2e2e30583069713073c5b54b87847a2e165518134970706340c345e58632179254fca9f047d2e0614584fe953f04a454f455d825615725bfc16702992d2e0288b4a96fb0d5c1894b7b873e0c4230fc00d0c3d15462a881348b130fcc00545078a0e16225bcc25b04792dde18c823c96eb009c0ad4b738b2e08f25b8c2a103120a745b7c20d070e12f25b6c1a3030d150e089805101fa150c0694b6b94b604da5b4c01900152d9e199824496cb0c5411e4b63804e095a5b0c199002205025afc33306112bce579844496bb05940a64b5b83a204d25acca63060d2d5e28185e096ab0ffc1fb4b5383c22d460e781c8969f006c2824b439686113a5a6ca71049517be2f78a8e890f126c2434b4b822602325a4c03d01312d1e1678b2e968b057c5a1c18d02652d0602884fc967f06740c34b3d953e08f259dc40107ed2ce60c6844e96032c0420f4b3787160c2259ac1331667154c598ca41029d2cbe15c829a965b0cf42ff4af184c2091c578859a954309845504b2b877a043a594c3b1073d0576013815c964f0df41ba8250964b02d404c461183461842591c33f06092bde1518af696430c541c38310884709dc2118ae904a92c7e0f1814e963b0ccc58dc315061d2c661ec811e88db132c2364b17863211c2236c49b08d92c5618c88f0962718042af4ae3867e2b8a588c33b04912c3e1798254961b169c14a4b0b83ba)) (q (ReplayFast.packedGroup 6 0x21e424f83f90aa2221c6378c6718fa1d0c45a8129001a03fc429449f839e321c2858c6708661d1424f88c70a0f0844615449f886604a400680ff10a90cde1b48cb30552073c43c812915a20cdc1a0c8c3191e23442158a9f0a12297452d85e30b1e04dc21e843f08810cde15481cf18ce101420a84330e221c3c3a28c9b10ca13240948a9f0a120fbc52a85c518a608f42378471068a0cdc1a0825d093e0eac2834ad1911a22246478cd5111d221652a85c5047e11c415084cd173221fa1b4cc5906d11546094888d114e22ec64081650aa110de44688bb02ca098409a8ad1048d0da615481cf086e0fe41b4888510de22044498891112a04a40b282898a4a04d42ab8a5b0b7614241448306910b0da41fc81cf10f22d644428c6f11592d661fc81cf110e31bc63e8cbd116b10bc65488be910f04a4654888686d30fe40e7850d070e0da445a8885115a31bc44948b5839e218c440889502ca2e2c09a486387e6315c5da826104c6218c64a874286d314341c3887310de2d641b4443598f631dc21a4437855222d42e68b81115e10dc44f4b81839e18342858c67199a0fcc3a288a3001a2e045328cc1191122d615481cf10f222d444688b31136319c62b8749193621a245ac2a91162073c43c8c31116a31544454c31912e30c44264c5587e6315c6338c551862325a62accc119361d12618ccc3047e16642ca8597186122d643c81cf19d2084462a88af19aa22d262ac12918b631546384ce9835a062a673c2fd089d33962d1824898cb0acc632473d8e7a0c8c3a44ce187e23382671c4c109b133861a38c07061d337e0b48c02974b2a3c6178ba48553334c1544cdd87be0f841984cdb87ce0fa41984cd98032056a66bc17702b5046e1e7811a99ab10ac63d4cd383d20722668c8c1119210dc63d84c91149333e574842699570c3c18983b10661327e189831106ea0cc41ef8366976b2ed411e484790c2211c1c58caa94d704a419e8bfd197229ac64f4ccd886e2292665c861086e2192664cc270b66331e52d8a550b8a04d411e841908dd211e4238863184e29ae1308a6a998b08fc55a830699870a8414e8387060e2e342d9843f16d5330644b833d10c9329e0f981c88bdb0cf418285b50b66291452a85ed049131ae0f881c8855321d41544c6182522a4602a84fe90eb2324191885689ef04a428f855909ed1c560b180348e2731ac43d44f782c62b7c5b684f68a17329c44142a9855221e444588a50a1610bc64e88cc8a172324094871307f222e40b2851f0ab2142a389c437118118364488437112d17b6130887507f217b443b42a9952221e41548c850993230421588cd07361322154c88b055204a41f888c907de2a7c28f85970542156411e829d0536096c1c98397058e0fac1a3825700361d1c0b1850b96b6215a154c2a90a1623342158cb31181142e630839b151e30bc1eb82da86df08340e542a982521c5438988c9113229741f78a9f0bb216842cb8c53054208f41b7824317320b941318261119a1d1c45c8c9b07f2219c4608a9d06820aa4266850b08d6183424f4cbf84c608f2548ca9110f222c44528b81085e10b44668ca9118132f61fc8b8118f932ee19d85e699732e042f3833d112132d60e88a5d07de147c63d85d90b2e1564457846f047a32d45ad4cb78aae04d2548c88b10f22a444584cb588320fe44564c85835a2cfa548ca9107f2143445c8387060e16d463acb3f148231d2548c8c90256316c20288c1190a10ac46684c9853a2a4410884c8990b0fe44608387060e16cc52a823f190a215a659c2b9165e14341e582db07ce0bd45e04cb187620ee414e4b1382ca2c4a657ccad0b7a16fa656c055000532ae4358ca984222b2a653c4371111318e0948c890bcd2c4e0f1814f1626185a62ccc6318b222ca631c31918c5329644d83231099320621688c307f23202651c0e10069328612585ef857e17ba63ec8a1190631f264fcc891141327610881ca99370fcc64a4c998736217264bc8470e7a32560068a64991304a464483049927058c56f814d16db06345b64c318ab217646184c918252316a647c39b17322e9e5d38a8e98a716842cb8c5298d331a44464c8d87620faa5c0c129153e2e042e94c8b871a174a644c5b314aa31e411f4c87914e10dc461432f803609dc12b428b847e0a2c183432d865e0f941964c8583a2296c2e28609087e2c5a640c8bb02ca09846408c8383462cfa640c4f7029a15842d08597185131fe09a8467083d31f61308b5d157a08f221bc42d05462a7a219cc7b086610d611f85990b2a15642ec8435026d10ce21b8433026e15562aa847098f704a452e851f153e17642ac8471087e04da2e6c86d10e221dc09585cc98f30a2414684fa98ef10dc2198137162e15562ec85548b9b10b415185cc98eb068c5ae48879106223c443842f167b098459e48c7918e10bc21588a2918f22ac21688c698e70e2c21785d298e32274215889698df05941308b8686d30fe45978875057e0da2636c42b10a91296252842698d70c8c4244c698646212a633c26302c62e1a632c2b707d5318e191885098c30e6c5cc850d056e137262fc29b151e0a841c38bb898bb16f46064c5b8ba62a7c55ac38705420a7207fc32303a2297428f8a9f0a52156415080c30c1203fc55a4c5986320c6c42c4c57867a315618285b50b66) (ReplayFast.packedGroup 6 0x13ac20d4955858601224a8c95108020ffc1fc898c923b24741ff83f912a9262650f83ff07f226f24a8c9911311247648e8950943f26e41fd89c293230ff42018a2e931326441fd898892b325641ff83f9144525665868a1e923b0fec4ac486590ca0ffc1fc891690cb219448e4a47948e083a506cb8707f20fec5064b8794060ffc50345ed8bda297a38ac26301c61c525c0c1010646192a453c113114d2d6661a888695c30c8c663406595c20192599c3ff07f220c2442c88510f92cb61ec811c94630fec1ff8a30961b0fec5134b07904e0fec4104a75864629d2568c51915830ab40c9806495030c645fe4a75809a04a40e88c4694df0ab45374a73809a000a535c04115020112468c31b06322472463c31b06321f2a45aca6d00060a842de8b07053922ce3fb83f90ff122be18c8bce915b013427e488584c216842cb8884914f0d1406944338646074421948a38646074466a489b966604d244bc05109fd223e1508b93048d221e13085a30b3222161238b9515f5162e192830c88e30e1c2c584709103059409a487d82ca155c2b0887b82662db45ae4877839e04d243ac5a30b7a3282438c33d14e6083a437c3f1158e21a60fd8b9c90cb0fec489486384c21d8a42fc49f11c921564c7842b133121460b48c7e90930c645da473f83a20c7439f48478a4232da3a4c60b16b51d1607181d1063a05a439fc0c1184a2d6a39ec26317791c4e2ac8b5a8e230cf4657470f84c61c3618c82a88e17098c18d82a88c1b098c12344fb871a015427d45f3867a0e3453a45ed97f608fa2e6c2630c0d16a62158a248b272f242474551885627b2285c1f3158d141e18d84f582d2038c1358c4b0d7200d2278c33d0495133e18c831b11fd132619e84f517f912fe2788c4a8133047404c449f8636317a21bcb0d0b250d8613082a9847a134c107c33d049101de1ef83e506c101ce03980770782042a07fc2a901fe10dc107444187962ca221bc3f10513009c5f6420f855203fc6428289041e0c5421b830f06660d541ab844106d231a439e8507118e13da220c86d10ee21c443e885f025610b415181e30a12297428f8a550a62140c11d814f06d20344018873e886f0c3c1a3834f06220e4c21acc6507d60b1c14d420f8512073c1078cd10b990d060fa80dc841f0a240e78341086e073c1b48129080a083c2648508841f296c52a8435026a12640af820e886f2234219888886d30fcc5a7434190da21ec43b812b191e221443f842b0a110a2662c8341039e0da42e681290a1610cc45788a3086e1d140b18288886f10141f8832f0666073c1b484331146318c457434198b20d0221aca5b0b8a04d423781630e910d0643c8405039e0804102820f0b32156409b8321831a173a107c23f047a0a8412d8ccf053505be547829b07920ecc1ce40ff855205bc43a80fe831f09ac19040ff831e03fc1a0820e864305a45c3420f95960fc461c83210386083c1028cdd09c62ca42488c9e868332cc07fc0ff06820da6643887a868303fc1a081cf086623021a0c1cf10e221dc151823f0b2a17641908471099a21fa07fc369031e04a40e78341039e10cc42a812907e22fb400284c901fd0ede1ba833086d310140c781cf10f621dc647887f099a10ac23885f70be6165c2ea8615047a096c2208179040a114c213418f98b2063a19bc29b07960e720c7c18f11310a3e6638508831f0da41fc818f07e230e41db8129086a22cc42888ad066e227c1308cb5051e0a1c577443594d6211a1dbc87310e217b442f4369831e127c0c783f118720edc45988a7118621641b48868876f063c1f88c39076e10d4458415783e6055a21ac3f11872073c09484331996228c6608c8919710ede439887110ee212442f836985462cb20c7c18f0a1a0e1c59782bf07f2073c1b4886f1136224c44a8cc910990da64318337958222b20c7c8c9039e063c4378893086a225a0c7c18f039e0fc461c8433115e315c432418f880a21cc43b818f10fe0c86108831f83d207320c7c1cf099a2c5c2fb85bb17fa2bb442f416f85520da419b8ca502de073c634812b031e21ec453855119020fe428483ef118629542d4805515ed063e634816f062a063c283820f861e0c441e4819d033e0e7c5cb83b7089e01ec03c800d0501063e389850706420c7c191812b062a0c441c3830f0666073c463850914ba147c1f78a5b0b1e140c2d08137026a09240c6816104ba092c463818e8323133425e416f862a0c441c381cf07361c4c0b78881113606441fc889502ca04d463a855283232274094889718e213342848a5d14b6163c09b8acf097905be18a830f06661c4c0e7816f07f22cbc15f84370646212c125859b14b604d40b2885282df04a418a831107360c3c1e48333039e10140b7888d1186234421585090a3e0fbc52d85030b4204dc09a824b031a058c15f87490536061c64d8c65034621a41a48add119d05be18a8323063e0c840b78c6d19320c420b7c1cf061e0c441c3839b082a05bc09483330a12297428f83ef14b6163c28185a1026e04d41258249031a06dc12e818f8312061c10681a3147e217425f84bd099a139c1e38227099e1c3c2a6416f82520ccc385870d1112223c21584cd0a1229741f78a5b0b1e168409b8135097a09240c8818f041e098c0b74337866e226224fc60d10dd0cde15481cf066e))) (q (q (ReplayFast.packedGroup 6 0x21602b81ff0d7e07f4321837303f619b40e1868f042201ac0c18677173604f409f8bbf0022100c22d810909ae1af432686c1010a105c23284a0810b10ec21e86c117ce1a82035ccc303d2015e0e4803b0d2e00b4094812b01e206ac38c871b039a084404281830406076c10086770c8619b402b81b70af2160c10e821b0d8201ac32640f1807600b410086970d0a088c03e8129025619b40d881a50ae2159c2be816b03ca032c10188e101c6190a065c01f02a9032633084e10d8502161088227044a1b0c33083db09c5015e09580cb03ca198406280c9023a0f5435b402d80ae00b401dc1d9039100b602b8085025607a40ec81ff03fa07ec34786bf0c8619b401d869d0422060c09f813d177e100c008800f09ae02bc360863308ca00b43b7403b83fe1afc27581eb0232198411086610242021402b803b03b207fc0fd868f0d7e054c36080f10422060c09f8bbf0806135a078c6610d3a2fac078864d0786043a0bec1f10046035c0b6c2030391054e094821908ca07542c2405782a607a40a9803b010a04a434b817d0cc208940e681830cee032c2bf857b0a7215ac54c816d0d1e08540ca81d300ae04042c3416d844a04a40958203040a080432186bf0cda031c275816b02da084c01584170c660a0435e417d8d2e04a408c8bdb0d02008c35b86c301ba12141058493132d054e0d6808480d70f0c26c403b807618cc0de866d010a06e433b8183040207ec0e2403f877a042a01dc03f0d7a06ec0df86770cda00ec0cc817d015d00ee04281830076054c10081c6807704a4095803b015e080403582070d1e193432180b711c100ee094812b10da188c01d8a651252044c08c8660807f0c04058803f1596117201fc2810c460c04058800d14ca0214094812b0306046433b8661036e19b401f81fb02ee05f43218697018e24a2042c685010a06d40d986bd178a18ca042c68505be04a409581a70c6602143308081034a15c42b3857d01961a5c0fd81fd0cda190c016816a819704ac0f281e70196031c23e86b70c86082c35f84810d8617a61e984e488732c441e18b3f021d021634282df034e18cc16f812b0232047c06281eb07b21a5c35681e5010a15fc2b981a485bf08ac11486c30d0219820d3c6850256069c546856f0bd2061c16f80b1167e01b403586a10c9a2f1435e856f0bd213b4173845508721b0426b812303b6160c10b868e85bf0f9c16f82fb06021a8435e8455086210e426d86c09a07008c0f881548b0f04243264565825204ac2c34213825204ac0168b4502d6085410985650d1e1a742bc81c303ca1a5a680c6410d2a031c32f45eb83ba17ac0e44c1b8a1e058c60d803499ff0e0c2584b3d82522cf25d3cba705392e961ba8ba4852b013c152829499fb07e467dc1ff08e92e165c2823a99f30c6c4724c6f924615a44904bc7881a2d522b1c26302c6158a5a2c1bd178d09ce012827282e700640b9400787fa001a197c01718dd049e204832e808700340538015008500be093802e95ef10b457b4a598466296230fcb450c3d33de119800a8be70b0c2f94cf584622962679caf519e32af4625450b881e142a66cc165166905fe18c89c882f72e5411d4175881605ec66c414382fe003c0a14007800e00240ba490986360c644844b9380422e4a677c5a1111d2dae0c68b6a998b16f42cc8319198933b620983f6884b12642124ceb855a1ff2674c5990b7a33120bac40b02e90646215819099af101c5624cd5871e0e344f048b5863622d2668c38f13c133364fa8ccb885e276a664c33b182d2b8e57184fc998704ac660c12912d932f652d887699730bd40594cb786462b5a571c33f0a6616ec571444d833a0ae422645b78b6e299a2edc31b059e2c3c54782a1070e176a65ac27504a5176e2ed8c2681a3038c0684c43854a1fe22dfc3ef0b7616fc1c680551885227e02a8051113d282e505842f146932be4928ca5885e241a581c319160532862a280fa98870ccc6218258993f0c642e94849871e21224d7c38d135d32664b1842f128d325e27284c499130f4c2714c8786363312571c0f515c53206028811301a629ea5ccc05102262e6453d40d38a62034a63fc04d00a21eca63ec0e3039e030263dc31b170d1ae6135816718961ae45e84445831a111263bc42b142d128e251848e98eb0e4414a4bef88f2148c23a417382e62fba0bac17517dd31c60d5815c912f04ac44b430d99620c32560c10115810d761f8835d092931be0f78cd698db04ac27f4c69840a1252631c26b15dd2d9612d8b648bdb074419185ec98b7209c1ff88228bdb0a942f6428f86460744094828e98af20241fc880698ab0c8c52f49ef84d62f42461c9ef116e0fec46149ef87fe0fe445d49e987d60e64193830c80e7029c03949e793ce0ffc1fc89e893cf279c1fd89ee98a70b4c16583ea8517165c2dd828a886f10dc11f4c47825213fa43dc16510f530c60e88a5e984b07446634bfd809a20625fdc04d0f552f3e0c9804d00cb0ab40808065047d2ed62b0814e973b0ab40258a6c9733151c07e4b93859e2f7a5c3c5bd0b322c0e581823c961b03241824a2f867e179a511ca8f14460a6a07ac0f50611288e14c8bad178619e250fc26501c6059c01a49bd863621924c8c31d060d0a5e02a82c3186e0a5a2f2c33d0bc92636199858c8b8316bc2e0441b89da) (ReplayFast.packedGroup 6 0xe444e3405f934e0ab43f94057805a00bc01881d900020e1c0958057053a32c4038805b8256032435a864b0d161194359820b0c7e02dc47a838f11d500be02e803100020e1c095805b151e0a746588187056e0f041888be5005e0e3c4008b8111e9017601881d900020e1c095819b08022f7409f83b9056a05c402e403183b200c426b84d90336100402f8171027d00c60ec803109b6334c02f403183b200c202fc001070e04ac1df83bb053a0176188805680b700041c3812b00ae0c445cb83bd171e016c400807d138d016e1c8812b134e1fcc266805c80af015c4db83911345015e1c789ae805f04ac4d889b70d921fd2016c001070e04ac4e8838f072226d45d389aa800300bc02b8211005a0764000819f0ca600c62018c4e800300bc0ec802d00ae0844018805b00be000403d8c1500ca04ac5ee813b0392060c0fd816b01e2270a09dc1d9025606dc0e486af03f607fc0f58ba1015e2ab467589c2815f1a9c32486890cfe1aa433386a50cb213a4091822d0362054a02fc03b005d017632786a700be19f2000c001015e00bc0168057042200c402d806508c2067c03d8c1503b2017459481c9027607fc34986b508ce1b1a02ec02f00ae0004057802d042200c402d806508c2067c03d8c15046604ec02e82f5016a2a9c29f413b8256133403ec2ad0c92040447a405d8c9e1a9c02e8634800300bc0168057042200c402d806508c2067c5ee807b182a0834000812b07da1bd437b88010ff2064426686190c1e193c2a485e301fa03c40c6818308861a1c11481b503b21a4c10b822f0ae6069403e80810a7e18d2078c02f005a015c108803100b601945ee8ae90ce101ee0168057042200c402d8065005e06640088c3d00f502be230802f00ae00b409582110062016c032819f17ba2702032c3b305320e7a02dc02f00ae00b409581b903b207240f481eb03fa07ec0ff8065030605ac09f813d17361004008800f182a016c4e2893b138626e43fc876b11da126c07181010d99016e0178057005a08440ec81c903f601940c1813d002205ac0cf8b9b03fe07a40dc812b00b61ffc40087f717c61ff202dc057005a00bc0ec81c903f601940c1813d00223054007816b03fa07ac0f4812b00b624fc47886390edd016e02b802d005e08440ec81c903f601940c1813d00223054007816b033e07fc0f4820d015e03c4327805b00be02d417d86a681e304ac26680f1087e23d411f854114cd02be337867b08ca19f2032c02f03b207240fd81e9000204ac0c3818d0332066c0578b090ff627244778065138102be02b802d042200bc0ec81c9030e066c3298199031a07ac5d081ff03d200040958005001e04ec04f8475015e18ac44688890f4e212c032c32300c906e601781b783b206ce0f681c882d70774201813e824b0d640fa85c908ad025e04b83a0805f04ac094896d006200b40178ba1023e021e0f881ab01960804635402f83d2021c01781ab1812032a043c05705d600b2017c08703d200bc5588119804e302a017c057010e05f40f4818300620844016816b005e0e741cf82350392076c0cf812505360bec0588575016500be02b808703d2060c0188211005a05ac1ce839f0392080c100820503b6067c0858a3d02320c3c0928cdb07d60dac1be81b30c6e139c094810f0cb6194431486570c76191c1e381b9005e04140e0412585b60b541798671089e049208cc031005a0c2c1b383e905b600b414d8bc3036618dc27381bd023208b40db86730c5a19a431e821d168906f632e86510c52195c31d8647017207020dbc12911aa020c3128627017218ba0d9c12910f105ae0f483e507ce0ec41d982db05360e8418781c9034e0d9a043c16b02ba021a0b5c1f10046035c1038d02810f05ac043803106ce07cc65381a7881e0814248416b8062015c108802d02520f941f4839f05b60a6c0c3887902d618aa043c03102521b3c0ca808703660bd41788b63034e04a432f86830c62020443c41b382ba0b6a043c1950d9e04a433c8086806306cc0e481e90061021e04381a79262265c1a28976806300b41e683c900620e5c0d38cc283670f8401683c903b632ac01841a787c2069c0ee8caa834f0f840e481a703f604fc2018caa834f04ac0cc819b00760aec0f681ff13961fec4e089a9054e1aa4352847f0d3d00c6018802d0796015c10883a1053607640e481c303f60f8c1ef81a708022f8415e80110279069e1f183df17c204fa01dc1e9007500c601683c9079a330c018819583e6103c24b4031805a330c1e5805704220e845118129130604a44cb802d079e0f2436783cb159a04a4018861d010f04a432f86ab0d06021c43c4031805a0f241e783cd00ae04a40c181e915921874184865f0d7619d434a85b50242139c1168481148a1a64102820904161a343358641042a06dc2b280c700620924495416b80da02c202bc12b00ae0c7c66041258252263a08cc1290d961a6c32286c7018e1204499410f90f2044c49840f188d2118c34840c981922c5447540c986460c6c4da409b83d6080c06b4097873a01ae1d9829a805b01ac016805783b2072a016c05703da00b2042c097165a026a016c211010a1a14016822b04520322016c05703f619b40428685036207f4321812503fe1afc27581c30d1e0844016807d025606940a9856f0d82160c21c82170c99)) (q (ReplayFast.packedGroup 6 0x7cc0e682eb034d1946130863f1585193e164829a81db0d2c07680dc8bcf10bc2f3409385ea024a297c2290a5e033a035c3cf0c9e0e741d0809500d5193e1e7811e88c70134231464d8626192e187825984b230cc1e583b1180e0faa324c35519550bbe1e582ef07d5001e1fe8007152901ee118807a8947101c2514497892e0c120b6c1fd02d9191e21582130b1e0642226c44d17662cba322c311061e0e4c1a483ea81670144089833d152d024e04980b2898f070c263464388222dd2180c30105f6113a320c83b07f220ca31fc333163608f231ec0dd0416125231dc5a9145918e61358169170918de2d0859702f705ec123453b95ea2d5c2b0846716e510a6214853a8c630d5c31846358b8a08222dfc5bf062518ce217835e8c630c4c01285be8c5f0e6c1884125981e049201cc2ff007202ca16cc3cb05b118b602a804d0f810b4e02781ba84fb09f41698ab28c570ee417b83ea8b3b0bec2ce435186a20c4a004c3fb00120fda314c9bb02d225b2313c8630ec118961318c1a8c4704dc551823c8c3b0f2c559460f882219e461983cb07d5037e06c81fd01bd09ce2048a6106ae09cc22043d5879e0f541894441861e11041894607846a2a4a2f3c38b0531174e0b38c028ba3014415d45bf87e209641e58c33061e338464645b183c20ccc30b459d80da02d22c3c23f0b0b295410444f1800621d2273c4e709e102f629480bc8b07105c0f18bb48aff0fe466b457d885607922bdc55910ed15e6217857387220a222b8c391038d15be19f84e48adb0afc54e456b822630ec1124567867a13922a4c54914cd14f629e80e48acb0a8c1404541837a21f229cc2110399147e2168a0a8a13058c27fc1bd0aae1584098c14f029a07840d18187031a2d4409844fd882e158227dc1e1176913e6028838f09c913ce18d8c0481170afc5b3406181162db4030414b89d6052a277c59f0c02185a275c1bd0ac113a6531821289cf29140ea44e5892e0c22231ca670a8a0892122c4630489138619982b689af08340c844bf82c6211a250cb310451125e00185bc891b000c6724485854a112223fc34503a511d630b86010425119612384638006168a22dc1bd0aad112619181ba800300045c8405d8002017221fc001197510f60008c8a8877000445a4439800229ca21bc00115c5105e00088ac87df00042df43ed800231ca1f2c00115210f6e0008c6287b3000451743d78002327a1e8c00119010f360008a6e878f00045ce429780020a5a1e1c00115410f060008a50877f00044aa438180022d021bdc001186d0dd60008a4686e7000425f436b800213ea1b2c00119590d8e000871086bf00042ce431f80023122074c00101d10b7e0008c7885ab000457942bb800213fa15bc00115350a9e00085d28533000452142938002179a144c00109f10a060008292845f0004569422d80022b52114c00109e5089e00084ee844b000452b4221800229ea10bc0010a3d084e0008a5c8413000428441e7800217420f2c00107dd07560008a84800700040014049800201220e9c001149103de00080f6838f00045cc41c584c607060008aee837f08cc52541bd800213f20ddc00114d906e601286c482870ff40a141b784ca107c5d78248836b077420184788363098455241a5854a10da0cbcbe5008d055e207815682a70d9c65540b789ae194c05b84da8277139455c83d3062504ae1bd8381061d04a61ba83bb07d5043e00e80dc8217005c06b40f181e233444ea40f1871a0e444f240cb87e2112205bc327062101660b2812904c22bc45d880b7048e181c2cd8a450752296c09a821518220164065828d1509032e17381bb01930abc2d8856d032d02de578843d176100261fa8009181502be18e8bbb14bd021e0fb802302b501f657a816714fe27ba03dc40907ed019619186b880bb2b5453d81e10a5231f40e44001800200c61088c2b193900b64c38391071e25ea000c031005a0004094805680b707c408e405793320e444be403180ae00041c38a8f053a30bc01881ab05a2061c02d8bb7010e047202dc06d016a07a45e9403180020e1c547805700b62f24208840f00620c4c617802d02520b6c1ec86cf00f60194105807d125e26144ba805d068a197a03ec12900fa0e3c49a407d8252340430e833d12f101ee0f4805680b700c402b8001070e2a3c03e805b16321b3a02dc05700fa01ec02d407d846621bc1fb407b80020e1c5e48a8e80b7015c0008387151e30bc03d81e90062065408e8313005a0b6c013815b0412016a03dc001070e00c402b8a8f005a0f641eb82d1032a07a40328071840a0722032c3870626016e094805a80bb04a4087405b80ba0e3c497898500b621ca02ec129133624d443f805b8226016a018c001070e0a740188a8f07a2015c669820503f2080c02e8bc900ca28f408f835f06c501761bd837900020e1c14e8031151e0f4402b81c9179228f4032811f00ba0d94208828880cb06ac10080ca80bb008c06b405b8caa198c240866480af00b40008387025204ac4b88391071e25a45d3896a80630c445cb8ba4805b0764018802d155a00be0ff81c8805b00c401d81d900020e1c016802f0216015c196805a80af0c4c1db8310805f017401881d900020e1c095802d005e066402b8313039607245cb81ff091a04240c181fb01aa0a74057805f0546) (q (ReplayFast.packedGroup 6 0xb8602a842f188d022e0f0816510160b842a9808a85c3172c52283f104c22b0c20f83330932120c24a883e848f16642d18261048e092457d8c29047a0f1417082ed07520db42e043ad87a21ed21b8c83707fe20f2172c7ff0fa606e43f8415b87e2057c0b4815b00321c9210dc83707e60fc459d87ec819b014c06640e7863207442ff860b180a17c40b182e50b66149c52d85c5018603043048b17075a086c1b880e70a6e186c2d684d107da0aba1aec12b1955082e0078588837306e4105835c86d30ffc41b424386220ffc0e584c10d4108660b281e31135062e030867d0aa614445228169031e27bc18a831b18b60c3c1998ad903160ffc3f086311019062e3ee8631101105ee39983ff0e6d052e19d81e50b76305a0a4c33b10e9048e1aa85be82431aa43ed40f9819a0fe43fb886f0f5d03363fc886f0f6102e641083f9104502360768caa8107048409180f8810311bc235821909a101860308a0d0106230c04689e70586014c00185ab150e08a428e80cd0d56020448e8b4b03462cfc5468a31146d020604188c3011a279c0308a0d00a6000c06686ab19360204356408d811a009c4c4801b0d5a018450680831186014c05c408d87e202344c4811183d20462046c0cd0d5602341b486ac819b01840668a0c81ef10bc5194083810621bc4c4408380c228341f980830d5a308c35580cd854a013c00181bb10ca16ac18a831b12b20c441c38295085e00c45188a388107020c4f38021011902e622d895102c62b7c09a818d039e061c0d181c903c2052a046c86500c22834046895901430c6c1b5408d80c228342df86310666247402a895102c6089c1168a5b0ca5022e5a8813481071a9c040c26300c228342d185991852085a030c60d0d5e0fc4045808313ce2e4c00d836911862f7c3558865057e040411382290a2e147403080810092247431886b48107022c30686af0b32168c1f980831186308c00a86ab10ca040411082270a8e145c04682bf04960ccc0448463070e0a7418982a10c262562046ca8f05360e1c15080f900c6044455d408381ee020c4324089841a30b2041c6af0b32168c0bd825b0116183436082270452145c28e8a410106092c1998089123a005c64d86ab020201840408a3f011a078453c408984521474110853102be044c02480890292028406680e1008d020e30682270a2e08842a3853101161abc2cc82bf04862a3c14d8387054208fc04186ab19362474089856b0172033a041c101010503de045860d07e626245b48865001a1aac11082270202151c28b80f7057e2a3c14d83870542020e07c808300c503de306808b07e6262443282290a3a089c28b8b69001a1aac080806101020124354891c8103068c040818b041a03da045c6af0b321ab436289890116256435986bf13cd1ace43786b31185022e43788c30c1a1abc2cc85a30d6e098c0e2823d05420c5414d808b061d1b1635689510c1a1422361c5570ac2324a360c60d09fe2542306c6af0b32168c1f983f100a2013446186ab1726308c4f386ad04c608ec5ca860c8d7f098c4de823c8d7b0e1c23146bb801a33da35bc9e70d67219401386af07e21acc35acc7b12b11ace31885bf123a0ccc29746af92a2156428186af13121acc64986ac8d670dec46183f3184610e435546af86f621bc46146ad8d5a0fec1ff87908d5b1e541fc87988d572ccc41c83fb10591aa601181f10d351a9e281855912a221bc64989888d4b0c6c1c68bb88d43072434fc1ff08ed08e62d08597111e08e234ec2250006169c263c59915ed11b60e7846d098d1a6e1f88c0a8b630fc401381190b6216fa34cc06d160916760fd8c088a77073c55f853a813b061c2ce809c8d2f0fc40f981188d2b30bc14e82b507d50b4616883ea8a5f044c02880e30a5d11c610884708d2701544414691885e0aea305cb5b0c162b9a32bc8c9119a2304266838f0cad1a3e1038c188d0f0134343447188e20c1a346c0510a811a2e02582208d131d244c8468783260f02342c05503791a0e02981bc8c570e2c184442188ba1082251c39307d5029605284a28b8f126c580861684fb18ac2e3802104f9183e1d88c070c1d19fe02782a507b519f60b4813484fb0f8c13e456b80a215aa314c12d0c5115e602a8578834f07cc0d3466b863a19aa33dc05518e9183e013860e828308cc0a040ed802e03b233bc14519ed147e142851e82e7003c0b942ef87660bba315c37d0c5512461da8ce287a712541e9849086bf0cf41af44e98036003c67b430989d20c2222aca8b08a910fe18d843e8ceb024457e4671881a0d54128435983ea0d643384673994e103c5f6467183920c4c10286608cdf003467a430d881a0d545e585930cde0e4c186466f859a0b1c1f5837f0c8919b62cb85bb160516de1c785b7181919ae5c58608878709841e18cef03c90506008814115522fca334c5990ab2164452081308ca72d4c09a4159804e10440ac46298ca618a43b6465382c605943c944c18982194a269cafb09a62b0a144c04f0511199e0e88ad702ca1c4c2fc4665809e0aea331c261177913ce13084f2805f08140174661839a197e1758492879700141e583cf013d19761cb8ba6836b2c2c0ff81b48cb7125464484908cb3074c0dd82870575037e1ab802501bd18d631a8ad68caf0c740e88b8c80eb30f403a4655994e) (ReplayFast.packedGroup 6 0x156c0e7818d0b2e296c2e181c903961244180816d03f606dc11d82a102b506de12d826b008e05ea0cbc6170bf6181452d850316b6053c3de4177811602041a7834707d6023441b80f9107e0c441f8811902ee0bbc16382f306e216c42fd8a5b0b8a0ffc1cf846d039612445a1417787e2022c08c81e1004e02041a7834707d6023441b883f066618c41ff8bad04b60bfc123849b0b62177420f41598412085c52d81318a0604c207cc08d082a20dc1ff808b010218c418a83af01f206dc42183b7172e0eec0b687cd03a205643ff816516b614944238a5b174e2074146820882b30ffc42181d102b2096c311818d1802113a0acc01b07e209540bb819702b106de04580f9010220dc04681b70936006c18a833307e20aa40dc825504b608f42c885950b96176420f8ad702ca2bfa0dcc333069e18c41d782a900360c541ff83f1049a0edc5cb83bb02da06e45c98c9705da07240f0861708ea17ec64c8cc716262bfa176c41507e2073c56b85f90ab20bf4175cb39026d06e60dc81e10392080429f80468373185c2fd8c2503710aa618a83f1023216c40f085fb198e074443781b98c621eec1e887a4836f023404580f9010218c441b83ff0fc206dc0dc87fc848f1f8404c83ac842310bc10b41b987e204420dbc01b062a0d3c1ff841507e205940f18b1f19b215840c68597047e0a8466d812919cd03e618a80810666022c318883707fe023407c8165031e069c3f0873719e22c7a0d3c08d1626174c39340f9862a022c318808d01f21f8c39c84f50f9903e60458631062a20dc1ff808d01f2023404581950b62180c2fd85970b8a2b5c0e88c4b0e4902060458631106e0ffc04685bf061e009c00d8315005e02043fe87ff032b337c39440818116006c41b83ff011a02040c7c8430e720486135853b031d02060468415025a022c013801b030220dc1ff808101f31f8439b84f50f950206046816509361bac24d81650ba61bcc378872703c62c7c1a183390ac2156c2af8a410b2e18040ea823f01021222073c2c7042103865c18cd8819b1ef427a8728817307d40dc409186320cfc24b408b825a022c04880e10172315c0308319019a0fe409084c9067a179415f829305be317c40a40cd80c20c643548461028e10143ee8a810e1e16d42de8733148a000c0ba80cd03e6205c320856d18bd0386073809101160da407088270d521f84463836081c3039c0708091011603e437f86fd105207cc34d81c90032073c397867d14b61564123820881f3098420a83190e1a1aa43f181f30d36072400c81cf0329039e070809101162024407880507fe07cc406869b03920c6400c81cf031e1caa070c09101160384404880507fe1aa440687d509360c6419f8b230b6a16cc2fe8a5b091607840db40e18122022c1b4826101ce29c435487d9093609843868345098603842cf872f0c0200640d3848a81cf098441386a906761f84269835f06ea21c4150828d070e0a7440d4091811602441b480f900c220e4406884304c21aa43f083450552134c55285570bbe0a8418a830f06220f241b383e902560ddc0ad815f02d2039c0bd415b826a04cc20e81cf031a114c0e58491089d03e6048808b01f2203c41d83f91066098415487090e0e0794123886f06f61eda07cc08b01f2056a154c5a10b2e18fc124415b8d521f7a07cc0f907f220bc045849b05520d141308ac3154a166c2cf83230b86180420f861703c2056a154c49b01161bec37c82a9188e000c0de8605044e155c0db81e10c2e1224199834306720c3c18a81bb010329542e2846b047a0eac25a82670a02186c04042a980a221bc3d441b78d36072400c81cf0cfa1caa0d3c1e10d3503e61b4808b028e04b440484050d5210543ee8345034e1ccc31085a306f603e20d3c6a90fba0d141b4812d080a10540a3817503c20f4407c40e7808e21bc05840e182d206da048c08b03e6329c0e6809101c20d4429c80e6832b1f6c0c7872681cf022c27181a681c30c2c17581948123022c32a831081170244045808d0ff20ffc3fe80e10fea039c3f8421185620a6a073c7fd07e21ef4191866303a216442ca8a450bb232dc23787ff09322b0c199830f091e337401884e281c31fc41308319115e0aa42cc85950fa614b453180e7002e1ef40e88c3f15ce03043ff833301c20d02073c7f104c20c6415487d3082a04b4394818104fe05a460186e103ea1ffa048c08d0116024440482dd07fe20340b2855b14b62d6c3df40918116023416e855b0b86296c2b085970a0605941b48261026a08f420e841f09da119c3828247042d023641b83f9105d022e04588b3106e07840e481cf00c211841f883f9100e039c048830f062a081463384950e6220cc0f1808d0fb502461fc836d1066078c3ed835306960ccc0f081c907f2201c0e782ed18ce2a94398825b002e05b4100809b008e303c10880ab012201541f58815172e0a6a176c3f905d90db60f081c9040a0fc429c865a85db0c8c3e242118376074c32c82a1057e0a6c40a40e787f2201c0f081c9039e073403083f101720c64633873105da0ea4102836d07a6039c3ed80770bca0a84108883507da0e7414e881481cf031407343a983c201840e481cf0632319c39882ed07e2081424a836d9066078c073c0e70f890bb61f88333067a0cec3ed8833002e18f2045c08b0ff5))))) (q (q (q (ReplayFast.packedGroup 6 0x17a426e415b816a026209ac40915c904862048606821b0d542f44107961e0ecc14f40f9864603ce622820881cb16ac263408181020c3a070cabd17ad03361cb84a281730ad415883ea8147161411d408d8646161a045c51f18ee282a033c3d5023900f601e80b4808b0114019843100ce076c20282050402304c13b8cce810b01443d340678036082a022c1cb041a07240f0803308620fcc051808b017201140668067174e061c1c3818d011a03840428aa709d21ed4406854303da0d1442140e188060682046c7e101c20fec66c87da80cf028c0458045011a019a070c7e108061f42046c033054610ac02a857280cf07240f0881b07f6100c40a80e10fd1011605c81cb041a00cc323838706260ccc2be85a1014610ac26684b30392022c0f081d51482019c125814f02be2e9c1888b2b01aa10c405b83f3011a0394401801b049a01140b6800f154e29aa072c6d501e61b72033c033057e2a3c0468818808b006c0b6804500ce011a066c1eb0391031e0b28158810b02e405181cb041a07240f081eb006610c41f987e1018e02143da40c787a231440e340b98146072c1068033085602e406381e50b76231c60640c7806610ac413808d099a191c40981e7070e0a742ea81870542111205cc40308c2022c0e481e1006610ac05c8b070fd603060b2855c8173072c10681c9006610ac1c782a703ce0c5430a84bd09961a7a045c0330856022c05c87f5071e0a9c18d87bc8173022c06087f10036072c10681c90b7e33841a781fb051a0fac05c87fd064e090a060c08b039608340e48033085602e43fe83fb08061fdc3f380c10fea090c18a8b3c810b0054525808500cf019c0c340c182960d7c3ff81f50fa502e6019808d0c8e1fcc1c3838f174e1fd2051c0a301161fea051c1c903460784019842b02a102361c88646811700640f4869a806700cc10d4081804e183a03fc1e3068a13bc5614035866606c2019c08b011a20dc1ff803500661a5c3fe813500fe209c091835500360c3c0bd8315189501fe1ff80b90fc21a5c3fe81070b7a0594181816d03da072419688c704021b8c58686d08067022c046803501721a5c12080e5006602043ec812306aa006c1878727062a0482019c08b011a20dc01a80e507fe03340b28033021a006c09180f90036048c066813502ca0fc42a98557148214ac16e81e10392073c3e1832d06462ef4060816d0402096c063828d04aa011c33a86d88067041c2f0813502ca09ac625841d10a2154c52d8511148200cc5ae822700fe028a086c0e5019a05941f8872f06aa04342a98a4105ba078463481c8821b2d6c39241078ab2140c43d40cd8d2e1fd4091835500360c3c18a80cc81cb039418c8697020e0c1c1c3810d026a312c11f82a1053a1cb416f843c826b16442cc8a410ab221ea086c3190d2e041c18383870be20ccc1f8872904d605a462583730b22165c2e581e5083e0a4424c87f3151e00c42c941078b6a16cc5208a5b14aa21ec625872881cb1a5c1f8801b0cda155c2b085f703ca21ec57f8319198e2c5c2d98307096e11c4400408188fa1f4c0fa82e4806b20dc1ff808d01160fc40ad803502ca020442187fd0d5204643f081e1067e231c5918c050b6a10642fa4081811a00d40b2816902b6022c1f880810e721ca424d80270d52046439381e1067e19b4301848a8103006c04083f1063219b424d85f70c0611bc0e781d103921ef40f086a90c2e0cfc3dd408187e21ffc3e681d115c216cc4378b030f6e0dec2cc403582b6023404583f1006a006c1b880810f9a2d6c33685568103006c1f8866d07e2155c2ef8603026a2d4c2e3403582b620dc1ff808d0102210c39b826b021a1ff4083849d02ee03140c781e10392073c09a86390316154c2888a410b9600cc01a8b5d083a0ba407284290b01063e1358af5166a226c2b0855b042a144c60d81d7006a14f42bb4177906e0ffc3fe87e1163e10dc2b0410d87fe1aa43f085070f95041e5ab841f03c217842bd81c88103056c040883707fe023420a808b025a0fc418c81770d5200940c0818f0936300c0ca86f30cce065c5ff834d0dd20ca41d283e707720ec41de83bb05061b9c37686d30dde1b94083821f04ce09a42a7810d0b5e0e24157419784ae2fa467f8c070dd1063e0c787fe82ef056c04681770fc61ce43a287cc82ef0c64046808b07e2300c393833f060a069c2da81950b9617f4013811903c2171a0adc081104903e65ad87c2810302340458837010203e441f8311069e0d1c1f8815b02be05a40b2819703c20464394828d07d60e641c98176832f0d3c1a3833307fe065c1f583990726091c0bb4197869e0d1c199863107fe065c1cd81b7051a1cdc10c8616851b0fc400d827104aa0bd40b68046836f0f9c3f987d70e5a0f4413887ab18a62eb20cbc3e701ce0e7a0adc08b011a20dc04080f9107e0c4419983ff02b60e541c981b7032e091e31882470fae0f4443787aa848f06e442285b104330d9430241b986ca08420cbc08d106e020407c883f0622056c1ca8393036e0ccc1ff8177032e053c422881b0a0608420dbc08b0c620fc40f0811902ee078c3f287d7085e05620bbc80105c21fca0adc83f02ee056c3fd808b0c62078c3ef415b82ee022c040834f068e0fac046883701f220fc18883330c620ffc0cb87e10ffa2c7c10c8b350ac2) (ReplayFast.packedGroup 6 0xe5c1b6400180c20004452407b81161742000c08100f6018416e8031000204340408c9916fa0a440d3410d8002018404082170412140c2e2810d03c2072458581cf034e25244a18cb711b50436086808100c228144a38af5034e0abc3c0400180c204340f18001010200c4086808b177e07741b98266800308c410b81e50a06281457a87810002006c2828818823f08c43ad8b4f0fad043603081111351020608f8081021a0944465411f821a21e4040810d046204941838c2d174e047c106838710ce09a445c840905b22b944608647119108fe11f8abd15b90c1e086827380622332134c1e3028e09ca092c10d0222222a086c269021a02041388997024a24c2138cc2d06ea2e9a134c269021a09c408f893084e301441838113066606f411083130ac2151c1c38add16e203f2134c10d12da04342088c39086224c2086c081046209c4204810d04d20b646168ba715ca08341c384090462071c18683bb0c8e257a186c95d12ca10cc46f4271822202046168ba7023e08341c382c7038e09c2163c1c7127909ce1908cd8823f0204012811f19ed0206030897d058e0d5c040806104e622944d48a0502ca303c53e805106710b1e030897d00c20b1c16ec8a505ba103450a42dd86f61664018845b06aa2852163c061114a0b1c030830d081200c416e89371932031c4a142dd80a206f42b082dd13510c3603082310062251c02881bd0576158404589a915260b760f182dd14090b1e03088a50102009c2088c0b03c20ccc03083d1128d0576208800502ba2f7a08fcba7072e0e4c002811e84e31a344a9411f86ae047c09580cd086a004c163827084a310341aa8c1d061a0c3c1cb829b04a22c9c55b415d82ba0afc229404987a21844024433187ce336c5bd42678626099c187411b9752046c18942d984621024549406180620154030846b05750b4e5858403016e33f2030c03100c10966095833080c3018421e814705fa147c0d6844e834f0d5c012830f1956336c1be81a704a502962c2823c80c300c41428061081a09640308c1d081a0a1416c835501490186030846b07c90186030848281bf1a744ad406180c210f4607835d01be11b44988357004a2df41878387062a014c22240df81be0a14169435d88e20842030c35d04621184204841500c1116e220845a890b11cc1f2435d86ba120e17e8473885e28ea237cc9905750d761ae821186ca08444cc435d887a11bc1428c0f08e20b4c1ab802506ba0362238c1e306ca0844341856105ba28ca169cc9909ee056417281650fb60b4c3ae446f8462102417e8a930a3d018617e842d00c20fda236c42f133111ae21788cc887b10f4088c4110221119e04582ba887b00c421e445b861e2d9412844458532082415f8a5516f2094a21ec445050a10f2229c1a30091048e09183f6889f066c0c34445877a0aea21ec0530d2510de28b82268863009c0408c0b066610a60f083d085ff013c24241a187e20682094c3df025100f617f803c8233104408c427d86fa09f2212c66106250f261e4861c883f101c3034419846a002a1e9c231178d0f16217867a85a3103c1684087881e021a12ac34704a90ef621789cc87772a4c4ab4129876a04a418843b992a61e4c116891486ef044c1bb427184e2094a1dbc81518461dfa1d7c9db0cde20621d6c9df0f0a19bc40e425588120d3c12a41bb809e000c2d582a5052a2c840dd43a980062e1a1d2c263000612342cc8333163632fa1cdc4eb163d0e6634e879a85b30d5460e8649061e0fa416c8b26872b058c5ad4377868a078c29a4375841a0e1c0e3437386660c1a1b8c38d052d0b4e1188b4e815f0744057413580aa01445fd4121854a0c6c169410d846604d4090810c86db09d455b4369926205a43b24367972a11921b0c2630c6d0d4e2048b9280db01b42e7414986f605221a8c2630c6e1b0a1a6c04d00a21eba1a1c345060d0b360018cc4849f0e6c1a18a8f185e093c16689e886870d1c2c5434180a206ea19cc1e109410ca600d86ba821b18bc5e5839b183a0432185c04d0a8105a600b86ba821b05a41dd810d09890c1e0f183d08597081432d40d5958e0b2c05a80d5176d0b4601182d085130a9414442ed885e179c0f282bf0b760bb433c4305885a1592143c261188e119414381c0860307cc29c42fd80a60aea054c0a9013109be2fa81d484ab0fac1378254850707d432d425986aa0c4c1878441165209643388b2707c6006c14140438c3e010a17bc15f08490bd619d84e485d310bc17442ef824e0bb61998b3685d30cec315418595f20612172c2a505122c8454f42e1839e0dba12bc31906d50956010825504ad037615281ba81af035c5ed80dc85bf03740af8ca285a307cc60542c983b6072a068c33f03c603445418b1e856b0ccc09342af801e17aa154c26314e10a4620181dd1616072c67d8bbf09810a362c2873c84f708d45e64255843e0952134c357004a192c5be426799ba2ca203dc3fd00f5091e1fd807a847710bc1c58288843f0d1c629411f823e0362077c12b01dd08662288219089d086e3228397062108661fc8bb284170b2416841d786fa0ddc18740818626104404041b79296250c24d8948834f0b645be41a189b611ca0cbc02104a5065617b827a831f004467b418b87d632c4322417b95d22bac14d417792922514266894c82d3)) (q (ReplayFast.packedGroup 6 0x8461c7804d05e906de026822082332cbc15c819d043101fe4b6803110aa262c03f83ff089a04643f6407f8062262c4ca807f1332260c130884880ff00c442a8ba707260e1c616899500fe0d64106893111ca118c19181c70fda1ae443c82b9173e1d9203fc995174e0e1c616820d132e239403f846306461fb42e98368834b2ad42c34181965e0ae4286819d02ff124410c4177871e0c7a0adc1e50b760cf42f784e6824707b40d040d5841a1af2069c97d131603544bb80d300560d7c0f28369082e1fb2069c0d30ec9047e18d80a481ab25f44bb898301aa25b208cc04d16b103be0268101185a2e9c112820d070e328206ac0d50466262c13080ef0d7604643f640ef93160984005818104fe1d940b380ef12622e8c0ea40ef8eca031447280ef0bad02e610580b90535046602680aa81bf1334109858f185a2dbc5d340d581aa262c43c80d984c2014405540d5802a03543b180bb84c602ea06ac01501a6189c05d40d384ca02ee31b81e48157089c2468a550c7d02a6217879e813305fc1b54069808a311a032c04f188d018618d83ec80bf0c641d4405d81422492022c42f145900060008021008a0d5c187805f059e2c3c02e827d04a5017e022835701310176022835700020084167829f00c22c3a02dc2a3188501160008021046201142068122808b0004010823100b61024326834f04aa0f9c549805f008a2aac1fe80ba808b017c018823100b61024549824f01160114055805d0f0a26b427b897e80bb016c00080210812017c055824f04622a4c02280310116015403280df00aa0004010864d0666089c34e83990502143c4c9891f02c62f4411b805c80cb15944e2405f800208c402d84091526093c02282410056108c02f897f12160eb4507804d02022b44112405f80b6093c000866f0462102454980450062022c02a81bb0d3a20ea02dc05b015201a4018805f008a1214032405b815201a404c805f008a0004010823101aa2aac02d80d281ab00c416e896f04b223cc4df828f139d02a60008021083201a402f80450cde003c054897f1432242c53a881c815300c424240658f0a28244a58a1900ca242a02fc0010042036402f80990832035400980a907ce0c9c094810983b61a8206ac03100f9034e4df89ad0ee219fc3ff405f81b201140008231048200ac33782af01320b741a7805f01a60eb44bf830b1411034e02a803108e606f40dd85570ac220cc43d87ee80bf00c44d6896f11e61ffc12c89d300aa0a941c883c5034a169418a85170622293c526839f138a063426a8bab16a901160008021046201145558069154e02641a780d3046200040108045155604240348099069e0d1c199803100fa12c419883eb02522e5c5ee808b00be047c08c817711b606dc08086d680bf0004018806901320d3c1a38231008a017c03e833107d62e5c0948bdd01162a9c0f180d50f0215740b38a0481ab0004018806901320d3c1a38231008a01f419883eb172e04a45ee808b06662a9c02a8001004208c40228aab00be078c0dd8291045a035208fc1bb02331f6c3dd87e1043e0c8c5a9863481ab1f1423a87ca80bf00040108231008a2aac0348aa701320d1c1a7805b00be034e20483fd01a5017e018825900fa0cc41f5812903ca2e5c5ee8597023e26943b3805f17ad016e1a7800104622a9c0108aab082206ac08c80d500b6027a08fc1bb0ff5034e12a83e7167602ee0ad824d005e108205ac0d3044101f60ee8bbf05a501160008231006201a404c833300fa1024549808b016a0844022897d09ee1e02022c031011619bc05d8981008a24b205dc02b0176085c28d8045023e251446d804d158101160f28277081209bc20b804481772534508881f121a078c0268193179e08bc05d83c0842300c41188409152601a404583e4816b01a404c807d016a02ac4d440b58462102454980ab00aa00040108305138102ae204800110d2046204cc001004210640188313061e0ec4220839f04a60f545a483c880fb01a41998099015601f44be8031042101f60348031016a01f464c84f70eb501f60f18781140a01f448340b580aa1a4405a8c9909ee1d7a05ac05503c60e6c0b283b8815701a40188099015609d41f2897c815700040348241015602d44a341a183b6072205ac3af140a05942c140ab80aa1a44000866f0062258c02a839b02ca03dc0dd8834813301a401882dd013225a40dc8970813301a416e89a900d200c416e825918c101a6000802108320b3c14d8a8f03420e5c04c806905f602ac05a42dd98e2000210fc7db08ea1f82054c00100420d1c1a7821f01520faa148c73708ea1cc207cc1d101f103860708af484df085c28181e3163e0bdc13740ab800200841678b0f053e041c1cb82bd0156026213ac46d12f906860008021059e068212cc3bd135109464e0842b1399093e1a9800083430a6c14f8b2f05620e5c066815b068e32d206cc0011726000401082cf053e041c14d824f072e026417d80cd068e0c9412982750706056c59781a081030a942bc40018002303c040825106ae00945be80d9061e0a441c9825884a30004040811105ba215c6168ba7041a0e1c12884630f650b760408111000230b45d3820d070e09440e382d98fbe118c46e426990ba118c3dc42518332173a0d3c1dd06dd049602682ba821b105c3dc406184a6) (q (ReplayFast.packedGroup 6 0x1d02034c001112200c40dc889c80bf0124038800900f6017c0008235174e0e4c1cb81e9039206840e784d9060a232c03480870542166c14d8a5b05b60bcc175407b80920024038805f049207942d0807b04f6021c11088bc810f2a745ca806880f701c4024824903ce18540048ba7185a0e1c106807b11a623140c888ce80f700245d38387009209240f285a1153a0afc14d82a100d2102c562807b118208bc464407b81fe0432034c34500d101c6647800880d3134c45c405f80022262025c3e3057901260048c0f0096012402f803102fa251c64c820e80bf00240258c8f0002008c5d38c2d12c60e1c106838103ca10ac4ab8cb305b1012e024800900be012c0f981cd041a329c0e7809f00a2071c1bd8847070e16640af831102ae0c540d18cbf077e1e0202fc04b00be0124018837b0b5628ec18f8a1480bf0124004834500be0a14161858d0b3e14c400082d7018a046c09d8113114e1b7c0f084810392081436d405f80920024025834500a20dec1e883a5068e07843c081751409012e13880088093002400081f100620124004800113ea10bc029800106ca15c4072820d037627b4565880a80930124004800103e10126004800104e2276a004c009116201240298031001201a2024c009009227fa004c00900be012c038803100f60bd404382d110cd021e030885a80f70ba4466407180960d8c02f404b80be002402480311156012c43082d111520cc40a5404b80be0024024804b1152027c3a0870b109d012e00480490062012a02fc00906a9012e198827d109d0026004805f0be6012402582d1060232641b8404b8012017c025803108e60dc202fc0090092017c168809f060201c43ad8c99010d01c6024800900be0c040f981cd041a02cc50b405f80be012e004804900620cec27c82b7142d0026004804b00e227cc168894080e3009c3398411060e2582025c0090092012c03889f303e6073410680f1038d01c618089f280bf012450a404b809200c40138673062d00260048411009201440f8826d0ade14e466a400980120064024804b00be0e8c4a0405f80320124018805f065e32641f7405f809200641d1894680970cfc0258031199a0aec14980530389012e11880310096014c176809108ce2d5451c404b846215d4018833f0032012c0458b5509f2017c50d404b85760a4c025831b0f810026004804900620bf4018804906a601442374009867e01c400484110221002603d8071009205e40aa826d0011055616e809102aa15ba136c33f085105e619f842902f2190a03dc07100f601242e88ccd04622d54028826c80f701c4024807a838b0c6c47b411189f227d2038c33f085214e2024c049116201c40248023129d01c60248111038a00c40388a2a838b0d14028837b07a2071444381e10f1605d45104111809204444f142f591a60b4443540498062012417a807111960cec466824102960e3c186856710ce2bb41ae42f5806201c4018804906f601441af85bd05ea309c491435f871e052451d435d917213cc42b404980920b2e0f981c9081e0c04165404980920d560888898809300c4088804903e3008c4a04049809205744fc828106362402024c33f00a2139424b838f0636240c208802700920afc5ef407183e6103c038865a804731ac0f8802306a90d5e31d8357024a1eb21abc0510c760aea1aac20301ad0bf64fa89db19960bf218bc05114761a4450a426d867e15bc1148003037a125c2e585fd0aae085c136842f097228142438a1284db0e9c50b8a330e461e7c51c838910a2126c18b826d09bd0d4e0138411060f07c4183434f8856258a1a3c5990b46194219cc2f7106d0cc623588a484a70cf42784249919a10ac460420f8586094a043c26303ca1684289820f0492251c1998086848b0dec66241c584c607145ca8244864f098c3c3432184c21e5218fc2c3150d0c3621588c1196631fa185c04d0f590c1e34780d6860b102c54942ed80a60bb217dc44d07fe060217bc42b10810b7e215879e80bf014402f42dd80a6276a169c00112ed0a8e29085568533013414bc26306ce071214ac61503210a4602289fe851f01fc4ba415593ba0e2c4fb401f8356007c0f48c0902a902d61a2847f15b602d2020c0a7001a0102141c26104c61dfa01fc03f06210a061bd8c5c82bb009c0ae8cf684fb0c6c1ec427787220a542a58a6684df0084167829f0792025a02bc03104de09dc13a897d00ae21e213bc8e510f201fc5d38c2d070e083423181c700a21fb41d2836884df2394137827512fa01fc11a81bb0fda308c10f876484df01fc11a8ba7185a0e1c10684630fda308c13b826f0ec909de0c08219974e0e5c1c982190171015e02b829684df215410f42658566193a12ac23514a5094e02982b718a20a6203fc03100fe25f44c1899904ea0e2c1b1893107ae093c4ca407f930609041198285006226641298997185a08341c7825500fe15fc2b4898f0c8e265212ac50b05a221e40e3893084a7094c15f8983067633e45a6425390be260a127c1eb0341093604b8a8e845f191c56780e8845b138c249422184c207da10fc26303ef07545228249163a029208ec1a3057e001204fc0190ce5021e01181f705be021a002c0050796047404f40d3880e129c141407f92ee25f403f80d284330ffc19281db095a11e20c0c1811595) (ReplayFast.packedGroup 6 0x11742524111853a2fd414d40f3866e0a72053cb5f032d024e59f81190572143459783b5178232140538092814b2d1c6424085809a0212021c031112e085c2ac81e50b7624242c380a5181a0a8412d8327008622aa070c349031503764888a29072a1e2a06cc16304c619a411e8315061e0ccc2b1862103c2166c65e81c8817305941a38559026102d60b28653018102ae05c83930d2902460f181bd012202d204fc0270045023e25f8b530941017e2158a3a801f003c02f4087840e04fa008c1410021009e018802703ba2efc03ec1dd1616100c67d85230369009e013807183b22efa013c027010e04a403e808f06ae01c40708439000600cc028842b0f71023e1fe83f307e22a9c5c9808f013e0ce40ae804d052e30d406c409f8412079452a85bb190e02aa043c087004e04a403e809f06ae01c406e80e18b7a16646748cc5190e2344215892681bb10e419c4071912e3164038409f80fa04a401380b3011e02cc04f833902ba0134001829701b333a416f88d0813f08240f28a550b76321c0558cd7082e027a047c63b03ca105c09d407d8252009c045808f03ca0aec09288c7051601f2047c0d9042e049404740d9827a055448789fd05fe289a047c36510250046008808f17e62cbc67a8cb8815702ac47f88f90e9e09ac5bb40ab83ca0f0c1b08752813f1f2c3df872505521f32043c1d917b101f6409881f103605dc3e04035899a10ac0794027806204a40008027006a0abc03e89f711fe203404380ef13b9021e21781ba80fb000411a800f149604a403e80871206213404088f7185a2e9c532820d070e071c46c40878002021c07783230002224434583c70a52276462a81cf177d021e19182a5068215e444e407d90221ea402882bb085e10ac4018677101100d6000802700fa00d404f80870e9e23fc47c8b0b03ba07845df80e1055a23ea043c09f010e03bc000877313ba275c585841702ce13ea043c04d00020a94043800307b616ac1e289ea810f00043bd8779085e021a04fc12900021cac4068807161607740f08bbf19e602dc18a847a806b00041fe803511fe07742ce809e806b00d4077800113b600d40268001054a000c11285ab0a320f1453489f7031a2c2c0fd816a810f069c13b4035825200d203ec129000223f40008323006a03bc02680dd13c2332c15d40358002202a013c031006a04a411a80ab004e003c52582af00fa216406c891680fb01f40be80ef0872098413385a3140e263445d407d906203643da4027815600d4013807d02521f2c0438916804f01f4013817d04c60c82013c1290e6e20c401383470226068c28a837b03c2287c3da81c90fc2095409c81868157050c01a811102ea248427e80aa82eb04a43e4411182520ff401a81110b3a03bc41e81dd013f05ac0cd809e822300d4088817502fa105c131856101561e0a0bac1291031044601a812900aa30d40de85a30b5615840558267107a0ccc1528621078a1e82055c3fd161607740f08a3f0346113c04fc4ab17dd00d601880ab0286003c0948035013e30b45d38677041a0e1c08880871232191c48941118f9e191c3e3409f825202ac00782351496050c0ba803503221f0201ac0ab028608d40078a4b025200d46168ba701de19dc532820d070e027c13083470c6e0dec30c87b900fe1ec204fc7af038e1f6a01ac323025208d4055800f149611840a1817504ce04d4088803508920f1c04382a11406027c5ee417588c20a14133833302ea07140bc82a5058615e4578891882eb015419181a501ba06c441a414383b2050a055c031025202ac3e4804d074a1d52055c12902ea02ac0c7817d01de0a0a0c7c323025205d40558461006a2e9c1c9819f0e6a1cf42e68591057e291414d862106660c3c66d8be1057a117c2dc403584ce00d440a40ab80620a1423080ab04ce0ccc0e282a50af2063a0e2c7c50c661f3a0bac129006205d40f4803107fa1d5449289070b3a0d842be81c5123507a609481e902fa03bc131878083d300c41fe87350b3a0a3419c81c5833607020bac0ab0f920a942bc89248157015419181a5015603740ba41c183b204fa0d2c42f18d906460438904831f021c48c417d809a06dc24685290666030e080830f06260c541c380c305c2118a094c01103b204a20bcc85d10a618cc427409f813e136201fcc3d007d054e000815282eb098c39d415d8aa227d20abc34f12ad0556415842b104504f6216842b140104ee39780bb100904a60cc8c4d0279046e225845f05f20f9c26c8bdc821b0a9411d4027804e2dfa047c10d031e2cbc0478bf28227009c57a41118f56021c450410d965e2fcc5fb850c81ff014418540e5809a31b2059c00104dd010600a8040813f0f9c094401f803e0022048c56115f1021e21c834680ff2e9c616838709ad006643c8019130600c44cc88e500f70c6c1404071834a0a9a02fc01719ed01265ca81c0804f140c1a340198002008a004c027003200241698982804f002402b401980120064181807f0ce6009c4bb40198606002443c800900ae25dc00489830092104400c800900be25f41f78069806209d202fc00902ba0d4c49840498012015c4bb802708220c1c00487651262265c4c1833f0a5e2392011c05712ed002616580490012008c43340098012017c024806900620cc411a821705760d9409a8575043e)))) (q (q (ReplayFast.packedGroup 6 0x9602e855b044e00940a640b1802a01741358c1b0ab6089c5bf802599060092034c02700d102a602a8086804b01545fe401380ba004c33b80310112004c0128cf68027017401880530126005401580a9000202cc009802711de0214057c43b136502a6018805d00e20222048c7fb08c623ba044c05d00a6024c044408b804e022a044c0890117008c043805d00a6024c045804d1015022e00a835100ad0226044801480a70174029801e8113268414c87fa810f142400a40838406021a03dc0e700bb00c402e805f8076007a02ec25100f6005402e805f0d8600c401581bd00a20924059815c80f7005402e835100bf009c0188854800f001c004405d8062022a02cc16513f5014e0cd8401030e06243518171027e077c08d4015802a00c42ce8053007609440cd8401038100560138014809f2e9c0588017019901165d380cd01c212a40f68424807305fc0c440178b3a075c0958046802b01740228017002a00c402782490b5209c40278045085601742d4800113da1e5c00a80310492005c0ab81690072246a027c05d003e005c049804f0f16016439a404f802a007c00b809300a6017400c804f00be00044058001185a2e9c10683870121017e63f89e300be018e2a08a2080bf2094119840916aa28a453a8910809f005400c8017003e014c02e809300be013c4428a21104a15fc5158343129e244453a824f1451013e00a8017003e0174049805f009e00e600a801900a631fc00b803904be09741128545185a2e9c27f820d070e058423180fb01fa020c3818103020a045408b854c809f005400c8017003e014c02e809300be221448a841f12460d0c46e8c0f009d017e45887b3185a2e9c106838708c6215a02ec017002a007c018805d0492024c63f843b10ad017600b8051087601440298045002e005400c801f0a821d54028838f09ca0ccc21582331236245404981270f9223f4108824518dd011600b801500622334028805d13ea0004022405d806200544668051002e006402e8a3500be18ec1388925086e00c43cf834f02d22b0417b405f8062017451a8015119a014402980170032094c0a48541069e017c0698a3280bb00c400a88cd00a2007c00b8093008a00c44208c2d174e03544924053803e005c0188251139a024c3fd88ef00a626cc18d80890b6d014e0188251012603bc3fd404f81d607ac0854045945a10ec49240178062013c64c80150662005c029842f003e096400c805d13ea0b0c1bb84730062022c143836301ee107c022405d8062013c64c80150662005c029842f01160004148838d0ade095c23983d31471013e0188017085e013c4fa800100ba0a42027c031003e0054198801700a6096400c804f0a8204c2027c031002a005c19884e10062005c217892500620054198801700a610bc05480d3056e089c239833b0a4e011411a80c3192a210200bc9070062007c12c80150662006400b8c990062022c028807b052200040198541009d005e38e871f002a241c01883310152031400b805100f6089c11482250522145c2938a450a8a08d400083590a0a00cc50a881902fa0404061833303a60b141608335015e0c5411b831100c60e1c5ea40af820201441138527068202fc1558aae80f700c403d8a16809f0d0c502841f142900ce66589e0802b007c018804f002a1e7c16f87650eda1e5c049873501661ddc019878b00b330b45d3820d070e118c3aa4033809a06f4108887d0f3a15fc3c94015809e007c0198015000230b45d38023041a0e1c02c809188c623f202ccba7070e30b4106865d037e118c5d3803111de249405c842b009a245448d857f0156248c07688dd082e078c1a28561147e04740e940158066013c0df82331846007c018803d0046005438b88ef124a244447e842b00b2246c48a857f0422248a00ac031009e06fc1198c23007a00cc00f80151366268418d849f19d20afc29684c9127a093c61889c8802b013c01980af006206fc1198c23007a28b431d89e30856005201ec107059e0a7c0b7839d032e0f3c01e8c1e802b1c8400a8059144215fc515804d14ea0244514824f129d02be027831b19d210e4019c04f0466308c00f80310f921fec3f680af006604cc4124033834600c419c82f7006630b45d3865d04322b140c180ab107a067c0768323175611443ef857f054208fc41f41338f921fb417b870110820c6c24f85db071e0afc40584c900b229dc3ef882f01a620fa057c0310466308c19c82f70f9221040df8187031a02bc412831b093e176c1c782bf101619ac264883d049e1f7a057c187031a1c040008ba70cba086440580ab107a01640768609105e1f7c00285530afe0afc5228a9d107d013e0278031195d013e00f8031009e10bc054801504b209d404580af103200340ce8072815f10bc018813313b60004148831b071e16dc057820d0592284a099c031009a29d45098123049e04cc50a404f8152007c018825904ea285c02780a10521013e0188a170116005411a8001184627d405c88411466013c2f6841f147228ec127813381223262076c1eb01d904c607b8a04815300c4054878080b309840b288870c6e156428185df110204cc5ae814f0836107402c8215035e088c1718454824b07443448b5b096e1552089c02700ad0126118840916a900e60248464806f02b401c803707d6) (ReplayFast.packedGroup 6 0x3e01b8a55006a16ec643800f12da009418c89c9049e239c05688d6801f008400788e7063604a43f88031139a0e3c2db8bb9041a310403e400f8062273400783fd19ae00d42cb85bb190e0344479400f810a02ec0568769001e24e2042c261014602ec01a823906322724157874c804304b4010407d8fe20ab44cf4075813a0a6a02dc2cf053e2c3c1c382a100ea02f412d8a63014d0086118807d12da2a9c01089a9006202ca010c02104622aac04287bd06361a94150805b17ba3104265820d184200c44004085824223ba03ec0190b9e066c0cc8085135202640ee8c9d00f902160428031059a01f44e4409592ea009c4ce404b859e012c14f406b812a01ac54740ef8ea202343c640d98196232204bc33d071e0362025c29b012e0ecc02540ed80aa013440140eb80a2004a05aca4500d1004600880b481d3004433240c78022031a073c011087d039600880f880cb0044032408d8022023205dc0110175038e008820e81c300440fb40df8022087a06cc0110611035e00882e481ab00440ac40d18022052a067c0110b0d032e0088896818b004454440c380220b52060c011153d02fe00882a6817b004410940b18022079a057c011097901060208c9480e700340c38073035902b6008815a8147004408f409f8022085a044c04d0025002e006800b00830fcc5b0804080f7015c4b34043802231b2020c07b008202240ed80310032010c051404180f607240f081ff0082027c054c187034602960088150814708d4119889f0025027e0088031003208cc11a83f3033a2fbc021889f18d9010e11a832d04660e84118804301e2133c3584043802208cc1f28042811f0044623407b8116006403d888b00220144623408b81120724020c1fd03f60102044c2030402010203dc3f307ea05cc00f40758022028a034c01103a9013e04280128093296c01bc011041100d600881e4804b00446484015802213da004c01101c9001e0128235002a001c203800911920fec5aa808a801300540038009083e2302004c0690022005420a888b0092009c0e581c9003208340f08009099a00d410481e703aa15742f186151482058409784bb147e03a4221822b05ce06a41ee4009804e00640038001002a009444e800911562e9c1a883870e9600dc03d400980aa1a72003c025119a013c00a80070012022403a88c90722191c106804903950226008804f002a001c004888b004e00640ea8a41046a0b9446588c10f662cfc64a81a315ba219a027c8a50112023c02788c0811f0044452827300ea037c4644089914a00441398075119200540038009185a2e9c04981e7041a0e1c14a88c0809f005403a800707f208d41fb8c2d174e013c24884590562032a004cbf1001101d604488a5002201d410481e714aa169c02a8af71181022e05b8086811301d400a83fb185a2e9c260808799fa068203dc02504d101d600a8069000e01d42ce8093009e09e422c84ab084d01d60348013190a04d2003c00700ea222a003c007002901d60088027003213dc3a34015802a222c034c03b001100560088001004e006400a80c7112900560088027003207dc12d821701b202e43a1801500d2000a00ac011004e00640ac815f03ce185410b8025117e00546168ba7041a0e1c25e84cb000601d41a681c30d420c940b680cd015a011a00ac001119201ec0f0801301122254043806903020052044c011004e030400c40158022009c00c81e70182005430a807f116d021e00880270032004c060834c80f7004c03ac0110392009c00c8001028e068446480490412296c05a8895116e01a417d834c80d3015401380190172228200ac025000222740128015117d01760088288806f2e9c1cb8393083e08d4282800d006e014e00b8c6500e901260e78273006b222c0088035062a0c441c38647041a07340f08209042e140c52d8027003204dc0c6818480670154009402580220f9464788a4802b00441104013857600460188011004a014c1de40118022007c02e801301260052008c01300ba004401d8015802a009447787fb009a0a5c4d08001015d004e0198013004a00ec12c40338026009400f82588027004c00f803b0027004c0128937002a23a4071805d19521fcc64e81b70202073c05e4025804a02a4024402580d200940188033121901a6012803319490096012804900ba051c052806918fe021a034c01300ba00540158021168e0b3c14f807b17422c92024c027002a00ac00c8069006202cc04f4033804e00cc00c80230002260c2ed8069006700c40248033002a1b0c2dd8597010e009c0a3805d0056024c04480b30107321c07f4033811600cc2178083009200c4148836313e9022e0188013193100ce01880131932022c041801501c61b0c04385330b7600c4019833d01ea033a041c0830142022e02480310521020e0248031052200540b180310026020c047808b01a23262047c31d0249022e50a805d07a6284a041c01502c600c4009805d129a03440718a1d0e7e0f4c50d4049802a058c024808f0d86144c02a80010062004c01987151931012600080258062022a009c0250026012401882588093007c02e8401033605140c381ab03de020c06b402580620094013842f01522662012c013004e25f4018801502c601744838a17016204c40128a5b0c4a2d6c66580491425)) (q (ReplayFast.packedGroup 6 0xc003808b0066022440e400780061e1401887a300c21d5a000c0350d0a000c00040058226003a000c001001e009c02b8007000a0c8c0078001006a0354070802101ca10cc067816104ba08741d584170191001e0048005801e001400380150f05001e00280350702105c003808b10350016007809f0ab2004400a8035000a016c11a8417076d00161fd800f0062000406a80e102be096c25580870342109c05b81e1088e02a2000c001000600140768012800b0004001800f004e25cc00280150ee5001602f800e8007009400780270006006401180010bb6260a001c00f00060094006801d002e051c0498233003e08645d38c2d0cba0e1c10680ab007e019c01c818d030600f415f8005005d00e600781870072068c1508044807b008401e8043006a168454e89f0808b03040348323148200f456e804388c61f8201ec463108500be5258074803f003c00181470126010a00bc123000600342bf801f013e156401881ed002e072422f81cf040a04dc32d818d07e2112a00fc031174e0e5c27180ab07d20d2410d837f092607e40d9401d801e051c0498031000200f452c401787ce0ac4079400d801a03ac003400d801e051c0018025012600dc01a801314aa16ec0414003801e009c00680170032007400680170002009400f832918fe000c2de8599190e28a4512882503a21a1a00fc00d0002005c007801f1162037402882a2803f003400b8025006210ec0288656803b003400b8025001a00740078147048e18a4000801f00a201dc458401f89fe003a00ec00d048e0004012832918fe01dc031800e802f000401880b30116012a006c00d0062009400b89ed13ea00bc4f18ba7185a0e1c106801f0c8e007200fc00d004a00bc4f18c2d041a2e9c1c3801f006a1524405402f806227d4014c38f063602fa00fc06b002d0076616820d174e0e1c00e82650366076c231880c803b2e9c1cb8044802f00340758898801b0124120803100e2005c006807b00fa04441ef83e117ce0cac084400d802e09040248071008e00c405b801d174e0e5c0068052803b003c0a3802700ae173c0078147031a068404381e107f601b200bc241009201c4007801d046601cc2ce8ba7181e013c1cb8017003e3194066802f05360bc41798426803f04ac1a581eb01b5005e0238017001e051c119801f0052044403785ce802f2e9c1cb8169002e054a039c025001e009c02b82410062051c03d8111006e01a41508a5b1482324c03c8073031a182406c4079817a298c01b8a55190e03ba038c01d0092003c0138057048200c4012808b00d601c401b80bd00d2296c52a8a631482324c643878d0f12228c3c740718062076c0d081ff00e20fec5f74071809206840f0808b001e009c02b8147014a068c0c3818d00db18a459a406b84ca08cc00781470b3a2e9c06681d702f601ac209804f158a0c940ed824280d712bc213404f804e051c2028cec807f04ac0f5834b021d00760248123003a2e9c1cb803f04ca011201fc01d174e0e5c01f800f004e015c1208047008a0fa41598cab053601e419982bf031a092c0d98b890b35011e00781470b9e1a645fc829a803b09040078031028e01ec00e811100da011a00ecc2d001e009c02b8031011607b40e4804f039e0814101801d00fe043c04d82bf066601ac125818716d6166a027c32d185a090401881c90406013c102807104fe01fc15f820b070a0ccc05a824a80ff00c4547816f0cbd011e018807b0482044403e83e100fe07b40e48047009e0652023c233001e051c10082030b9e011c014806e80ff115c0fa835b040a1724340849280fb00c416d824c80f70f9c15980f28093010c5d38387009230b4007820d004a009c02b8463017200c405b882f07f6021a03bc037017a29545318c868093012402140718392081401883df00ee08b2021c00f017a298c01b8a55004a010c0268c87104901260128ba7185a0e1c1068463001e00c4013802500ae20dc41e88a3108100960198907004a2454007802711ca00c40248071124a248c01b80bd00d2296c5318a4119261d546648c17056a23f2038c23300920094018847d185a083448a892518de15fc1c7891b099a0c64062404f880e07b4253865a809324440278049001e009c472800111fa1d540388906809f00c44928ba7004a2454004892107f60e1c0588615185a083405784cb010d002600088fd001e009c472846100921d540388907174e30b402784911236046400487c880e3038c06b885701161f22027c0b10c2a003c018807f0eb2013c3e7805f8116016e0658006809f00dc52d8193055a0f3409b846901850126007802711ca00ee00a800e804b003c01380c711c9007e1f183e902a5003e007801f0076003a010c0490c11003e04f800f06ca26a2007c05f11de017c0108ba7185a003c1c3820d009e0094163808b1115013e0b48090804b00d42a487fa801f013c02f8021191e2734000800f01d6222c1328ba7185a0e1c066820d098200944e48325061e0de40ed8476809f0084000805f006a105c3f880df0e5100963238035133e0d843b5400f801e017c4d9805f004a024c10c804e804b016c02f89c9013e15640388025000201ea02dc05f1392063402d8039853a00e414d405b8542023447740258c1223ba010c00f00be26ca007c05f006a003c02d83811115) (q (ReplayFast.packedGroup 4 0x1c0068009002603a40508035013e16ec2ac85030062006c005800f0f9e0bbc43d87c48027006c0058031002601343168029103d0026006801b001600cc0008008800f000c0088241002a022c003801f0042000400b800f00620074409804d01a6016427f4021806200840198089103d00860dc802901121f0200fc01100060054045801f0062008407481b906c61f92010c03101121f5c04b881e803f00040088003002a022c00480110006005400b808b003b00041c8805d1049005e00080311459005601880150002227c0474015813e00d41bd81bd006604d44558041012e2182008c0010f16000c01a85bb00620094613838f071a1e1a002c03b0002001400780310022009c0168027017e004c18d805511c500160078031000a00340158027016600ec00c4011807600040078027130500160078015000900360008017002200040078147002e0254006803500761dd404586831125005e00180250142276a006c00d01121efc0448031102200d42dd803714aa01846438802801b0034000801180062752006c001100a0004018808113c9001e0078007000600040068027051e0194000878b01162092006c0010efa000404580098112204a003c003000e00240508024801300240188001006a16ec0788c2711ed00260738024800f) (ReplayFast.packedGroup 1 0x50006004401880070002003c01380190116260c4be8999021a1fb2003c0030022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19832 : (runProg 6 (evenMask 217) (s19832,get4 s19832 0) p19832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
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
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h34 h50 h51 h55 h57 h69 h73 h74 h77 h85 h89 h92 h98 h117 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u28 := (R u92 Z1413 92)
  have u32 := Z1625
  have u96 := Z1626
  have u95 := (R u96 (R u92 Z1644 92) 96)
  have u94 := (R u96 (R u92 Z1648 92) 96)
  have u88 := (R u96 (R u92 Z1652 92) 96)
  have u80 := (R u96 (R u92 Z1653 92) 96)
  have u128 := (R u96 (R u92 Z1654 92) 96)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s19832 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z6970,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 (R u92 Z1450 92) 96),Z7802,(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,(R u113 Z2555 113),Z3855⟩,⟨⟨Z308,Z7098,Z308,Z308⟩,(R Z1868 u98 98),Z3006,Z4389⟩,⟨⟨(R u13 Z676 13),(R Z7263 u74 74),(R u13 Z676 13),(R u13 Z676 13)⟩,(R u112 Z2076 112),Z3327,(R (R Z6085 u55 55) u119 119)⟩,⟨⟨(R Z1038 u88 88),Z7545,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u112 Z2281 112),Z3613,(R (R Z6859 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7016,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1575 32),(R (R Z7819 u55 55) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2675,Z3885⟩,⟨⟨Z353,Z7146,Z353,Z353⟩,Z1924,(R Z3078 u28 28),Z4601⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7287 u55 55) u74 74) u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u34 Z2153 34),Z3394,(R (R Z6637 u55 55) u119 119)⟩,⟨⟨(R (R Z1147 u88 88) u94 94),(R (R Z7601 u55 55) u119 119),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R Z2346 u77 77),Z3649,Z6882⟩⟩,⟨⟨⟨Z188,(R (R Z7033 u55 55) u119 119),Z188,Z188⟩,Z1765,(R Z2755 u50 50),Z4097⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z7163 u55 55) u119 119),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z1984,Z3141,Z4701⟩,⟨⟨(R Z932 u81 81),(R (R Z7366 u55 55) u119 119),(R Z932 u81 81),(R Z932 u81 81)⟩,Z2207,Z3441,Z6740⟩,⟨⟨(R u32 Z1221 32),(R (R Z7623 u55 55) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2389 112),Z3759,(R Z6909 u74 74)⟩⟩,⟨⟨⟨(R Z268 u2 2),Z7060,(R Z268 u2 2),(R Z268 u2 2)⟩,(R u34 Z1821 34),Z2946,Z4233⟩,⟨⟨Z565,(R Z7202 u74 74),Z565,Z565⟩,(R u48 Z2032 48),(R (R Z3260 u95 95) u128 128),Z5353⟩,⟨⟨Z990,(R (R Z7393 u55 55) u119 119),Z990,Z990⟩,Z2237,Z3505,Z6797⟩,⟨⟨Z1360,Z7775,Z1360,Z1360⟩,(R u112 Z2473 112),Z3800,Z6929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7004,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u92 Z1457 92) 96),Z7806,(R u96 (R u92 Z1457 92) 96),(R u96 (R u92 Z1457 92) 96)⟩,(R u113 Z2604 113),Z3860⟩,⟨⟨(R Z322 u3 3),Z7102,(R Z322 u3 3),(R Z322 u3 3)⟩,Z1879,(R (R Z3021 u51 51) u57 57),Z4433⟩,⟨⟨(R (R (R (R Z718 u74 74) u77 77) u80 80) u94 94),(R Z7269 u74 74),(R (R (R (R Z718 u74 74) u77 77) u80 80) u94 94),(R (R (R (R Z718 u74 74) u77 77) u80 80) u94 94)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3335,Z6095⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z7552,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,Z2306,Z3617,Z6864⟩⟩,⟨⟨⟨Z139,Z7020,Z139,Z139⟩,⟨(R u32 Z1580 32),(R (R Z7827 u55 55) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2680,Z3981⟩,⟨⟨Z383,Z7150,Z383,Z383⟩,(R u34 Z1941 34),(R u92 Z3088 92),Z4617⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7307,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2183 u98 98),Z3417,Z6718⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R (R Z7608 u55 55) u119 119),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,(R u48 Z2359 48),Z3668,Z6892⟩⟩,⟨⟨⟨Z193,(R Z7039 u74 74),Z193,Z193⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z2781 u117 117),Z4153⟩,⟨⟨Z522,(R (R Z7167 u55 55) u119 119),Z522,Z522⟩,Z2007,(R (R Z3156 u117 117) u121 121),Z4725⟩,⟨⟨Z941,Z7374,Z941,Z941⟩,Z2218,Z3447,Z6745⟩,⟨⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R Z7627 u55 55) u119 119),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2428 112),Z3763,(R (R (R Z6913 u55 55) u74 74) u119 119)⟩⟩,⟨⟨⟨Z286,Z7065,Z286,Z286⟩,(R u34 Z1832 34),Z2965,Z4281⟩,⟨⟨(R Z591 u28 28),(R Z7219 u74 74),(R Z591 u28 28),(R Z591 u28 28)⟩,(R u48 Z2045 48),(R u48 (R u32 Z3280 32) 48),Z5400⟩,⟨⟨Z1005,Z7493,Z1005,Z1005⟩,Z2241,Z3512,Z6812⟩,⟨⟨(R u92 (R u89 Z1388 89) 92),Z7784,(R u92 (R u89 Z1388 89) 92),(R u92 (R u89 Z1388 89) 92)⟩,(R u112 Z2481 112),Z3826,Z6951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7008,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z7811,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,(R u113 Z2617 113),Z3866⟩,⟨⟨Z335,Z7137,Z335,Z335⟩,Z1891,(R Z3047 u121 121),Z4457⟩,⟨⟨Z724,(R (R (R Z7274 u55 55) u74 74) u119 119),Z724,Z724⟩,(R (R Z2134 u73 73) u121 121),Z3352,Z6151⟩,⟨⟨Z1113,Z7558,Z1113,Z1113⟩,(R u13 Z2315 13),Z3633,Z6869⟩⟩,⟨⟨⟨Z161,Z7024,Z161,Z161⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7836,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2734,Z4025⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z7154 u55 55) u119 119),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,Z1953,(R Z3099 u128 128),Z4656⟩,⟨⟨(R Z905 u50 50),(R (R Z7316 u55 55) u119 119),(R Z905 u50 50),(R Z905 u50 50)⟩,(R (R Z2188 u74 74) u98 98),Z3427,Z6725⟩,⟨⟨(R u32 Z1206 32),Z7613,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2375 112),Z3679,Z6896⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),(R Z7046 u74 74),(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,Z1812,(R Z2785 u117 117),Z4193⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z7171,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z2018,Z3182,Z4945⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z7383,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,Z2227,Z3488,(R Z6757 u74 74)⟩,⟨⟨Z1327,Z7631,Z1327,Z1327⟩,(R u112 Z2432 112),Z3769,Z6918⟩⟩,⟨⟨⟨Z293,Z7087,Z293,Z293⟩,Z1851,(R (R Z2971 u50 50) u57 57),Z4333⟩,⟨⟨(R u13 Z621 13),(R Z7224 u74 74),(R u13 Z621 13),(R u13 Z621 13)⟩,(R u112 Z2061 112),Z3318,Z5953⟩,⟨⟨(R u92 Z1017 92),Z7500,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u48 Z2260 48),Z3539,Z6816⟩,⟨⟨(R u89 Z1400 89),(R (R Z7791 u55 55) u119 119),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u113 Z2506 113),Z3842,Z6962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z7012 u55 55) u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1532 32),Z7815,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2648,Z3871⟩,⟨⟨(R Z348 u69 69),(R (R Z7141 u55 55) u119 119),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1899,Z3052,Z4501⟩,⟨⟨(R (R (R Z771 u77 77) u80 80) u95 95),(R Z7282 u74 74),(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,(R u34 Z2144 34),Z3375,Z6349⟩,⟨⟨(R u85 Z1127 85),(R (R Z7563 u55 55) u119 119),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2333,Z3641,Z6875⟩⟩,⟨⟨⟨Z174,Z7028,Z174,Z174⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R (R Z7850 u55 55) u119 119),(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,Z2748,Z4049⟩,⟨⟨Z472,(R (R Z7159 u55 55) u119 119),Z472,Z472⟩,Z1960,Z3119,Z4681⟩,⟨⟨Z926,Z7326,Z926,Z926⟩,Z2199,Z3434,Z6729⟩,⟨⟨(R u32 Z1215 32),Z7618,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2385 112),Z3703,Z6900⟩⟩,⟨⟨⟨Z257,(R Z7050 u74 74),Z257,Z257⟩,Z1817,Z2878,Z4217⟩,⟨⟨(R Z560 u73 73),(R Z7179 u74 74),(R Z560 u73 73),(R Z560 u73 73)⟩,(R Z2027 u119 119),(R (R Z3207 u94 94) u128 128),Z5201⟩,⟨⟨(R Z985 u81 81),Z7389,(R Z985 u81 81),(R Z985 u81 81)⟩,Z2231,Z3496,(R Z6763 u74 74)⟩,⟨⟨(R u92 (R u89 Z1335 89) 92),Z7771,(R u92 (R u89 Z1335 89) 92),(R u92 (R u89 Z1335 89) 92)⟩,(R u112 Z2436 112),Z3793,Z6925⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z7091 u55 55) u119 119),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1863,(R Z2996 u121 121),Z4353⟩,⟨⟨(R u13 (R Z640 u9 9) 13),(R Z7259 u74 74),(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,(R u112 Z2070 112),Z3322,Z6065⟩,⟨⟨(R u92 Z1024 92),Z7537,(R u92 Z1024 92),(R u92 Z1024 92)⟩,(R u112 Z2274 112),Z3572,Z6853⟩,⟨⟨(R u96 (R u92 Z1440 92) 96),Z7796,(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,(R u113 Z2549 113),Z3849,Z6966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z7001,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u96 (R u92 Z1451 92) 96),Z7803,(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,(R u113 Z2557 113),Z3856⟩,⟨⟨Z309,Z7099,Z309,Z309⟩,(R Z1870 u98 98),Z3009,Z4397⟩,⟨⟨(R u13 Z677 13),(R Z7264 u74 74),(R u13 Z677 13),(R u13 Z677 13)⟩,Z2083,Z3328,(R (R Z6087 u55 55) u119 119)⟩,⟨⟨(R u85 Z1070 85),(R (R Z7548 u55 55) u119 119),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u112 Z2285 112),Z3614,Z6860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7017,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1577 32),Z7820,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2677,Z3954⟩,⟨⟨Z377,Z7147,Z377,Z377⟩,(R u34 Z1930 34),Z3080,Z4605⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7288 u55 55) u74 74) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u34 Z2156 34),Z3397,(R (R Z6697 u55 55) u119 119)⟩,⟨⟨Z1148,Z7605,Z1148,Z1148⟩,(R Z2347 u77 77),Z3651,Z6883⟩⟩,⟨⟨⟨Z190,Z7034,Z190,Z190⟩,Z1770,(R Z2756 u50 50),Z4101⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z7164,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1990,Z3147,Z4705⟩,⟨⟨(R Z933 u81 81),Z7371,(R Z933 u81 81),(R Z933 u81 81)⟩,Z2208,Z3443,Z6742⟩,⟨⟨(R u89 Z1281 89),Z7624,(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2390 112),Z3760,(R Z6910 u74 74)⟩⟩,⟨⟨⟨(R Z269 u2 2),Z7062,(R Z269 u2 2),(R Z269 u2 2)⟩,(R u34 Z1822 34),Z2958,Z4241⟩,⟨⟨Z567,(R Z7207 u74 74),Z567,Z567⟩,(R u48 Z2038 48),(R (R (R Z3261 u95 95) u119 119) u128 128),Z5356⟩,⟨⟨Z992,(R (R Z7394 u55 55) u119 119),Z992,Z992⟩,Z2238,Z3506,Z6800⟩,⟨⟨Z1380,(R (R Z7778 u55 55) u119 119),Z1380,Z1380⟩,(R u112 Z2474 112),Z3810,Z6930⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R Z7005 u55 55) u119 119),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u96 (R u92 Z1458 92) 96),(R (R Z7808 u55 55) u119 119),(R u96 (R u92 Z1458 92) 96),(R u96 (R u92 Z1458 92) 96)⟩,(R u113 Z2605 113),Z3861⟩,⟨⟨(R Z323 u3 3),(R (R Z7103 u55 55) u119 119),(R Z323 u3 3),(R Z323 u3 3)⟩,Z1880,(R (R Z3023 u51 51) u57 57),Z4441⟩,⟨⟨(R (R (R (R Z720 u74 74) u77 77) u80 80) u94 94),(R Z7270 u74 74),(R (R (R (R Z720 u74 74) u77 77) u80 80) u94 94),(R (R (R (R Z720 u74 74) u77 77) u80 80) u94 94)⟩,Z2110,Z3337,Z6117⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z7553 u55 55) u119 119),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z2312,Z3619,(R (R Z6865 u55 55) u119 119)⟩⟩,⟨⟨⟨Z141,Z7021,Z141,Z141⟩,⟨(R u32 Z1581 32),(R (R Z7828 u55 55) u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u49 Z2686 49),Z3993⟩,⟨⟨Z386,Z7151,Z386,Z386⟩,(R u34 Z1942 34),(R u92 Z3093 92),Z4625⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7311,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z2184 u74 74) u98 98),Z3418,Z6722⟩,⟨⟨(R u85 Z1186 85),Z7609,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u48 Z2362 48),Z3670,Z6893⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7040 u74 74),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z2782 u117 117),Z4161⟩,⟨⟨Z531,(R (R Z7168 u55 55) u119 119),Z531,Z531⟩,Z2010,Z3158,Z4729⟩,⟨⟨(R Z958 u51 51),Z7375,(R Z958 u51 51),(R Z958 u51 51)⟩,Z2219,Z3449,Z6747⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R Z7628 u55 55) u119 119),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2429 112),Z3764,(R Z6914 u74 74)⟩⟩,⟨⟨⟨Z287,Z7067,Z287,Z287⟩,(R u34 Z1834 34),(R (R Z2967 u50 50) u57 57),Z4289⟩,⟨⟨(R u92 Z599 92),(R Z7220 u74 74),(R u92 Z599 92),(R u92 Z599 92)⟩,(R u48 Z2048 48),(R u48 (R u32 Z3283 32) 48),Z5405⟩,⟨⟨(R Z1010 u28 28),Z7494,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z2242,Z3531,Z6813⟩,⟨⟨(R u92 (R u89 Z1389 89) 92),Z7786,(R u92 (R u89 Z1389 89) 92),(R u92 (R u89 Z1389 89) 92)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3829,Z6952⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z7009,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u32 Z1521 32),(R (R Z7812 u55 55) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R Z2626 u119 119),Z3868⟩,⟨⟨Z336,Z7138,Z336,Z336⟩,(R Z1894 u33 33),(R Z3048 u121 121),Z4461⟩,⟨⟨(R u13 Z735 13),(R Z7278 u74 74),(R u13 Z735 13),(R u13 Z735 13)⟩,(R (R Z2135 u73 73) u121 121),Z3357,(R (R Z6153 u55 55) u119 119)⟩,⟨⟨Z1114,Z7559,Z1114,Z1114⟩,Z2326,Z3635,(R (R Z6870 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z7025,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7839 u55 55) u119 119),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2742,Z4029⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z7155,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,Z1954,Z3105,Z4661⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z7318,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,Z2189,Z3428,Z6726⟩,⟨⟨(R u32 Z1209 32),(R (R Z7614 u55 55) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2376 112),Z3697,(R (R Z6897 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z7047 u74 74),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1813,Z2840,Z4197⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z7172,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z2021,Z3184,Z5085⟩,⟨⟨Z967,(R (R Z7384 u55 55) u119 119),Z967,Z967⟩,Z2228,Z3489,(R Z6758 u74 74)⟩,⟨⟨(R (R Z1328 u25 25) u28 28),Z7632,(R (R Z1328 u25 25) u28 28),(R (R Z1328 u25 25) u28 28)⟩,(R u112 Z2433 112),Z3771,Z6919⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7088,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1852,(R Z2993 u121 121),Z4337⟩,⟨⟨(R u13 Z622 13),(R Z7225 u74 74),(R u13 Z622 13),(R u13 Z622 13)⟩,(R u112 Z2064 112),Z3319,Z5955⟩,⟨⟨Z1018,Z7531,Z1018,Z1018⟩,(R u48 Z2261 48),Z3540,Z6848⟩,⟨⟨(R u89 Z1401 89),(R (R Z7792 u55 55) u119 119),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u113 Z2509 113),Z3845,Z6963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z7013,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1533 32),Z7816,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2650 u50 50) u51 51),Z3874⟩,⟨⟨(R Z349 u69 69),Z7142,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1920 u69 69) u117 117),Z3054,Z4505⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R (R Z7283 u55 55) u74 74) u119 119),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u34 Z2145 34),Z3380,Z6351⟩,⟨⟨(R u85 Z1128 85),Z7566,(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2338,Z3642,Z6876⟩⟩,⟨⟨⟨Z179,Z7029,Z179,Z179⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R Z7851 u55 55) u119 119),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,Z2749,Z4053⟩,⟨⟨Z475,Z7160,Z475,Z475⟩,Z1974,(R Z3127 u57 57),Z4689⟩,⟨⟨Z928,Z7327,Z928,Z928⟩,Z2203,Z3436,Z6730⟩,⟨⟨(R u32 Z1216 32),(R (R Z7619 u55 55) u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2386 112),Z3704,(R Z6901 u74 74)⟩⟩,⟨⟨⟨Z261,(R Z7051 u74 74),Z261,Z261⟩,Z1818,(R (R (R Z2888 u88 88) u119 119) u128 128),Z4221⟩,⟨⟨(R Z561 u73 73),(R Z7180 u74 74),(R Z561 u73 73),(R Z561 u73 73)⟩,(R Z2028 u119 119),(R (R Z3208 u94 94) u128 128),Z5289⟩,⟨⟨(R Z986 u81 81),Z7390,(R Z986 u81 81),(R Z986 u81 81)⟩,Z2234,Z3498,Z6771⟩,⟨⟨(R u92 (R u89 Z1337 89) 92),(R (R Z7772 u55 55) u119 119),(R u92 (R u89 Z1337 89) 92),(R u92 (R u89 Z1337 89) 92)⟩,(R u112 Z2437 112),Z3794,Z6926⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7092,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1865 u98 98),(R Z2997 u121 121),Z4357⟩,⟨⟨(R u13 (R Z643 u9 9) 13),(R Z7260 u74 74),(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,(R u112 Z2071 112),Z3323,Z6067⟩,⟨⟨Z1025,Z7539,Z1025,Z1025⟩,(R u112 Z2275 112),Z3574,Z6855⟩,⟨⟨(R u96 (R u92 Z1444 92) 96),Z7797,(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,(R u113 Z2550 113),Z3850,(R (R Z6967 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7002,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u92 Z1452 92) 96),(R (R Z7804 u55 55) u119 119),(R u96 (R u92 Z1452 92) 96),(R u96 (R u92 Z1452 92) 96)⟩,(R Z2574 u98 98),Z3857⟩,⟨⟨Z310,Z7100,Z310,Z310⟩,Z1871,Z3018,Z4401⟩,⟨⟨(R u13 Z678 13),(R Z7266 u74 74),(R u13 Z678 13),(R u13 Z678 13)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3331,Z6089⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z7550,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,Z2292,Z3615,Z6861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7018 u55 55) u119 119),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1578 32),(R (R Z7823 u55 55) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2678,Z3973⟩,⟨⟨Z379,(R (R Z7148 u55 55) u119 119),Z379,Z379⟩,(R u34 Z1931 34),Z3086,Z4609⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7289 u55 55) u74 74) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2165,Z3399,(R Z6714 u74 74)⟩,⟨⟨(R Z1169 u21 21),Z7606,(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2348,Z3661,(R Z6884 u74 74)⟩⟩,⟨⟨⟨Z191,Z7035,Z191,Z191⟩,(R (R Z1787 u3 3) u33 33),(R Z2759 u50 50),Z4113⟩,⟨⟨Z512,Z7165,Z512,Z512⟩,Z1995,(R (R Z3152 u117 117) u121 121),Z4713⟩,⟨⟨(R Z934 u81 81),Z7372,(R Z934 u81 81),(R Z934 u81 81)⟩,Z2209,Z3445,Z6743⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z7625,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u48 Z2406 48),Z3761,(R Z6911 u74 74)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z7063,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1828,Z2959,Z4249⟩,⟨⟨(R Z588 u28 28),(R (R (R Z7211 u55 55) u74 74) u119 119),(R Z588 u28 28),(R Z588 u28 28)⟩,(R u48 Z2041 48),(R (R (R Z3262 u95 95) u119 119) u128 128),Z5379⟩,⟨⟨Z993,Z7396,Z993,Z993⟩,Z2239,Z3508,(R (R Z6802 u55 55) u119 119)⟩,⟨⟨(R (R Z1381 u25 25) u28 28),Z7781,(R (R Z1381 u25 25) u28 28),(R (R Z1381 u25 25) u28 28)⟩,(R u112 Z2477 112),Z3813,Z6931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7006,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1466,Z7809,Z1466,Z1466⟩,(R u113 Z2615 113),Z3863⟩,⟨⟨(R Z326 u3 3),Z7104,(R Z326 u3 3),(R Z326 u3 3)⟩,Z1881,Z3044,Z4445⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R Z7271 u74 74),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,(R Z2130 u121 121),Z3339,Z6119⟩,⟨⟨Z1095,Z7554,Z1095,Z1095⟩,(R u13 Z2313 13),Z3620,Z6866⟩⟩,⟨⟨⟨Z158,Z7022,Z158,Z158⟩,⟨(R u32 Z1582 32),(R (R Z7829 u55 55) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u49 Z2687 49),Z4017⟩,⟨⟨Z392,Z7152,Z392,Z392⟩,(R u34 Z1943 34),(R u92 Z3094 92),Z4629⟩,⟨⟨Z883,Z7312,Z883,Z883⟩,(R (R Z2186 u74 74) u98 98),Z3420,Z6723⟩,⟨⟨(R (R (R Z1199 u88 88) u95 95) u119 119),Z7610,(R (R (R Z1199 u88 88) u95 95) u119 119),(R (R (R Z1199 u88 88) u95 95) u119 119)⟩,(R u48 Z2363 48),Z3672,Z6894⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),(R Z7044 u74 74),(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,Z1796,(R Z2783 u117 117),Z4169⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7169 u55 55) u119 119),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z2014,Z3163,Z4918⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z7376,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,Z2224,Z3452,(R Z6751 u74 74)⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R Z7629 u55 55) u119 119),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2430 112),Z3765,(R Z6915 u74 74)⟩⟩,⟨⟨⟨Z289,Z7082,Z289,Z289⟩,Z1837,(R (R Z2968 u50 50) u57 57),Z4293⟩,⟨⟨Z600,(R Z7222 u74 74),Z600,Z600⟩,(R u48 Z2050 48),(R u48 (R u32 Z3284 32) 48),Z5409⟩,⟨⟨(R Z1011 u28 28),(R (R Z7497 u55 55) u119 119),(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u48 Z2243 48),Z3534,(R (R Z6814 u55 55) u119 119)⟩,⟨⟨(R u92 (R u89 Z1390 89) 92),(R (R Z7787 u55 55) u119 119),(R u92 (R u89 Z1390 89) 92),(R u92 (R u89 Z1390 89) 92)⟩,(R u49 Z2501 49),Z3830,(R (R Z6955 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z7010,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1530 32),(R (R Z7813 u55 55) u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2628,Z3869⟩,⟨⟨Z346,Z7139,Z346,Z346⟩,(R Z1896 u33 33),(R Z3049 u121 121),Z4489⟩,⟨⟨(R u13 Z738 13),(R (R (R Z7279 u55 55) u74 74) u119 119),(R u13 Z738 13),(R u13 Z738 13)⟩,Z2136,Z3359,(R (R Z6155 u55 55) u119 119)⟩,⟨⟨(R Z1116 u21 21),(R (R Z7561 u55 55) u119 119),(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2327,Z3637,Z6871⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z7026,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7845 u55 55) u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2743,Z4041⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z7157,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,Z1958,Z3107,Z4665⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z7319,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,Z2197,Z3430,(R (R Z6727 u55 55) u119 119)⟩,⟨⟨(R u32 Z1210 32),Z7615,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2377 112),Z3699,Z6898⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),(R Z7048 u74 74),(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,Z1814,(R Z2864 u55 55),Z4205⟩,⟨⟨Z557,(R Z7174 u74 74),Z557,Z557⟩,Z2025,Z3201,Z5170⟩,⟨⟨(R Z983 u81 81),Z7385,(R Z983 u81 81),(R Z983 u81 81)⟩,Z2229,Z3493,(R (R (R Z6760 u55 55) u74 74) u119 119)⟩,⟨⟨(R (R Z1329 u25 25) u28 28),Z7769,(R (R Z1329 u25 25) u28 28),(R (R Z1329 u25 25) u28 28)⟩,(R u112 Z2434 112),Z3773,Z6923⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7089,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1853,(R Z2994 u121 121),Z4345⟩,⟨⟨(R u13 Z633 13),(R Z7226 u74 74),(R u13 Z633 13),(R u13 Z633 13)⟩,(R u112 Z2065 112),Z3320,Z6049⟩,⟨⟨Z1019,Z7532,Z1019,Z1019⟩,(R u112 Z2269 112),Z3564,Z6849⟩,⟨⟨(R u89 Z1402 89),(R (R Z7793 u55 55) u119 119),(R u89 Z1402 89),(R u89 Z1402 89)⟩,(R u113 Z2513 113),Z3847,Z6964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z7014,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1534 32),Z7817,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2651 u50 50) u51 51),Z3875⟩,⟨⟨(R Z350 u69 69),Z7144,(R Z350 u69 69),(R Z350 u69 69)⟩,(R (R Z1922 u69 69) u117 117),Z3060,Z4533⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R Z7284 u74 74),(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,Z2146,Z3384,(R (R Z6613 u55 55) u119 119)⟩,⟨⟨(R u85 Z1131 85),Z7598,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R Z2344 u77 77),Z3644,(R (R Z6879 u55 55) u119 119)⟩⟩,⟨⟨⟨Z180,(R (R Z7031 u55 55) u119 119),Z180,Z180⟩,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z2750,Z4089⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z7161,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R Z1976 u98 98),(R Z3130 u57 57),Z4693⟩,⟨⟨(R Z930 u81 81),(R (R Z7328 u55 55) u119 119),(R Z930 u81 81),(R Z930 u81 81)⟩,Z2204,Z3437,(R Z6731 u74 74)⟩,⟨⟨(R u32 Z1218 32),Z7620,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2387 112),Z3706,(R Z6904 u74 74)⟩⟩,⟨⟨⟨Z262,(R Z7052 u74 74),Z262,Z262⟩,(R u34 Z1819 34),(R (R (R Z2890 u88 88) u119 119) u128 128),Z4225⟩,⟨⟨(R Z562 u73 73),(R (R (R Z7184 u55 55) u74 74) u119 119),(R Z562 u73 73),(R Z562 u73 73)⟩,(R Z2029 u119 119),(R (R Z3210 u94 94) u128 128),Z5290⟩,⟨⟨(R Z988 u81 81),Z7391,(R Z988 u81 81),(R Z988 u81 81)⟩,Z2235,Z3500,Z6773⟩,⟨⟨(R u89 Z1342 89),Z7773,(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u48 Z2471 48),Z3797,Z6927⟩⟩,⟨⟨⟨Z300,Z7093,Z300,Z300⟩,(R Z1866 u98 98),Z2999,Z4361⟩,⟨⟨(R u13 (R Z644 u9 9) 13),(R (R (R Z7261 u55 55) u74 74) u119 119),(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,(R u112 Z2073 112),Z3325,Z6073⟩,⟨⟨(R u92 Z1029 92),(R (R Z7542 u55 55) u119 119),(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u112 Z2279 112),Z3575,Z6856⟩,⟨⟨(R u96 (R u92 Z1445 92) 96),Z7798,(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,(R u113 Z2552 113),Z3852,Z6968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7003,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 (R u92 Z1456 92) 96),Z7805,(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,(R u113 Z2603 113),Z3859⟩,⟨⟨Z320,Z7101,Z320,Z320⟩,Z1874,(R (R Z3020 u51 51) u57 57),Z4413⟩,⟨⟨Z697,(R (R (R Z7268 u55 55) u74 74) u119 119),Z697,Z697⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3333,Z6093⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z7551,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,Z2295,Z3616,Z6862⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7019,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1579 32),Z7824,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2679,Z3977⟩,⟨⟨Z380,Z7149,Z380,Z380⟩,Z1934,(R u92 Z3087 92),Z4613⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7291 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2168,Z3412,Z6715⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z7607,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,(R u48 Z2349 48),Z3665,Z6888⟩⟩,⟨⟨⟨Z192,(R Z7037 u74 74),Z192,Z192⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2775,Z4121⟩,⟨⟨Z518,Z7166,Z518,Z518⟩,Z2004,(R (R Z3153 u117 117) u121 121),Z4721⟩,⟨⟨Z936,(R (R Z7373 u55 55) u119 119),Z936,Z936⟩,Z2217,Z3446,(R (R Z6744 u55 55) u119 119)⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z7626,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,(R u48 Z2409 48),Z3762,(R Z6912 u74 74)⟩⟩,⟨⟨⟨Z285,(R (R Z7064 u55 55) u119 119),Z285,Z285⟩,(R u34 Z1830 34),Z2962,Z4277⟩,⟨⟨(R Z590 u28 28),(R Z7218 u74 74),(R Z590 u28 28),(R Z590 u28 28)⟩,(R u48 Z2044 48),(R u48 (R u32 Z3274 32) 48),Z5387⟩,⟨⟨Z999,Z7492,Z999,Z999⟩,Z2240,Z3510,Z6810⟩,⟨⟨(R (R Z1382 u25 25) u28 28),Z7782,(R (R Z1382 u25 25) u28 28),(R (R Z1382 u25 25) u28 28)⟩,(R u112 Z2478 112),Z3823,Z6946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7007,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u13 Z1482 13),Z7810,(R u13 Z1482 13),(R u13 Z1482 13)⟩,(R u113 Z2616 113),Z3865⟩,⟨⟨Z333,Z7106,Z333,Z333⟩,Z1887,(R Z3046 u121 121),Z4449⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u94 94),(R Z7273 u74 74),(R (R (R Z723 u74 74) u80 80) u94 94),(R (R (R Z723 u74 74) u80 80) u94 94)⟩,(R (R Z2133 u73 73) u121 121),Z3351,Z6149⟩,⟨⟨Z1108,(R (R Z7557 u55 55) u119 119),Z1108,Z1108⟩,(R u13 Z2314 13),Z3632,Z6868⟩⟩,⟨⟨⟨Z159,(R (R Z7023 u55 55) u119 119),Z159,Z159⟩,⟨(R u32 (R Z1642 u28 28) 32),Z7834,(R u32 (R Z1642 u28 28) 32),(R u32 (R Z1642 u28 28) 32)⟩,(R u49 Z2698 49),Z4021⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z7153,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1948,(R u92 Z3098 92),Z4645⟩,⟨⟨Z894,Z7313,Z894,Z894⟩,(R (R Z2187 u74 74) u98 98),Z3424,Z6724⟩,⟨⟨(R u32 Z1203 32),Z7611,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2364 48),Z3675,Z6895⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7045 u74 74),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1808,(R Z2784 u117 117),Z4181⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z7170,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z2016,Z3165,Z4942⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z7379 u55 55) u119 119),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,Z2226,Z3455,(R Z6755 u74 74)⟩,⟨⟨Z1307,Z7630,Z1307,Z1307⟩,(R u112 Z2431 112),Z3767,(R Z6916 u74 74)⟩⟩,⟨⟨⟨Z292,Z7086,Z292,Z292⟩,Z1850,(R (R Z2970 u50 50) u57 57),Z4317⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R (R (R Z7223 u55 55) u74 74) u119 119),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,(R u112 Z2058 112),Z3317,Z5415⟩,⟨⟨(R Z1014 u28 28),Z7499,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u48 Z2247 48),Z3536,Z6815⟩,⟨⟨(R u92 Z1394 92),Z7788,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3831,Z6957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z7011,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1531 32),(R (R Z7814 u55 55) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2646,Z3870⟩,⟨⟨(R Z347 u69 69),Z7140,(R Z347 u69 69),(R Z347 u69 69)⟩,(R Z1897 u33 33),(R Z3051 u121 121),Z4493⟩,⟨⟨(R u13 Z739 13),(R Z7280 u74 74),(R u13 Z739 13),(R u13 Z739 13)⟩,Z2139,Z3372,(R (R (R Z6217 u55 55) u74 74) u119 119)⟩,⟨⟨(R Z1119 u21 21),(R (R Z7562 u55 55) u119 119),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2332,Z3639,(R (R Z6874 u55 55) u119 119)⟩⟩,⟨⟨⟨Z173,(R (R Z7027 u55 55) u119 119),Z173,Z173⟩,⟨(R u34 Z1723 34),Z7847,(R u34 Z1723 34),(R u34 Z1723 34)⟩,Z2744,Z4045⟩,⟨⟨Z471,Z7158,Z471,Z471⟩,Z1959,Z3113,Z4673⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z7324,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,Z2198,Z3433,Z6728⟩,⟨⟨(R u32 Z1212 32),Z7617,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2378 112),Z3701,Z6899⟩⟩,⟨⟨⟨Z247,(R (R (R Z7049 u55 55) u74 74) u119 119),Z247,Z247⟩,Z1815,(R Z2865 u55 55),Z4213⟩,⟨⟨(R Z559 u73 73),(R Z7175 u74 74),(R Z559 u73 73),(R Z559 u73 73)⟩,(R Z2026 u119 119),(R (R Z3206 u94 94) u128 128),Z5190⟩,⟨⟨(R Z984 u81 81),(R (R Z7388 u55 55) u119 119),(R Z984 u81 81),(R Z984 u81 81)⟩,Z2230,Z3495,(R Z6762 u74 74)⟩,⟨⟨(R (R Z1330 u25 25) u28 28),Z7770,(R (R Z1330 u25 25) u28 28),(R (R Z1330 u25 25) u28 28)⟩,(R u112 Z2435 112),Z3774,Z6924⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7090,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1854,(R Z2995 u121 121),Z4349⟩,⟨⟨(R u13 (R Z639 u9 9) 13),(R Z7257 u74 74),(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,(R u112 Z2067 112),Z3321,Z6051⟩,⟨⟨(R u92 Z1023 92),(R (R Z7535 u55 55) u119 119),(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u112 Z2273 112),Z3569,(R (R Z6852 u55 55) u119 119)⟩,⟨⟨Z1406,Z7795,Z1406,Z1406⟩,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z3848,Z6965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z7015,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1535 32),Z7818,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2652 u50 50) u51 51),Z3881⟩,⟨⟨(R Z352 u69 69),Z7145,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1923 u69 69) u117 117),(R Z3077 u28 28),Z4597⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),(R Z7285 u74 74),(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,(R u34 Z2150 34),Z3385,(R (R Z6615 u55 55) u119 119)⟩,⟨⟨Z1140,Z7600,Z1140,Z1140⟩,(R Z2345 u77 77),Z3647,(R (R Z6880 u55 55) u119 119)⟩⟩,⟨⟨⟨Z184,(R (R Z7032 u55 55) u119 119),Z184,Z184⟩,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z2754,Z4093⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z7162,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,Z1977,(R Z3131 u57 57),Z4697⟩,⟨⟨(R Z931 u81 81),Z7329,(R Z931 u81 81),(R Z931 u81 81)⟩,Z2205,Z3439,Z6734⟩,⟨⟨(R u32 Z1219 32),Z7621,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2388 112),Z3756,(R Z6908 u74 74)⟩⟩,⟨⟨⟨Z267,Z7054,Z267,Z267⟩,(R u34 Z1820 34),(R (R (R Z2891 u88 88) u119 119) u128 128),Z4229⟩,⟨⟨(R Z564 u73 73),(R Z7187 u74 74),(R Z564 u73 73),(R Z564 u73 73)⟩,Z2030,(R Z3235 u55 55),Z5291⟩,⟨⟨Z989,(R (R Z7392 u55 55) u119 119),Z989,Z989⟩,Z2236,Z3503,Z6778⟩,⟨⟨(R u92 Z1348 92),Z7774,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u112 Z2472 112),Z3799,(R (R Z6928 u55 55) u119 119)⟩⟩,⟨⟨⟨Z303,Z7094,Z303,Z303⟩,(R Z1867 u98 98),Z3005,Z4385⟩,⟨⟨Z671,(R Z7262 u74 74),Z671,Z671⟩,(R u112 Z2074 112),Z3326,Z6075⟩,⟨⟨Z1031,Z7544,Z1031,Z1031⟩,(R u112 Z2280 112),Z3577,Z6857⟩,⟨⟨(R u96 (R u92 Z1446 92) 96),(R (R Z7799 u55 55) u119 119),(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,(R u113 Z2553 113),Z3854,Z6969⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19832 ok19832)
