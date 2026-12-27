import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s33400 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 981879287706239020) (lf 1204363) (lf 1204363)) (node (lf 64325255864371) (lf 3355713562) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771141) (lf 882783596853886990) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440295481) (lf 1098987168514752550) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 82209907356971112272592904) (lf 981901280086278228) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3959840795) (lf 5534662808028219293704) (lf 3959840795) (lf 3959840795)) (node (lf 6376087579) (lf 1062931982679490582) (lf 6376087579) (lf 6376087579)) (node (lf 3375365) (lf 9076897070334237114436) (lf 3375365) (lf 3375365))) (node (node (lf 85837127663781805736280076) (lf 9150296715071022415900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 7305793433487435923464) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 129749620129818) (lf 1810649) (lf 1810649)) (lf 3375457)) (node (node (lf 475180) (lf 9150566932148176764958) (lf 475180) (lf 475180)) (node (lf 1062970472298815628) (lf 945832893064986636) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 62129856946257) (lf 127550328455204) (lf 62129856946257) (lf 62129856946257)) (lf 981891931351760920))) (node (node (node (lf 92919001391241) (lf 1135002774548742190) (lf 92919001391241) (lf 92919001391241)) (node (lf 65424767508531) (lf 8657354788) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426781003799) (lf 1098956382188912654) (lf 65426781003799) (lf 65426781003799)) (node (lf 1121530463204868280) (lf 1099009158747635750) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1728659) (lf 5829855753602429288464) (lf 1728659) (lf 1728659)) (node (lf 4094074909) (lf 675614714251886600) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 82466727837718) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 9224444002425929318470) (lf 3522841) (lf 3522841))) (node (node (lf 105014031999119) (lf 7896044218846057807900) (lf 105014031999119) (lf 105014031999119)) (node (lf 5772001351) (lf 9003056017858387312648) (lf 5772001351) (lf 5772001351)) (node (lf 8053981289) (lf 108856349179930) (lf 8053981289) (lf 8053981289)) (lf 3424633)) (node (node (lf 1062952877965025420) (lf 7896161328929044070458) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405532684431) (lf 7305793435686459179020) (lf 131405532684431) (lf 131405532684431)) (node (lf 1085498367919587536) (lf 1044942872669356068) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 963859940924637212))) (node (node (node (lf 112711552835723) (lf 954863187500105782) (lf 112711552835723) (lf 112711552835723)) (node (lf 135252279746710) (lf 108860308766758) (lf 135252279746710) (lf 135252279746710)) (node (lf 122609976533143) (lf 9076680867865308987406) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727732084797) (lf 1098987168514752562) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 47832447049751) (lf 9150296708473952649232) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 1071931485487054856) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 1098960780235522070) (lf 16980353229) (lf 16980353229)) (node (lf 3457327) (lf 9224480056511715786868) (lf 3457327) (lf 3457327))) (node (node (lf 29140078370853) (lf 7527046288075924013086) (lf 29140078370853) (lf 29140078370853)) (node (lf 15637979273) (lf 675616912335618060) (lf 15637979273) (lf 15637979273)) (node (lf 68177238007852) (lf 945864778902454298) (lf 68177238007852) (lf 68177238007852)) (lf 878288798419763216)) (node (node (lf 104465417232526) (lf 74769206878216) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948559) (lf 9224317869750525509644) (lf 16174948559) (lf 16174948559)) (node (lf 68177774944340) (lf 1108000964973576228) (lf 68177774944340) (lf 68177774944340)) (lf 927848736225869854))) (node (node (node (lf 42884040736783) (lf 927853684363739212) (lf 42884040736783) (lf 42884040736783)) (node (lf 16711622839) (lf 1071964470836232225) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 9224416950041839468558) (lf 14564384981) (lf 14564384981)) (node (lf 16846348511) (lf 1126034055449444402) (lf 16846348511) (lf 16846348511))) (node (node (lf 10268893321) (lf 8855148807692109463576) (lf 10268893321) (lf 10268893321)) (node (lf 516145) (lf 882780298319020040) (lf 516145) (lf 516145)) (node (lf 1827031) (lf 9002956946363166375958) (lf 1827031) (lf 1827031)) (lf 3473729)) (node (node (lf 31338833174537) (lf 7600896314765679738910) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315529805) (lf 1107962482066145292) (lf 7315529805) (lf 7315529805)) (node (lf 1957999) (lf 1108013059601661978) (lf 1957999) (lf 1957999)) (lf 1134996725959720976)) (node (node (lf 11879702701) (lf 1107974028549603342) (lf 11879702701) (lf 11879702701)) (node (lf 8929188018558074372242) (lf 9076473702282449567758) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440148023) (lf 130849266090022) (lf 66528440148023) (lf 66528440148023)) (lf 927833893154439208)))) (node (node (node (node (lf 1597587) (lf 1135001675037114412) (lf 1597587) (lf 1597587)) (node (lf 64325255864357) (lf 108862456250394) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443482325) (lf 1062927584633061390) (lf 16443482325) (lf 16443482325)) (node (lf 136905775554793) (lf 1062964968028782630) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 79724190736521) (lf 981902377450422358) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124558541550665754) (lf 639585917232857096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694811) (lf 1125982378402201622) (lf 67626072694811) (lf 67626072694811)) (node (lf 3547567) (lf 8707809067571555745862) (lf 3547567) (lf 3547567))) (node (node (lf 14832607389) (lf 6862963500321660567580) (lf 14832607389) (lf 14832607389)) (node (lf 1614019) (lf 9076680864566774104072) (lf 1614019) (lf 1614019)) (node (lf 1777825) (lf 137447141048346) (lf 1777825) (lf 1777825)) (lf 3490145)) (node (node (lf 7315267629) (lf 9298275992726942973982) (lf 7315267629) (lf 7315267629)) (node (lf 6375989319) (lf 1098955282677284876) (lf 6375989319) (lf 6375989319)) (node (lf 111225898279995991730552880) (lf 135247849373732) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 734173611149213724))) (node (node (node (lf 92369178460297) (lf 927840490224205876) (lf 92369178460297) (lf 92369178460297)) (node (lf 30239992635415) (lf 107762944606244) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 945833992576712718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68177976049722) (lf 891820483057057842) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 14295474329) (lf 5829873768000938803216) (lf 14295474329) (lf 14295474329)) (node (lf 8389107741) (lf 8559964864919107715080) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1044917583901671446) (lf 8389369941) (lf 8389369941)) (node (lf 3473693) (lf 8781695129655400267858) (lf 3473693) (lf 3473693))) (node (node (lf 999903581619609750) (lf 9297996768450533867548) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14564253893) (lf 9003083039456151584776) (lf 14564253893) (lf 14564253893)) (node (lf 136905372803241) (lf 130849266090010) (lf 136905372803241) (lf 136905372803241)) (lf 3539321)) (node (node (lf 3288719399) (lf 9150566947541339553850) (lf 3288719399) (lf 3288719399)) (node (lf 1071971074416623758) (lf 8781532961585907662860) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577896691) (lf 1126007667169984548) (lf 16577896691) (lf 16577896691)) (lf 1116982328255512604))) (node (node (node (lf 112711552966797) (lf 1080963977066709046) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655849) (lf 129749620146209) (lf 3825655849) (lf 3825655849)) (node (lf 8191327264458147414166) (lf 8781541969884674048014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419772) (lf 1062964968028782642) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 118209782161559) (lf 7895981161854204739600) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 74769341120520) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 7748515298953851863062) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 28590255439909) (lf 7600842271570151194654) (lf 28590255439909) (lf 28590255439909)) (node (lf 972891882010476680) (lf 8707538819708075819020) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 132507057873069) (lf 1098987168514752538) (lf 132507057873069) (lf 132507057873069)) (lf 810737552788455440)) (node (node (lf 130854635823246) (lf 88520081571852) (lf 130854635823246) (lf 130854635823246)) (node (lf 14027432081) (lf 9076861010750892507148) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 1126027458379579428) (lf 139104664576213) (lf 139104664576213)) (lf 981891931754414110))) (node (node (node (lf 113811198713999) (lf 981896882039767116) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416524441) (lf 1126027460996972648) (lf 12416524441) (lf 12416524441)) (node (lf 1777877) (lf 9003083042754686468110) (lf 1777877) (lf 1777877)) (node (lf 16846151871) (lf 8781541999571487998020) (lf 16846151871) (lf 16846151871))) (node (node (lf 7969822190145161576584) (lf 8043618169236979400728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 499745) (lf 1071931485487153160) (lf 499745) (lf 499745)) (node (lf 1826975) (lf 9076861016248450646038) (lf 1826975) (lf 1826975)) (lf 3457357)) (node (node (lf 57727112224777) (lf 9150422816960100646942) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315496973) (lf 882782497342259212) (lf 7315496973) (lf 7315496973)) (node (lf 61580100878382) (lf 1108015258624950298) (lf 61580100878382) (lf 61580100878382)) (lf 774708756306296856)) (node (node (lf 11879686313) (lf 882787994900373526) (lf 11879686313) (lf 11879686313)) (node (lf 51132995625029) (lf 78068681228302) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986659382) (lf 891820483057057830) (lf 7986659382) (lf 7986659382)) (lf 981891932425502760)))) (node (node (node (node (lf 565257) (lf 918829992434565166) (lf 565257) (lf 565257)) (node (lf 11363716799950966136882) (lf 130852689133594) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 48934106587207) (lf 1125977980355772430) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775325369) (lf 1126015363751493670) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 114910844559503) (lf 1080983768276009050) (lf 114910844559503) (lf 114910844559503)) (node (lf 16778756283) (lf 8559928836122088685576) (lf 16778756283) (lf 16778756283)) (node (lf 138003676356819) (lf 891795194289356822) (lf 138003676356819) (lf 138003676356819)) (node (lf 3457297) (lf 8707908146763358076998) (lf 3457297) (lf 3457297))) (node (node (lf 34636696870935) (lf 6862972507520915324956) (lf 34636696870935) (lf 34636696870935)) (node (lf 5704884293) (lf 9076689871766028861448) (lf 5704884293) (lf 5704884293)) (node (lf 1925315) (lf 115454224154650) (lf 1925315) (lf 1925315)) (lf 3408241)) (node (node (lf 7315365933) (lf 8043618180232095678508) (lf 7315365933) (lf 7315365933)) (node (lf 7449731087) (lf 891789696731332620) (lf 7449731087) (lf 7449731087)) (node (lf 132507192107185) (lf 115454224252964) (lf 132507192107185) (lf 132507192107185)) (lf 783715955829489692))) (node (node (node (lf 1946296333) (lf 981891933230809140) (lf 1946296333) (lf 1946296333)) (node (lf 65424633159703) (lf 108860308766756) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1107963581577969678) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599003) (lf 1071964470836232242) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558702772370) (lf 7600761199080276983824) (lf 116558702772370) (lf 116558702772370)) (node (lf 12685058221) (lf 74769206820872) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1107967979624382486) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 9224435001823744327762) (lf 3408159) (lf 3408159))) (node (node (lf 270367) (lf 8043735265026314502172) (lf 270367) (lf 270367)) (node (lf 14027382921) (lf 639588115316588556) (lf 14027382921) (lf 14027382921)) (node (lf 16040960235) (lf 891820483057057818) (lf 16040960235) (lf 16040960235)) (lf 3441021)) (node (node (lf 3154436111) (lf 9150548947436481200212) (lf 3154436111) (lf 3154436111)) (node (lf 5436465229) (lf 8560181039900245147660) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 1071965570347876388) (lf 16577880275) (lf 16577880275)) (lf 783715955963707422))) (node (node (node (lf 918828892453707914) (lf 927843788759089210) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825639449) (lf 107756703334433) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 8707809036785230168078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245805) (lf 1126015363751493682) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 963870386017198226) (lf 7896161305839299887120) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819292335) (lf 945830694041714696) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 9224254824853300346902) (lf 6376054863) (lf 6376054863)) (lf 3359035)) (node (node (lf 3624206375) (lf 9297942726354516951070) (lf 3624206375) (lf 3624206375)) (node (lf 1044953874766004360) (lf 76969169600524) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 139104396091597) (lf 1062964968028782618) (lf 139104396091597) (lf 139104396091597)) (lf 927831143100301328)) (node (node (lf 3288719377) (lf 1062926486531309580) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 675618011847245838) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 1126030756914511908) (lf 136905641074869) (lf 136905641074869)) (lf 1134996726899245086))) (node (node (node (lf 927828394321764490) (lf 963883580894396494) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1531963) (lf 630578717172793352) (lf 1531963) (lf 1531963)) (node (lf 1777817) (lf 9224480000436622770190) (lf 1777817) (lf 1777817)) (node (lf 137455464202462) (lf 8560235113882099269700) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 50031738740763) (lf 6420178592157042720796) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 882780298319118344) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761937) (lf 9076897045045469675542) (lf 761937) (lf 761937)) (lf 3391829)) (node (node (lf 128105521160329) (lf 8043708244528061857822) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724033677) (lf 1062926485121433612) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194287) (lf 1126030756914511898) (lf 16175194287) (lf 16175194287)) (lf 837759151089598488)) (node (node (lf 16174686377) (lf 1062938032812687382) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230532) (lf 1044913185855062030) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16712130743) (lf 1071964470836232230) (lf 16712130743) (lf 16712130743)) (lf 783720904101576748)))) (node (node (node (node (lf 1170973288927690760) (lf 963877534318641198) (lf 1170973288927690760) (lf 1170973288927690760)) (node (lf 134153036562613) (lf 137449758998554) (lf 134153036562613) (lf 134153036562613)) (node (lf 52232641470535) (lf 945833992576614414) (lf 52232641470535) (lf 52232641470535)) (node (lf 136904835801273) (lf 1108013059601661990) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7674638256168252850316) (lf 1135026963804553306) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124077) (lf 9224011622776840503304) (lf 4094124077) (lf 4094124077)) (node (lf 137453719216338) (lf 1071939182068531222) (lf 137453719216338) (lf 137453719216338)) (node (lf 3408153) (lf 8781713137456840015942) (lf 3408153) (lf 3408153))) (node (node (lf 52231030431771) (lf 8043600157037493141532) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630279) (lf 9002956938666584981512) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 134148203528218) (lf 1597603) (lf 1597603)) (lf 3506545)) (node (node (lf 130304812884109) (lf 8043618184630142189620) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858267791) (lf 1071933684510507020) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057856721) (lf 135247849472036) (lf 132507057856721) (lf 132507057856721)) (lf 878304192388087836))) (node (node (node (lf 42334217707533) (lf 837769597188259894) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669463) (lf 3355754529) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 8560172033800502018062) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 945864778902454322) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 6862900443329807499280) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 891787497707880456) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 945838390623223830) (lf 14832853149) (lf 14832853149)) (node (lf 3522847) (lf 9224435013918372233320) (lf 3522847) (lf 3522847))) (node (node (lf 1319071) (lf 9298140883638609985564) (lf 1319071) (lf 1319071)) (node (lf 15638077637) (lf 8707502790911056789516) (lf 15638077637) (lf 15638077637)) (node (lf 68727060930637) (lf 1071964470836232218) (lf 68727060930637) (lf 68727060930637)) (lf 3383707)) (node (node (lf 61026049777679) (lf 134151224172660) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 9076689873965052117004) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 1044950569250865188) (lf 68727597867093) (lf 68727597867093)) (lf 837759151492251678))) (node (node (node (lf 43432789811215) (lf 981891933633462330) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639513) (lf 115459526115378) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 9224317870850037137422) (lf 5973401625) (lf 5973401625)) (node (lf 1139548161054572732) (lf 1126029657402867762) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10330428900450345598984) (lf 6420178589958019465240) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564847) (lf 1098953083654012936) (lf 1564847) (lf 1564847)) (node (lf 14967070927) (lf 9224263832052555104278) (lf 14967070927) (lf 14967070927)) (lf 3522875)) (node (node (lf 31338833174565) (lf 8043600158137004769310) (lf 31338833174565) (lf 31338833174565)) (node (lf 737356) (lf 1044912086343434252) (lf 737356) (lf 737356)) (node (lf 1135039063399416012) (lf 1126015363751493658) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 981874338628845584)) (node (node (lf 7583703085) (lf 88520215805966) (lf 7583703085) (lf 7583703085)) (node (lf 6040502355) (lf 7305586271203111387150) (lf 6040502355) (lf 6040502355)) (node (lf 1117027414004367540) (lf 108856349179942) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 810740302842593320))) (node (node (node (lf 1187857) (lf 1117005968225271886) (lf 1187857) (lf 1187857)) (node (lf 4228341811) (lf 7748263089678137262088) (lf 4228341811) (lf 4228341811)) (node (lf 6241869851) (lf 882787994900316182) (lf 6241869851) (lf 6241869851)) (node (lf 135255903944894) (lf 9003074065242245660740) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 33537051025421) (lf 7600770212876601507868) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564833) (lf 1062924286098292744) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 107756703219738) (lf 1827037) (lf 1827037)) (lf 3424599)) (node (node (lf 127555698237576) (lf 7896161313535881281566) (lf 127555698237576) (lf 127555698237576)) (node (lf 130305886822541) (lf 1125976880844144652) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040714415) (lf 3355754532) (lf 16040714415) (lf 16040714415)) (lf 954852741401444376)) (node (node (lf 3892740147) (lf 10804822042) (lf 3892740147) (lf 3892740147)) (node (lf 14832804051) (lf 1107963581577773070) (lf 14832804051) (lf 14832804051)) (node (lf 66528440393833) (lf 945864778902454310) (lf 66528440393833) (lf 66528440393833)) (lf 918828892922937388))))) (node (node (node (node (node (lf 1335435) (lf 981891932693938220) (lf 1335435) (lf 1335435)) (node (lf 33538661834789) (lf 10804936730) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368581) (lf 891790796242845710) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955258445950812216) (lf 1107994367903711270) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82209907429036952849072140) (lf 1080980469741125716) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8254873651) (lf 639585915622244360) (lf 8254873651) (lf 8254873651)) (node (lf 67626341195803) (lf 1071939182068449302) (lf 67626341195803) (lf 67626341195803)) (node (lf 3449251) (lf 9224471022924181962820) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020239958028) (lf 9297870667660967264284) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515681) (lf 7748515291257270468616) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 130849265975322) (lf 1810641) (lf 1810641)) (lf 3408225)) (node (node (lf 475182) (lf 9298140884738121613342) (lf 475182) (lf 475182)) (node (lf 1695823) (lf 1044912086343532556) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991999184976) (lf 129749620146212) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 1080953530968047640))) (node (node (node (lf 10268844169) (lf 819754099167117364) (lf 10268844169) (lf 10268844169)) (node (lf 65424767508519) (lf 3355738145) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907527) (lf 1125977980355788814) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056315) (lf 1108016358136594470) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 6346364587667236257808) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 7231799291609604079624) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 882787994900414486) (lf 8389369947) (lf 8389369947)) (node (lf 3375389) (lf 9076897071433748742214) (lf 3375389) (lf 3375389))) (node (node (lf 122606218043535) (lf 8043618171436002656284) (lf 122606218043535) (lf 122606218043535)) (node (lf 14430101703) (lf 9076842994153359736840) (lf 14430101703) (lf 14430101703)) (node (lf 7517052968) (lf 115454224252954) (lf 7517052968) (lf 7517052968)) (lf 3449251)) (node (node (lf 129754989961356) (lf 8043735281518988918842) (lf 129754989961356) (lf 129754989961356)) (node (lf 131406606491791) (lf 7748515293456293724172) (lf 131406606491791) (lf 131406606491791)) (node (lf 1085498367919390896) (lf 1062957271447273508) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 981874339434151964))) (node (node (node (lf 95118293082253) (lf 963870386754863158) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252682399894) (lf 115454224154657) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804653068439) (lf 9224254820455253835790) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727732019261) (lf 1107994367903711282) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 47282624118807) (lf 9297870661063897497616) (lf 47282624118807) (lf 47282624118807)) (node (lf 4228341791) (lf 1098953083653931016) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 1107967979624480790) (lf 14832738461) (lf 14832738461)) (lf 3506479)) (node (node (lf 3020234789) (lf 8043555122140730982430) (lf 3020234789) (lf 3020234789)) (node (lf 15638077577) (lf 675616912469835788) (lf 15638077577) (lf 15638077577)) (node (lf 61579966644268) (lf 1044943972181000218) (lf 61579966644268) (lf 61579966644268)) (lf 756694357259911184)) (node (node (lf 130854635831471) (lf 74769341095944) (lf 130854635831471) (lf 130854635831471)) (node (lf 14027448465) (lf 8707908114877520871436) (lf 14027448465) (lf 14027448465)) (node (lf 68177774944308) (lf 1126015363751493668) (lf 68177774944308) (lf 68177774944308)) (lf 963859941058854942))) (node (node (node (lf 87420906365067) (lf 954875282128011340) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416622761) (lf 1071965573770756166) (lf 12416622761) (lf 12416622761)) (node (lf 1777879) (lf 8781713106670514438158) (lf 1777879) (lf 1777879)) (node (lf 16846348479) (lf 1126035154961088562) (lf 16846348479) (lf 16846348479))) (node (node (lf 14563877015) (lf 9297870665461944008728) (lf 14563877015) (lf 14563877015)) (node (lf 1056831) (lf 891787497707978760) (lf 1056831) (lf 1056831)) (node (lf 14967038111) (lf 9076743922658138800150) (lf 14967038111) (lf 14967038111)) (lf 3506497)) (node (node (lf 57727112241161) (lf 7896044219945569435678) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315497029) (lf 1125976880844062732) (lf 7315497029) (lf 7315497029)) (node (lf 62129856700463) (lf 1126027458379579418) (lf 62129856700463) (lf 62129856700463)) (lf 734172511369134104)) (node (node (lf 11879702697) (lf 1125988427059118094) (lf 11879702697) (lf 11879702697)) (node (lf 8929206032956583854226) (lf 9224047654872394416142) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8054038614) (lf 134148203626534) (lf 8054038614) (lf 8054038614)) (lf 954855490918711336)))) (node (node (node (node (lf 106663500726410) (lf 810743601377476654) (lf 106663500726410) (lf 106663500726410)) (node (lf 64325524299813) (lf 115459526115354) (lf 64325524299813) (lf 64325524299813)) (node (lf 16443416773) (lf 1071934784022020110) (lf 16443416773) (lf 16443416773)) (node (lf 136905775554777) (lf 1071972167417741350) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 97316511015053) (lf 1080981569252753494) (lf 97316511015053) (lf 97316511015053)) (node (lf 12752224443) (lf 7231763262812585050120) (lf 12752224443) (lf 12752224443)) (node (lf 8255135771) (lf 82465922514966) (lf 8255135771) (lf 8255135771)) (node (lf 3375377) (lf 8781596043866528170054) (lf 3375377) (lf 3375377))) (node (node (lf 990895282853224588) (lf 7527046286976412385308) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1630403) (lf 7748524298456525225992) (lf 1630403) (lf 1630403)) (node (lf 1712289) (lf 3355754522) (lf 1712289) (lf 1712289)) (lf 3514795)) (node (node (lf 4094009381) (lf 8043618178033072422952) (lf 4094009381) (lf 4094009381)) (node (lf 7449731143) (lf 1107962482066243596) (lf 7449731143) (lf 7449731143)) (node (lf 111225898279994892218925104) (lf 137447141064740) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 878288799225069596))) (node (node (node (lf 9597722763) (lf 954862087988478004) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 107760797122596) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 1044913185855258638) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255127610) (lf 945863679390810162) (lf 8255127610) (lf 8255127610))) (node (node (lf 14295670937) (lf 6346382602065745772560) (lf 14295670937) (lf 14295670937)) (node (lf 12685107381) (lf 8781325793804024987656) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 1062931982679588886) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 9224416987425234813010) (lf 3490077) (lf 3490077))) (node (node (lf 999903581619609742) (lf 8043699236229295472668) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 15637995717) (lf 9224470989938833129480) (lf 15637995717) (lf 15637995717)) (node (lf 16175145129) (lf 134148203626522) (lf 16175145129) (lf 16175145129)) (lf 3375485)) (node (node (lf 3288719375) (lf 9298140900131284402234) (lf 3288719375) (lf 3288719375)) (node (lf 1071978771065200782) (lf 9002893890470824935436) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16846332147) (lf 945864778902454308) (lf 16846332147) (lf 16846332147)) (lf 1134996726765027356))) (node (node (node (lf 774704907479523466) (lf 1116992774085738550) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825655833) (lf 129751030005798) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 9002902898769591320590) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 1071972167417741362) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118209782210711) (lf 8043555114444149587984) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325111) (lf 74770146426888) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 8781532967083465801750) (lf 6376087639) (lf 6376087639)) (lf 3359031)) (node (node (lf 30239724216359) (lf 8043564129339985739806) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044949476048404616) (lf 9076473701182937939980) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 139104127639757) (lf 1107994367903711258) (lf 139104127639757) (lf 139104127639757)) (lf 819744752043212816)) (node (node (lf 1450033) (lf 88520081588236) (lf 1450033) (lf 1450033)) (node (lf 1974481) (lf 9224434963340837355532) (lf 1974481) (lf 1974481)) (node (lf 139104664576181) (lf 1099008059235991588) (lf 139104664576181) (lf 139104664576181)) (lf 1080953531370700830))) (node (node (node (lf 113810124955787) (lf 1080976071694614604) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711622825) (lf 1126029660020228204) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 9076870019049658892302) (lf 16711885013) (lf 16711885013)) (node (lf 16577847519) (lf 9002902928456405270596) (lf 16577847519) (lf 16577847519))) (node (node (lf 32437673631771) (lf 7896161310237346398232) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 1098953083654029320) (lf 466993) (lf 466993)) (node (lf 778333) (lf 9003083047152732979222) (lf 778333) (lf 778333)) (lf 3359055)) (node (node (lf 89464347826477860678582280) (lf 9297996769550045495326) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551661581) (lf 891789696731217932) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449722926) (lf 1126029657402867738) (lf 7449722926) (lf 7449722926)) (lf 783715955561054232)) (node (node (lf 11879686289) (lf 882787998994300950) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158341) (lf 882783596853805070) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 945863679390810150) (lf 16712130803) (lf 16712130803)) (lf 1080956280485314600)))) (node (node (node (node (lf 303117) (lf 927837191689322542) (lf 303117) (lf 303117)) (node (lf 11363716799950966136868) (lf 134151224066074) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426915254355) (lf 78068681326606) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641238745) (lf 1062977062656868390) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 97316510998665) (lf 1080983770423492698) (lf 97316510998665) (lf 97316510998665)) (node (lf 16778772667) (lf 8707502788712033533960) (lf 16778772667) (lf 16778772667)) (node (lf 122060556427474) (lf 945838390623109142) (lf 122060556427474) (lf 122060556427474)) (node (lf 3490065) (lf 8781695123058330501190) (lf 3490065) (lf 3490065))) (node (node (lf 52228882915351) (lf 8043564128240474112028) (lf 52228882915351) (lf 52228882915351)) (node (lf 5637767237) (lf 9224263824355973709832) (lf 5637767237) (lf 5637767237)) (node (lf 1925283) (lf 127550328455194) (lf 1925283) (lf 1925283)) (lf 3441009)) (node (node (lf 7315234829) (lf 8043699245025388494892) (lf 7315234829) (lf 7315234829)) (node (lf 61029271330831) (lf 945832893065084940) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507192074449) (lf 127550328553508) (lf 132507192074449) (lf 132507192074449)) (lf 810737553593761820))) (node (node (node (lf 3020038157) (lf 1080962877555081268) (lf 3020038157) (lf 3020038157)) (node (lf 93694038668630720082395158) (lf 127550328438817) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976631495) (lf 1125977980355887118) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980598971) (lf 1098986069003108402) (lf 16980598971) (lf 16980598971))) (node (node (lf 116560313385106) (lf 8043483056850111528976) (lf 116560313385106) (lf 116560313385106)) (node (lf 12685058205) (lf 74769341038600) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 1125982378402299926) (lf 14832853205) (lf 14832853205)) (node (lf 3440927) (lf 9003083080138081812562) (lf 3440927) (lf 3440927))) (node (node (lf 270365) (lf 8043744272225569259548) (lf 270365) (lf 270365)) (node (lf 15638143175) (lf 639588115450806284) (lf 15638143175) (lf 15638143175)) (node (lf 16846266603) (lf 945863679390810138) (lf 16846266603) (lf 16846266603)) (lf 3473789)) (node (node (lf 7449468967) (lf 88520082333708) (lf 7449468967) (lf 7449468967)) (node (lf 7583965263) (lf 8707754992490189996044) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 1098987168514752548) (lf 16846315731) (lf 16846315731)) (lf 878297595452440606))) (node (node (node (lf 918828892453732493) (lf 954865386523361338) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639541) (lf 107762944606258) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 8781596013080202592270) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 1062977062656868402) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 963870386419859607) (lf 5829873772398985314328) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819292319) (lf 1044909887320260616) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 7748524306153106620438) (lf 6376054815) (lf 6376054815)) (lf 3391803)) (node (node (lf 3624255527) (lf 6862999530218191224862) (lf 3624255527) (lf 3624255527)) (node (lf 6107553869) (lf 882782497342177292) (lf 6107553869) (lf 6107553869)) (node (lf 139104396091565) (lf 1071972167417741338) (lf 139104396091565) (lf 139104396091565)) (lf 954852740864573456)) (node (node (lf 7583703087) (lf 1098966829160628236) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 675618011981463566) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664330421) (lf 1126034055449444388) (lf 139104664330421) (lf 139104664330421)) (lf 1135014319085289502))) (node (node (node (lf 927837190414786698) (lf 963883583041880142) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094124083) (lf 630578717978099720) (lf 4094124083) (lf 4094124083)) (node (lf 16711884953) (lf 82465788215318) (lf 16711884953) (lf 16711884953)) (node (lf 137455464202430) (lf 8781596042767016542276) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 49481915793435) (lf 6641539521041959993372) (lf 49481915793435) (lf 49481915793435)) (node (lf 1564861) (lf 891787497708077064) (lf 1564861) (lf 1564861)) (node (lf 1056857) (lf 9224480004834669281302) (lf 1056857) (lf 1056857)) (lf 3424597)) (node (node (lf 101166882300040) (lf 8855364983772758523934) (lf 101166882300040) (lf 101166882300040)) (node (lf 130306155323533) (lf 1071933684510392332) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507191861423) (lf 1108019656671526938) (lf 132507191861423) (lf 132507191861423)) (lf 878304192119652376)) (node (node (lf 16174686353) (lf 1071945232067444758) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530437) (lf 1062927584632979470) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577650871) (lf 1098986069003108390) (lf 16577650871) (lf 16577650871)) (lf 810742501865848876)))) (node (node (node (node (lf 1122313) (lf 981880387217866798) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 137447611514906) (lf 1499191) (lf 1499191)) (node (lf 65427317907539) (lf 1044913185855160334) (lf 65427317907539) (lf 65427317907539)) (node (lf 1121531563521933528) (lf 1071986461069115430) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7674638256168252850312) (lf 1117024659922944112) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 675614712641273864) (lf 4094124061) (lf 4094124061)) (node (lf 137453853434066) (lf 1098960780235407382) (lf 137453853434066) (lf 137453853434066)) (node (lf 3424537) (lf 9076861042636729712710) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614550798358) (lf 7527109337371195686940) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5772001351) (lf 9076743914961557405704) (lf 5772001351) (lf 5772001351)) (node (lf 133056612024482) (lf 135247849373722) (lf 133056612024482) (lf 133056612024482)) (lf 3539313)) (node (node (lf 103365905588364) (lf 8043618185729653817398) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967695) (lf 1098955282677383180) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057856689) (lf 137447141163044) (lf 132507057856689) (lf 132507057856689)) (lf 918823944650850332))) (node (node (node (lf 42334217805837) (lf 918834390481076278) (lf 42334217805837) (lf 42334217805837)) (node (lf 104465954168982) (lf 107756703236129) (lf 104465954168982) (lf 104465954168982)) (node (lf 118211661586583) (lf 8707745986390446866446) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 1044943972181000242) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 30238650343447) (lf 7600770206279531741200) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 945830694041632776) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 1044917583901769750) (lf 14832804045) (lf 14832804045)) (node (lf 3424553) (lf 9003083092232709718120) (lf 3424553) (lf 3424553))) (node (node (lf 1319069) (lf 6862945487022662680606) (lf 1319069) (lf 1319069)) (node (lf 14027366537) (lf 8781289767206029213708) (lf 14027366537) (lf 14027366537)) (node (lf 68727060930605) (lf 1098986069003108378) (lf 68727060930605) (lf 68727060930605)) (lf 734170311808974864)) (node (node (lf 91277957943850287122137102) (lf 137449759055994) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965201) (lf 8560235083095773691916) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 1062964968028782628) (lf 68727597867061) (lf 68727597867061)) (lf 878304192522305566))) (node (node (node (lf 43433863553039) (lf 1080966176089964602) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 127554154201138) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 8707908115977032499214) (lf 8120901717) (lf 8120901717)) (node (lf 1139548160517701820) (lf 1108016358136594482) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10330573028833030774806) (lf 6862900447727854010392) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564831) (lf 1107960283042971656) (lf 1564831) (lf 1564831)) (node (lf 1827035) (lf 8560235088593331830806) (lf 1827035) (lf 1827035)) (lf 3375425)) (node (node (lf 22542605918217) (lf 8855256897381701435422) (lf 22542605918217) (lf 22542605918217)) (node (lf 737358) (lf 1062926485121351692) (lf 737358) (lf 737358)) (node (lf 1135039063399415980) (lf 1062977062656868378) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 981891930814890000)) (node (node (lf 3288670225) (lf 945844441963970574) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 7748308128972945932302) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513849524) (lf 115454224252966) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 819747502097350696))) (node (node (node (lf 9346855575561) (lf 1135020366734786638) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341787) (lf 8707493781512778776584) (lf 4228341787) (lf 4228341787)) (node (lf 67626206978075) (lf 891795194289274902) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056893) (lf 9076861041537218084932) (lf 1056893) (lf 1056893))) (node (node (lf 51129237069837) (lf 7895918118056491204636) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548473) (lf 1071931485487251464) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 108856349065242) (lf 1827033) (lf 1827033)) (lf 3539287)) (node (node (lf 1044936280432255112) (lf 8043735266125826129950) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 130306960629901) (lf 76969169698828) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080995317913600174) (lf 107756703236132) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 963859940656201752)) (node (node (lf 3892756531) (lf 2550407194) (lf 3892756531) (lf 3892756531)) (node (lf 134704470319301) (lf 1125977980355690510) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393817) (lf 1044943972181000230) (lf 66528440393817) (lf 66528440393817)) (lf 927836092177694764))))) (node (node (node (node (node (lf 1597579) (lf 1080958479508570156) (lf 1597579) (lf 1597579)) (node (lf 64325524299827) (lf 8657453082) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206597) (lf 945833992576598030) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445145505848) (lf 1126008766681628710) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82209907429036952849072136) (lf 1117009266760155220) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67623924949019) (lf 639585916293333000) (lf 67623924949019) (lf 67623924949019)) (node (lf 8255135827) (lf 1098960780235325462) (lf 8255135827) (lf 8255135827)) (node (lf 3482023) (lf 9224480030123436720196) (lf 3482023) (lf 3482023))) (node (node (lf 12684861581) (lf 6862945485923151052828) (lf 12684861581) (lf 12684861581)) (node (lf 1450145) (lf 8707745983091911983112) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 134148203511834) (lf 1810593) (lf 1810593)) (lf 3440993)) (node (node (lf 1417261) (lf 9150666011339979096094) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1062926485121449996) (lf 5436465223) (lf 5436465223)) (node (lf 111225898279995991999184944) (lf 130849265991716) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 1116982327987077144))) (node (node (node (lf 11342585993) (lf 837768497676632116) (lf 11342585993) (lf 11342585993)) (node (lf 34638307680295) (lf 8657453092) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907479) (lf 882783596854001678) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727731871803) (lf 1108019656671526950) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14295474323) (lf 6420151563962208682000) (lf 14295474323) (lf 14295474323)) (node (lf 4094009373) (lf 7305586267904576503816) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 891795194289373206) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 9224471024023693590598) (lf 3391773) (lf 3391773))) (node (node (lf 855771900802154638) (lf 8855274910680699322396) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 117661570228418) (lf 8781713103371979554824) (lf 117661570228418) (lf 117661570228418)) (node (lf 8053923880) (lf 127550328553498) (lf 8053923880) (lf 8053923880)) (lf 3473785)) (node (node (lf 1062952877965025420) (lf 8043744288718243676218) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1071978771065200838) (lf 8560172032700990390284) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1085498367650955440) (lf 1071964470836232228) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 981891931620196380))) (node (node (node (lf 112710479126669) (lf 963877534855512118) (lf 112710479126669) (lf 112710479126669)) (node (lf 1515577) (lf 127550328455201) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 7748524301755060109326) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 1126008766681628722) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100615985504407) (lf 6862963493724590800912) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309039) (lf 1107960283042889736) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 1125982378402398230) (lf 16980353181) (lf 16980353181)) (lf 3375413)) (node (node (lf 3557105701) (lf 8855211861385427648542) (lf 3557105701) (lf 3557105701)) (node (lf 15638143113) (lf 675616913275142156) (lf 15638143113) (lf 15638143113)) (node (lf 68177036410924) (lf 1062958370958917658) (lf 68177036410924) (lf 68177036410924)) (lf 774708755769425936)) (node (node (lf 130853696299150) (lf 1044909887320236040) (lf 130853696299150) (lf 130853696299150)) (node (lf 1712333) (lf 8781713105571002810380) (lf 1712333) (lf 1712333)) (node (lf 65978550091828) (lf 1071984262045827108) (lf 65978550091828) (lf 65978550091828)) (lf 963877533244899358))) (node (node (node (lf 96217938927759) (lf 963882481382768716) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622745) (lf 1071972167417741345) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 9003074035555431710734) (lf 16711885015) (lf 16711885015)) (node (lf 16846282975) (lf 7748524331441874059332) (lf 16846282975) (lf 16846282975))) (node (node (lf 101715094462601) (lf 7600842268271616311320) (lf 101715094462601) (lf 101715094462601)) (node (lf 499769) (lf 945830694041731080) (lf 499769) (lf 499769)) (node (lf 1827023) (lf 9224317875248083648534) (lf 1827023) (lf 1827023)) (lf 3522881)) (node (node (lf 57727649128485) (lf 8043618172535514284062) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167947789) (lf 76968364376076) (lf 5167947789) (lf 5167947789)) (node (lf 7517102158) (lf 1071986461069115418) (lf 7517102158) (lf 7517102158)) (lf 734173610880778264)) (node (node (lf 11879702673) (lf 88520752578582) (lf 11879702673) (lf 11879702673)) (node (lf 8929206034056095482002) (lf 78067741704206) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8054038582) (lf 135247849472038) (lf 8054038582) (lf 8054038582)) (lf 963862690173468712)))) (node (node (node (node (lf 106505) (lf 819750800632234030) (lf 106505) (lf 106505)) (node (lf 11363464596172608782372) (lf 127554154201114) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9003002018649834406084) (lf 1098956382188896270) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775456473) (lf 1098993765584617510) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 114908697059469) (lf 1117010366271782998) (lf 114908697059469) (lf 114908697059469)) (node (lf 137451705696443) (lf 7305550239107557474312) (lf 137451705696443) (lf 137451705696443)) (node (lf 104576584825608357357961242) (lf 82466727821334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408145) (lf 9076743949046417866822) (lf 3408145) (lf 3408145))) (node (node (lf 1302559) (lf 8043555121041219354652) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 8707754990291166740488) (lf 1728707) (lf 1728707)) (node (lf 999920078052524192) (lf 107756703236122) (lf 999920078052524192) (lf 999920078052524192)) (lf 3539297)) (node (node (lf 3020201997) (lf 7896134297435675148328) (lf 3020201997) (lf 3020201997)) (node (lf 5302181903) (lf 1125976880844161036) (lf 5302181903) (lf 5302181903)) (node (lf 132507192107241) (lf 107756703334436) (lf 132507192107241) (lf 132507192107241)) (lf 756694358065217564))) (node (node (node (lf 9530605707) (lf 963869287243235380) (lf 9530605707) (lf 9530605707)) (node (lf 65424633258007) (lf 108856349065249) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 1062927584633176078) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599027) (lf 1044942872669356082) (lf 16980599027) (lf 16980599027))) (node (node (lf 14295670941) (lf 6420169578360718196752) (lf 14295670941) (lf 14295670941)) (node (lf 12685107373) (lf 9002686722688942260232) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 1071939182068547606) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 9003074072938827055186) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627843072142) (lf 8043708243428550230044) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13356277897) (lf 9224479997138087886856) (lf 13356277897) (lf 13356277897)) (node (lf 16712016041) (lf 135247849472026) (lf 16712016041) (lf 16712016041)) (lf 3391869)) (node (node (lf 7449485359) (lf 7896161338824648720460) (lf 7449485359) (lf 7449485359)) (node (lf 1071978770998018190) (lf 9076680866765797359628) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 1044943972181000228) (lf 16443662547) (lf 16443662547)) (lf 756694358199435294))) (node (node (node (lf 918820095555379338) (lf 1135007172595253302) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639543) (lf 134148203528225) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 9076689875064563744782) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852675792889672121417788) (lf 1098993765584617522) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 819742003801809042) (lf 9297933711458680799248) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819325103) (lf 882780298319003656) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 9002893895968383074326) (lf 6376087631) (lf 6376087631)) (lf 3424567)) (node (node (lf 29689901285415) (lf 8855220868584682405918) (lf 29689901285415) (lf 29689901285415)) (node (lf 1044953874094915720) (lf 76968230076428) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 139104127639725) (lf 1126008766681628698) (lf 139104127639725) (lf 139104127639725)) (lf 837759150552727568)) (node (node (lf 3288719405) (lf 882794047046451212) (lf 3288719405) (lf 3288719405)) (node (lf 1712273) (lf 9224470992137856385036) (lf 1712273) (lf 1712273)) (node (lf 139104933028053) (lf 1126029657402867748) (lf 139104933028053) (lf 139104933028053)) (lf 1080971123556745246))) (node (node (node (lf 113811198828687) (lf 1117004868713644108) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622809) (lf 5239505895649074839560) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 9224443971639603740686) (lf 14564368537) (lf 14564368537)) (node (lf 16577847487) (lf 9076689904751377694788) (lf 16577847487) (lf 16577847487))) (node (node (lf 50029859676187) (lf 6198817663272125448220) (lf 50029859676187) (lf 50029859676187)) (node (lf 401441) (lf 1107960283042988040) (lf 401441) (lf 401441)) (node (lf 778321) (lf 9076870023447705403414) (lf 778321) (lf 778321)) (lf 3457359)) (node (node (lf 89464347826477860678565896) (lf 8043699237328807100446) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100344827939109294114897932) (lf 945832893064970252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194347) (lf 1099009158747635738) (lf 16175194347) (lf 16175194347)) (lf 810737553325326360)) (node (node (lf 16174686381) (lf 891801246972297238) (lf 16174686381) (lf 16174686381)) (node (lf 12544200349672429731908) (lf 891790796242763790) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775538359) (lf 1044942872669356070) (lf 136905775538359) (lf 136905775538359)) (lf 1116985077504344104)))) (node (node (node (node (lf 565261) (lf 927848737299611694) (lf 565261) (lf 565261)) (node (lf 16443187381) (lf 135250735710234) (lf 16443187381) (lf 16443187381)) (node (lf 65426915254343) (lf 882783596853903374) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641238713) (lf 1071984262045827110) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 114908697043081) (lf 1117012565295038554) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548349) (lf 9002650693891923230728) (lf 1548349) (lf 1548349)) (node (lf 1126021967399051474) (lf 1044917583901655062) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3522833) (lf 9076843028238220197958) (lf 3522833) (lf 3522833))) (node (node (lf 34636696870927) (lf 8043591149838238384156) (lf 34636696870927) (lf 34636696870927)) (node (lf 14295867589) (lf 8707809033486695284744) (lf 14295867589) (lf 14295867589)) (node (lf 1990851) (lf 129749620146202) (lf 1990851) (lf 1990851)) (lf 3457393)) (node (node (lf 59926403915789) (lf 7600896323561772761134) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 1044912086343630860) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192074417) (lf 129749620244516) (lf 132507192074417) (lf 132507192074417)) (lf 819744752848519196))) (node (node (node (lf 24740957921293) (lf 1116991674574110772) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 127554154201124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068499) (lf 7305793436785970806798) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067163867) (lf 1107993268392067122) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 116560313417874) (lf 6198817656675055681552) (lf 116560313417874) (lf 116560313417874)) (node (lf 16980091061) (lf 74770146344968) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 882787994900512790) (lf 14832853197) (lf 14832853197)) (node (lf 3473695) (lf 9224444009022999085138) (lf 3473695) (lf 3473695))) (node (node (lf 270361) (lf 8855419025868775440412) (lf 270361) (lf 270361)) (node (lf 14564253833) (lf 639588116256112652) (lf 14564253833) (lf 14564253833)) (node (lf 16846282987) (lf 1044942872669356058) (lf 16846282987) (lf 16846282987)) (lf 3506557)) (node (node (lf 7449600047) (lf 88520216551438) (lf 7449600047) (lf 7449600047)) (node (lf 5436465169) (lf 8781541968785162420236) (lf 5436465169) (lf 5436465169)) (node (lf 1126035163149394130) (lf 1107994367903711268) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 810737553727979550))) (node (node (node (lf 1171471) (lf 963872585778118714) (lf 1171471) (lf 1171471)) (node (lf 3825541145) (lf 107760797122610) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 9002956941965119864846) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 1071984262045827122) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 963870386419851410) (lf 6862891440528599253016) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564855) (lf 1062924286098178056) (lf 1564855) (lf 1564855)) (node (lf 6375989279) (lf 8560181045397803286550) (lf 6375989279) (lf 6375989279)) (lf 3440955)) (node (node (lf 1384489) (lf 6863008537417445982238) (lf 1384489) (lf 1384489)) (node (lf 6040436812) (lf 891789696731136012) (lf 6040436812) (lf 6040436812)) (node (lf 132507057627309) (lf 1098993765584617498) (lf 132507057627309) (lf 132507057627309)) (lf 963859940119330832)) (node (node (lf 3288703017) (lf 88520215707662) (lf 3288703017) (lf 3288703017)) (node (lf 5772050515) (lf 675618012786769934) (lf 5772050515) (lf 5772050515)) (node (lf 1135043461982863572) (lf 1126035154961088548) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 774711505823563816))) (node (node (node (lf 927837191354318991) (lf 981897979403911246) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124059) (lf 7231754255613330292744) (lf 4094124059) (lf 4094124059)) (node (lf 1794139) (lf 82465922433046) (lf 1794139) (lf 1794139)) (node (lf 137455464071358) (lf 9224317900536851087428) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 49481915809819) (lf 6862900449926877265948) (lf 49481915809819) (lf 49481915809819)) (node (lf 1564857) (lf 945830694041829384) (lf 1564857) (lf 1564857)) (node (lf 1056849) (lf 2550431770) (lf 1056849) (lf 1056849)) (lf 3359063)) (node (node (lf 127555698294953) (lf 9150512888952648220702) (lf 127555698294953) (lf 127555698294953)) (node (lf 130306960629957) (lf 1098955282677268492) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943823) (lf 1126034055449444378) (lf 16040943823) (lf 16040943823)) (lf 918823944382414872)) (node (node (lf 32439284441139) (lf 1098966829831716886) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368595) (lf 1071934784021938190) (lf 14564368595) (lf 14564368595)) (node (lf 1117028513516011702) (lf 1107993268392067110) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 819749701120606252)))) (node (node (node (node (lf 1677860873) (lf 1080959579020197934) (lf 1677860873) (lf 1677860873)) (node (lf 31339772796967) (lf 2550431777) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003847) (lf 1062927584633077774) (lf 65426781003847) (lf 65426781003847)) (node (lf 1121531563521802424) (lf 1099008059235991590) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7674638256168252833928) (lf 1135039058432458864) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 675614713312362504) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 1107967979624366102) (lf 1810525) (lf 1810525)) (node (lf 3473689) (lf 9224434995226674561094) (lf 3473689) (lf 3473689))) (node (node (lf 86441664369572614550798350) (lf 7600896313666168111132) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 639047) (lf 9224317867551502254088) (lf 639047) (lf 639047)) (node (lf 1908841) (lf 137447141064730) (lf 1908841) (lf 1908841)) (lf 3375481)) (node (node (lf 129754989985965) (lf 8043699252721969889338) (lf 129754989985965) (lf 129754989985965)) (node (lf 131406606491847) (lf 1107962482066341900) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507057660081) (lf 891820483057057828) (lf 132507057660081) (lf 132507057660081)) (lf 927831143905607708))) (node (node (node (lf 86321394720907) (lf 927841589735833654) (lf 86321394720907) (lf 86321394720907)) (node (lf 135252682408119) (lf 107762944606246) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804116164759) (lf 8781532962685419290638) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 1062958370958917682) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 8043492064049366286352) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 1044909887320178696) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 1062931982679687190) (lf 16980353237) (lf 16980353237)) (node (lf 3522857) (lf 9224471044914414518380) (lf 3522857) (lf 3522857))) (node (node (lf 1319065) (lf 8043537107742221467678) (lf 1319065) (lf 1319065)) (node (lf 15638143173) (lf 9002650696090946486284) (lf 15638143173) (lf 15638143173)) (node (lf 62129722466349) (lf 1107993268392067098) (lf 62129722466349) (lf 62129722466349)) (lf 734172510832263184)) (node (node (lf 131403519221903) (lf 639585916092006408) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448525) (lf 8707809035685718540300) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 1071972167417741348) (lf 66528305913909) (lf 66528305913909)) (lf 918823944785068062))) (node (node (node (lf 43433863667727) (lf 1116994973108994106) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 137447141163041) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 9003056021156922195982) (lf 5973385241) (lf 5973385241)) (node (lf 1139544861982818492) (lf 1126030756914511922) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 84628054252200188107210760) (lf 7600770210677578252312) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516157) (lf 1125974681820889096) (lf 516157) (lf 516157)) (node (lf 14967070879) (lf 8707809041183276679190) (lf 14967070879) (lf 14967070879)) (lf 3408193)) (node (node (lf 57727112241189) (lf 9297978755151535980574) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 1071933684510310412) (lf 1679437) (lf 1679437)) (node (lf 1080994218401956012) (lf 1071984262045827098) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1080953530431176720)) (node (node (lf 7583703081) (lf 1062938032275816462) (lf 7583703081) (lf 7583703081)) (node (lf 8929206034056162730178) (lf 8559964868217642598414) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982617780) (lf 127550328553510) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 837761900606865448))) (node (node (node (lf 44533509398537) (lf 963886879429279828) (lf 44533509398537) (lf 44533509398537)) (node (lf 8254906427) (lf 9076428662987640897544) (lf 8254906427) (lf 8254906427)) (node (lf 6376087635) (lf 945838390623027222) (lf 6376087635) (lf 6376087635)) (node (lf 1056889) (lf 9224434994127162933316) (lf 1056889) (lf 1056889))) (node (node (lf 10478020867438799962124) (lf 8043492070646436053020) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548465) (lf 1107960283043086344) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 115454224138266) (lf 1827025) (lf 1827025)) (lf 3359067)) (node (node (lf 3959808045) (lf 8043744273325080887326) (lf 3959808045) (lf 3959808045)) (node (lf 1062970472298815684) (lf 882782497342275596) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1974385) (lf 108856349081636) (lf 1974385) (lf 1974385)) (lf 963877532842246168)) (node (node (lf 1482805) (lf 10804838426) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 78067876003854) (lf 14295916741) (lf 14295916741)) (node (lf 66528440393785) (lf 1062958370958917670) (lf 66528440393785) (lf 66528440393785)) (lf 954857689941966892))))) (node (node (node (node (node (lf 1335443) (lf 1116987276527599660) (lf 1335443) (lf 1335443)) (node (lf 64324987412517) (lf 107762944606234) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832804037) (lf 1044913185855143950) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955257345633878072) (lf 1044950569250865190) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82209907429036952849055752) (lf 1135023665269669972) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8254873627) (lf 639585916427550728) (lf 8254873627) (lf 8254873627)) (node (lf 6107586587) (lf 1107967979624284182) (lf 6107586587) (lf 6107586587)) (node (lf 3514795) (lf 8560235114981610897478) (lf 3514795) (lf 3514795))) (node (node (lf 14832345229) (lf 8043537106642709839900) (lf 14832345229) (lf 14832345229)) (node (lf 855787295642878112) (lf 8781532959386884407304) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1777873) (lf 135247849357338) (lf 1777873) (lf 1777873)) (lf 3473761)) (node (node (lf 3288703013) (lf 9298239963929923944478) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 1071933684510408716) (lf 7449747535) (lf 7449747535)) (node (lf 111225898279995991998988336) (lf 134148203528228) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 1134996726496591896))) (node (node (node (lf 11342651529) (lf 918833290969448500) (lf 11342651529) (lf 11342651529)) (node (lf 65425170161715) (lf 107756703219745) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426780905495) (lf 891790796242960398) (lf 65426780905495) (lf 65426780905495)) (node (lf 8322506842) (lf 1126035154961088550) (lf 8322506842) (lf 8322506842))) (node (node (lf 12147990681) (lf 7600743184681767469072) (lf 12147990681) (lf 12147990681)) (node (lf 8389107757) (lf 7748308125674411048968) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 945838390623125526) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 9224480031222948347974) (lf 3440925) (lf 3440925))) (node (node (lf 999887088878010510) (lf 9150422815860589019164) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14027382981) (lf 9224434961141814099976) (lf 14027382981) (lf 14027382981)) (node (lf 16712081641) (lf 129749620244506) (lf 16712081641) (lf 16712081641)) (lf 3506553)) (node (node (lf 1433647) (lf 8855419042361449857082) (lf 1433647) (lf 1433647)) (node (lf 999913480378695822) (lf 8707745985290935238668) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1085497268139327664) (lf 1107993268392067108) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1080953531236483100))) (node (node (node (lf 112711552868493) (lf 981884785264377910) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655861) (lf 127552006717478) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 8707754993589701623822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419804) (lf 1044950569250865202) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118208171548823) (lf 7527046280379342618640) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 1125974681820807176) (lf 4228309023) (lf 4228309023)) (node (lf 9298154428528259072156) (lf 7305793441184017317910) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3391797)) (node (node (lf 3557138469) (lf 6862972508620426952734) (lf 3557138469) (lf 3557138469)) (node (lf 1044953874766020804) (lf 7305586270103599759372) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 132507057873101) (lf 1071965570347876378) (lf 132507057873101) (lf 132507057873101)) (lf 783715955024183312)) (node (node (lf 1071961176731410574) (lf 88520081489932) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948557) (lf 9003074034455920082956) (lf 16174948557) (lf 16174948557)) (node (lf 68177573347380) (lf 1108013059601661988) (lf 68177573347380) (lf 68177573347380)) (lf 981874339568369694))) (node (node (node (lf 113810124972175) (lf 981896879892283468) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622837) (lf 1108013059601661985) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 9224434964440348983310) (lf 14564384921) (lf 14564384921)) (node (lf 16846282943) (lf 8560181070686570725444) (lf 16846282943) (lf 16846282943))) (node (node (lf 119309428007063) (lf 7896026202248525037592) (lf 119309428007063) (lf 119309428007063)) (node (lf 499761) (lf 1044909887320277000) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 9076843001849941131286) (lf 14966972575) (lf 14966972575)) (lf 3547567)) (node (node (lf 57728185999397) (lf 8855274911780210950174) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315628109) (lf 76969169682444) (lf 7315628109) (lf 7315628109)) (node (lf 7517102126) (lf 1099008059235991578) (lf 7517102126) (lf 7517102126)) (lf 756694357796782104)) (node (node (lf 16174686383) (lf 82472029437974) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 78067875921934) (lf 1744981) (lf 1744981)) (node (lf 65978684325942) (lf 137447141163046) (lf 65978684325942) (lf 65978684325942)) (lf 981877088682983464)))) (node (node (node (node (lf 303113) (lf 837765199141748782) (lf 303113) (lf 303113)) (node (lf 93091568025198314593337380) (lf 129753177489434) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1107963581577854990) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 1108000964973576230) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 114908697059465) (lf 1135024764781297750) (lf 114908697059465) (lf 114908697059465)) (node (lf 137451705696443) (lf 7748272096877392019464) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003542139091) (lf 882787994900398102) (lf 138003542139091) (lf 138003542139091)) (node (lf 3440913) (lf 9224317901636362715206) (lf 3440913) (lf 3440913))) (node (node (lf 17044242358287) (lf 9297933718055750565916) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 8781541966586139164680) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 108856349081626) (lf 1990891) (lf 1990891)) (lf 3375473)) (node (node (lf 7315234853) (lf 7527109346167288709164) (lf 7315234853) (lf 7315234853)) (node (lf 7449862223) (lf 882782497342373900) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107217) (lf 108856349179940) (lf 132507192107217) (lf 132507192107217)) (lf 774708756574732316))) (node (node (node (lf 1155085) (lf 981883685752750132) (lf 1155085) (lf 1155085)) (node (lf 65425170161703) (lf 108862456250404) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415303) (lf 1071934784022134798) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599019) (lf 1062957271447273522) (lf 16980599019) (lf 16980599019))) (node (node (lf 98966516727954) (lf 6862891436130552741904) (lf 98966516727954) (lf 98966516727954)) (node (lf 12685107357) (lf 9076473698983914684424) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 1098960780235423766) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 9076861049233799479378) (lf 3359007) (lf 3359007))) (node (node (lf 1318945) (lf 7896161312436369653788) (lf 1318945) (lf 1318945)) (node (lf 15638077639) (lf 639588114645499916) (lf 15638077639) (lf 15638077639)) (node (lf 136355549880488) (lf 137447141163034) (lf 136355549880488) (lf 136355549880488)) (lf 3416479)) (node (node (lf 4228243495) (lf 8043744303011894837332) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 9224254819355742208012) (lf 1712209) (lf 1712209)) (node (lf 16846348531) (lf 1062958370958917668) (lf 16846348531) (lf 16846348531)) (lf 774708756708950046))) (node (node (node (lf 918828891648401546) (lf 918836589504331834) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825639465) (lf 134151224066086) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061472918) (lf 9224263827654508593166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792886373586534460) (lf 1108000964973576242) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 963857191877664914) (lf 8043618164838932889616) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564859) (lf 891787497707962376) (lf 1564859) (lf 1564859)) (node (lf 6376087583) (lf 9076680872263355498518) (lf 6376087583) (lf 6376087583)) (lf 3506487)) (node (node (lf 3087335463) (lf 9150368773764572102686) (lf 3087335463) (lf 3087335463)) (node (lf 1044953874766020744) (lf 76968364294156) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 130307900154029) (lf 1044950569250865178) (lf 130307900154029) (lf 130307900154029)) (lf 918823943845543952)) (node (node (lf 3288719401) (lf 891801246301208588) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 675618011176157198) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 1108016358136594468) (lf 139104933028021) (lf 139104933028021)) (lf 1116982328389730334))) (node (node (node (lf 783713206245908618) (lf 1135019267223158860) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9150418326558640242840) (lf 630578717038575624) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 2040025) (lf 9076897040647423164430) (lf 2040025) (lf 2040025)) (node (lf 16577716415) (lf 9224263857341322543172) (lf 16577716415) (lf 16577716415))) (node (node (lf 50031738724379) (lf 6346391615862070296604) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056817) (lf 1125974681820905480) (lf 1056817) (lf 1056817)) (node (lf 761945) (lf 9224443976037650251798) (lf 761945) (lf 761945)) (lf 3375445)) (node (node (lf 128104984289417) (lf 8855355976573503766558) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323589) (lf 1044912086343516172) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194319) (lf 1108016358136594458) (lf 16175194319) (lf 16175194319)) (lf 819744752580083736)) (node (node (lf 11879653521) (lf 1044923634303172630) (lf 11879653521) (lf 11879653521)) (node (lf 12544308438262711230546) (lf 945833992576516110) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16712130775) (lf 1062957271447273510) (lf 16712130775) (lf 16712130775)) (lf 1134999476013858856)))) (node (node (node (node (lf 565285) (lf 963865988708352046) (lf 565285) (lf 565285)) (node (lf 16443220149) (lf 137447141023770) (lf 16443220149) (lf 16443220149)) (node (lf 65426915254295) (lf 891790796242862094) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641107641) (lf 1099005860212703270) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 114910844559497) (lf 1117012567442522202) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094124085) (lf 9076437670186895654920) (lf 4094124085) (lf 4094124085)) (node (lf 137453853442267) (lf 1062931982679572502) (lf 137453853442267) (lf 137453853442267)) (node (lf 3375385) (lf 9224416980828165046342) (lf 3375385) (lf 3375385))) (node (node (lf 52228882915343) (lf 6863008536317934354460) (lf 52228882915343) (lf 52228882915343)) (node (lf 116561924366530) (lf 8781596009781667708936) (lf 116561924366530) (lf 116561924366530)) (node (lf 1990819) (lf 130849265991706) (lf 1990819) (lf 1990819)) (lf 3482023)) (node (node (lf 130304007577741) (lf 8043618181331607306286) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 1062926485121548300) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191877809) (lf 130849266090020) (lf 132507191877809) (lf 132507191877809)) (lf 837759151358033948))) (node (node (node (lf 42333143965709) (lf 1135006073083625524) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407757334) (lf 130852689133604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609976631447) (lf 7748515294555805351950) (lf 122609976631447) (lf 122609976631447)) (node (lf 16846250203) (lf 1126007667169984562) (lf 16846250203) (lf 16846250203))) (node (node (lf 116560313417880) (lf 6420178585559972954128) (lf 116560313417880) (lf 116560313417880)) (node (lf 12684992669) (lf 882780298318921736) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 891795194289471510) (lf 16980353243) (lf 16980353243)) (node (lf 3490079) (lf 9003074085033454960744) (lf 3490079) (lf 3490079))) (node (node (lf 270353) (lf 9150566931048665137180) (lf 270353) (lf 270353)) (node (lf 15637995657) (lf 8559928838321111941132) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 1062957271447273498) (lf 1941613) (lf 1941613)) (lf 3539325)) (node (node (lf 7449468943) (lf 10805583898) (lf 7449468943) (lf 7449468943)) (node (lf 7583965261) (lf 9002902897670079692812) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 1126008766681628708) (lf 2007157) (lf 2007157)) (lf 819744752982736926))) (node (node (node (lf 25840603766799) (lf 981886984287633466) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639529) (lf 108856349179937) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 9076743918260092289038) (lf 8120901719) (lf 8120901719)) (node (lf 139104664527069) (lf 1108013059601662002) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1253401) (lf 8043483061248158040088) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 1071931485487136776) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 9076689879462610255894) (lf 14967070935) (lf 14967070935)) (lf 3506491)) (node (node (lf 26940786663461) (lf 7896026205547059920926) (lf 26940786663461) (lf 26940786663461)) (node (lf 639052) (lf 945832893064888332) (lf 639052) (lf 639052)) (node (lf 139104127393965) (lf 1108000964973576218) (lf 139104127393965) (lf 139104127393965)) (lf 963877532305375248)) (node (node (lf 3288702993) (lf 78073982828558) (lf 3288702993) (lf 3288702993)) (node (lf 6040485971) (lf 7231799294908138962958) (lf 6040485971) (lf 6040485971)) (node (lf 1135043461982863540) (lf 107756703334438) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 783718705078321192))) (node (node (node (lf 927837191354310794) (lf 1080977171206242382) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 67624059232283) (lf 7305541231908302716936) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869907) (lf 82466727739414) (lf 6241869907) (lf 6241869907)) (node (lf 137454927200446) (lf 8781695121958818873412) (lf 137454927200446) (lf 137454927200446))) (node (node (lf 1286173) (lf 7526983236581629083676) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 1044909887320375304) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 3355738138) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408215)) (node (node (lf 127555161366664) (lf 9298086841542593069086) (lf 127555161366664) (lf 127555161366664)) (node (lf 121509793800333) (lf 1107962482066227212) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 1126035154961088538) (lf 16040943791) (lf 16040943791)) (lf 927831143637172248)) (node (node (lf 3624304691) (lf 1125988427595989014) (lf 3624304691) (lf 3624304691)) (node (lf 121510330785989) (lf 1098956382188814350) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 1126007667169984550) (lf 2039929) (lf 2039929)) (lf 837764099630121004)))) (node (node (node (node (lf 22541666230281) (lf 1116988376039227438) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772796951) (lf 10804838436) (lf 31339772796951) (lf 31339772796951)) (node (lf 47834326425623) (lf 1071934784022036494) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531562716496056) (lf 1108015258624950310) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1237139) (lf 1135043456478969976) (lf 1237139) (lf 1237139)) (node (lf 4094074925) (lf 675614713446580232) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 1125982378402283542) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 9076870049835984470086) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614550765582) (lf 7822257242551085383708) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 704583) (lf 8781695088973470040072) (lf 704583) (lf 704583)) (node (lf 66528037642281) (lf 107756703334426) (lf 66528037642281) (lf 66528037642281)) (lf 3408249)) (node (node (lf 129754184654988) (lf 8043708259921224646714) (lf 129754184654988) (lf 129754184654988)) (node (lf 122609439662223) (lf 1125976880844259340) (lf 122609439662223) (lf 122609439662223)) (node (lf 132506789224625) (lf 945863679390810148) (lf 132506789224625) (lf 132506789224625)) (lf 954852741669879836))) (node (node (node (lf 112710479093899) (lf 927848737836482614) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107989974287310998) (lf 108856349081633) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804653068487) (lf 9002893891570336563214) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732084845) (lf 1071965570347876402) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47832447000599) (lf 8855148803294062952464) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 1062924286098096136) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 1071939182068645910) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 9224480053213180903534) (lf 3359023) (lf 3359023))) (node (node (lf 1319057) (lf 6862963501421172195358) (lf 1319057) (lf 1319057)) (node (lf 14564237449) (lf 9076437672385918910476) (lf 14564237449) (lf 14564237449)) (node (lf 68726792233005) (lf 1126007667169984538) (lf 68726792233005) (lf 68726792233005)) (lf 734173610343907344)) (node (node (lf 131404458745999) (lf 88519813054472) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712335) (lf 8781596011980690964492) (lf 1712335) (lf 1712335)) (node (lf 68727329169461) (lf 1098993765584617508) (lf 68727329169461) (lf 68727329169461)) (lf 927831144039825438))) (node (node (node (lf 42884040622095) (lf 1135009371618508858) (lf 42884040622095) (lf 42884040622095)) (node (lf 12416639129) (lf 891820483057057825) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 9076842997451894620174) (lf 8120901657) (lf 8120901657)) (node (lf 16846348527) (lf 1108019656671526962) (lf 16846348527) (lf 16846348527))) (node (node (lf 10330573028833030774792) (lf 8043492068447412797464) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 516153) (lf 74770146443272) (lf 516153) (lf 516153)) (node (lf 14967038159) (lf 8781596017478249103382) (lf 14967038159) (lf 14967038159)) (lf 3440961)) (node (node (lf 26940786663433) (lf 7527109338470707314718) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436448837) (lf 1098955282677186572) (lf 5436448837) (lf 5436448837)) (node (lf 1135037413930401964) (lf 1099005860212703258) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 1116982327450206224)) (node (node (lf 7583703057) (lf 1098966829294845966) (lf 7583703057) (lf 7583703057)) (node (lf 8043744303020015894674) (lf 8781325797102559870990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 129749620244518) (lf 2023543) (lf 2023543)) (lf 918826693899681832))) (node (node (node (lf 82208726765350394861289480) (lf 981901277938794580) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 67624193450011) (lf 9224002615577585745928) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195859) (lf 1044917583901573142) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056881) (lf 9076870048736472842308) (lf 1056881) (lf 1056881))) (node (node (lf 10478164998020239958042) (lf 8855148809891132719132) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548449) (lf 1125974681821003784) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 127550328438810) (lf 1826977) (lf 1826977)) (lf 3539291)) (node (node (lf 376876) (lf 8855419026968287068190) (lf 376876) (lf 376876)) (node (lf 990906280989720716) (lf 891789696731234316) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856946281) (lf 115454224154660) (lf 62129856946281) (lf 62129856946281)) (lf 981874339165716504)) (node (node (lf 31339638579237) (lf 8657354778) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443416787) (lf 78068681310222) (lf 16443416787) (lf 16443416787)) (node (lf 66528440295513) (lf 1071965570347876390) (lf 66528440295513) (lf 66528440295513)) (lf 963864889196724268))))))
set_option maxRecDepth 524288 in
private def p33400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2424383d907ae0d6420d8413094e0d8427b46c5834e06bc0d886ef031e0604807821b044608c40a581490026003c0fe86c514b630ac65d8b9515ee405604f80e1005602247c680af00e6041c7e446c5852e40541ec848705121b4439c86c50422405e2fc85e2a02b17842925013890e0d6a807c1b1034e3b840a88c2b02b6403c57b501185e20a2478686daa01f005c0098e2d172a00ac0448073065a0e0c18e8e3a8ddf06c46cb8bff0dde0f642438cf6a01b1b6c17846ef881e10743408d8e80330064377900b84560fc2804c2f10dce1b92803c22b1dc11bbe76f82811a01006611583f10dde0064802cedf050233f200cc22b1dbe00640be8152a00700ac044804e80333b7c140827104560fc4681817f036214d400c84750bd21794207841d0bf2054428f85410c7a18ec28a85ab1b66400c60646eb99f61a061859002803306c41ec835906b6106c20e83b106d20d8c1ca86eb0e721a040a881630031400e1d083248ddf08ac1f88edf050233fa1f8c151028a07da1d6c35907b20d6c1d683b1083610741ca8efd0ddd0eb61ac83d907ae0d9c1b1841307e10ea60d98c1a83930eb427e83a8838b071417b81c8a0031c3c35fc7390d7d3ffe20783d89ffb081c0a44ffb8436054a7fcc42706413fde2fc85e69feb063c0c04ff38c7e18a27f8c48b06b53fbe20783209fdb08a40fd4feb8456054a7f4c909006e23127f3c19303013f9601d88b29fc7016402d894a9fc304cc12a80de8b93172428d4fdf83d602627eec4db0cf10d36270844686970d2c283834c9fb70f1425a850c8b1319fc2c44fd9879a02627ebc1d30b0d3f562e98fd3897a19627e8c2670b9e18727e7c2a90c993f3635786969f9713e427e83809f93118c26f83bf0a193f1e09883b100ba3e6627b8f99023d3f16078862503ea34ba37fc133053603bc07f46b98236123437f86b89f87116405e80da820704dc01b84af02053f0609982a5006a040a7dfc5ad061a02841ff83e28d23096422f84f70d22036a7dec02100dd3eee0d78f049ef704dc12c845f1ef602127dcc7190d271c2c3494fb783be0eec0414f9d89623e747d9864e9f6b12c4154864f01fe3ece39a86ab8e161aaa7d8c5a90a351a2634486b89f5f147c12b8fad9e06162a7d5c28703011bce0998faa8d071a0c3794fab81be1a9407f46f38de60fba7bac2a90962192c7ba86029f530aa47d3c4b11f4b04cc0814f91826a3e4234dc7230d353e8e36f82f09ec33d841784f7d826a3df2347c69b0e461a3a365c7390d953ce609980ed099e3ce4080469f8e161a7a7d0c1d30b153e7e0648f0e9f3b0aa40814f9b81420f82343c687026a1a7c06f4f998d5e1c027cbc4f70d231a6c39187048d0b1a1434846ff8d121bfa7cac70f0d5f1ce43574f93813e02c218bc309062d3e4606f86a502053e3e14281fa8d931b241084f8d81c2027c0684f8b86123e0a7c4c48507b13e1e24483d89f0b02b42ea4f8388160c5a34ac6890d293e0609b81df0776021c22f82591ef53c960998f248427084c36386989eff089478246a58d4a1cbc34c47158d0a1c5235ec6890d793df60438f7b8d1e1a0c34d80de9ef3077c1dd858a9eef0aa425886070c9e3dd638f872d8e5e1cb27b9c5b908b612a430383ef0de21c7a364c6c90e461cc2350c6890d4101ee1b2818d00f6231a7b8c22902a53dbe21d8f5e9edb13942864f6b8972042a7b4c5290c413d9e0f48172921f3d9c14e8299121d3d9e48482a712513d9633e8457099613da7b1c2f10c0a3d8639086de9ebf0c2c1924f4b878a3d2a7aecf3902053cd627b8f3507e13d6e1688f5a9e9f0efc7a74f5b83c607027acc2cb060d3d5e7a084929eab0c0417a81c09ea7016c02c88d89ea316ac28d4f4f89be0c8c1d34f4d85560a2a7a5c31506913d261e585a69e8f0c5425d837e9e8b12cc25a831691cb237402b88e48dbb1b741784f43834e05fa79fc3bf1e7e14327a0c3df07c216cc24b41278272049a79fc329074d3cf6185800a9e771a2438647218d061c8279cc4f70d4a1cbc38143ed893e0fb207ecf1701f90fb626583ec841b0afc1064f378276130c024810a87db11541e984f707da3cd638186f18e5e1bc2384c6870e1213da799c48b01e93cc62438dc2841b0a5c12381f505e23cc410646c78e5e1b1a798c6c70e5e1b72797c46f0c3d3cb624483d69e5714cc2af4f298a5a1882793c1e90562066a792c10304261a9c791c7230d913c862d7851a9e3f0ac410c4f1d8502121c07a4f1b856207a418341258272049278cc5330a353c5e35582f10d0e1b8a78ac2811bad3c4e165828a9dff0c2477f4f118612002a074c13d08e203a2787c13d01d13c261548f089e1b1ce43684f0b8a6a146a784c67b09620bc408186dd1e0f1cbc3524f058cfe1624781c2f10e2a1c5c3704f018cf619fc2a04eff87fa0f8a37ac7390de93bf639c86ea9df706c40a74ef98362060a77bc5e1063d3bd6070844e9de70e0c1ad4ef1871a0d6a777c3eb07ad3bb620e83d89dd70a0476f4ee9836605fa773c09f00153b9604f80d49dc706e40a94ee182ba054276fc22b03f53b7610381f89db30c3476c4edb805601ca76cc3fd062d3b5e1c5835a9dab0d8c1ac4ed3850207ea768c02b1d9f02240394ecd862a0df2765c38b0ad13b2628985111d8f00ac0054ec58366060a761c323068d) (ReplayFast.packedGroup 6 0x69c0c082711e0214d42b0833d06820ce481c8a410af60d9c1b086650afa150431e89ed0a2e384c243828106b6295c1ca86ed0e0927b619589d90c76001c7a289ed0a1940e61a08271031e14d41c1835706b60d7423a84870cca40e428b8e13957234840ad8e12a0730ce419e863b062e12f4504850c875b40e481d83aca08f410c1908de8a08b0d4c1ec43ad864a0eb2571c00f15c540e681c902ca0870d8c1ab504188ca187281fc337207b0044564503ba05a10742098421083640e407ac0f51bb140e619b832b206f40d456480111af540d600b800f15c140ce10381f6a06308f412f80cea05b158429b902d042140be0b1814ea05b158429b83d12057188c00c50298616146a813cd9d06c640961ac848719f5408e1b18cf8a043064c1b486c58d8a407e23a8358a03b06c40bf46c58302151413886c4a037121c80cc35907ae40561ae83e7062d403e1ae8fe19fae0c5a2e2c5f90b8927b609e8139019e27b27efc38d06ad3f5e1f383d49f9f0d8c24383589f8f16ac29a863b0cce19541834fc388e602ca7dac62d0a351c7e38f872d0c950dde1bb83169f5f101c18b4fa183560bc2791cdb1083a3c8a7cec4871a053c8e1928d029def2a740088c8e9c270a047098a391a61384e1408ffd1a91296619286cf86b6103c3674a4d82fe0d5c2a181a714b1292e2d586530c7529060bf85430da3069c3684a3986123d42512c3eb07a92766184851a81eb343c520848705020d641ad80f503060d9c36fc2c91f8d1b6607080b08dab1b0437046cf87063d7a2e0c5f90b8214e42904211842233d4243832506b6103c20e83831ebe35f2119cf5f04430e0c1ab421184223bdc207841d1bfa3d7c1c18a4b06b50846110818f0dbe05fc0c08f01034e0b1411983251a2608441d6c31f1a1d0846311830b0bc60c942fc8601042218040a481cf07b211f41d64211852e0a2436a8f23042108ce20e84130842106c2f08ddd1bb23784185840f149a0e0c36c835b06ae052423b83d306ba0d8c1b081670b8a289438486cf04651b7e11085e9083a376400b800f0dbd0eb61d6851f053a150236fcdd7065a2b7a36cc623052e28e47af838306b60d5c243847706c20a2436c84f6864b121c1ec42218442386c70985350dbe2764192818293b3276477bc3d91497121c68a4a49871a0c824ecc1a71492292c70d841d0826106c2f08dfd13b20e0c1d0835b06ae307425081ab0a420edc52dc587148f1c5438246df83f60c961408d148443063c0bf83250442089c116818f034e060478081f504e605240e78017001e1b7c52383d908fa178c77b83ad06160c246f443ad9e02147c2fc85ff075a150a523c21b081e1074209841b0bc2296c5238ae31f1a3292523c30b149a0e0c5234325831e0c940bf46b982621ae27bbc1dd1f5d3d760998f5c81fb04cc07e4f758cf63dd2348c1350d213dce0998f9c9e4b0a847924f538cf63dda79cc4a51e713d061868f409e3704cc7da4f098cf63dca472cf5311c91ce60998f088e5f11747f047238cfe3f5a38bc1351f851c3633d8fce8e1719fc7d0470784c63c6a373c25d0475181e33e86068c0b19f430241018266040207fc13301fd01fe09b807e810304dc04046038cfa180a324c67b0c91021e09b8086810704dc04145858cfe16122c1c67f0b05162e33f858a81bf04d406f40db826a036a06cc13501b1037609a80dc8c9719ec325464f8cf6193a323c67b0c8d193633d864c8b0f19fc2c346d98dce1b62356c6e70d591ade38586b68ddb1c5c37646e98e2e1ba2360c7170d811be639186f88d9b1c8c36646d38e5e1b4a37ec7390df913de38684f68e0b1c1c27b47038e0a13da380c70309ed1b8e38084f685e31b8c17846e18dc20bc27ecc3091d8d046e098811a823b04c408e4085826e021208fc131023d3ede09f8fde9f3704fc7ec4f83826e3eda37fc4a50dfd3de633f8f789ed70c347cd4f4586123d127a5c4691e953d9609d8f6a9e8f098c7b34f3b878a3d1a79bc2631e3d027609f809c813704fc04d4099827e0262085c13b021504b609c812c825304e409443e1861a0f821efc30d07bd0f7618683dc87c70c341f143e5861a0f92095c139025532ee15b8f3694b732b47c68ae8949b14d44ec4a4786b60d5c1e985c5075927662bd857d0a411b7e5228a4702d60bc436f86bb8e461aea362c63d0c750eb61b38a4c864b07ec1398279050207dc0ff82070dde17a4192840f083610742098a471bf61b141858c1b075a3d7c0d58477070629341ab46ef83f60a0468b43ad87ae0d641d684a703562932192c271034e063c29a85e9081e106c20e84130d8a1bbc23a84770cca179433e8325035627641858a4d0a860d5c52cc57d070615ea526c35d06c20d8c51286e585e213dc79d86e4944b28ec7c18a4c93b319f423a8e01147e16ac178863b0dca18f437385450e1a0d847b243258a6a30844ec8c170b560c2c31d83250c7a194c79f854506c63052377c1a706b60e0c0a285230da315f42bd46c58d02343a00cc0190d8a394c6ca8e4902ba054410d8231197a003c57c8f8d081e0f642438d268d8b1b147238a591b2205740c7817f1dc205240d381b1043608c4009800f03fa30a465c8b93202a2bd2362c6c50da21b6e0c7817e8da3288c512817f030606240c88153045e088c17886db0dca1ce437386d10e1a)) (q (ReplayFast.packedGroup 6 0x2e040d3831d07060e342bd8c191e92022c76d4233947208cc07a86d7147a39cc21d832b1be2332c11883f11c6139ce1958e72947b28f479f500181420f8a51ec43b031e060451e800f0bd208c41158cb506822a8251ec27114793c5678a8d0c947b10cc21585b30a6a0c2c197832b147a143428d848f000e18ec25e83e29e7f003c195833716051b5e51c86d71c1610ec7598f3f065a4002807c2f30cf140060078aab163e3e761188ee09e7f003c1968ae88daf28e419184630a6a063c29b818102fe09c40d3857b0afa3d241e58665060a143479f85b3091e1b5c31d4f3f81ea14dc31180191bd63aa61968e07801e2b9251cc18f01ea3d7c1df8a390656381a51ccf5f07060d6c23a818f0302299407a85370c4628e2119c18f01ea103c119832b1ebe0efc703c333066e106c0c0817f04e214d41ce83a107da16cc7038a3d0a1a123c1ee84bd0c75381e0d889ec87db37ac0d88c368467103c1f6823294870fec18b43ed81ea103c7af838306b611d40c781810a6e188c1f680071e4628e600c8d110502376a1f6c38306b611d41b0818f1e02103c07a8a3914860fb4532c5b301420f921f6cea914ca0fb2521c30b0a6a290c527c5b30a35290e1b080f50a6e188c00c8e0714860fb61f685c094730e0c1ad8475031e0604138817f01ea28e45278e0b07ba3acc19683fb001e2ca2759ce311be2401c73b4e0b81ea14dc31180191c15293e2d985ab1d6528e61c1835b08ea0c2c29a839d0742293c00781b1147230fc1968a94947316ac51c863b1f3a30da527d001149e38346f985b307ba0fdc79f50018b5628e431d8deb1f3b17241ee4f238b660f92786c5351ea137b60088aca960f004454e4a6187160d5a52fc1e9009d28ee1f383d6945b14d451c4a23881e17a236bc63d0a8116062bf85228837003c5834413857618ea1d6c61d0a5d0e1e116903282bf121c1eb40f582be03d41c385810c460eb451681b308260c940bf8183031206442b3867f0bd208ac11782231445104e20782331e45057e1c383ad01ea160451686d706c6289c51581b3083a104c20d8d9d070a368419b815f159928b66d283631f3a0d622c0c38701ea0eb4311818f02fe060478081b3035e06a42c083590a8a121c14e8a2d0bd208ac11182891e1a005c530900c945b0e1c2c08357031e0e0c0bf81b301ea0eb4207841d002e3d7c7344581831e0e1c0bf81b30362069c00780f5075a0da41b18ba9187a2c1c015808900e60e0c1ad84871a710e1e07a83871af60d8c800438781ea0eb40c7838702fe295c1b185811bd20e2c20e90468b03063c1b18f010b020c94686458186c628ec8078413070a37b419b9036870f005c6f840f5875a03d452f83870b0228b436b8f2386ae0e2c8124a2d8b0210745169024946315fc2b34a2d883a28c4516841b082606cc1c28dad06822b3c0afc14f02be05fc0c881609467096437245818b0206cc19285670afe0cac67f46d7836605fc29e90450ad116060d9817f03120644195841b0826159c33f857f0b0214f451986d706b10e1e52f83871e45297e1e8818f02fe06cc811800f2056297c18f9026a057063c007902302fe06cc1e8841d14be409e1a08b0ea0470f441958a5f831e05fc0d9853720550e1e1e882118a6e188c1958018835b06dc0bf40f5875a03d40d68d7d083a0c9467a41ad875a03d40d6832b1b0106b61d68d85201e288450e857f14be17fc0d68385031206441ab8359070e11dc108500f88fa0e3c1ad45ff8bfe14821c2c57f035a297c0c48191070940061ac848719e90e161b3838494bf06d42b341ad8afe06040bf85410a860b040d684ad053a0e161b082118dca180429040f581ea063c807818102fe0b04108851d14be37fc1ec902306ae150c7ef838503a6162480081baa0470d4c18d42118a6e08441928d0f20230e2c18d500f81ea0cac0c7817f0a6e084452fd00f14af0d5c2b185428d8b063c36240f588361084209841d01ea103c7af8383065a0d6c243898d801e2aca36bc477131a054a1d6d02d075a297c36b46ed8462054a36bc6d720751bae0088ab08daf295c37581910dda107420781830dae412c81346d7883a103c311815304561b5c1c18f5f1b1d1b5e1ad84870dad3b3e35b82f094af14d437686eb032640440d881a7081e10748258b6b1b3a300c015904314ae0e0c7678ace8dd71bb481186eaa09b11d41ad5023883a408a375c6ed0a6a1bac811c535064a408c52646eb881e104c20d86eb203a412e7af904987060e848218c0094bf40b41d68a5f20771bb4808c3252075288e5119010a07717a481cc22b19ed1b5e030815306b60b1c115823108fa0a2408d86b70dad384e0d8815294bf0cac20e86ed0a6a0d045678a57883a28b4518841b0826103c3758189032240940b0c36706c226340a98151035e0584372498d845e088c37246eb945a28c42b0817f149a06c41b3836118061b8c77e839506b6121c37546ed8a6a063c52686ed06c60c944c68a57063e34c252bc3371483003c55b498d831e06040bf8535149a0d8c195833d131a0e0c18d9038931b069c1e885df0af60d3429585e9029641144c646ed8a6a063c526836106ce05fc0d88f010ac2103c20e84130842106c00b86ed1482297c3718efd072a0d6c2438d309483103c7af8337074227b60078a8a8ddb0cac0c7817f0362) (ReplayFast.packedGroup 6 0x5fc52b8363030203d4703801901ea2e045d1818f030235041408e389c0f38ac1408d3297470e2c18e4b818032063c0bf81b301ea3aa251bc43b1ede0efc51b4b6f9922299667d85211b1d298e0d38182946f3c8c1998a3c945f16cc1f183e1085628f24c6ca3d0a1a10cc79145e38c760b547ee45c1856a197213ac2610c39090e5c0804c84830cdc0454233871a0c72082c105015d08462d98007062e0f8c1f084630bc5058612182f50481006600c836306b211d453285b314c5022e0088ad08033084400c808b14ca17046d28d9d02c206460518cf9191e28bc6c6416182c208ac6c64161846630045268b69144e28ac0a985e9034e06a42078423082a3c8c23a835906b633e41c18ed1159a058413a819103011706108808b0b8226340518d03193228bc6cb498d811600642e08db10466302c4c685131fb22dcc1b4835908ea1ae4791498d8b82022c10880191b6208cc6058a370b6640845b98d970456054c0d385b306360c7c1c1840f1db60f84791808d07e628f22e0c08b0b822632387cc731dd632322e0c0a1149a1c3c4e485b3063e103c1f08f2307ce0fcc1fd8475147a2dd41ac83390b822dba387c5370a6a16cc186831b063e0e0c20783e11e460fdc1f9831509221c3c28d850d00060f2c1e6857b009e01340f08b81856e0672517c2311da526361088019011602845268b6b0a6a26346d68a2f0bbe2e04648823102a2054c0b181a703622b3c601833f06763b4451e83a3089e3c8a5c0ca2f161e300c0158d8f045605440a9815502c6069c567833f0676022451e806f0052031c7914b0f83622b660a9822b1b1d263651785df067a0ce44c64a4d8a6a064c1b48a4c94cb022c10880f5200a364251cced319f9084600c808b01ea35fc6c28d7d0b6608446bd836306ce0d6423a8a3587c60f9c18945e389223f6a1b3c0a30bc633d2108c53501ea35fc1088d8106ce1ae6207831e86cf03d46bf85b3147211d41ac8cf506ce0f8405185e3991635e4290c22d1da50d9e1f383fb0b82361a18dc31b06b6103c53242118b66287c4ec833d063e0ce4003840f147a3c8a00cc08b0a4208441b1835908ea03d429b831300220f9c00c822f8b66400200cc62315a20cdc00c42118a42022c108822f1b4a28dc362422f81ea188c2f1822f1ede3d7c647840f046217a2117c38320920d5c1ad81b11df20d9c0a98061045e08c407884cf0d71178e2d9853520420c2c29b832b0bc60d5c1ac838308ea3dbc1968a35161e2b6418a851b000e0f8a587cb4114de08c4581c16302a12b6638786c48bc70cac1ae8a35065a2c0c7af840f0bc617e4587853d0a46058c5218ad8961f14d40bf81a70af615f42f4814b0a452c0e29a838306460d6c532c475147128d651a86c4842303d41088d9e8a43022c07a8d7f1b0a16cc2908d7b06c60d6423a8a6386260f9c80049cf81420fe41f1452181ea35fc50f85b30a6a0cac6c0902116ca273c290835707063d7c1948327086614341fb83768a430d7429e85210bf2290c6c349cf81ea35fc50f8535065636040c082710cca0ca4193850d147a292c51c8d87081e405a362c5b301420ff47b583e308560c9c51e408b802e022a20dc22b15410d8623a8efe84670e34778832108ea103c791408b81ea08cc0458361031e177c362817f034e06c400989cf14c6106c5d48c3d1cd23b441c1832106b63fe420784751996028c7914a63831e06040bf80130362069c138800f14c611d41ad83831e02382a531c535034e16cc31d863d0a8215f42bd8383170229924e7c5b31db20d741ac8475062a273a4c6ca3d13191b1607a823301160d843628a3f831e3c540c046c5831e1b1451f818093970d0457146c58b6614d429b86c520420d7418b8339067a0fdc332850d0e1e272a1b0c18f02fe069c1b083ed1cca003c581801317461b5e768838306390d861b0800f0682402c57a43618682381a045c233011616cc1b0800f0dae3acc739848f09220ff47b5840f08c60c7c5318b0f06761432739c5b30bbe0ff44e7c3e307ba028c2708463089d1b5e0c7817f0362069c0c082710b6614d4362902106ba273c36b847506b60e0c7398f019e023b445a98281171d3c065f58281184939ce0c7800f0302382e55b828115e11b5e2d98535031e05fc0c082710c7618f42a0857d0b6614d40d3830d0af60e0c36b8b81881e17a411583211c51273e29a81a70a6e273c23a835b070615ec2d98f4907960c1451e83f308c63daa4e7c5350b6614dc31d863d0a8215f429a81a70bbe15ec1c18a39077e103c231831b131a1c3c4e74361831e06041b08a3f9a2e0a046f04a3d891e1244286498d8b6628e4270844f0a1a028c1fb83e286c3063c119817f034e022c2d985350d8a40841b08de916fa003c570898d08ea0d4c7fc8ca301463fbc791498d86b63bc41c18ed118291c3e18282ff027604fc300c19d00a50d8629a85b30d8a0d840c7818102fe0b040d382710a6e18042bd857d1e920f2c3328541060a07cc31e863b08ea123c286833f07e6118c571898d07c23bc4140800100e6304a300c5351e0216cc1c183bf06b611d431d86650c7a0e9c2a0805503a606ec35f870f0b1228e4207831b0bc628fc300851f201a05241018dd8947316cc18686d79e46001c28d408b846603d470585370c4600646fc818f02fe14d429b8a4d06d2))) (q (q (ReplayFast.packedGroup 6 0x1b82883c0bb04963b3c08f5077a0ee25aa525c9c706d2283a522c4b5149527168818350938729144e2815d138529160ad81691489441633a8f0d0cf1101613385d10c41100620084050a19440e1df8f5ea2030ae40f0819aa1ff14cc2d586510c7543f625a8380a1f7067c3fc50f989d219d287bc3eb0b8943d609f813b009943ce20f83d8a1e304fc09c8070a1df18fc2a250ed81fe046c35786a2a1d704e409e80cf13c91a9606d869b1f450b7616e82df0d4a3e92874c2a90c9541c61f380b680d30f0c03441a38966135c838419f833e0bf40d150e78052118c1e6850ca1cb00140f781e300e5438e0ef83bb0b114386185856f07820e92347c2d709d215c433c445184b2117c06e868f0109113622884fb0899437e186830b09be0e9c2838446a1bb0c2418585010a060d1a86dc30d061643662318446a1af015c164811ea1ab0c2418584fd09f60d1a869c309098219441be50d184b2180a867c499092e13642198f5ea19b0b5427090cb8be619e27eac2b51fa943261e6809aa187430c1c8838d1c7d431e16d84e9025543162dd8cc0a18730bc1c58c2680d307940348098a1830b6481150bf85aa19d285ec1e70b4d42be26b90aea17712141eb50b98796169285bc4e50ced408e2729022a16b099c05950b3890a0d6a858c4d909be0f92857c4631fb540861c8835a8bdb40842f6851aa15b07a41568306a157122c31550a9883e0c822d0c3cb0b41429e2718126a14b09d42f68f18a12f14ec84b50a388ca187a850c0a3087a16c41f04f2984d63ca284fc2bf048e1b7284ec4b10e5a3c1c32682870201426e258803b0a7e04047d9864ca133094c2dd8602a12f07642c3509589c24252065c4e301960b4c094509585aa17cc33a509383e60272848c463211f11c4068508d8cb614d4845cf510cb942262228f5e8d4b1a9406d508788e618822e5c5cb056a146c29a865aa10b0b64841c58d0af5420625a84bb07c541fe280810707f202d405882651e1d41f62c6855c852732e41f58cb485230a441798292a0f7063c7fe4957821e08b44ab5079a0ba260a83bc0ed125141d63f787eb0a761f52839c92b12da03ac4ce4943931e242c0758940927f23bc4a180ef127d41c61ed8492a0df1aac07f506d80b20d5a835c1011f061a14354506984b2117c30290678b123ffe38a872486ab0d541c18fff1ebd41960c0853f0c51418e1438182a0c316247dc8084a0bf08a40fb505d935603ac49c505b88760f9277fc0a11dfd41662458358a0af1034059505584ae181a829c7210e0541464b18955017e236a827c3ff07c1191632286e4a09708b42f3468982361a2427b504982ba053a823c38320494116298851aa07f06e40a7503d8e5a1c0281dcf791f723e0a816c49707c940ae0d98152a04f0a0c0fd502586ba0d5a343c68705e1408e2bc8678a043098430f500f82160acc0595005897e0abc08550018966125a7fcc2d702553cfe2bf85429e2b0d5c1ae8ed89e030b4412f823c9d9706cc7f54ec989ca0e924f7c9ef060d3ace5a7802b17cd3aa60d9814e9ce70a743258e658e5a1b72705c42107a9381e1c881b7070b0e140bf4da180222bea5b7ced906ba2dba5c0c22b02a12dbe1ac8475014216cc77f4ae38462054256cc31707ce171a567c22d03f529961868a598a6a293a51fc2b103c20c1a51ac38d2085282e5058306945717e429245d38b56174c31d4a2995be00446eb4a27845607da0a6c22b0299288e282850b027604fc1be804c943f0da41b18b8e93970da41b18b7c931b07b42d1470f81c202ca1d4c3831da10d9e08680c286c3191425186e48637107418f4241890e29620c8c57b03e601ca07ad01b1a1d00660c880f5063600641b0824102fe0ea41ab8359071611d46ce83670b6628d21d4c3630a7a3b2c6ce438f80222b3a1c2c3570a7a15a21b3c0a316dd0d8600c819101ea0c6c2b085370bbe09040bf8183032609c41b0835706b20e2c1c8847518062dac6be83670146299438743679fb2144c1d443618a7a15a41c58ad91af9090600c819101ea0c6c0d98d7d06ce0d82108ca231ebd064607a831b003208440c8835908ea0e14518838f04823c8c207843b0bd208c42ffc22b19190e3e6bd903f1b010e161ab83910706069c0d98a5717fa35ec0c98b651da240f20c8c211003203d418d83631af628a40c881b302fe14f42b4838f070a368451b86ed191d0e161b18a2714560e12108c01906360844518832b1b02054c1158d928483028c376870e8423006407a85b30636069c0d981b717fa287c1b3821106ae0d6452b838308ea064c1f18b6507ee0fcc76d808d1319084650f836916ca3f6410883f707e6381a07ac31b003203d41208ba31b55090618d80f5048235fa1c2c5ff0709090600c81b3063603d44e58d9f146209046dc49cb863603d400c81b3065628c46dc431b80320c6c0c7817f14ae0d8c0d98a3e86372e0400c8e0b01420c6a1d4c5b307c63c8c31d83f707f61974270900e8637063c0bf818104e206cc18d89cb06c30e2c1ad84751e46103c808431b8b66063c52b8369036e06cc0d38361063615fc2a0863d07520e2c2b243a9982e2dfc7688ec90706413431d431b9bf62e0c1d4838b1d920c6a1b0c5b315c60e2c1b0835a9c1700640c7817f03660604196800f15660a0456f4e07864e26325c0c019031e) (ReplayFast.packedGroup 6 0x248c09f88cf0272259413b8509060604bc17f8505060a0bc436e86930d3e1cb44d2898b003e1cbc4d189810cba188482e852709621c344d383bb0a76021c4c8802f03492696320910520a224dc09f88cf04ee44344d283bb134d441642b885902722594163907184ea266a828c13b0c82248c09c896505fe141415082a91332414482e49a5827a23a409d892302722594284812f05e21b7434f872d1e5226044d184ab08ba269437249818b6e173482e84b10c9524de09f88cf03b6077c4c5910d134d190609c88df0c8203ac3e487c7126e116422f897d1302414e28484ff06060be42f789b5a20a187249bc1390c8203ac09f88bd0536237c49b893d003e076c12a89b512fe0eec7be813902760bfc182802f006a069449f468784aa1a1a4dac13f027222f4097850b060a168c2b78a6912e201d44a583b51fc60b044da910a926f04e432080eb0f8e1f2446f8937049609644ac8275130141462e7865c84eb142427f82f90be2441413a493784f624da811c30305f208f2766c30505f2070a535c6cb0cb929a6285830514d124de32080eb027e04e445e850b060a24dc0e881df129625fc534c5710b4524de32080eb0272237c09f88bd025e24dc14d8fa30d36263600e80de9273142c182852b0b4d24de09c867f0cfa25fc886898091ab04ec09e90708c8304ec17f8505027a190449c865d11aa173c2e680b68d0f007c0ed868691ab141417f813b0c8224e432e813911fa0b0c46f850b060a24dc12c845f11aa169c49a898d0532243417f83050339263609d813f11660eec0ef845f04b219f42db84ff025e0be4804900d05e21ca438d86af0d7e1a4c30390d10a3e177c33c85610b0e263409d813f116604e447e85090a1613542698117125a24cc042832313b7006c1a7498d89fe0be42ef86790ac204ec09f88b303be04e447e898d122605fc8118193125a01647c1498da1ae015c57181ba91ab04ec49b867d0a0a0bfc32d865d0b6e04e447e82c3027e22cc3d287a3025e142c182851d1e1a181c2d18729126a077c8048299033a2432365c4ff05f218bc7d891048c8304e409d88fd058604fc45988df0a160a74320893704b2117c365898d0a3a235431e845f04b219ec09d813f116604e447e84ff025e0be480482f10e521c6c34f86050bbe19e42b0853522263c1431d89350b6615bc2b8892d00ea01644ed87170649263612c867b027604fc459812f0a160c142d3893503be4024178869f0e6e04ec2858277027214144c686490c9a16e425689311d9a41ca4c6c13b060a142c2d38935027e22cc1dd845f04b219ec09c88fd025e14e4839898d09ee269608980da931b04ec285850509523b3449846cb89fe0be433a867b027604fc459812f0a16177c365851d0c0a1ca480488d583ae07440ef890d122624d42b8898c8d97177c13b8a6b0cf604ec09f88b3025e142c18285a714d224d40ef851f0a764024483890d0e52180c84c85b71e6e2452320c63d0a1213fc18182f90c8219e433a861d0a6a16ac31d4641853a19ec09c813b11fa0b0c09f88b311be09dc097850b060a04f42ef85f10bde246406980bb049627dc32f85a3126a077c140847ba01a1b2c11a427789fe0be4311867504ee17c42f7847b050e04e409e80d30a0a0bfc311865b027e04bc09d850b060a259446789ab124623a44d2899b0cf612c415480c108b2134c12582c713e218fc4fa86090b4e269c0ef83bb0dc911ee31184ff05f219d42ef86770a0a0bfc32d8139025e04f423d8489090609fc16f90770cf6190407682e320a2258c22c86438e061be421446418cf604e409e80d3027e04bc09d88f5115e245c49080bb04960b1c22c842913e21bec37a86430d424034371807d01b909fe09c813b0c8109de28282ff0c46196c09c813b04ee09fc320c0f101de1894481427f8c4613fc17c86750bbe19dc09f813b124e09fc32082e301da22bc1dd83b5124a15bc48e464185be117c12c850505fe188c32d90770cf6120c23d813f025e04ec285830520a61c2428e87270b4e180c32086e511aa03b445781df1249235609f81391172077c4b3427f8a0a0bfc311865b20ee0b7c27f82f90cee158433a85df11aa09fa493c139027625a40768926a0ef04e409d907691ab04fc09d82e301da0b244578911077615c449242e3827e04e445c83bb076a259c2b7896085bf04e409d813d11aa03b446d427f85c20b7c171848308f604e4097813b0a160c1422f90530e12147439387190b4e180c31f858712ce03b449242778c4613fc17c86770ac219d42ef850505fe196c09f8139025e142c182813d221e169c88d827712ca233c4d588e91352269c33d82a904b2117c0ef83bb222e1a84804811101b509de09f8139025e09dc13f88df01d626044c188bd223225fa88dc13f025e04ec09e8923127224dc45988d7126a09dc13f91198cf6096422f81df0776402488bc7290e36180c31f8586a21f188c27f82f90cea177c33b850505fe196c28e8287221d445649b80eb1301444e2b0813f027622cc87183b5126a15bc496511181d612c44c148df827204ec09e88df01d6235a829c67d04b2117c8298604a21f158409f8139025e04ec09e8965119e26ac49188e9135219ec258825908be181439287270e2a438c4d3856f133e13541da8708a21b142c18285290b4d442e04291098d0a)) (q (ReplayFast.packedGroup 6 0x13fc09f82ff0a160c142d1896712e606941d545658aca28420d2c06f02fa00ac0d08944822b034c08a8383027e04e42858305034a168c534807513aa159c461805b12a1159e09f813905fe141432e856700b61cfc3a086ca8acf1ecc3d88f0c834b0e0c09f8139117e261c31781a5129a09de03a8276834b141417f8139130e19743e687cb027a04ec0d38567016e284208ac38301a604e42858505060a04542d18a1112fe0d4c1c8896f13aa0e0401590f0822b18f41c180d302721424181813f0cbe14d450a863b0b56280c30e811513aa01d453489fd204608ac4ad41158272034c02089b7027e069408a88b912ce016c5348946834b04fc09c88bd12fe29a47f14115855212c409c812f027a133408a81a5076a190453488d90b96253a320c2a9096204e4097813d11c226142e5c45f0e020d8678380fe834b04fc09c88b714d222fa08ac2a9027e04e4097813d0582016c46088a104b21bfc3558fa08083034c09c813b027e142c18288a9008223fc2d18a690ade0d82020c1390276034c507850b0a0a045450881a5120614e429d88f711de0e04020835707060e4487889d4834b04e409d878b0f120bfc2828a6b0cb5045609d8139022a0694481436191e201d447c827780b627520d2c50505fe196c29a865d027604e43c5813d0f1202de2e580b6822b15f409c813b11fa23d40698a0f0a120c0c31e86250a762864477865f0a6a18ec50a85ab0c3a284c48085bb0bf223cc5068f370a5d034e0d2813b0c82034c078813901de141417f865d12060a742518361027e22a408a88ff077619fc13b812f060a1724380872d0c9a14ec0ce893e8b9304ec09c878b027a234c3c485c8834b0d8409d864101a603c409f813901de22a408a88ff077619fc3c5813d11a61e2413b812f0b6e069448184a3053a192c39a87090b93116422f88fb20a624020d2c13b0c82034c078813901de1e2c3c482ff0a0a196c2d5862f0a3502de2e480b6822b190406980ef01e204e409d850b060a168c08a84cd0ade23e208ac64101a603c40778691022a04e409d878b0f12142c18285a30d96240c251867b025e13dc3508691027204ec09f88a9027a234c0d28939120223b412c801f01bd1a4609c813d0276234c22f81a51201045606981390c8203c4077813b027e22a41da825111f1034e09f813901a622e408a83bb076a259c1288960822b1a4432082df022a249c22f81390276034c47a84a5025e0d8427b8259027e22e400e86458d42037a1b0c4810c81094628583050ade168a08ac6910272034c3dc87bb0c820944322811509960d82348c13901a61ee43dd827705fe141433d89bb14d625aa322c13901a61ee43dd864105be11641b0d05312c5069628583050349094609c813f1172142c18283bb04a1045632081390276034c47a84a5025e142c18287090e0213dc39a8f070d420454128c967034b149c2d341158c8204e409d80d311ea129416f827705fe141408a85b70cba41dc386853b127e04e409d88f5055206940178fa6834b0bfc18281a4822b04e409f88b9027623d417f850521d225ac32e85cf12a609444c640d3822a04fc09d864101da22bc3cc8797099e09dc2848303027204bc285830501a624942d18a690ade15b43658911123a01d4397907703a2015c1da89dd13c619ec32f8f0d13c218744ef89270bf617f432240d3822a04ec32080ed0f321e5c16f82770a1213fc181813905f204f434883610d86249c13a9053122e034c05d89f70cbe26d2361c561027e04ec07688af1222015c1dd81df0cfe133c16f812f08be247c38486e30d861c6435781bb0b12435c28f80bb02a1247e09d82ff0a0a128c49489210cb50d8632080ed0276045427f82f906c11a4608a864101da13fc09d82f90d220d8633c86770bbe0d84493891f094624a4490c62f0e5d247e32082df08be096409f813b01da22bc1dd81df0cfe0454267812f05fe141418286e50e121c9c30185b70cba0674487436189fe0be433c813f027603b445783bb03be19fc3cc8797099e0b7c1818139025e0bfc2828305027a09d4829891701a6248405d824b13e211644f9857f13de182432e89f506c241da348c13f027603b445783bb0cfe1e643cb84cf05be04bc2b085770af2247402c872f0d22249c13a9053122e248405d84591f311a4622f86908e5f04ec3cc879705fe1414251849f1252247c2e4865c8d2304fc09d88af0776077c33f8509025e142c38486e309ee1c6477e86950b120e54042851d05c30c644ed4115827e04ec32080ed115e1e643cb82df05c2045408882c9058e244448b8a6904ea249449383bb003a1142320c1390c82259434889a70e5e0b2453489968e5f04ec32089230272259442c88570a160c1434889a70b461b2c82e82a9096204f4474872f1352117c12c89370a160c142d1813f119e04e44b2812f14d215bc4cb899f03a213541da86e4934b1c7c30346cb85fe14148464691827a1904474872f135224dc09d8923027e233c09c8965025e0bfc282811920ba196c32e885710b21b2a08cc1df08be096415486910232044c35249818d3e036a348c2a909620eec0ef845f04b21b9408886908e5f24dc320885710b204f4474872f049641c249bc64110ae216409c896504ee04ec17f85050cf626ec82e862f21151cbe320910520a224dc09e88e90276) (ReplayFast.packedGroup 6 0x68432089a70aaa267407c86a90205190633d80f9027e233c09e88e90272259442b885900be010429b8509060604bc08c80fd0c42441428e8f790e364024125827500f9101607c813f119e01042a98557134e267401b84af080a1aa47d24405827e233c1dd81df008214dc27f850b0d0a1c547c1858700aa0e442b083ab133d03e602f804105ca0b9c15280f905420aa44c889991356154c4d38641027e233c1dd813d11d2010429b8509010e3df4349845d08be1c644d180fd0b1614742024641827e233c09e801d11d118b60ef83bb1f59180609d813f1166248c02f804103ae077c48685530aed17f625186468bf70eec5238f788b8f171c02090ff0276172e3cb87990919171e02090ff00be04e409d80ef01e21e243c5848c8aef04e409d893501d625fa2b6c50b060a16a430490450b49123627f82f90cee19d4117c5311f6103f602f80fd1351068602f8139027641e207ec1390276445203ec05f027204ec4cd895501da245a02fc041034214cc02f85af0c7618f487f82ff0606284c4fc8a030432081c46a85c680bf01f40d085b3008204ec02f89c70a6618ec07e83e307ce18f487f8a13027a02bc0fe85c681fb04fc09d80010096155c026407d8606142402081a121fe187450a82ff060a0be4505848d0ada2794210807d01fa3f8450340fd827204ec02081a100be43fc50989b70a12141409e830f045e10344d688eb136225e44d089af125e0d7c22f829b1e7101f617c82ff027204ec1818305141612342b689e5142a10842848041034243fc30e805f138e284c4db813f0a0a04f41bc83d9140e103423b847d045e26c44688979134224bc47585fd0bf60b0c14d86f31eba01f407e456d8276017c4e38041027e02e42b6804d06f227e400b8a068adb0004875448d8a1213fc225850909fe111c09d8041034243fc50a8a130a0a04f4246840d1f251236196832b137e28344fc85f902d2149213bc5331f6908be18182ff060a0be41f383eb045e282a02fc05f06ae27f42b68383027e04e480e817f13aa069c03a405f93fa00bc17f830506ca281c02f856d091a0d4c0cd82768adb06344fc448d8656123202fc139027e017c0c2901d02fe27540d381b300ea28441c1856c80bf04ec02081a106ba14cc09f850b060a15742d2805f06a609dc01c8fe484ef04fc09d88cb006e243202fc139027e017c4ea827702fe069c03a856d8742123618e8a0884ef04fc09d8039007622bc458817d0ae622b202fc1b100be00e480e42518c5a27620d0c1a11432280c141862a834315b42468a1909fe0c0c17f830505f219d42bb81a104ee09420d0c1a1101d15de2bb85cb04a3010412890448b970c0c17f830505f209de2d882768aef04fc09c800313fa01bc0d889d48adb13fc17c86768acb16c421c83e4891b069c50c8a0307030a0c0c1436183be161a128c30305fe0c1417c830d04ed08860ef83bb14b5034e22f8a328083034c507857705fe0c140ce804083430a0c5014041834200bc11080d30276010428484ff027e04f402988a3118a232c455835d0586133c1b084a50536040431186a30d5e1bf408e811b091a094405c80bd07a22844464865f0895068611080d3141e04fc17f850b0a0a0c144e381a103260e0452588c686c304fc17f85050cb6286431288cc8443034c020822106ba04fc09d8a4b00a60614026802b13aa015c0bf42218276034c5078041027e08840c28193138e1594025422181a60104285850506c20e04836822113a90d86069813b00820bfc182856d0342242c4c9898f094a133c161829b20da04741b086b08adb43d42b2c02b20da275205bc6090a5d010602080b701a6283c2b2865f003228522b2ca0f142215fc506856d0aca15de0c789f88adb04fc09d82ff060a0d743008a4a8acb284428582510aca275401590f114460cac764422180560884878456582720bfc2858505060a0e040d0894084a30e441ab41a584b2117c7b141158d561bfa020c4ff05f219dc09c80d31432283c020863f142613fc17c811504a21eec3dc81a5128d094627f813905f218943e487c71296069633a85771f61045609c80d31432283c020863f142613fc09f82f904a218943e488bd0f8e045433a81a512e1094609c80d31432283c020863f142613fc09f82f90f7622e43dc811512c219d40d2c5751f61010609c80d3141e286428282ff0cb602dc02089b7130625ac252829b034a09f41284277890a282a128c139027e230c0ef812f05e21aac0808035006e15120d2c13d0272238c3e887d3049609644ae8275131104560d3813f02720e0c13b40b781a604e409f82ff0a16141418280b70cb6286408a85a3034a230c534856f0c8209dc4a841a5860a142c09c850505fe02dc32d80d3143204542d18a0f09fe0be431f8a1304a21eec3dc81a484a313fc09c82f90c4a1f243e381a58cea15b47d8411592ce25fc3128986816f04e40698115016e29a44b985790ac902de08a8139016e2524128894c816f045402080d3027204ec17f8505027a069429a85cb0c821f2c3e68987016e1972320c1390ade1f043df86cb12ed172e29a865f027226dc2848303027e04bc09e863d09620aa431d85ab0c3a19042b7896111ba22ec2e589748c830aa4258813f027204bc09e88e112ce22fc4c285cb8582074412c8567a0de0bc20d2c1150272)))) (q (q (q (ReplayFast.packedGroup 6 0x68609c813d0276017c03e80f111a604fc454801f008214dc7bc87190b921a7c12a80de81fb017c03e80d30a12171c79440d3827204ec49380f1120101f602f80410a120c0c09f813b00fa1e943d189231166034c0ed81df120e15dc0d080fd1ed214a42b6861e834301f4069805f0276248c09f88b303be15dc11f81db120e0bac09c88fd027a235c17c845f0342037405c80bb0dce24620d0c07d01a618040d0813b027e22cc0eb890d0082017c49181df0aee155449584ad07720b9c177813911fa14dc09786990d361cb4381864d09aa0e4c4964117821e045c7cb80dc847f04ec09f88b303b6241c1818305038f006c295817a81a704e409d807d11fa04fc45980d300aa015c02c8913125a0c1417c8579038d034e069813b00fa1e8c3d2804105fe141411f862304eb123432c423f827a04ec03e88d7027e22cc00e80d3095604ec03e8923027223f4161813f116601042848303025e021434982dd047e03f430e82751fa243fc48a89bb052e0bc211fc13b027e01f445984ab027223f409e88d706060be422880b9017608fc48c42dd827604fc03e88b309560214349813911fa04f446b82dd01fa114405d80bd123217cc49942dd81a604ec03e8923027223f416187a30f4a0104097827505ba0bc414c890d0a9a152216ec13b00fa1e8c3d2804104ee26ea13ac13d027601f446b87a30f4a092c13a891881a704ec09c807d11fa04fc45982dd125a034c02b89130af23b32069c07d02760b7449681a101a612a4498813900be12b483984eb12460a7433d84ab11fa0b0c09e88d7027e22cc3d187a5025e441c48c827501fa096437082f10d0a1adc042811f003602f449983231e950b7609d807d0342034c25489310272017c256907309d6248c14e867b095623f4161813d11ae04fc45987a30f4a04bc02c9107123209d407e82590dc21a14041802f1e75034e09d807d1246068414e867b095604e447e82c3027a235c09f88b30f461e9409784f5072624b402c84d5220e034c16e43938c4613fc17c813b00be01f433a85df0cee15843d187a5072615d488d85498bd6146a27ac13b00fa248c14e867b027223f4161813d11ae1e8c3d280410a6e04bc32687372012092c12c82dd85ba2462255c13b00fa248c09c88fd058604f446b813f11661e8c3d2805f008214dc284812f09ea13c41dc83bb076a41cc2bb892d0aaa151c2a881a1121e0e4c3268737201209541258259120e246407e85290bd90e4e27f82f901f7188c2b7867680fb017c03e8393095609ec07d44ab827e04e402f807d01d622f4020813b0cfe19ec2bb89830aa2154c4b68053006e26ca1c9c13f0272017c03e80eb117a010427f813b05f2075c0e881df127e252c2bb85490aa615c433b8679023316bc31d40fb8272017c03e80eb0f8e1f2446f80fb08b2117c4be905301f903ee09c805f00fa03ac3e387c911be03ec125825905ba256207dc13f0272017c03e80eb117a0a6c46f80410a6e1424097813b0a161b8436e82f10e2a1a7c08c868701f60e4c3729111095e12ac83980df12f6154400d83150aee0d4428e862c8727017c03e80eb027224f409f88bd008214dc28583050726161c2bb852b0b4a15bc2b88fe312e10e4e02a813900be01f407584ff0a1615841c983ab12e103ee097807d05361b7408c90090e6e1b8438a8685027e04e402f80eb117a010429b84ff02760be407d808309d600d401b893f20e6155c2aa81a10aee19341b086230ae7158433b4119827e04e402f807d01d622f414d80410a6e04ec1dc83bb20e615dc2a88555034224fc01a909c80fb010442c8857080a01f207dc6e10dca1a1407d808280fb04f4474857301fa19f409f88cf0272259442b885900be010409782ff0a0a01f44d381191356044e13b865880fb04e44b2885710b2010427f82f900fa0b244cb8571020719dc33c80f98b5e3c6203ec13d11d215cc07e845f0cfa01f408980f9027e233c0208537025e04ec28583050c8214742d286912012040c39b8991006a274c029855103421b0e258864e8d2304fc46781d10ae2265a320c67d0a6e3d4c30389ab0e52154c80481d7132115ce03e811301f204fc46780410a6e1424181812f220a15cc4dc86210a3a18b429389a68ae7215c42c84f38082101687f848c80fb04f4474885710b2092c12c807d05bb09d407e4113827a23a442b88590082142417f85050b6e0b744d586590226092c12c807d214a03f2089c13f119e044c4c881d701f204f4474812f080a13cc277845f1f8203f4355910505e1101602082ff0a0a16dc16e89ab0cb214cc42b885900be142409c813b080a12bc255907313460c54527840c880b04fc467813d11d2044c4c8803503ae16dc07c813912ca017c284812f1f823e4435386ab003e1a6c4c580db1e52044407e867d05e10b7609f88cf0226264401a81d7027a23a409c896500be12c420280fd08be096439c811105b910162db813f119e044c4c881d70c82269c28483030a4e1882089c5b701f204fc467813d11d204e44b2805f008214241818405034219ec258810305d6076c0ef898b134e3da42aa80fd133a117c1dc80371f4a3d7435381130d36036a081c405034204fc467813912ca010427f850b0c82269c2aa899d077200dc08186850106015402b8059132e267c2b983aa820704fc4678041080a) (ReplayFast.packedGroup 6 0x542379c09f19091b9e14181808dcb027c63f46e39b26058c6bc46cb813e325a350c09f19351a6627c850307491a4600086908d2b069c768469181123b44038868785ae04a21bdc37b0a1917ee2fd80b08c8b1364800464185620672316c219056602c2300c2670c4117ee13284671e1d17b609d813f009517ae15582188b97099405845c9820e02c22e3c37b020e01422bbc5f9209515b61b190588aa31374093454f97ea0e2c5f6454d97aa0a045e74549809a0adc0274547820e02d2284c281030513d616c8676833306640cb830689e70a0476e449988c21262278c28103f113b60d986ec89d706cc82444cd850e3b12255c41d07a91296114902a8937081c513442d814610b41fa83e08933119c059448d840e417a241c41f063d12061418edc880b04d48834395826e18b20d2c13503490e4e33e8f7680fb0afc03e40fd826e03f21b0c297213d0c0e00e8fc685df0aa47b9411383be044a02fc1d300bd0bae29a8f2085cf0a9c84d42e38cf63c6a019c45f00650b861dd836082f312c4874417782f20c040bb42df88be434216ec0a320b509fe298908284ef14c4842427589621c3212ac26b1ed108fe27290e084430b6c87c41c785b604920d0c26d210d05ee1e79092825f11d420783e482331634297411785ee0c0411d41138776020c7dc83608223126c27c849882070bdc0cd40fb884e0c7a069c1e1038101f614b82470dc1017e2b185888083136c33b403384b2181200ec4ff027204ec17c80410a6e017c03e801d01de03c4069803309d613b426688f901f6240c14e864d0e661c5408186770cf214cc08c4103827604fc09c88a90ac215bc1b088fe81f704e409d805f00fa007407880ef00821e243c5827705fe141413a40d3827204ec07780f10f121e2c17f85050c4609d413f403380be007413d81390276017c069807d003a03bc09e80f111a6117c3c4813f11521e2c33e80410a6e13fc17c80fb0e36040c49f829903ae00cc27884a30942240c47b855111fe161c2b082770ced00ce39b8537027204bc09d84f70c9a00cc4814103827604fc09c88a9025e040c27b83b9077623dc2aa88fe820704e409d810281f7034c02f807d003a03bc09c813d027603c44698259027e22a433e8041025e03f449f80fb0207128c25089030aae23da07dc05f027604e403e801d01e204bc069867d01de04fc454813d11a6096407e893f08be1e243c580410a6e13fc17c80fb120615342a988ff044215847da867681fb0a640eb900881f7034c02f807d003a03bc09c813d027603c4469825908be04fc454867d008214dc097829d0c9a402439a81df03ae1c2447f893f0772155447b4033827604fc09c88a907720eec47b855111fd007603e813900be010400e90ff006603b43dc87bb091900ce09d8041003a43fc2e5401d81a6017c03e82df04b2117c33e8041027e04bc09d80fd099e03b445780fb124a077c1dd80331212007408b84a3094241dc2ab891a803b04ec03e805f01fa03b409f88af003a0b7a019c07d00be03f407682df0222017c03e80fd01da04ec09f88af01f624941dd81df01a60b7c12c845f0206043c06e869d0d0a00cc0434111827604fc00e88ae820704fc09d88af0776077c7bd40fb827601f402f80fd01da133c06982df08be19f4020812f034203ec482810309ee1a8416f825908be0c0c18281c701bd040e03e805f01fa03b409d80fb120a04fc45783b5123a14ac08940fb8082017c03e80ed034204fc09d88af099e034c16f825908be19f427f812f05f205ec1da891d01f603b409d813f115e04bc16f84cf034205ec1dc891b0aa241dc2aa890f003e076c29b81030c9a0444398869b01b9068609d84a3094241dc2a8891a82f7007c0ed8117822e13dc34a8084820704fc09d88af0a6e04bc27883b9123615542a8890f20ee402439b864c81fb04e4081893b027e22e4069807d00be010427f82f901fa0ee41dd82e312be259c33c86770a8e154408c40fd85be04e409f88b9003e04ec47a84a50f761ee412c845f0cfa14dc09782ff0a0a191439b84f7090603f2081c07d027204ec47a84a50f761ee409f88b901a6017c16f825908be19f40208537025e06840bd851d020617ec4b3410389fe0be42c6810282f704e409f88b90a1204bc285830502f6259c2d281130ac20b8c2b889610dc613dc4a38efd0c8a016c170839482f70c0c0978305077613dc322801b02f5068602f848100f9044e28583050ade169207ec70d022641da069c07d00be142409c80d301da03bc4b480fd1e5201f402f80d301da04e407787bb0f7213ca07ec07d00be034c076813901de1eec3dc80411276101402f807d01a603bc09e813901da236c09f88b9003e076c4b487bb0f72010429b8509060604ec30e8621034203f40438035006e24fc4af854f0a9103f609c813f11720c0c2848621034214740ed86930e32162c07e41a1877603f6293896681a701f402f80410a6e1424181813f0276034c2e3862101fa068416f88af04aa0b741dd823e85bb04fc09d88af120a007c0ed82dd0109095609f813b115e241400f8255027223d418185090c42147429b810f0a4e24947bc87190d3e036216ec13f027622bc48281db06061424310851d0d261c642c5823f8a4e24920d0c3030a1201f42e386210a3a017c09c813b01e223b40d0852711fd)) (q (ReplayFast.packedGroup 6 0xa3e2428358827f0b4403a413d86120baa09dc74b02961d1a00ec01d027a13fa09cc0a107d100762858505003a0dfc1be83050bda283414740538b663c6200ec3051392014c4e68a53027e04e409d82ff05f20074503828b05023fa44a1401d9392294c17f82f9140e0a2c140801d08ea0d6450cc03b01e5272600b80151392014e09f813b00a5285623a8974942706343a04a1183621fc2507c18d02fd17b600185ec941b00142f6413d814204f20a4c15d0291282e1c890129413063c2a24053860a014a09ec13b027a0ff4058498184b2180c348c9810e4d13fe27f82ff0a0a0be4348430594160c1417f819b033a04fc09d804d00060014147c28f0a66146c14784ff0a0a16cc2498a08851f13fc2828497051d1a461458690851f007417f82f9051d282617f82f91411282e0c2835d030209c480f801c94130a2c00e4a038806101c28649fd88d63f0a4fcc4751f7d11b6233846d07c127de2318ec293eb07bc04e49f3983e0e2c60b49f1850e27be1418cf693cb118425e850c824f0b4c068812693c7034409449e18bea19d24efc633044127760b586bd0e51276e16989d293ab13a409449d384be031411d47738ee21dcc00549c783d6066a4dfc2b703351eee3dc87bb001526de15b8043136e140c08549bb83ca07024dcc2af051526de0218fb693130f3c4c449b5828226824a0c2d3128126ce12f8f9e93631c540d98722935f0b2408e49ad84b63d624d5c0af016612fc08549a997de122c62c49a39346269e243848b1ce9268e69f84851a6526864cf8d09090a33f24cfc48b1e6126764ce8e11091634424cec485090e34724cdcd010c7e34124ccc2650199265e231844a915b01bc456807293270f3c2d24991898a042a4c7c5e11939263607080ce931307cc04c49878b5a0f8a4c2c2d103ce0c1a4c1c46f0c3525fe2d585db0baa11bc133861e92fb16344bdc55d0ab20ae47e949798b5a0fec1f04977800e02ca4bac36506b125ce08384c692e30b4c11e496f890a189a4b6c317215e0f8a4b5c21b1f1925a61418ac6880b0b1c20246df89aa1b7a1cac67f0729259e050907e85df19ec177405f8766017a4b2c1b11815258e1c690a892c30c2c763495f811200ac34083a100e23b44271868692bb0ab414547c9821e1f224adc6511e55256604f8cb692ab0bdc14549338b5624ca109c21301bd17a647080170e5e005c47085e9090633ea4a9c4610be925460918070929f16a430485d491e307e44788628929b107c80848e1890e23841eb494b8716404a2f4c3d10bd125263288558924b07bc04d48b989c219c22f4c3e90bd209044a486a11a5e249449e8d2d117234aa4a4c3551a4d251e17b8fdc928b0f341a845e987d2090446243e9802e0fa44a2822d0bd228e21f4c5e907d237024a2c5e91163005c458494184ba08f249fc2db0cf117a612085e89277005c67a45e992760fa400b8d07045a10842f4493d8012001c49c493b8482005c39749398a663d4249bc63b126b0b3c14548f991f243fa499c6510bb524c61158ee2925f08ac709492d83663592367c01115891a46249801c87d30fa4367892d002a005c00880b905022db45688d7f094a3be46de8691180924b6367892b802e33f2367c2410d9d24a67f68d84924f08a481349139dde341247dc38321651b3e00b86cf124a1a8468446cf86aa3402365c18d03011a8624286ce8913056c0a843e9802e22c400b800700120fa428d85af0b521cbc35083eb1e5a23ea1f4c0170e5e1b2c489801711f60a142448017002a07ec77783d7043a0fa40798f2503f1244e00b89128d97005c1aa85330d951b3e3678f88924b002400380f892470a0c644492183d6190248fc089155d24767b086029237138433b48f5845a23d248cc229045a383a48bc0a11aa524561418d6286ab005c1aa4913813e322a488c09f1985243e04f8cbe921b027c656490b813e321a484c28315b923560088ab286ab0d5446a8cf4920f16a430485d8920b10242ed48fb813e327a45cc3eb1c150d5645c88fb11aa0d8c1aa84851a12340c004800705d6240e00c8d06917323ec481836311720d52481c8d51203129467b48d591f60d8c46a48ff881e1a0247ec2831a3923ee050839f873e22c247cc2cf0cf123de2ed85d504ce428a47acc870452346a478c63d11e123ce116902691e307f42ed48ef813e028466948ed85b215e485b48eb802a2db2474c24901f922de14087c0873f364445b8cfc86f70dcc1bd4399873e0e6428648e3887e0e7c7af48e186220d6246fc2f7033923767d982748d231a041d0843f0d21236e1c8856891b3022402648d78c963ecc7d448d5890e0d52469c2811d8923460e0857a919f0b440e048cd85023fb2465c2291dc523262fa88c785aa42da462c09f18ed1a561c1869517d122be05088ae916f0a0445b81fa9187027c0508cc89183027c63a48bf883e0c9245ec0a11a2122ee0508d329173121c39748b3814222ca35fc6bf037522de1148d7e91630284458415f87d6057a459c09f19b522c604f8c92915f027c65c48ad89ce04a2455c3831fdd22a60508e468dab027c65a4205840a1b52451cf9b00511f4e0508e2a8f9b06c47b847c1836e060a3d9c5f70a491e960c787408f3334fc1408e368dfb057437e478b811200a23a0c28103011cbe04f8c728e1b289468246fd8452) (ReplayFast.packedGroup 6 0x144c28b863b07c602c44d0899d09e212dc3c787ab0f2e18940c78ebc896f001c00180ed01de1eec09480e1018e03140b984b689e335542428d74896f217c42e885310aa20e43ee83d3049a057478443ab831e359a05bc069000e0ad426280b70b96086205bc51700d2001c25b83e309820c5c329849d00620ad426285b70b9e085405880b706bf268c00b89a0864706340c78b5a816f200444a887f10ce1e8c152845b007604cc7d286a70d521aac390871506460a3405b8856864719f415e82f701921f9c0ea825705e103260138172816f0be40e580b704ae1f9c0f7802703e2078c3ac81771122206c1dc851d0a7a1c2a05bc67d05e2180c15f85df047a211a043c035006e1fe2018c0870062130426286570f0d021e1588069000e3c7c18082650b92066a018c2b100d2032423a803112e615ca018c2b10a0213e4018864106f6066a018c35f056203242db803105ee07ac04380b681ef17bc44740b78ec23ea4355873502f2188c312828d0e99021e03480310562145c06480f706be07ac0f081e90756072c17b8133000e11d41f185b7016e3ea435486ab0d0a1cd40bc86230c4a0a3442d83bb14d6021a05bc06906ee145c003847507c616dc281850109f21274443889d0cfe0eec278888f0aaa27dc19180b7088d1556410889d0a2615ec43d8edb00b6158c605801718790eae0f481e103d604cc28b800708ea0f8c2db849d033e14dc1ba82ef110e22743b088210cfe0eec278888f0aaa140c1d589f68aab20843b0889d0006144c2bd887b00e6016c2b18b3a8757227428084f90a3a02dc81d844700b60c8c43d435f81ee130c06484750b6e0ac428084f9075614dc1bd8375138e066c17b81cb03c20d7a1d5c4c301ee1e9c3d5867b00d21e7c15885170baa099c06485b7093a067c320804705ee07840f4873d0f221e3409b83bb09e21e842aa80b7047a0eac3ca45558a0217bc30f40f783da155432040c9819203dc26184b50f4503de158851700d2175400380030a260c5c2b98107124201342fe80b081930ac428b80690baa16dc00380030a2603dc05880c9113212d47a28573124201342fec5590a061404011852706a115ce2898763033d032607b803109f20bbc7d485370d52067c320868512420bdc0f581e103da12d43ac881b11223e0c02a805702561f1a018c2b109f21274289802f033e271c0cd853705ee072c18081e103da08642db86570ab2130c25a837506be00c444888990eb20aa41dd864f0e660a2c38a8a450ae6161a018c2b1005e3c9c4e3819f0a6e066c17b81cb03c207b418082190b6e195c2898559098612d41ba835f00d2001c0588517210200c417187ef110e2084064884d0757052c1d544f189960f4c22a86830e050eae28b80072102144c1458a451339032641087610006045c06480c5111e01bc3e883d300ae2fba018c0ef051600c43a6435f8a06140427c87a30f561cf43c887a714d20eec2fe87330d0a1c542c3870b0ac2158c28e879d06a20eac00d8055010901a628984bb097a0d7c278802f00d2067c15887638ab207b40cd44f189e210243b149cb80360372278c4bf097614dc27887879242067a3b1c0ab0966272c1af84bf097a12ec2898003000e27442af82b11e3e3cdc17a824504ce096c3b18b2115ba1dfc3c38fa90d561cd413a86230c4a2c8e14687729643225444f8fa90d561cd413a86230c4a0a3442e4add893a145c289845f15ba1fbc590828b0c752c8644c828d10be26844ce829b02b63e4256ec4f9093a0aa47d48f910d4e1aac34d873501b609d405c8623051a04a4535884701761f1a535c6230c4a26844ce815b0fb91d8e24e87a30f561d8c3d4879514d229ac398864d053a0a2c3cb4a6b88be140c28084f90e421a6c06f80db003602e405f87a106a2112c28e85df0c0929a63118625051a1e5a4e8c4bf09762744490c003009a248402849cb8a2e273a1afc50309f22792034c35f097e1e3c25d87f9006e1d1427884b31002144c25e855f000601441b283531bde1fec03487f1036230ec03387af01da34da278c4bf06be12f425984bb0ff2000c028850309f227941b488090a72201440089cb06c60d4c3fd8ee90ade2ea21afc003097e12ec02884b3097a0f9c28184f9093a10244f283f901560d7c0c9818f16da2da45ba815f16990d7e289855f000601440fe835f0f3613c452dc18d148f0d946d1435f8a26157c001805103fa0a941af89d10076219c0c68dbb090e121446e80fe93a307f4278cb9709e22d6a1afc2a5026621bc44c8787007627445d38bbd148e0d7c23e83d51e0e11643804a53831a2682525c7ab0a7e1e6a523cb9709e2040251fcaaf001e327251ecae7164608ac57b4a3984ae147c3024a3783be021200ec0a107fa0072519cf5f2206136417f4a2f800a000c785498d813e2632511cb2115a6081c57b464587c219141f24a0d8b5a0fec00e4053861a014a503cd590506348a41fc83d107e002a501c38d2165007600e83e092db0aac17c401d803a25b24f2c01d1405273600e89e4930b00744c249ad803a26b21bdc01d06f50e6600e8398833300740cc4401803a10024e4c01d21cd250e00e90ac8e0f007451f46c5803a1b122f6c01d146d143600e8a2e8a17007451e4505803a3f6a27fc01d1f910c1e00e8f6c860b007438342ff803a143217cc01d060d))) (q (q (ReplayFast.packedGroup 6 0x2da22d3c3231699131e2aa85c686ef0d7c2898031016e157c00180df00a2131c42785a70b9618141bb8283031a36522e5c5a706be131c06f8003006201440c98763109d169e1af84c7109e037c3cd849d016e03242db800300620144289855f054e188c0bc87350d56169c0c98fa48b4f171c07587bd218e1554043874f00ca05f4408455585022e5a263c513006202dc2af800301be014403483170a7e296c07b43778c0a06346e6435f852202dc03480df0c72131a07bcba7002e2dc206fc0b700d200c415984c30972041c49a85130abe0c5c28b863b01be215c3fb884f0f0e171c52d848b1795037e28b800707c6144c2af831701be20242e5855481bf144c2af8517000e0f8c18b80df0aaa0ddc52d8a5310cd037e28b800707c60c5c1af8800819302dc0188069093a145c003851301920acc26184b9020e029c10c855f07c60bd4122826704c60a2c31d80df101220043b487fd0fee201c3ea899d1342189422e829d0b7205744d240df8a26145c31d800707c60c5c2d385550b9603dc1bb873114b61a6c43188670eea1f7c4ce89a108ba056c06f45cb90de226452d81951341155630286a70aaa21bc44c83631345155629f85548b4f0c5c42787870b96296c5e340f7853203dc1bb8a5b0c9a1556312886686ef065429f89a110cd03de14c86050b4e18fc35340c9816e00c403485030a2e001c00185130162099410c82fd0556032431d84b500a2157c07b8809110e21bc42f86010a7a22742d1857102fa208207bc0030062144c03480070162099410c82ab0a2e02dc064863b096a01442aa829505fa0bcc28184f9093a03dc39a86ab1f5203fc04386570076213c3a780eb013a0ddc3de46578a0613e43fb874501d602743d7837781c204a207bc513006202dc03480070162099410c82ab0a2e032431d84b50abe188c2aa82fd0a06140413a817906ee1fe43fe85390b72201440380f70b450dde28185010a7e14ec431886b0b72168c43680f78cbe1872064c55501ee01a400380b104ca0864155829505fa0bcc05b8031093a03247a28377062e0dd444c880110ae19ec32b8759006a3f0430286ab0d4e1cd435440c98aaa03dc03480070162099410c82ab052a0bf417980b70062140427c85170006032484084b51132200443f885711ba0dec02588e90f8e03ac503865313360eac1f5863f1a6d23a6281850109f204a4095806701c2031c7af834891bb19ec27c849d0cae1d6401a81d71f821aac39a85a711ba03ac3e3812901c203140b988470fce0afc124873891bb2d4c1f58b568caf04cc28184f9093a02740708021047604a43f388470f8e075415f824901d6159a064c069000e02c41328219055602dc018800300a2195c064878703261d8e3b186a68f0f217c29f884e8ec7063c1418b668d5318fc2d346a7831e2de22d3c64b05062e6a064c6570a2600c405b855f0aaa01a400380b104ca086414a82fd0a0612743fc88090ffa14e440285a70a3a1a0c7d286a70e42032429387d5100e116c2dc90548d070da43fc46578a2600c405b855f000601442aa8069000e02c4132821905560bf428186570ff21fdc30280370e8a008c04e46578a2600c405b855f000601440348555000e02c4132821905560bf417985010cae213c429803b178e2e9c5cb8b850b960fac30e8bbd214208ec5a482291071195e28184f90c0a00d401d874f013a171c07080eb02521ef2302cbcb05062e5a2aac0f700d2001c058826504320aac05b80310006144c3c787a30f3e1e5c25a8f4500a2157c3cd8a4b0c0215542e346019e8a123c52d8bc7174e0fac5de45c7864634022aac79b14b62f2c1428b96896f015c3c840f780d2001c058826504320aac14a82fd05e602dc018850309f2127428b80030a2611d41f184c70c7603dc29b85c706ea26844d184b70f1e1eac3cf87970c0a19ec31280f10c9a1e2439b812901c203140b9809d0f2a1e3439e82bf11d112de28b8069000e11d41f1851304ca086415580b70c76140400184f9133a2684018855b0b8e14dc17e82f30aaa17f43fb8605096e18042c686768c0b13c41f5818d16ad17f607785c907d6281a2aac88710a61bfc31288dc81ef001c03480b104ca086415584750a26145c05b863b05fa0bcc01884f90aaa17f407b87fd110e214c07786250ca503de28082650c3a144c10c82ab0a2e02dc23a863b00d2001c1f1860510be03bc50383d301ed181628082650c3a144c10c82ab0a2e02dc23a863b00d2001c1f182fd05e600c427c80030c0a1fdc32b80ed0f7604a407081730fba050c4d046578ca6266c1d585ef0c7e21541e98d508c0b145c003847507c603bc2e48625140e34241f58d3f06ee004c5b145fd800e11d428985170c760f8c058878f0f561e7c3cb86250ca603c43c4812901c2031c0b987a10f1a0f4c7088dc302b62c722aac00700d202c41328219016e15542fe87a90f5616e43cf45fd80d202dc15585cb0a26145c23a863b000e0f8c14a82fd05e600c428184f9026603bc37f86a70d561c842fe8809113e221c33e845b0cea177c50383d3111e4254426824d057e0bc430281d90a3a169c44e46539ad6063c68445fd8c4a35ac684818f0ffa16e440345cb90be21742dc88528aab001c03480b104ca086415580b705fa0bcc01884f90aa917260778d75050634aa2aac00708ea) (ReplayFast.packedGroup 6 0x3e94355873504ea188c1484115905e20dc28b8513104a18ec07786251ad501a605b80690062145c2898115097615642af81f105c609542eb826b0a5205d212ac03104f6056405b8513022a12ec034855f030a12cc417883702aa145c412863b01de18942e48ffd1a5d04560ac80b7006209ec03485170a26176c08a882b0b0607a412a819b0aa60bec0ba82ef0a561562177c0310a2e001c84084b508fd0956018882b0a2e176c41b850109f2144c017837b0ab209541774583806209ec415851702b202dc2ed883700d21404289855b0fe609540c682ef906a16e4177455383d213c6156819a88ff20bc28b8513104a18ec2fe89a284f7001c01880af016e00c428b890504f602dc03480310a0613e423f837709762794278835f040e39e45e3818d06ca43ea278c2690006014402681e9004300840b9447f8062001c28982bd0ab10d7e5cb818d0cae43ea13ec007015d09ee03481f10062001c13d852b00d1056603481590a5601a40ac803103e2001c13dc17504d202ba0acc0310f2601a428084f90a2e001c28980b70f5605642ac855b0976420425a837b03d2176c3cf87a3033616fc156863b0f2e13c431282811cc105660188793016e1eac15187a700d212741bb84bb09661e6c0ac87a3076e0bcc17e82fb02e605d41a0851d04f61c44396864d0c9e189410387970cae0ab413e427b8b061c2c2b081c30f2105660188793016e1eac15187a700d2127400380af016a102413484b30f46056414887970c4a39641038ebc82b31e6c1db87ab0a2e000c28986230c761934167873312860be4028878f03c606343c889b1170901a6018800700d212f405a40c98572154c0f6819c816f12f423f40698062032413d8069106e1e4c3ec82a90266055c0ac815d016e0a4401888370cf61274311864d059e1ccc39b8715201206bc40581c30ac215c42c28832816f0bdc1af406984f611fc25984bb0a260324034815702b205740a082e30abe20243c787f9100204cc16780b706bf0bf414540b78546140c16780b70b8e20142b7835e8b8f158415183b71e0a06bc3f8857906bf0d4c3fd40b78b46070c40287f1076e06cc7dd406980d202dc13e82e3855a24d213ec0030a26157c0288b96816f00bc0c680b70fa909ee23f84b3019200c428b85130c7609ec3ec87ef0f1a1f743f380ef0c4a34bc034c20700d109ee0ac8157096600c424e8145106e1e4c41282a905c609e428985170c7609ec13e867b05c61e8c312864d14ba3992171c67b02661b743968f0704ea0a1c07f427d8f56226409980ef0dfe281478b427b84f609f4697411586ea0c5a081c1e1038501a63f7878d00d20bbc140802f031a1f743ea82ad02060a2a06fc18d1709032601880c901be0ddc08a84091bc5045614084b301be10241fc8e0d090e1e8c44c86cb05dd037e06f84f31bbd037e01880070a260d7c2af80df016a140c27c89e507f2375c0af8dda81bf06140188281040e037c412802f016d032601885170a26032408a82e306be15cc156847f096618ec68e8d0b0506169e103882488ff00c41bbc00701690d7e018800705790b8e018851305c606343f98809040e16fc6ef87fd0976157a171c031000e144c5c2855f057b12ec05a41159a2a00bc28084f900060dec02881851a16037e018849d040e20dc3c982a91f4a1aac39a86e704e903260188007016a102468c40b7855a15ca018c51301920d7c1bb803080d31fbc171878c806302dc23f828706be12d403480b708fe189406f87a30062045406485b7057a14dc17142bd805e0af223fc35f096a04541488031000e145c840847e857b064c2e340b7822a00c4003835f096a0a4428b9081016e0af423fca5310ad0af60c682811b3502de0c68d0880d302dc034888706be12d444c800701be0a4428b908110be1eac0778a0707a6223c08a8031006a1d8401780c90baa140c28084f90bde425433a822108960bdc06680e1013900c600380df06be12d414881150a2e420405b80690192175428084f9093a00c43d5888710be226415280ef0202281c2d386a308fe0f4c357888f0bde112c33a822101720af408d87d0806300c400380df06be12d414881150a2e420428084f90f2e1e8c31285a7098e0dec4d08281031e39622d3c35f022a140427c865306f62d8a018c6050d4e001c06f835f096a0a4408a8517210202dc03480c90baa099c2db8031042e0bbc29b853b0b4e215c0c789a08b4f000c31288910f8e03ac2d3804b03e60be416c817d10351a9e302800306be12d408a8517016e01a406485d504ce16dc28184f9042e0bbc29b853b0e62189435388908e63000c1488517016e01a406485d504ce140c27c885b0d4f431c11082db129e0be433b90bd03e615bc0394605822a0a9c06485b7093a235a08ac35f096a037c06485b7016e00c4404811506be03242898377948a0aac49a4115822a0a443fb411590021e3c3128179022a1cd21afc0b7006201a428983170abe0d7c1bb87f90fee1a9c30246a98d5239641438d268d530a0c1408d6a8d4f0da432b828106ca34da32bc3651c5d181601880b706ee202406f878f05520d7c3fb800300a203242db849d098e188c46b44c7898e2e7c1408b62898f0a1c1418b5086ef0d7c2898031016e157c00180df00a201a418b83770f5621bc42f803b098e18060c785cb86c6)) (q (ReplayFast.packedGroup 6 0x1daa2dec7f500861e522a3c4e3019a11321dcc5bd04a6180a171c2e309fa00c427d830685c7145c00383b909c23d7c302854709ba048c1f2816105c608a442188470ca6352c2438e8c8ca708a420f8ed31aad0b8e1dc854702461384171454789c20ee4001807708fe151c00183b900ee01c40f28605045207ec140828305b2070c3328d768c0b0ee40018d9909d201c4009800f173a022457e458389d201da1dcc4e10772145c0038f5f189a06c42c1881307223a7c33284db1d4e0f9440d84851d19160e1dc8f5f189a390c0e2858302c2335c114860509ba1edc0878d4a8c0b145c00383e5108e3a3424286651d4d0ee628b80070c0a069c270858307721a0c1c684c510e20f94329841f080e3272341cc0f002e31021dcc605034e145c00383b9071a21c426283e510ea194c243841f190e160e27485828ca7393c0c182811aad13161c6904c877330c460783b918ae13141fd8c6f09e62fe21dccc31077213742c1816117c208a420f8842877330c4607865310ea222420f83b917c1194e2438bf88c0b145c0038605036206cc63584e90cca138426d858318e20f945f08c570c9f121487946058a2e001c409838d071631ac33284e109b631c41f2881b090a315a2e5c517000e172a2fec0e305fd172e234846307c1141624885130a1614142c785c98c6215621cbc39705fd171e1bc83168773005c1c683b90b8e1ae42c145c7821a048c78e8bf887730e3418c83d1006243642c183b91882172417f833b0b8d172619f85c7801e2a5a2c1c0070aa7033c24ec0d504be0b5411e447f800e033c78080d4877300c408681211e3a34f41dc846905fe0cec0078ac4877300c40038317078a0bfc2389091047a096c4bb4377806232741dc837719ae11fc2268017199e127418b835d1fbe0d5c5f083830a8e0f1417182fe8a8f327400180710026003c48f8b4a893b32746618017199e102c67884f3190d11fe1bb83b90062127417f847f098b145c00383e109ae0f8a24ec517000e13f422783e108ff327400b83fd199d102628b800708663d7c26c83e486ef327400b8ccf065a0dda1dcc3b91939101e00b8cce8773005c667833f06ef003c55742e3821a330c28b800709ba0f946438f1d19c50af600d801f0fb20806296817683130ee425680830c9a1cb4346415f81523d5a0acc89f110e16f441b4127800e000c42b80ed0f7503de00380d1110a21f43bc8841017e263a034c127025500c6001851300d200c425d84bd097e03dc17180510abe06240ac886f101200ec5b8815f0b9506262898031097a12ec07b82e30abe000c25f805100d21e6c3c78a4b16e2101c523415982b2144c01884bd097603dc171855f00d2140c27c818913ca00546d1418981ee0b8c01884bb03261a0a0acc031097603dc1718003097e0144034815908122dd20acc069000600c425d84bf01ee0b8c0288513097a157c5b8815f0b9643ec0c48b6716ca09c40ac82010e7208940fd415f880e00c207bc03107f203da084c22105b610f409440f78a2600c425e84b300d2145c31d80f7055a215a018c031000e13140188007016a145c03480070a26130c25c831707c6057c6cf8d8d0a8e04245b48cf90ae60a04243855f10ce3f9c523415f857a145c00384b907c6144c26180310bb601a42a381090ae6157c6dd8dcb02be340215ec517000e12e41f184c30062176c0ac806906c621bc43388630b7e36fc2438d0482b3154c03480310a2e001c2898159057a12e441783e3021224dc4d042bd806205641bb42ad93e2366c1408d0882b301a401885170a2612cc25f8159104a11fc31d8281050634220acc031097620dc289815905c6157a0acc031097e1e4c25d882700d2000c08a87f300a214fc01d8b70822b000c0cf82ad02b103de28b85130c762682034c0310a2e000c28980690a6e03dc15e8115031e1fcc0cf849d096612ec25f8827009a07ac0ce82ad104a18ec140828306c6101c69f449d80d214dc15e8031031e1fcc2a3819e822b0af403485370062130425e8115104e0c5c0cf87f3032a180215ec031000e0af424e854700d214dc24e81150a2e000c28984b3097e014402681eb033a0ab431d8017081212cc07b8207080e3a0c1778d3a8a8f00c40038546893b01a429b819f031e43ec07b8553101214e44028203040e00c424e835f06c6160c25984bf10021e3c1a98fa50ff61aac39a81790c460a0c3fb82cf0b0b15bc85b45838a2e0c5c2ed8baa8aa700c4003855281ef00c400380f70aa712f4262c4c501690af626182bc88ff20943c988370a2e144c417863b01de1894697435f8a6e06541b490fa85df122c13d411580061314028804d0572045213dc28710ad03de0348031000e03dc05a81070212130c2b98317143e063c3fc40f781ee12cc25d80690a0613e420489e507f209ec31f886f11320d8c2428e2a84f738cc7268363090a219a07bc0690a0613e44f280f684ab005c7154159809a04560f5819c81ef063c00b8dd71c6e3ba400c80b79c62197c71a40698a2601a426184c5016e15642af81ed020e26fa05bc069098612e428b84bf000e0f8c18b8031098a176c05b8107033e0d7c1038ead178e359c0c68487100102de03484c3097e0c5c0188107033e1fcc0c680f680d300c400380b500d2056405b803104f620dc154849d0966045417187f3031a) (q (ReplayFast.packedGroup 6 0x9b413583db00520514018861905fe076c1a882670a4e186c289857b0c0a20740a588488c3720f40a588128c0b1814411880d0ac61bfa302c0070296138427480d10d1a294c3d843db8c0a1dba0edc14508f60d44018826b04c209b400d89f705fe076c1ed876f0eee1cec15e85270f061b747aa86050c351b7600184e900e1186e2898f550af62aa42b1805b183d0f6e0a2803113ee0bfc0ed801b08f60d44130826d057a183c270801f0e96145c00380031ebe03443aa80bf09b613a41f280710d063d540a58aa8857b186c1a7843f1ebd076e18081450036026c15e847b000e000c130826d048a0bec17a81db07b61dbc3bb83b309d201dc3b281c30262158436e866516451b760ee81f5057e0a5c371851d1e090f6e18081450036026c0ed809d057a13a4146c4e108f6077433f84fb0992015401783510062145c003800304d6098412282fb06020bd403b81c30ac2199426d866b0cb20a341f2861b0a3a0f6c46e883d10861edc42386dd0766116479c48dd826a19fc0038003080a1efc3dd83b3057e3c121edc2970546217a0edc301028a006c04d835103b60c040a2801b013609b41ed88dd0f050f6e3078301028a006c04d82bd08f60d44130826d07b62376001830105ea13a403b85ff8ae2070a1edc517000e21242708f5f01a2222c05f89b509b60f94341815b0bfd0af600d814508f60d44018826704c209b4180876d057a1d2404d846f05fe076c28e83db0a4e20ca1edc4c910521db441180070a260c0417a857d03ba0ecc27080d1105a02fc1ed880b0af6052c2b18cac87b701540e180650ac21ed42c482c71f2a047a0edc46f0c36238c1a7414584ce09b40a283db0eda0af41e68748828b09b4133826b0ca605143b682611046141c1d7847b06a2001c1e683cb0e9220cc0ed8a8111ba147430d85ef01a220b405f899a95031d244148003101601cc0a5805b150d237618082f51eaa070c02a856120c1194e1e6802887b711ec130826d05f60bd43c383db1502069c1e68aad0672194c0ad818303ea00446c646538ca607d46bc814102fd194e46e801f0ca52376001800711b92ab61e6826d04c211ec3c3850706a2001c00182fb05ea186c371865f03ea0a343a6801f0ee52a061ed851312e70f2c2bd43db84da0984135847b0f0e0d4418082f503860f6c4b986e303ea287c3718003079a01cc5408aa98ed6007c3a34a81836e29ae5fe8edd1841287e70a81691b0925ce17a84fd12e526ae02d89f28f0f1dbc00f83cd0e950f6e302814b003e0f343a3414589fa11ec1a8800704c209b418082f5028a03441ed81c30dfe1e1c4b9c60f0cf11e1e4a188d7133608a40d9880c87b7001c1368261028a03441a889430a0e11ec17d82f507b6186c51188d71336197c0ae8229051a1e1c41c43db89fa001c001826104da0bd44b98f55079a278c038414588f60f6c0a28aca87b7001c133826d0166141c27e83510062145c289826105f60bd42f7861b0cf219d428e832f0b2625cc2238f5507b60f3402a828b135618ec017865d0a6e287c0fa885b20761d3250fc84920761d2a4b9c5130b2615ea4a1cadf0d4f2bac1038ac888f70d44135826704c209b417a87d90d4e11bc30d847b09fa287a37fcad714d62bea23dc26b12861f84353835108de186c23d826d0ece04d413087db0062091417f84c90a4e1fac33f83b309c21f9437f845901ba1a5c34d86af0e06136c27487e70f5a11e4163811a928711bc4a146a78c22099c13587d904c21f6c1a8803105f60bd44b983cd05fe198426d84e90cb20a343534a6b840e2ca24b9c26b08f6099c3ec835104c209b401485ef12e529a61a987e694a7016454049738ece001c06886ff153a2a841038aac88f709ac1368767026a099c3ec82610fb6091417d82f512e6294c2ef83cd07961d0c3f581df0cfe17bc37f828b0fba07d415f829708f5294e135826d12e613f44fb82670fb209841a882f50c36287e33c851d0ece04d43ed82fb05ea15842c987eb0cfe0f343a1828b03be438c3ee871500f925ce4fb826704d61f64136876704c21f6c1a880310a2e001c17f8973143e294c7af80d10fca1bfc4da84db07ca1a0c52ec22b14b732dc20e8cb894a727dc0188a4b89c20bfa50fc9f712e6006c30785ef1ebe0d3a4fbc00713a3099c4fe49b5998632741038cf093631f7c3f587430006144c02787d50aba00e429e8a7a934708b41148aec9337266c554491f923e28f44cdca9d02ba2a7a48fc6e3123e322c4c7c1691951247e0ad891e92e700c41834943806224de1df830692430f343a8491f82c608ac6e346e38dc6056c0b48ddc920b0d740018513030a050401c853f009e157c5b8465385161d321a8c9050ca6185430b80070006144c133826d05f60c04059840b0b9a0d441e283cb0ab2067402789aa9213211c41781f510ad235e46b8aca920b194c30a8617000e099c13680b308162512474c03109252376145877291af2b7c0ae8af68f0f2424565476388120bfa39cc0eb18ed1cc63eb81410fe11c2e27184468dff1f6c05f87e48d1b1a3442180bb0f851a3605e80bf0f6d194e30a861704d609b401483cd0ca61a3420583468d1b00c401483cd0d1a0bfa36ec7db0b7a26d442346a78fde1f9c3d68fc50fb91a3627084e51ebd1a0e6528cb1083a329a329c26d000e42d2302c7670296) (ReplayFast.packedGroup 6 0x24d21a4c7010e5a191a13bc2770b56194429385d484ef194429985590b561754309894f06120f1c499826704ee0d241a1858d03320dfc2c8c4f9096a23e22c6c5ab0ca21754299855912660f1c30982b105ee16340cd43498a660d242ac4305860a3c9c2c6c66906f50d26184830b078a0d2213bc6510a6615642c68199032e0dec13b84d9114d163632885330ab20ac40cd82f703c209fc1df830712ba29121e3c95b0a6619442ad83c70b5617542cd8591129e163430988f9096a0bfa2c8c947061a256c2c884b5092516464ad85330ca2156c1e385ab0baa24cc13390ff05560b3c17c859112a9166e4ad85330ca2156c1e385ab0baa382c4ad835d0a6619442ad85ab0baa24cc133859b203e229e87f866912d9229621082311085228647288a711420174452494792b614cc328855b078e16ac2ea893304ce3b8c25a89469dc7256c29986510ab60f1c13385ab21fe0aac16782f90b36164470588f90c163aea705c4fb1c15251e26d82ff0c26182c4a386670b22085c17c4947928e1692766c4b509b2124a761ccd7071a2f8275dc2ff0062146a4aac9550b491a46644865f190500ce019845f0d21113e26b844f0a02125a2fdc5fb07c13ab61ff80b29d4f2cc40c98c0897672d545c88bb30f4a2daa128c62f04a13a361b48f3e9d0706dc1c04e738b620f924f2c317077e2792732c017191539861868ca70612328c4708c749c67078c16881c28d0f01c434380729c430c342d89044941b00045064e17817204a270ac5cd097a1032705c6610cca187c18085a49b970c34004830b0a8d173e15a85ce9a97361c57581691c2d334e32d8a1f15d1196e0ad815d163d170e10385c28a9713042a5865a8b9f099c2e7821899370f1c17f4c9787f6261a638c43307ee0bfa637c5ad00390e761df83cd00e10e5e1ce839698d712fc20649c5830a3d0a1fac9c50a0213ec1fa8f40989b043c7994c3189ae125a5eac0191aa12f2e1c68b9ba04a0c5a5b6c43913070f94369c3e11ebe440c26c84b308d20bfa144c29703ea0d8436982888497092c05f80da81ff03b407f40238046260a4d6c2ab13592d3626c83bd05fd254e235895296932c2400c8b0496530bcc17e81c09647096c11e82f304312c861158b0295bb02cc12d862c95930384034898c955b0384540c029079a0d1a537c263139118b631680b294a70bf41808218946f403c05849f79ebe440c18349dd8b5a413a4eac36921dd260e0f290c892cb0b6c4ea49518e2e0b0c26980bd0d2e1abc08d41f183e2097417c49438cf60b0c73948e38a3e277451c48dd858e135408f473185b219d238dc55922021572150d0e31f720a82389c00909ce137c06746ff8b5a0ffc7b546c385521b0a36ec133096240f413a46bd83e214ac85c46bb84a6181a355c5cd0c41196606381288c53183417f4619850639ba191c323169a064c680408580ae074404243b988b60ee2307c131076a0164307461187a6132c321460f89aa3e62302c26d08e63c3a2dec5790389162625d83c505fd160e0159003056e013223dc47304da187220dc3b70b0d0d4609a845f0e110af62f7904085430eec51b428d851a36bc0c98b6a851b063c0c68bb284c33f340edc0bd01b905b60fc83d70b7e18a20b5c6250301026e008801514dd017e02f84e501350516103882c8137017c018846f077e0bfa04cc9a311ad017e23d8031000e0984136814503b6026c02f809911ae05ac17f861108ca268c068899a82d7026c04c814506a213ec15e409980be026c0a2847b06a200c4135826704c209b4180802908de260c17f816b0dfe0bec18082f50cd60a340e1809902da1db441488331016158c0a58cad017602fc3da84e3105905b633581c302da0a8420d814b036e304c1038c20883700c42898731033a011c2ac86610cb10a861508d7917fa07d43e042a18a2e001c0a5866109c2136c40d83e5134105b609d8d851b2e08a464c413b8276057475d82071ca904ee09d8e2080bf026c0a283510062099c130830105ea208c41e805f08de260c17f816d109219ac0e1880d0ac638846c2813b840e378202fc26d04c220f4133809b03b6051423d8351006209ac12282fb06020bd409d802908de260c17f816d109219ac0e1880d00be0574146856312c90a3618082f50cd6070c001858282db0c040b5c66b0b4904ee133809b028a0d44018800713fa0af417f409b8a4e05ac1368261028a00c430c82ff0dfe183c0ed835104ce05b404d860508362aba04dc301028a04ec136826104ce0d4423d81db0c3205b404d809d00620bfc28e824505f61dbc411883d1092017c032828c82db00c417f8517000e0d0427088dc80bf208c424880d03ba017c38c871b0d561af40b681410fea066c023802f0b7a20ec15084af1f4905ae28e81db08f60984122830105ea1b7441e8527109207741d9816b0d761c4c2c4805f0ac2070c40646dd82760514018861905fe183c0ed835104ce098413683010dba0d0427088e2921321d448490c291c700c417f8517000e237626d83e520ad1bfe00380cd09c6034236ec00701362b7c4d18a9f0246033209dc1450062186417f860f03b611ec1a8800304d6099c130826d005204ec56f894310462a044d18f5512a22a7a09dc1450062186417f86dd027518164d1823115f904ee23d82611eaa04ec130847b1eaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac3d08691096206cc40b81c30396159a0d5c1310566086417c80ad0b6e072c43e84a91285055e0a288550c46058442181d5111a06ac318824702ae0a0411a41578c4605140ea888d035618c41238855111e0a7433d83b502c2210c02187c3058604c42898cc3191a328465b822318ee03ac3d0832104e21abc80681cb030e055c3ff87e519760adc0ce81750a521562190c0550362205c16c90c10382079443880590ea909c60b088430f862374190424790aa223c14e816110861f0c28b80bb0ef611ec2db824709de21f42ed84a9014e192c3d0873501d641ba123c7c302c2210c114822d078e346a0d5c161108621543e1888903560f5413841d582c2210c021814510aa1f0c12381d50c6222240d583d581e223d20eac5f702c2210c42a8517111e0f5441685d703ea16ec0ea43d5911e1f0c0b0884301761dec2fb88550a2e02ac16f887d0baa1e842dc80eb11ea34aa123c5f70086051442a87c304e218c41ea824705be1ce43d04247911e17dc28b824710590f560b0884310aa1f0c0fa882d05be1e84075823485bf145c1598f85043109c60b0884310aa1f0c44481ab01e208d663a822b190d010e3e1814510aa0b0c098851705ea0c0417d824500be223411a877b04e220b412d826310861a342fa87e505ca0b7c14d8299053a1e843ff888f0336010c06480290a5e247a172c1cf03ba205c2ff888a85bf117c33e86a484e308d43bd805f111a19f418082f50f86051442a82c3052e09c40b0825d0bbe197c3f281c3102e073c0d2851d0a3e42e4445427183fa08d43bd805f111a051442a851710861a342fa81f5035618c444782478bae431211ac05f111a051442a851704be099442185f5105a07d40d58631111e175c2dd8cc103ab378c1188e5e835721543e1888901e234b463b82311a150516319888f028a06ac138868d0ef6075402f8265046907560a28633111e06ac138868d0ef616dc31c80070a2e0f9401885eb105a16fc2dd887d111a11ac20681a1068218120d5c7c3059e18e444482e5099e18cc44784a30c460754446805f0476210c1638f4d105a0a8c12381aa83ab05143e182cf0c72222417284cf0c66223c251862305be210c34682c7049a1dec0ea81ab05460aa441680a70f4106ae33d81310c961cac39b86af201204740e58055035616420eac67b02620994134882d0fca0a8c325872b0e6e1abc804811d039e075402a881701a61ffa16fc633111e19ec167813102c2045c11d825d0bbe197c4d681c3048a097c3f2882d102e1dec15182c9039e3d8416f427182c2045c2f889ad046b22342dd882c828b1f0c167863911120b94319888f07aa09c442185b7028a08d2172c0ed05160abc3d04235858e133c251862302361ac4359872d0d9a192c32382e5003208d2138c7c307aa210c0a282cf0b4a33040038ca10c66223c13881fd0b7622344fe805f0c3a197c7628cbe87ab18e44448633111e128c16781310a2e188c0b08117047617c432f89ad03860914446882d0bae205c2dd82a3059217446574145858e086c31c88890c66223c25180070a2e0f9416781310c4616640a2821d0b36173441689b50546197c2e882070b7e0f5464945d18cf6192c67587370366402440b81cb0385173628b85eb00be099413185f5111a1dec3f28c9d02ba00ca2cdc4cf111e128c2cd85a59e9a20b22cdc5b7111e19ec098851703fa0a8c2eb864b00be1cac39b86af2012047c0e581a900aa164617c8b29102d051600385170c720f9431982711962329c2fa805f0b22322c65785eb02891666138822b1916166476e8cae8b33001c28b863907ca329c31982710b2307e40fe8fd70bb5140e65b82311bb10ed623783b489df16dc2e685d10152223c41687a1048e0a8c36481788993001c071c0e3019d0f1e060828110a90ed60188a3286ff0a0464343498152033a182c4ef21d90bb629e853f11390b2e1cd82fe824f12b425787aa81df049c07780eb0f8d09de33f867d1135011e2d586511266175413383c7056209dc02381ed05f20b3c29986510b560ed433186670596184c2cc8eba85971694283861e808f16ac29982770a36194429985590b5617541bf861304ee253c2c888a712660f1c18282ed0a3a0ac413385370b6e000c38383c505fe13241da859b04fe011c03982cb069221ec44e8761109a208402d814b0ac6307a023c047138d0ed626d863a8693188c28187330e2a0d243a88f7910ed0d2631185030e661c5465d834903ba162a1a4c7a711161d744418133076a0d222c5c3b30b15140e28186c319761e7a182c6130ca214cc18285588b2316ac01890450b21229e1de830685db16ac32885d506fe184c299827705da146c383c6510a661564380c031078a292a176c37f0a3a09dc2d586510a6614dc2db86230a361f843f287ef0fc61fac1d984d10692140c17687330e2a162a2f1c131026e22d2165c5e3059608f22cdc2cd0e0d163616d807686ff19444bf89330b5619442ea8267078e0dfc158866305f10dfe2d586510baa14cc2ac827706fe18ec522893d09b617bc7ab434988aa0d22293c10d081e1a34060876e8a0712a432343498cf612a41a4437f8a4e0f1a13bc933078e16ac32885d504ce0c3413b837f0a05149e17b895c8a0714cc31d84db0926140428184b50c3e156432f81ed0b490dfe49983c70562) (ReplayFast.packedGroup 6 0xebc3e787d10cfa115c258864309a20efc3df40f382661ee442e885f09a619f422b84b10c85023600385df0aa6177c04b9103075e010c28b800702c2023479183e108ea18c431c80f30356109c2128417015209c42818d210f6e20e4075879484e3188c116884d0cf61e5400c86dc81e7177c1d7862304e20c846528c7513ce328420a842300320a0442f86dd01e50c861158c8d003232f4190836f002e32d2190c5130ab2157c2c781851dd232fa149c513077a0f042ac427182c2000c3db883904e220f486083c3101a1d2c03780570a9909c63db82030a9a0174190420380060e72046c5df02c2025c88180430006144c0ed80dd0f6e09c4101841d052620f41ca807100ee0f241e7808d0e360a340cf87f4872b2f640d8832180b220343a5829d85b226ea149c161000643041e1880d00de06c45ec420382c21edc001839d079a0efc1018bda84e31edc04b91030086000c4528427073a0f341df8c4504071d2c02c883c83b71a0c0ed8e03083e383a0edc421084e37e206ec22b0462296a04bc0dd000e025c06a80430062000c23883b513ee0bfc18386610cd21994123807704061edc41e880d00ba27cc0ed82e3114a109c622420381ee03043df90c3045208b448c841f1c0503de3418a5d06ed037601880dd01ee0ccc4fb41db80620bfc183827081ef080c04b80dd03b6147402181ab000e03540188623076a0c84318863909b60bfc2298469067a03dc3b7884b1082213441c8259053a12a42dc89a481ef145c2ea8683074e0a4c44280f70bc2101a149c39505260fac1158cce874f33041158cf08643010c04b81ab01ba076c00380d5076a080c341803100060ddc52d822b108e0c8418390c109ca3b242b783a708d20d14297806f12ee098c0f78172872b338c1158cb886431a0c018827105fe11a419e884107a6324c00b8cc884e320f43db80030cd21994123880d00ee0174130c1b317bd091e00182468407025c06e81db008606ac00380d50062145c2fb820313ee0bfc26d83e50d060b8c52d822b0bc9091e0e181c503ca01c2101c05f000e11ac309862c83b700c428b86610c5217d206ec097000e00c428b80dd00be076c33082ff0c16254c31641db80be3cba06ec043012e06ac00380d50a2e17d412380dd02ee1f6c3f685e1147d037628b80970bea010c0d582030a2e025c2fa800701aa010c0d5832119ce330c123839500360ed41ea8ce319ae104420c80dd0fb61eb43b3821d04e2076a06ec4190822006c0128261043a11ec3e7876501ba1a7c39386030b6e081c26487b488f710642088525043a089413881db0e7611ec35987210c0616dc103876d0993098c529817488f7047c86b80590ed643043bb4271844a1a5c3578efb023d09863db876f109609c412c82608643006c1238517012e17d402181ab000e03541da83d50642296a1eac031066a27da1dac0071e46172c28543958036145c2fa80430356001c06a8c9d191a0c8611587b70ede212c3ed84d308b209640ed86970d5e0094138c7b700061d2c86b880d05b243040f180710381091e28b80970bea010c0d5800701aa000c0aa81b50052080c1238c9d191a3254115884b0a3e21240f990b90ade15c4406807703622f42123c00701aa06ac0da85170bea05746738271066a172c1238cd484e306d40aa80310a2e27dc5408cd5003a091e20e8cda8407001c04b80d5008600c410189f705fe1a0c26d8f2284070cd42e58682836b266c0da82468357149c3468764812f00c4003809704b6097c06781610cc206ac17f41a584e2334c0d2899b036b056c4c741a5938609dc19081cf036606d41ca80bd0f9e1ed43e5851f1bba080c0d2439584ee1db43c287830a3e28e46ee872904064022190c7b1017a1daa138c247064202f43e787b104e21f2a190c7850f061dac138c51f1b8a06cc6c042479336322c0b18c948357001c0abc4690165025e16a8031000e08ec11e80cf0cc217f2021c031000e010c06a80cf05aa097c11e8661012e132417f4097800e010c06a82d5019e097c11e865f012e0b5411e85f103aa205c00181ab02e61f940f890b902ae0e7413841f1879614ba0d5c817035607c43f2824704e2167c2974271844606c40db8a1e8447088c0b1816917f9091e001809100dd088e603815b183507c617e88170f86000c28981f103de07a4445875500de1ffc1e2805710ca1574027853d00722ce20d5c81704361f0c00181ab02aa07bc3aa806f00ae054454341ab902e055c2cf859d0b41055e3f2888d111614bc28f8b1f03662b9a0a2c1450446304a0a2c1b1036e3782047c003011d025e4c680438f8600c428b8007028a215402181570cc2198c32f823b108617d40d580bb0ef611cc30289f705fe025c11481f5078e20b405583e11a22120c68740978006091c6f080970386205c0db8c13011f023c03740979bc2000c04b81d500de205c0db8c12848f1f0c05d877b0006091c0e18817029606c40d987e51f7a30ba123c003012e075440b806f0362088e0d98c2e83ab000c1ce81c48357010c0ab86630476210c32f87c3028a215416181ab191a328465f81b3102e070c08181e303ca079c3ff87e50eaa222c0c7818b049205741ca41ab828a2154140814510aa145c0ab80430cc608ec2fa884303ea20b42e7888f053a19ec32f87c3058604c43118c75043a)) (q (ReplayFast.packedGroup 6 0x26ec2bd40fd857e03f2060c5070c3e030402182db047a13f449f8561075e01541cd80ab02ea0be414a80dd034e1a3c0328133108622343f2888b0eaa0934172851f03aa04dc113413384ee05a4099884b1136094c3af42279e0a0a8411386e284a704dc0ee8249075e0f1443681e50dc20afc0c141e58d0a1c54041836905c104ce1d78203026620f40f288768407095c3a5875d0bc2147c0ee8a671c323dfc72b4133878a04cc41d81e510d504ce09b84d108ae13f41d780310c460d4c101863109260f4412985e1109204cc426425388ae190c21484ad0dea227438e8a388407211c44881e58bc2075628f8e191b8e056c1504169875e188c3f687e10fd61d0c22b84d1026e0f143ef81330fde0d4c31887e681e7006c15040dd8736000c2898073079e15ea055c39b000602aa060c4fd00860b6c70b40ab837a02440394097845236640ae8e56811f02e4452842701ba36ac743815d0fb502364458755111e438c3d087110e5a05e2042c5930a5e0d0c0b940438086025c283808d0156021402f808f02c2187c1bb81ab06861812047c0ab012e440c331865f0182023c0798169034b078c0e1416981fe0722099c4ad0cfe14e481e864c81e7091c07f80f30f7e204c099875100ae09845e9413380f22482079c24701fe03cc1e6805b84a61ec402d873e81e72f641c58bde811f025c88180ab010a197c2f880c1079603cc0ea808f034a0efc1a18133013205a40f2820304a62f440ae8bdc84a7017402c874684070e345e941e58ea2204c30d805717a506961e6809682d33294648815d19a903ce30283cd00060e741df81c5026605a40d280f3003e2aa43a885630eb903ce54f80f3154906961ed88a117a505a66568c9902b62aaa099c1c50f5a1d0c3f587e10fae158c02c8bde81e70e2c30d40c1810a17c432f80ab012e440c02181ab0c0a0754013808f0036080c1e580990182203442483cd077e1d2c41e80570ac60a844f9815d181502663db87b102960f341df873f13561efa042c0ab011a025c021851701e604cc04286630cbe17d40e2823b04ba091412d825f03e2194c0b480bd08b202643d641698ca607c43b3878508ae02661e581a4810b04cc07980ab011a025c283804302c206ac0428269004e3c3a042c16103e2080c04c801b010a1edc3e7824d08ae05a43d8814b039e238c1e587ca82d3093416c81c5038215c40e587cb0a3e238c1148e56810b006c0f880c11096115c0b48085101a0b640e281c1218215842b881e5107a21243a5851f00b20a82042c257003613f40d381cf010a0a54129867905ee42e4424851f11c606c462f42538a26199c17c8597077e15ea042c1cf0592095c33e8131075e1b8480486850e52021451c874b079e21220b4c13109fa0bd418082fb04ca3d5433c882302d2203204cc161040607c428384fd1e1e0bd418082fb04ca3d5433c809902620304406884b104605a616481690fea05046c481b1181d05a61d785130336067429b83730b1e1564424863307260a5c41c40998f6e1ec404c814b1b1205a470c42038fb603043d640f3812e000c1ce80ab011a025c07982d9038a070432f857903c6079464e8cb117c207c4673815d0f5a1f8402c874281e703cc055808d0406330c129837f101d080e07980ab012e010c28b86630cbe17d411d825d048a097c0f88653036a1eb43b387dd0fae0514140895081e702ac04680970a2e0b3c09980f30406207c12985f50476097412f81f10fda194c0da4253996206c45f04203826603cc04b80ab011a440c0e285bd0cbe3b0c43c41338406025a07fc00300de0f0c03b40f38156023407981c50cbe0dda079c04301e6025c31980ab011a440c1d780ff078a115c33e84cb10de1ef41bb8811094604c432f82c903923e6402e886081ff010c22b867d01e6025c28b82cf0156023488184a106ee197c2fa81c90476097412f81f10ca606d43d687e10dbe1f5a079c639059e18cc0468097075e010c3e38895113204c4269867d08ae03cc43384ad0e061c8484c8f4d105d03ce1e280968157023404b9103075e010c28b80070a26188c05c80d5019e0b5412f823d0cbe17c405583e5026618ec0798f4d0cf603fc3e38895105e04c426984572132094c2dd87271eea1c243d184a9015221fa07fc3af0006132c251827101fe115c22a829b073a0f3435181c50ebe1abc86b881e81ff04c425184cb0cf613dc38186110d5a1c8414d9099105602a43c982a901fd0a6e2518885106a0a8c05480ff0f5109c63e787b508ae0a8c84c85bb0e3d04ce16a8633077e0f1412383cb02660ebc1e6827108ae225443c835310d909c613b800300ee09c43e3885710ea22443ac881b10ce0b0c2b180590c1e314c25383d684e3000c03b82710f7a0d4c3df4271826209c4428886101e20b0c250868884e309c41a9881084e304c4164805d1f3211e42a740f38a0e13f41d785170a2618ec44c889f1e9a19f422b85d7078a1f44098803110de12843088887081a2794123887b0dbe2082055c097015603ca099c4d309a21efa079c4fd11d102ae31c8631000e035416a80cf04be08f42f880b9011a025c02183d1214203cc09982710f121eac26987a908521bd438e909901561e4a138c007069104ce22b80a90f5103ce05c83af01e60a6c09984d301d60b0c08d86b30df20c1421441338266) (ReplayFast.packedGroup 6 0x1e3c3ce828d05da00e409340f78a2615640cf808701ee062e404887b051a0bb409340f78a2615640c580f683ab144c2ac8003009a067c3a7886b10c221bc3cd90fb0a76021c146812787162f1207bc19f010e049c1548179100a1fdc07b85390aa905e60eb82ed031103f60cf87470e9a05f43a240f7900a1e3c043906a804307bc01040c1810a197c02182db00060f041e7809703ce070a05fc2db00060c0411c81c3011b01cc0e3408580860b6c27e8003127e030405f80430316021402f808d113603dc17d830109fa010c49f856101fa201c0ce819b0a6e00bc08940fd810a017c046889b01ee010c27e893f0ac2023c1e2886c811f00e429e8112811b03dc09b808500be09dc02182db09fa24fc06082fb0602141c1d78031000e000c04787190e2a1a4c07e835d03aa01541cd820f011a115c79185050c620674027810b024e084a046c08501ee023c38c869301fa075402a820f09fa010c49f80dd07360d7438a805f04ee0b6c060808d05f60c0488183af0006080c113802f009e3e0c0c2887706a605e2113c35d026e00c4289871b0336197411384ad04271c1426887fb10ee00e47c1420f85f60c044458f83005e00e40cd87fe8407115c22f845b11161dec43e8f83005e00dc01c80a903361e3a0ead0c7008503f604780f7010a010c27e893f05f60c042b080fd078a1fe4435819d033614dc01781130317015486340fd8e221cb402182db09fa24fc060808d010a0bec31183c5030a00c4001851310d6013c2ae865d10de14ec15382750c9a1e6c2518f6510cd023e07b804305b613f449f80c1011a021417d83010ac200c4047888b05c214dc0ce865d078a1ffc1768864811f03dc02182db09fa24fc060808d010a0bec18085610a0e115c04780fd031606740cd853706f60b84435418b878a1fe207ec2fb0ac20ebc01880fd05c2425c29b865d078a21ba07ec3c510d5023e07b808500be09dc02182db09fa24fc060808d05f60c042b083af0062000c289862306ba023c0c5818503ae00e407e804f0aba1ccc32e868505da020c1708b8500aa06c40e0881c83170d7417d8301006205e417085390a6e067432e880882f30bec1808513100a22442e4819c81fb0d7401880030a26061401c804f0aba197417682e116e222740c584ad0c99023e1ae813722060ebc0188517000e000c2898475099612841f287050dd203f40c28039009e1574146865d011e0bb4187836c81fb00c407e8537033a19740b4c8050a72202207ec2e106a60efc43b40f7810a010c16d84fd127e030404682fb0602158428383af0a26188c3aa875d01ee1d140ce819b0a6e0dec2ac874f0c621d6426584a101fa1c64391874721820d4c49040fd80be1d7c22b8277075e1c241a882e90e76097c13481f104061d0a07bc05f0ebe1d7417d8561075e00c4289818501ee1d8432e83c50ab903de29d82a7212e1c44396864904ea16ec2dc873d0e9202b43a940c1879e0a22046c0430006023405fc3c10d1e025e03990c6811f00e43008168811b16dc042805f048a0bec18084fd008624fc2b09103075e145c003808f0c6219441f2819d011a1d543ae875f0e8a115c0ec80970a3e1d0c12e82690e96034439d80bf01ed025e8338606811b021417d8301011e19440ce86310086277c02f82770b6e091427e893f0ac2023428e852f04ba09a4131820f012e222c42a87ff10860304416409788ae181c39287270e2a1a7c871884904961e0a046c08505f60c040ce80070a2e0f9402f84fd008624fc2b082db2206025c07e825b04ca098c0688653038e015404640fd8ac20bec180819d012e04dc02f8277048a010c0ea820f08ae05e407e884910b6201441985e1052e0afc0eb891c81fb025c122805f041e115c13b82130bc2180c39287290e2a0b8418187f301fa2092181c1df026e0c0c3fb8297057e4022181c0c10a7a0b961e2884e842713f400387db04d2278a107c2771096226c42e8807018220d20bcc1791092216c402883303ea17840a08d9883ab0bec180819d04ba097c32981d50fd6201441987830282007c10741d584ba0bec180819d00be09142b0821302f220d442e8807052e05040ea417988ae147c0bc860683ab097412f805f048a15840ea82138fce0efc3f083c506a61f7a107cadb00322b520eac1d50f0a116400f821283ab115c28f86bb02f33ffc8714097826e017c13b8245075e223444588550ffe077c14c8097105a0304421825d04be1f94329877b0a3e050400f8ad281830a640ef813703ea01f41b087150d8e0b840c7820e812f017c446824504b6098c42187e5057e147c782408f810a017c28b82150bad023600380d1011a1fb43ed87670bc202fc1bb408d83b606d4047809710960754424408589fa010c49f856105b6440c0188517000e000c311823d018214742c98289053616dc86389e3073602ac17c8085052a19541e2852d042e27742ed849301520c0c026808d12ba089c0bc874f0ea20d4c3ac417985ca438c388872d0c9205e429c879a85cb21ac3f58805120a20ca130c83b10d6213c13088268537164c28385130c3a14bc04283bf03c615ea144c513078604cc032857a844f144c2ae889d0ec221bc113880884e320f443b88511052098633f8253857e0a22060c0430182431a113c0390a7a0a340b4cbc9083a2ef2099c5130786))) (q (q (ReplayFast.packedGroup 6 0x2d209dc829010a04ec6e2420384462a420d2c50701c20cc42244033804e118c01941978062042a094c2b9138d00ce019802709c600c4093c3cd05fd039e063896481b32dc45cb8207178d02ae5998b3504562cfa040c0270062144c328804712b6156c2308c9a8087064c77440338066009c0408129018e09f2019c043006602040138129018e00c428b851312ee042c8028412808700cc04080270252031c018800704fa068c80740338006009c271803108c60bfc1e2804f01b2065c1e585130ab214dc02682b7005e02ac0408129018e13fc02182db0c620be4137812b00aa01cc019856101ce049c089887706a621aa093c75106a61d3a073c7590226224206dc1d303be1d1a06cc003004e138c018846305fe0f14027804d056e13fc06081a5033902ae06c82f7004e144c01884ff09c6118c17f83cb03ce15ec0558ff881b3017c04080270062138c23182ff0a2e17bc16d82bd0c3e0be4197865521b20ffc2ed40cb833e2cec01d8a11170d02b653d801914f90206001802709c600c423182ff078a13fc04083cb0a26173c2ac820f009e039a040c0270252031c05c84e30062118c17f83c507960ebc27f80430006144c10185370ab202fc2ae82b514a63c7c79b819b05ea09144e481f1005e013409580ad00aa01cc06585610cbe084c06d80d90d3a1a14040875f0e961d0c3ae851f1479036e06d812684271e143b387830e76147c81d40db88ba036c34e871504261d0c17087ea8427007c3af875d0ea2077428f858a8407009c271803108c60bfc1e284ff0006080c027820f818219040d2c1a50255080e01380e78252031c16d80270062145c0038513146e039c0d185d30b8218ea0f5c19f0ed21d9c3ba80870e75079e2f78678810f00e430080868253009c271803109fe000c34390a7004d032e16b81c28087032c013c129004e00c417f820f08d2010a073c00705160abc15580ae8087010c16d851701ce04a4013803105fe079c0f58007040217d44e985df0172114c31685b70baa18c44c08895110a127c44684cb07a6080a107c04305b6145c0738129004e00c417f81e703d6001c10085f513a6177c05c84530ef611a431687790b6e1754318877f09960f4c24f820388520fbc37886f684030b6c23985f113c507ae0038971211d079e4b2804283ab182c31641a5800607ac0f080728323000c28981bd0321057e24f8610825313a402140e782be0bd40138043006213a417f80e70251057e02182f5000e13a44f1825b004e00c40ab82fe824f1de43f1801f0ea5045632885d6820704543ef40c599a603146c281631b89030617988de80772dcc0c78bc4806b00d401d87f8817f144c4a4408d8f3a1d4401b8860810b21e428f88768097056c754403385ae0692013c0430062000c16d80850bbe197c06080270be2012c4b290c713a602e405f803307060f3403981c302060bf4046810a818b2b5c32d8ae8817f38cc1e680be8067000c1e6815f00da00ca05fc00302bd025e28f9068806721e43bb88770fc2095c28f80328097021401385f10cbe010c00183cd009607c4719809680970f34042865f00860b6c001804b0206025e1df8096809702fc02583cd004e0304042804322060f1432f82db00060efc19d80c50386025a062c1770a26157418b80310c460bf478980c50816197208ac7eb0a7a1f5207bcb5b010e15543ee40c58a2615740ea80fd007603dc0438742817f0f3404280270cbe010c16d910300060efc1a580bf047603143298e33012d00ee01a803b0f1d024661d83651671012e1e680850cbe010c16d80030096013408183bd1db6431a013c007004e18c4048851707ca02142fa85cf024e02d201ac1e7006a04520f3c73d00721e6a048c0430122431a0ebc74b03ea1d320c5c13706a609820bcc751026e09c20b4c1c910ee212442d883303ea430a03ec7eb0fb61f743ec867f00f9024604280270086197c048412780be141c35583391c29024628b85f500be0b6c15d82f90122000c4c881270206057e1df8072824f0244001808d878a013a013c51700860b6c27e80070a26009c4f1808d137218ea046c4fd00621464003815e804f0214060865f0086000c04683c5004e067c1e6804c804f0efc013411580761d3a07ec2ed02d1021e5c28b7102b629ea013c6230086021432f80c1004e0f140018051011a440c1e681d5010e1cf43c7879d0f560a3401c82a7071a05e2043c00303aa014401d818b0006075401d8051010e14fc0a18b70810f000c0ea80510c461d143fd80f70c720d4c400403b810e00ec3a2408d85b6000c28982930ab2156c1e48103012d009e060804305b6144c07e802712ba156a013c0fd0c72145c04285f50182197c0218623078a001c28b83e522060ebc001811500a20f34013874f10d62194437879b10ce43ec33f853b010e132c1468bbd08221b72013c00300a20f34003851707ca440c093802703920154036808d0f1e1eac0eb82ed00720a9c0c4408d810e0234402880903be14e41548188811b075c17682a5178a2e140c481b31041009e1e6802714d21f82013c05f000e000c296820102ea009c0f180d10119049e3ae87610e7a1d643a2853900760b9c2438bbc81fb0214060865f00860b6c88180030a26188c1e683bf078a156402681d501ee1d0c0d280fc81ef144c2ac819f01ee) (ReplayFast.packedGroup 6 0x1ee01b80030062009c093846305fe0f1402783cb0a261574028865f21b20c9c198807b0fe61f643a48087104d01ee01b8031004e049c23182ff078a144c00184ff07961574028865f21b20c9c198840d03c200cc1ce857b1eaa199c11e904104ee0a6c0e081cb165219740d3804f031205640eb807b20ea056c6a5407b978e319403d8e7883c3000c02787fd0fc61d4c043886283af05640068b7482b316fc0ac4189806e000c02785130aba288c0568b491362235c353836502ba20ec4e0820d0305014601390cd004e00c427f8050830f06dc0d98b32828b063c774411d8362361202bc7af00ae1d12075c2d903850216230808480a300cc02880c585b2091a05fc1b3187901f605f8c0a80a300cc01380310336075c03e80510336000c0198077004e00c400380eb028a2fa43d8880f01e2206c06281a309260f2c28640eb80a2000c0198077006e062407581e10fe21ec4409880d09aa0b1c098829905022f9c5f289d7023a08740c38ece83c30a040d98be681d7203c0d98a6a80fb0144001803300ee00dc0f0807d03ce03ac0c441e7800600cc03b80370a262ffc617814517d2079c3f887b101e2063c40d8c2d0c62156a075c1e701d61fec0be881281d709dc075880502fa2072075c5630fe21ec440f880d0532076409884d5058e09340fa82f1080a202c35b876b023a029c075879083cf216c407856310a101f603e802683c300c4013819b0066075e04c812788c6049a028c003006601dc01b80270a26083c0cd81d70aba0b3c14582fd055e01447cd800300a201dc04c8035166a2cc459c87a5165d075e001807703ae01444c48099006a2cd459e8b3109e62cba0ebc031000e000c157828b02160bd402785eb079e126417f41a584560b8a0c5c46305fd06261098bf482f323846814037804e00c401b816988c60f3452540db845608b465640d38f6e20f402e880c8193066c17f40c5a18605144094037804e118c01b40c183662a1a02dc15d145500de0c2805b019200dc7a18260817f06cc5fe408d802e375a01bc027006213fc01b407d80be0af201bc0030062009c02d84e105fe18cc0198071038a026403e82b9019200dc0178343078a02fc17a90cb011902fe01384e11ece14bc15e81e7017e0302046c32f06861474180805f033a07c429b8f4702d240ec0d2407d80b60ae40648037005e00cc01380310006144c311807d03d205dc0ba825d033a0bd413185370aae13fc03880d30af6026427086330c620bfc1988169034a242406d8113011a158c0c587b101e2203a046c7bf10a203c40bc407d818a01f402d8037006604ec0468189005106963a4892103ae430a0c4c0270062145c003800309c218c417f83c5009a069405483e28277009c01884fe818b016c0648033004e00c400185130cce020c069824e810701c41d182ca80fb016c15c80c9006e00bc01985e30e861fac0ef808303c2067429b86510aae03143ef85610836044c38a805501a63d5446782cd1e3e01f2041c7eb0776077c01987ad0fae015c041868b0d5e18cc31887dd0fce133c07889ae818b016c06480330f5a00dc01780270062000c29b80c50fae071427f8070818b1fac3a1803100ae044c2b184ff0fc1016e018819b05fe0f2c02d408d800601c40e280c5011a088c1018a8502ba2a1a02dc20f006e066c11380c100620bfc1d7802f0066009c0018623009a0adc0ce81cb060207a40f0826903ce0b7c125800300de145c29785d700b604ec12b818910da209c28f826e84af09dc3e5889b0eba20cc44e81310592095c04182a32211062628b85d7031220dc41a85390a3e316a0c4c26f0a3e1d7c0c4889e84df30ac603820718b904ee405881d10421d1c0c4881080b7145c2eb803100b604ec27f808c827714bc01884ff027509a600180370336089c02682b7033a0784130c031004e144c127c4ff0af5092e3d687430fae1fbc3ef87eb0fb2015c0c4c2a30a720622113c51306f6156201bc037041f009c231812883db10bc17f419b89c2009a094c701004d00de01b80c903da15cc27889bf0562144c28b863b000e083c0134037804e138401b409980b61efc3a88057102500de0cf85130ab20ae40cd8301017e009c0188007006e0bfc4e6808588ce18b201bc19f017e144c2ac82b90336294c0f4830103960bdc019871b000604a40378537004e00c41d7850712ba042c0428099006e03b4113824b0e7e1d1c3ae874902620b0c0db867f049d092e019805b004e00c409b824b00ae13fc409424b8066009c31187cb0f6a19fc13e825313661eda113c24b026e089c3e587b10f6a19fc0db82c1049f093c14b8f030b0d092e39f80eb0e79089e07584b681db1ee43a68057101d00de0cf85130ab20ae4018810b05ee257409480ed044e2cc45ff82810f2e1d3401b884e844f294c0f48301044e088c15e81f0844f2a2454a82810b4d03b65f38a8302b62f9204cc7ad0e861f5c3ef87eb0fb21f743c68057052e03ac257803720d502162838033000601bc01380310a260cc427f83430af6188404287ad0e861f843ee878d00b203ac2a740858a2615ec001803300de009c31886790be602640b48909044e0214046c05b036e204a042c5130af603b4042808d166d03b62b1854f01da1e42113c5130af6000c037813b00b6430c2a7821398d213cc605420f8346)) (q (ReplayFast.packedGroup 6 0xc428b8003003a0cb4151801304f6348c6908b51090a21d41c5838d1a522fa404480830246138c1528c7684f70a6400f829104f50a9620f888885470a6400f829105de33da13dc10904f50a7e01882428537007c14882ee84870cfc1214299803e00c428b80031b3634bc0098017001e2e7c71b8aff003a0cb4722810902223bcc43a838b071a39746198089067e020c2748242852f01a40674293831a4072144c33105fd09f623a88f0813b0f3c039407580ee01d401581f3013a0cdc7a442778456409a13ac01f14c909c612b83fd014212d426c8f56815710ec7af80a308760c5405583de84df12d425d83de84d309a414082871c8909a669082831a99095e1fe825684c30fec2d683dc84af02841ef424f878a0d1a126c5ad11ee1304521424b831e40720f6c43f03d9090e19d82fe846b007c02942278b66123c4e74219813a27d40bd83010759084e5b28b8916f6084c04f83871685084e5c48b6504262e3400f8309001e29c41968b7f001608cc2798eb284272dec5c48b65040e17141f3831706ba41645a7420f8b660bfc285843707c908362d8801c8407005c58341eb802e23aa0ebd02f0da2075a0f4c79903cf0a1c1418d1e83c7078c009800d1599078e5b4800f14e9022e00b808a83c330940d88dd683af058c29141b583c605d20a3c14703f1067e0ae8efa83370a0c77c419787fa2f2a0c4c40f1491061e00f82ea82d3138c32c415f850630b20acc27f208e04ee298907c826717e42f24131850e1f02094c1631d51045e08b88ce823b003c0098a728213121c2458e5082071e9474840fd8f4a343a07bc18f0dcd03be0078aa281d7064c74640bf81d602fc60a40eb836206dc6f840d98bf602d2020c6090bea0b5402040cb803e0c2c2d5904481931114844898d01c2139c03440c58372236a060c5950a5d02b625a8fcb092d02ae26c80511d9a12d47a040a988aa057a04dc09104690266298897c812302e447a408f83d205d2043c4e90211021600b809a8103028c2f6407d896a2d32028c4690b1100ee30485a90baa0ad4483403989c217d201bc19f03d2090a012c3cd004a2492013cd250452344a00fc02708c6007a01acdd70067005c6bc401f810e009c0188a4b027600e401384fd0076197c00f865306623bd200fc037000604ec27e803b00fa01543338133078a013c32f803300f62ca402880810072009c00f832f21b2065c01a828b01ee3efc31880fd0ff221841c6828c803f04ec27e803b0cbe01f402a803300f63d54333823d00a2009c28b80071e5e007c22580cd011e007c09d84fd0076009c028865f078a0244193807d00aa199c099803300f62ca401b8081007200d4001804f0062124c14580f7010a02643d780590ff50266191860101de1e6a042c74f010a1d1200fc13b09fa00ec01380510cbe0f140488327006e000c03e80550cce04cc027803300f63d5411e8b29010200e47b78f0f03d6065c01a80ad051603dc08181b5003e1e1c05d873e81230d2c52190d8811f029c05485d880fb009c01884ff00f9021629e875c80fb009c042808709c200ee01d803900a200dc019802700620bfc04083c5000601f4062807680fb00c40e287f11026204440e853d01b20c9c198812700f9021e018819b00ad02160948033004e00c4001808502d2020a042c0310192014401b895b0a26000c01883cb0cbe15ec3338f55165226ec11e804f010a1fd4055810b00690216753818d031e2ce203ec003009e1f5c3f88811010e1d1a01dc0270062144c0d3813b007613842bd805787960bfa01dc0270062292c0018033034e04ec03b805700a200dc27e8081078a000c01d83cd009d00ee03e81a70076023c19d800f0181015e0d38033004e00c402b84e105fe13fc03dc5130af60f3c04c4057804e13840d8807b036e014401b803300620bfc0408e1b031e1ebc02b805d07861fea01cc02709c200e203dc1b7023900e6018802709fe00e201dc1a700fa023c0c3818d0ff20da40484039810a00cc01d81a700620bfc07f8051006e020403d80270006049c1e28099009e01f404781870ac61fec490803910c1023e631835f01950216019803b00620bfc0288037010201ec01386bd034e03fc01887cb100a13fc43b805d00fa023c197833102ed00ee01384e1006e021403d8051006600c417f8081079a00ea06cc0d9071a0e4474c40d9811e302201dc0ff078a00ea047c08f031e311a047c18f0716318a01dc7470fe20554001804f102200e401d808f06760ce40bb408f8072180459c903f1709021603d81e301d501ee01980270062000c270866705fe01ec0f1839d038101ee018802709c20bfc289813b12e501460288033004e1384333807b0602023a03dc02700a2197c03d84e1000e0214018851305fe03642cb81e3049d023e01880030a26023a06cc29b02e901ee013803300f60364289821900a20bcc0cd8a530062000c04740d980f6066c52980510066009c01880030a260bd4047c4ff08c6049c17f80710796234203dc02709c2009c231803109fe01442b080370066000c28982ff024e0ebc1e2839d0796197c2ae804f0af6199c5948f550cba08f4820807b011e03643de87f9107621b4435886f0fbe04c4163829f0a760e4a06cc51701fa007406c8657148e081c1b28e78811f1ed43f98749106620a44138059011d) (ReplayFast.packedGroup 6 0x8c00f8291000615e42b8885100e2216c01083b30fba28e428f906680f7001c001801f05221eec04885f110ba425442a85df014e15840118055048a097c12e877300f61f7406082c9101e15e42b8885110b60ecc04b40c189a6047c359869b0e2d024600f82210106007c14880310a2e001c048873105b213ec27084db13ee2154060847f07ca20e40d281da8123007c148800700061eec0538023010600c4407807700de03fc1d1856f060e0aac85f867510b6114c42b883905ea0bdc0e984cf01a6024405d83c708ce1dc2069c01f052220e440782c9014e158401180550106001c001811f0d661ad434d86c1037608740a587dd004205cc4e58772814f007c069867101a6029c011801f000613a433982d900ed034e05380230006034c274866f048e01da069c0a7018f008c05ec01f000619dc27a858c814f02f4011801f0062145c06380d3119223b427290b705b603fc17f8473014d034e00f84e50ce1031e00f88c68183001c8188160817b138400f8291017a13d440740bd803e42540d38023003e0a4405e877108ce039c018800300ee03fc26f82fe817b007c011800701ae02f40668121123502f600f82911072001c00180bd017625943dd40bd810602f40fc8c8b01ae020c1038caf0546001c0fe8eac817b103c0d9801f0a2e33bc64c8c83002e332c7c3801d19bd015e041801f00ad01ee003800300f61dca053c517000e254c2fa805f03a901ee42a80bd0f75008e0538023055601ec00f82910062145c0038003060e431c14d846907c60aa2053c3bf004501ee86380c10046007c14880310a2e001c15580c710ae01ec5fd8485135213fc322407b81a6007c14880c7101e008c07681b107860a8c03d80a6818f008c06081ff018d046e08d81e883ff007c0118101010601ec26f800705060abc5fd80d50436384a08dc01705590406041801f11f9034e011801f11d9030601180c1018f0efc05340c1803e0a4401184d905de008c03d82a3000e000c00f829101060a0427387bb09b2215c26f82b101aa086c70984871351029e018809b88e20bfa03dc517000e42c2011c0c10046007c03d826901060a0c1198bfa80f701ec2048f5f09c6110415a407b8046020c14080a70062007c24b80230136020c28b800701a611b406382ff05062fec1c6839104d2045c7b7833100f63d5407440d38106008c00f82a3014e0a0c1578bfb071a09a4844892f1aed029e018801f092e008c04d808310ea030406982a31342281c13c827305060abc50b8bfb143602e40d8847d08ee204c0098ff90f7e046c35886b71e0e04043ce80a705b220a40e081ff03960bc2069c031003e125c06088750046020c28b800707c60f940698bfb1a3a06c4409809b0062007c24b80c7000e145c1f28023212a1cc415e843d0575034e00f80070006189443d90951faa20fc0fa88288183008c140808280af0a045034023803e00c413d801f0522214404d803110ae008c23384e105fe0d4c1724023856e007c1488851000e145c1f2809b218e0ad406a825f00061eec2f8885d00ae07145948023119e26147ad85610e9a030442d87dd00b2088c28f82a080af0adc04d801f0522001c28b83e508e20a8c0188513101e06cc069857b0cd6015a15bc09b000e431c28b83e5093a0ad2063c517000e0ae406383e481370a6c04d40d3803e0a440d880d2853b007c01884dd092d0a6e00f8007218e033c84a80cc822f020c00f8281050635c2069cbf505de31b204dc01f052200c40038003056e034c3b9809b04f6215a04dc01f05222144003800305721eec08b851708ea0f9414d829d107202ec177809a853b007c0038517212a0f9214dc851101e017400f8be30176425441c411788ea001c001801f05220ae43dd8517022e20e405d809b0536327c00e801719a1026e041800701362f3c1c6856518f5034e15b82b9053a0aec0698117057b001c28b847507ca0f8c2308083003e00c4140828317f63474114883d0f6e0d4c1c68059107609a43a583c90ec5034e15d84750572020c00f800705020a0c5fd8d1d045206c4069881302c215941c682688577020c1408083003e248a14ec2b705720aec2a682bd057e21d43e380590eb20a7402e881a857f007c0188c30857b0adc00f80310a2e001c13d83e485770adc00f80310576125c20484d704d20adc15c8083003e0a041418bfb1a3a06c41c681ab022e204a15dc2b70572007c28b800707ca1dfc3e380bb212a211a15cc517000e154485383e4856f431c15ac01f02220a44003800305530abc42b87bb0552122c158c48718b2043c67242a9803e0a4408888570546020c154848517de1f3463e42af8546020c00f828105060aa664487cd17f50a8e00f811101060a444ce8857050223f20d5c68d045206ac473429980060bdc0f988ac81070a6400f82910a2e001c04182a905560a8c32282af05de3482157c517000e0f8c230801f006215941cb88b88557007c01884d9092d0aa60418517000e007c15188ab0c890a8e14c82a51de6020e1548083002e0a8a154c01f006209ea14fc017054d020e0418299003e0a440188d1f05de09ee26d84968107020c14f827b003e044400782a2854f007c156427b8532007c1488517156a09ec17742a5890a122c691429f8a2e0072041c01f0a2e020c13dc01d0221020e14f84fb0532)))) (q (q (q (ReplayFast.packedGroup 6 0x43bc31f835d15b10086001830901c23b9c04f840b062e1b6405982b30041020e001830908163ec418b894f007609442a5407d800640a203dc0030b620c3405190a11ce6146c26d8637200101e6001851a80c7095c4c68f4509ba090a01ec003131a03847738f8d05a600a4591823d00c602bc180803d114501de26e898c80e70984521832900fa3d7a036c439086610ac1fd824d064e0bfa035c5b116d901962229089019201ac4c6405780ca3e2402b8d0880cb103c20f8c7300ca01b47c68ab080db107c0328c73081e16dc28e831d17460e0c681872f01a233d40d081d70a1e17d2032cc730b6e086c11c8cf516062ac439780e10c5a0f9c02b90bb1a11017e20e8ff680af000c02b8cf906122e8c18d8d0305d6341a02bc3eb07ae00c618983530639008e1ae8a608043130c01f810a803f10ec05183de800f2e0c1098b8a80070244041802100060aec1148057034e054a001c0570046000c03681a7012200c400384ff1ff60352001c0030436007a001c0910042015c0d3808300063dc415d40038006015c0d380910046020c003812301aa110c7f582e30121007e02b81a702a60242001c05f00ae069c04880032092007a02fc2a70041007e0108083003e0a0448a40038006055402b81a7029e0242001c021003e00c4001805f03e20bfc19e811a8007015c01180c7037e06f4010801f0062000c17c807700ca01cc17f8339078a07a42a48015098d01ce02b846f00e501de02b8023018e06fc0188007000601c41e682ff00ee08f411d843101c501de02b80910042020c03b84650c1a11cc23f81ab057501de02b80738ae214ba02bc0230006144c02b807300ee15ec27480bc80e713940108073003e01ec03c826880f7007c01082ad004600c41cc8329002e07a203cc01f0042020c1408283055a0c64053800f074a07a419d8ac680e701e4041802100f6008c00f803101ba0e8c17f8495103626841408283014e01cc0f4407b8706008400f8517000e01ec1348fef0c8901ee011801f0062145c00383990856191203cc0910106015c0108023003e00c4289828105060ab40d98117002e03742bd81e9060e01ce19f8067801e2b1a02bc0230042015c15d8003010e01dc090807303e601e428b8067012e007c4f0822104720be44ed8f5f006201ec17f800708d2026c04e8ed1146d029e14f8020813b07cc7a4817b0b8e0d2a04dc469000e00ec31640978006008c043802100ae0aec03b803100f601e417f801f08620882043c0870042015c15d8023003e04842c240578062008c03d807905fe008400f80b90532025c02b826907420ccc85c40978172008c001896500ed015e01880790042007c28b8007012e103c20f902d00ad025e04880830452030c08680868123008404182810201021e011807b00ce01e40018077010e00c40c54087803e145c2b788c90ce101e6011800309d2139403b406780f213a403c802300f600c4033407b80060f0404e407980f2008c018800300ee01bc07f81f313260c1c00f84fb0c1a19c203cc023000601e42b7807680f3008c06e803109d2019e17f8465003e001c10082208043008c00f82910062145c0038003014e0244010866b0cda01ec06e82ff00ce216c2b7807712ca10c410089e080cf007c14880910a2e008401880a70cd6008c03d80dd05fe254c42984531072203c16285df00aa020c00380030a2615f40e9857b0556215c1f182a30452052c3ee80790e9a019c0f787bb099e047c06986b300be098c390885d0772209203cc01f0522008441c8083014e008c03d85130afa15ec28b8091006219ac06e82ff12a6001c15583e3054608a442b867f10a619b42ef800300f204dc1dd88ad015210c442a407b8122029c336866b003e0a4401088390ac2008c02a80830a2e001c2b881bd10b619fc04389e100be0be414a809700f601943a68137013603043ee82490dc2089414e83e5054503060ba81730a3a03ca04dc01f0522008c04b80650e9a00c404880a70cd6145c010866d010e2784003820105fe01ec2bc88510ae2216c1d9856100aa07941724097803e029c04380910cd6145c010866d13c2008c018800308de0e7417f4087814e15e4048866b004600c40018087024e01c2043c01f052202442f7885d014e15e4428857110b60ecc336866b00460154018800700062594043807b00ca05a405c84950e9a1dcc2288857001e2682010c01f212a0084053801f0522025c476856f101e074c42d40978122029c33680210046007c1488003012e259411d807704ba15c43ee81dd10b5025e00f82910122029c3358021004600c400380030472025c03d80cf073a026a04bc1cb0a26203c2bd81cf0fba14ac0ba407b814e008c00f82910ae2019442d81df0e99008604885df014e158400f8291000e000c84a85f110aa217401089db12ca1dcc11c807b0af215c4428885b076641a428e851f036a1f7203dc259026a259405c867d08ae0244053866d0cd6177c011801f052200c440780dd05fe01ec428819109a20be414a85cb08d21254429885705460f4c21481af20121bea03dc13512ca02e433e80910bbe029c011801f052215bc03382ab10b61d3442b83bb015211a44294021803e0a4404885f110ba425442a84570046029c336866b0062001c03d823b019e008406e85fc804302442ef80a70ac2) (ReplayFast.packedGroup 6 0xd8c0628cfb14c203b2062c5e90006340418582eb1a0615fc0d980c502fe2f944b08322806303e41eb80e3006233ea071c0030a6616bc814409181c6024467d40f987ce0fac0238d0481db197c68140918cbe2e8c681405381ae017c029809100060c3452c80171a6a13ac69c409199f20244680836301da33ec001830d14b2298468140ed8b5e10e41aa89828123000c18680f880a7035c001805301da0c3452c8091002e0202076ccf90006014c6808363061a296468180e314c233ea071c3370dd5035e4958d32819335440a28d52815b000c1868f2107fe3efc31a894e8123005c69b4081828a34e202fc05f1a36024468880810636343a040c05f010202b4071409180be346c0648d1319ea020406b8d1d01ce343c0078ab3012234642fc8d0b040e0e1c2e185c518ea18fc1f380a31a2a0c5c1ae837506b2090c23a843707bd02460488d1a81cf003c071c32d1565035e2d980a71a2a006468d40c980be02040568341156502b602f800f19e9024618f80fb081e31d4051897880bf020402f80911aee341c69680ed1ac21bf4643890b015a355c24283d71f120f9c207800f158a03840108add1f1902b66838d611a5a35dc37e890b012e12046b9409180be020404880ad0192043407380e302ba046406b849b0636352208cc11909360cb45614119865a2ad2073c0e302ba2c8406bca2b1a55032606b80e70192046408d815d02a214942f08f8882372af46a18021090631fa08cc31b1a99039e19680c9157a401c55a40c98192102c18b835d051d035e19580d71f12107407383411571039e244831b0456348206bc0c901a70d0456340c9813a34ba063c28f202a42ea056c09100be020405680c701923b8469290331abd03261158d2500b634aa055c0ab1db1031e040805f012202b40638d4f200e348a063cc6f010102b619580c70236000c0078341156a2ae405083fd032e08ac18f831d062e2a0c207838b1fb2095c08f80ac818f31bc691809d01cd02f60ac83588153000c1849044812f0fec4bc8c97049a30c2048c11900bf020402f80d70122358404b8d731a5a12340018013033e2d845fc890b1fb1025e0018309145a025c0548d6e8123020402f80c70122032418d80bc8193020402f80d701220cb4071815d145604da048c003061228b404b8091065a05a2063c05f0102034c063816b014e2f54053801900060c2452c80c8818f020402f80d701a60cb40b58137018e033c080c00f1575031e0809033018d05ae2d9811b9aaa126c69140d381ae017c0408b6f1a9e057406940d780be020406b80ed801e0d0456240d78102017c076811b0682035a0b4c0190191035e0b481370936035a0b4c003145a0d04048c019012104de561809d1a55046e1848097021b0d0408d849b0219046e195831b1a4104360078ac281db2dbc00780e786822aea069c003145a3aa46a940c99a8a03fc6b240919aca012c55f4073864e143202fc0811a0e024467f807319fa034c67d80c90b56341467b822b00bd034e67f8cf704560cb45818ab08193029c06440738b66029c4818d0080db01b403940a780060c2478c40919a0e024467e832b014d02460698d06810302040488d3d1a7e33e468680ed01ce34d42428d1f02ba2b8c63c8b2107ae289c55b83e703fa027c38740e79a7e34f40738ab7066e046c69840e782b6039a076c0911a7a34340408cf91a6604dc698810d01da34d2086cd0d1a7a34fc67c8d1f021a053669b81e71fe90436115810d029905660c7816b0a89053607f8d38826f04dc69a815d15c631e406785ad145634ea09bcd1f0456122419b8ab6826b2b0455a812783660e0208dc41d1f11024608d80908243000c773411f821a2b0208dc0811276005c08ccd092072409c67b40c18006030208bc283070206040d3818502b104360a88155023217dc2f24101845608c463b40ff83660e2c2b540c197da3b1c5aa408181020302048c0171a0d0206040809101e733d400b8d0c814f0c6c67d4091814e024400b900b1a3d035e00c8d26817b352424d8d20812333e467d80c9083a1c340488046814f000c05e8d3300a6029a05ec017000602f467e40d3800602f602980c88103020405e80c10616035c6898cf51a1a342c0798d19012e034a079c20721ed035e06b8d3519f203b60ae80e79702347a06bc01701ad038e692849b1abd035e06b8cfe81bb103c7c640d799ee08ac18580191a02025c0998d04817b02f406040cf88760b7405186d2817b020405e8d3519f2343445d8003033e004c5f5896116a502f605e80ce81a7006468a40c79a4a3e7463b40bd802e000c299830b149e33f2040c0c1017a034c05e8081018e005c67a8d031a0a33dc1158e13144a23fc5f240c7818e034e69d8cf91a1a126c68f40cf802e0322063c01719ea3b2c67b40818102030668380171a79020604080c7003234546b280c11c262fcc1d082108193006468040c7846a33f40078337157502060408d33046a029a040c0c7003234546a8808109da3202063c003046a344467e8ee91a4606341f4893116ae25845f740bd80060c2c04b8f0d018e02f46b740c7818e00646b240c78032345468081b31dd2349c51381410299030668a8d510462020464040bd9a0e346c054c1451ad1029e00c8d36813b056c5c0409b8816011a04bc003127102461f384aa810f)) (q (ReplayFast.packedGroup 6 0x3a620d4c65f1c6106960578c6b016506864978dc08323004c53c418b801e2bc20bdcda3002a2dc20b9c2811df105b614080c88287050c7744167828640720b2ce411d4624bc625414d802e1f4a0a5c04b1615051e71f8e9f125e31220a2c15b15c504d6051820e8253102c5cd41178b5e0ff47b58eff086a123c121410185060322079c35d01db407c12b40e7865601b2069cc8718fe3fdc642406b814201aa03dc43d00f503260a381808123358c2fc8d74810307a40fd406783d22b3a02fc02b00af02840054053871627e41ad4031865e0bfa013c0270062014c02b80c71a3900c6013805f0b5e014c0538d1500ae33d401889ff13f6177c0c780671a32020468786db03020b04685903320f609cc0b381651f461b8436686c1046e107c8088a49037502060138cf501ce014a033c5af014e34540c781591a2e06b45f380e71a1e0e2c8548e8d169e23040624057804e017c029820d1a21014e01380f28063009c689805f19ea005c6868309030e345c1958ba31a1d009e04883d100a6017c04080c9022200c40138057004e057403380d30dfa03b47c4840f090232144b5815081db35d40a78edd02fa3ff2069c15d1a5e12140a781a7033e004c1ad8be907522d42033c067004f33fc6af8d631a4a081c24281f70436009c63f83d9081e3e340694031819202040298031022e040419680ed0dfa04a476e800f12d104a63798172822f017c0188053012203240808cf71a120cb45588b03045231cc47d9088820333fc19680d3801e2af2064c091010200c402f80d30192015c32f85af014e188c0ae814f029624b40ae84eb20f635b2064c03100be16bc05380530191034e018805f0612061c02f803100a616bc05380c901a60cb40ae800f157e160456040d38b5e029c064830901a6061c68140d39a0206cc51840c98cbe0322040c09100be00c402985a90252034c1e88111022e051408080a900ce04d4040848521760f9c14188f08103285c50d80811ad504d66978d27090a004c0cf86db06b61a545a8406782ba0a440bb8067090a262c14180ec820316a409a8021020104d609a8066828b0f4467b8d0913420d641418ec51a0602a48328d00822f350c6b18d25090a0a0c8798ec51aba02a46ad8fe7022e1b940628b5881a7188c05381590192034c0a2814b0dfa00842758c828297281450080811a4d0516275800f158104a6018805f0122014c1968177065a0c242d4807907a204a40888145029605340b680ed0dfa1a84644416d8aea42220a6c15d02f6062c09ac00f0269052e1488111156234244d0816313e2262a0a2c29119fe2af46b18d2502b61214141898a82530cb42d480a702b203240a2815d029603b437e8a9b0252320a0a5c44522061ecc18485a900f2198431784010ba905165588d011a06058c2c041179a86358c5018bf082030574080405799f6015c682410182a2086c0808f89081e06aa080cd4d191225346b840d399f6340468181b3019f0e2c1c240c999fe356c0a28d5c8123014c04880c919fa353c6a08d2302ba054410d822918fa003c55d86b91f19032602f820d00610246018805f029a02441968100812300c402f85b108720ca47af893707ee3d141ee408396ba046c5fa40538106032402f803100a6024419580cf01a612141a0828f01da0a0c76e90651acd03b60078ab481a735ac6978d7520f61b6c0a59032819f034c07682831dba033c859838314c609fa076c0d31a422e8c694828f06ba026604c831681a7003c069409180a600ee18480ed1f16102c01d854b129d020e064805f0062014c1e889a119ee014c68489f1010605b4682408386b20d747c54053861216bc0c380a700a6020c1958117032202445d181a08323027c1198ba317ea03140098b5c822f351c0a28d44819f3b146b640c98062017c064814d041a3564691832b019e03dc6a840cf9ab2045c067416b82d62fea0a6c20d19f9032618485af030e029c0a6820d01910536184818700a7340c1958ba319f500c60188053029a064467c8d3f034a347a0c8c017032105360298031029a017c2d481a919f234fc69a815d1f12103c770821b03571ecc2fa417b8f6605ea0d4c05f0b52014c018801707a234244d08cf707ae0f9c4f788f083230f444d08912829b00c4029805f029a33e469f8d1f0322069669d820703ee086c1148f8918f2103c7c68a408323064469f41a19a5212346414191a1760f9c4a7863d12dd062e6978ac7191208a4244414d80a600c400b814c82f7422422288c8829b342414783112175014e018805f00a634fc6998cf9029a16c418681191a7206cc0f4818280a700c402980171a1234041b18011156233dc4f8835707023be40c08383034e2f94768832282d7046c5b1405380be005c02940cf9aa603fc6a0405399fa014c67d80ff02d2340a029c5b1019e31cc0b489011a0500c602f805302d600c2040c15d031e053c0a881a90292094c0c0403182f634dc018865f010105ee29985af00fa34c432f8ba31a7105ce6af8013033e2d7c09b8bf682d7017c02980170061000e0018f1082d3000c7104159800628b209ec003027904de0018960823f000c117411b80063b1a08cc003208904360018f0c81f3000c4ec40ed80063ec2071c0031e7903160018fd88017000c005409187563ba46b6403199f2024467f80311a02) (ReplayFast.packedGroup 6 0x5440b1832d159506a6195800f065a2bf47ce8af68267019c0998d79001e0cb476c835d004e416457f413380ce039c19581a9035e37546e98dc9045a04ca0d7c8f31b1106a603380e7001e04041968b2d045a40cc595406780ce06a471b802703d231320d4c0171b36009c08782871e65019e18581a900ce16b408c8081045a369c74280f71cf5019e0338da71d0a120474041ab80262eb20d4c017004e043c1408acf1e6637520d0c35d20b10676186827080cb027c032417d87e631c2042c08503c5023e131808e81b3028406c4031885600c20b3ced5183905962458145850e18aa09dc68109c2197c4cb40cb8042032c6de80691b21032e09d80211b22032c60281a10616061a065c02102760c2c340840f0196061c6e040cb8042364409d822b1fee00646df80cb1b7504ee0108dab027608cc602413b804204ec6cf808b03d636446d580270502060c0d386d6827700846c8813b00d236f209dc0211b2204f46e08129845603e6769802681e300646dd406991a6009a02fd01b004d014e186805e804303e4009801701e20084034805302520c3409d8b6f028904ee05081298026005c09d8073116503e607c80f181e204a40108069115202840b284eb1c9505960ae8009030e2b8c72740f180a603c418685b3002e004c00e815982362e3a0a2c11b174904ee5dd80c51ce104a601088af025203c418680530026046c5a2412981e2004c02985b3061a005c086801d171d03c6010805300262e4c0628254818725143434021804e04a44668129004201a40618d2502ba00247ce8ea91a5a061c69440c3818622fc09440c38252008409d815d15c617a400484eb028a030c0788187065a003c57d40f1801e03c2061cf9d018505162f480091c62061c7ce8e34827704a401080691a4a051408b813a8253056407c812882b304a4010806902da1b9209dc0091cae061c72a4129804204ec05bd01b1189008609a802100d2014c05b8309002604a40ae8ea915c6046c5ce865f173104a608d8b94816f008403480171c5a05747548e2d02ba054411880b680b70c2c08c4021802604a4010805b09d6014c0628b990636197c5ce412980b601a402980c500262e5202dc02100b6005c18d8e3509d606a202dc069002e38b2010c0530026003c0948021026e0cb4539402182520c24007801300d2014c0ac80c5176229dc0ae8ea9176a00840c3805a82b3046c5a3405b818a2ee45d8805b176d04a6009801700a604a47144143890e009a071c241004d019603280e280d301a409ac16d004d01ce11483f080d301cc03488af028602e40508341026905360098b92828701a40a680738286120c0a1806900e623120a1c069028605641958d210656051408b80c282b301a42f48e29001e0cdc578414588420c920a1c06902760cac4ac413b8bd21b52018c433006104d657a83090096392c0c3813480d301a40138053027616cc00e8053002e004c013806902760c3408d8b8f11a609d45d4413b801e004c09d8341018a29e209dc01702da38aa09acaf51c9e051465c411d997a2e5c086c02b024101a6013816d00a601a41a080c5023901a601380530026005c007813500d2121c5c78af101122e8c718835906b60d741c190030b06043476881bd033904d61958129826e2e3a08bc1431d51043613f89c5027503e60ae80c9029e05440fa817d029102a60d880a880c3004c5364053804e014c050806080e7252c07c807281e32bf41968e348187002471f81871c8501ce004890f030e2442034caf3068238a2029c01700e601a403085b3003a309402984f3187d014e2d9801d061a04340298c3c815b2a5424d8a9680e7003c0348061002e01cc54686c5151501ce00b806900c20c3406180ad001605640398c39017e4122056c0170b6602b2061c0170b660cdc056c01d186901a60348061002e003c2d9801d046a092c58240698466018409480ad002e16cc034892f01e20ff41f0840f065a045c08782290185045e08b8cd681e316cc07888cb026a038c0ac8b6d1cfd04d637e8e6681e3331c5b68cce80d3089c2d9806901c210b409a84fd06760a5c21e892f1cd902b600b85b302ca03c449780ad021e08a4061840f098a0f92056c5b3003a333c05684f31999059600b892f01e20cdc2d9801d198e39b424680ad1cd505662d98a2e828f0c340c3412980c2005c2d9801d046a078436d8e2e80e70ff403940698b660b7421d80e102061244034410388762632078c2270b6610b41a1813480c3005c007806101e230dc5478c29065a3114184828109e63b7c62a8c570252061c1c58c5281f3107419240f182da018400b901b184901f61ac835b07ae0ec41c484a7063e104479a406182e601f477881b1071a0184078818280fb01f407c800f15ea0cb471c40f9802e0fb4054c167029d01f603e84871de101f603e80f90482005c0a381650b5e02a40ac819f020505960ac892f033e3a520acc19f1c7503e603e82410a6a003c00b814701f205642d7816509e60d04579414782e638a203ec00f002e051c03e8a0b035e06fc0da407d8b5e003c00b8a0b049606ac29980a700fa39a20a3c00f002e072c5058147037e06ba0e5c1cb14160cac0a341cb802e072c19b800f002e2c24497818a839739b47758e28837f067c1968b1e836b067c74941af833e39da0d5cb25066e))) (q (q (ReplayFast.packedGroup 6 0xc2c57284f31d8a3b7c58c8b17023e2c6a065c01f00ca009c00787a51629019603280268187086c06e40ab86d63cfa048c0cb004236e2032c32d0482019400f8d91002e02aa032c24100ca007c048816d1b3d024600f83e9026e07aa032c09100ca090400f8e5102120512032c0ab0122090400f80171afe30146e180c3192624bc0328dc0818708a47c740ab803e02ac1208d9e81570244120801f1c56007c0808e7481230cdc120801f012236e40658d7e8123005c00f8deb0042367a01ecd7f002e37aa018c13f0479007e048833300623dbc1c1803d003e0e62048c091015600f401880a308763d7c194839904de3b62055c031014610ec1fa4091806210ec7af803d066a0e641c1801f86b611d400f406b802e00545b2403180d600c2041c19313a901d618081c280db410c6c1404387f2273c25c80d8806b02840014031806a00c4036832b066e04ca01ac031006a01b41958cb5066e0044550403580da00c40218035007a024434083a10866020c01e8681081e0cbc1d0823102a2179c0aa85f70dda14bc0d3836700e902460368031006a0cac04880ab066e3682055c4ed006902462768e30806b01b419580310069010e0218275046a0cac05583370b6602440088af8815700f41e88e311c5e06cc0bf8193171e1f4c09b404386560cdc5144031807a01b4021832b066e1a0401880ab12ce04c2041c73104fd010e03680830156030c67681b300860e046794043807a0c2c11a832b19d2333c1aa811b00862d2a061c0ab010601b419584a51cfe005c6e740ab8252020e03680830156389c68d848b065637d44ba8b8b039e00f2055c5b3046a0cac70f80911be9020e0368083065606e2041c06d031616cc050808281230d54041c1cb130501b60368083012209d4662816518ed0246041806d04ea024469681651cc50246036803d010609d405583a104620842041c06d0106036c0618091007a1a0420780d319e6075c64340918122030c1148083035d024603680c30106036c01e8681081e08a476f90270bce0a0404840c38106036c01e806d0d02103c0c2803d0d0210cc215818b1a36389c24580c3064e05f40d0831681870e846fa8975171600ac4af80c281b701b4041830b0b5a046406d80e7007a05ac0da8ccf19e6321c2b68ce8836b08ac7759027191105ae02a816a835f07ec81382811aed05ae114830b03f6409c14081e90d5200541aa816a81b7039c01e81b90316346c6fa8e27091625d400880da81a708ac76f828101a506166588ca9202e32ba06dcb8b12be2bb2041c27500db01b404181850156036c65f8e551cb608c40a88163065a2bea06dc1d509da31dc2668cc4815706bc685406d80da02ac0c280db19da249c75f40db81b606f20c2cb6f010502ae03681b31d9612942848c8680db020c0558c75030a01b4657418585023b7464540ab810631bc362818b1a3638941408edd1b11020e04180ab194232fc63b8ec5050e33140108c8c8157020c0558e311bc234a401e81850042365a055c083036a02aa0eacd2d099a398a0dac4ed007a028409b81b48157020c6eb801101562b7a0d7c1651bcd02ae01e80a1026e06ba041c083015632b46768eeb190502ae04180ab190e234c65840ab9d9606e2041c0ab010635bc4668e228107036c37781bd007a01541e8830b0042020c6d241bda04e3b7c1408d70810700547758917010502ae05581d5094a07742d98d1b1bea0a040fd80111346028411381bc83bb13b42d9803d07a207742908d191a2615dc45e840f026e0f9450a8b4e83bb148468640ab815607560ea84a51c4e346c0ebc28521550756276818b845a14848138d1c8157062c05581d511a61b3c69e41d595da00446fa40ab89da1484055418b844e062c37f41cf814204da0c2ce5d050e4164008818106ba0d9457d818520062e620e5c2270061007e1fc801e837f36a400a8b7880f316c403c403d80d600f2055c8d51a1900f601e86c5014202ac01e82270b6606f64c1818b885610cc1444103804e3bac60740ef9af6004c5be40ab831606fa033c0ef1ded00f60358067007a019c05581bf00ce06f401ec0a308760c2c0818f8d0dfe250401e41bd80ce02ac0c5d0370316025e04b80171bd9062e0c5892f1b4e003c584418b802e00444978ada812f062c6c6406780ce06f404b8bd1002e0cb45eb41bd812e0cb40338027037a2ffc6088c0f050a2b3a0dec067002e05b461240ad97fa005c60a409780ce02840de81bf1db20cac1ae8027012e072c00780ad1511072e82c8c10837f06fc5428017151506fe0078011180106f60de81bf06523b644b38371219e0bfc2198256837f40d45fe41bd837a01860078060837b2a140068b308373399465141b59c6a00545ce41af96f600541968dd6826738d40088afc826304c4584801514f904c60068011175901ce577800d1719019e0338073191a005c0078cb5065a2a82039c13100e6066c64f4073801e04cc80580728267005c4978cce826304d46454073865a2aba033c067026201cc0548d971b3206e4376407380e6249c4658dd0826304cc6bc813300ce04c4007832d035e2bea098c1b51b2e04c46cd41b5802e38c471b81318262009a099c067026506be1c88f14826704d40998dd1035322dc0134133804e043c1428f3280cf019c19581330f9a06a46cc8d930462) (ReplayFast.packedGroup 6 0x2d2016c03b07fa00fc2e3802c807f01b401d805b014a00fc03083711db100fe052803b00b601b41fe80a1010e02c40308035007e3b62052c03b1db200ec01683fd06120d7405b803b013a01b40528026816f048401f8102814b00ec00f8c6f0097103c82c831f009502760798ed881333b6487e8256805b00b401a4087803e068202dc06d00760ff4637820d0682016c00f808680b7007c02d8e3d046630b202dc06d00b62f2c586809d1d35016e036800f1525012e7228ea5091a336201dc1af0076017c025805b02c6029202dc09900b60c24052810d016e072c14181fb1dba08a467040b782aa3ad45d18e8e80b7026402d80a582a204040a6409981320404614819f1c8d02660aa8e8f04663162025c05f035e029404c832b009602dc0a8812700262efa05bce4b01fe38e2025c3090682043405b80bd094a012c55340bd801e2c5a05bce4b00962bd204cc0a500be06bc05b80a5038a017c0d7803b0682058c1958099004e0a440e480bd03660e2c7f8899505023942052c03b067206c4053805f035e0c2408c81bd034e19ac2da8163014a418c01340a5941e2f0202dc53103620c242e3837902c6100c4bd805b0b1e0d3c08d80a5030902de1a080b6817b08cc62940b7816e056c0c840b79d52314c1498bbe81330264195814b1d1500ee01d80cb035e02dc05e8f8b06ba033c1478e5902da35aa05ec1af019600ec05b80bd019f39240808eb0817b0c2405e8013033e033c0808c2d023a193c71e40cf9cb23af42798d6a817b3ae472984811d6d02de05b80db08163e2c1ae818f141218f406780bd1d55036e0c780db1dc205247fa81f5037e394206dceab01ee391a067c15d029214940fe85f70bb902de0c783090496033c770814900263fd40fa80db04d2131c08d8483016d036e0e18c32819f092c1848ff5019e09a400984c70236120c80d86e4819f31841418c2a80770d040d780cb019e00ec7c5835d01b6017c7578e49013a2c5206dc00f01b602f458e40db801e036c18d8afd02022cb206dcaf3162609dc58840cf819606bc06d8309019e04340c6805f1c92073c758418d80be003c58e80f715e9033e0678087031a08cc0638c66831b38f4623819b1d39036e06d800f14f62c9c0b5c18d02d5074e0078b0c81b7003c0c7816b002629fa067c08718a208cc74440878496021c00781b3019e2a32043c51d031e092c0078a95153226f406d90ef010e1b6c1db81d3041608247dd40cb835e038c06581d502a9032e0658e4883ab063c0b5cfab004d0186030816b00262ce20b5d01d033e05aa030c24b00c105ce26e8172839f249c66e405b8d02016c19381ed0b69072e72584cd1a4506f60d8827f06720cf418341af837a031c4d081af0c55070e7d58be8837f39346918287054a3fca0decdc31342406208ac5ab0229055600f8154833b067476c40418b5201020c2c02b11b104fe0c281be80cf080c03340ef8a662522035c06b01dd04ee00f813a8207027c36c406d837a01b409f8c05061a040c2d9801f1806046400141bd80da040c09f8c05003e300c001830d181200640c38c0e820701b4081813f180a007c6018003061a06f42d68118837b01b46048103027e30146378fbf180211d476a410380da30445ff81bd00da04fc602801f1806000c5fe8169020506f60368c0d18122ffc1418ff309162f920dac63f0c4d05ce26b898c827f01b409f8c0111c22f9209fc06d20362f92036c06d046605cc09f8daa82e705cc11980e31af905ce11980e31b1e05cc67d41b186ea3eba0d4c28d1dd104f609e8002814f0cf417f406d803e08cc6be806d07a206a40538db51b1e0ff485087cd0369029e00f85b30032029a0d4c233003e36dc0d88d7c80db007c03680031b6206a46c741b1803e070a036c30d0396061c00f806d1b6e007c03681c31af901b60368147039501b60e7838d00da06c40de83811b52410c6e641bd871a06f20e7c1690397007c1198d7d161e36d20e1c19b1b1d06f66c690431b2901b60368d7a836b324c00f8c90835f0a1c67e40a7814e36ba04cc379013104be808812f1dad06260c486fe83570ff42e341a188e20d3a0c5c01700262e82082c2170209061600b8013175d05f600b81aa822b085408a40f9843603e20bcc4f3004d05de3a08026808f121c51d804682d706345e1416386f23e2a0aac0cb1ca105460098bc0828b0a0c365413f81963642099c0031b5504a60018db080c7028c09440038006028403140039746365c0018ba300c604cc6058d8502e6340a099cda5061a046c00a8b728263233401341098236021206ec30d021901a600a8b6680c7018c6de800302f23692031c0dd00d23642006c8e1004d000e09880a1026204240068d970006326401382811251000e0018a0d07fa047c07080630db218b40598437020e29ba006c1091b2e2b5c0138d85001a05cc605400d818a00345b94131821236f480d8d02825310f47394109804604246c88109129633da08fc0a307fa038436c8a3709860c5a084c10900470ff4011831682130374034c0691afd039e184810c81bb0e2c0a1835a81b718fc2a040d982362daa02bc30d00ad034e07180cb80ca007c01380cb15a20a04069801f00220cac6cf40d39afe2b446dc81770122058c4cf811101b1032e01380cb001e034a06cc2911315034e1408065003e)) (q (ReplayFast.packedGroup 6 0x2b22012c027004a00140238029023e0c3432f8111133a19b406c4029804e00940028561008e0c34185802f003611340b081db103200dc02a8089005100de185830d03b6113473080ad021e071c3e240318e26002406790df052d00a6186830b089a076c3ab884503a201fc16286bf0d1500962bc8005808e001401280e100520224018838312ca01c2018c047061a0c24013835b090e00f2012c047004a0224014c06d002e071418581c9015a0c2405f80311029009601c802506120c2c0028029006e05d41278a5e806f009401c80290d7a0114023830d06120014288802f003614b4028804d009e00dc25f81990ab21034328811100910146014852d02de0d0c01280390d7a0114023830d00120c240178051097610341be810505f20c34184830b000a006c0248111034605cc26e82d90cc6398403781db01b601b407e80ac80930c34030899d1126225c3c08f810eb501160148047061a0024184851506160014017801b016218b40598045068614b42ea808f0092434c088899d1126225c3c0888110061d6c0ec83bb00e9023e1868005005e00dc0778111133a21a444988970f0222043ad83b703be01d612c845b1ef90116047812080730094023830d0012145418580050a02141c27d83a508de00e423480290c5a02cc2318345004e124c2ea8175011e0bdc872804f052e434c07c4039808e0c34004830906161444049808908d20d1405890b900710096004802513a2009427d8501061a01d404a82f5008e002428a830b008a098c12d89c9212217d4730812d03b6024406d4045804a00240ab402580ea02540228024812b0bd4004830b000a022476880f300de139c34c84ff13c5011618680090612099c07281a4807326dc022855d012d009617a8047061a0024184830b000a00e40b8826304ba009486a90dd049e02cc0958493081a00dc01380cd01b204544ce4039808e0c34036830100120c2418580291502025429785a3007202bc05989b7097e0114206895b0222267407f403985ea0bec1458027008e0c3400485150616085412d80ed0162041c17f80390a8e03440ed877d1cc2049405d884481db0bd4186800906121454288840d09f212cc25e812b0c7603b407cc99d01b10396184830b04d609b430a8617150103660568e61024a1f22068c0e505ea002406880cd1b9604aa023c04700d101d617a8074808f042c081830d06160084023865f0265011e07c802702060474184830b1f1a103c32f80210c46000c06c80bd144a011c6d94103820604bc08e40cf811200243c5814121b6034409e80cf047905060028123028104be044830d06160014070878b025e118c385844702831c4c038413d8012039412e80d0824f049c09790d521b504be7c689411319049e070800906120c2c55684fb08c60a5a090c24f009d042e01382810215047608e811f020701b40168102823f0014044896500dd040e034830d0222009c148828110b20c341848102823b069c013850900d1042e013830d061204441488859133e040e00b89a681ff20c43f48141100503f64b180171bd103ce12f825d0f15033e00282d105a601ba056c0ad01e6306480d8be6809703c4067804b1865033e0eb80f100da03cc00b80ce81e72f9c609801f01e2308c07980ff01fa308207fc2851dba01b207ec0f11846122c18685ad18de04640b38c1481e727cc7f840f1814200b400f8c170b6609d40978c1e81db096c4cc40e9803a2c0206dc0b902c2376c6888c1912ae383a05dc0bb0f8903660108daf0c46007405e8fcf0266035618680a100b5033e00e8c428197007466840bd9b3a0084737405b802e016a05bcdad00423a5a05ac31b1bc9029e0808068814b329c18d8cb08147034c652409d818e32ca04cc0fd1bf9025e04b80918122307c60b894b17cd02460a18090812f37e47048deb146a3062048cef1204237fa01bc037009d021e050812e80f30654746406980ae019400e809680b701b400a80d880af016c00b805b00da01a40158cf711c2015c6c8406980d2016a03bc06d02362de202dc05b00da00740548c2480b701dc03c801d1c52008471b8a5514a238ac147848500260f5c7c484a70822016c03e407981420c3400e81591b1a00840f486ca80ef00746c64061859e43fa020c0a30081016e242828f21660ec41c487050dd206d41b6404b850e122c8329058808310f42d6804107c900fe03190a1087a01dc800403b861a01e2018c38d072239a200ec01d16de00c400e805f012100c600e802100620cac02f8daa8063007401080030076017c6e08091006203c201dc01d004204f2018c1b106721994053402d804201b200ec03b014200b4062804b007600b400f803f003a06c476c836f0b620d74018834f08c603b2018cc6f067a029c10c8030807f00ec043840f007e0ff400f831706ba016c013403f809600ec1fe80a1003e00fc03081b11db20dbc0d08a3680c300ec043840f0096007c03040879db20f1404c403f809600ec0168c6f067a0ce41068219010e06c417f803187fa028451b803f01d2048c21b80d5033a00c2043c03b0672012c00f8099081e018618f826917663f9c0e9404b8076007c0138ed906ba012c076840f00b70d6418f848b1b6d012e01d80a1061200b408d801f1db20d7408f802718de012c04e803a807f0bec51b810b04ca) (q (ReplayFast.packedGroup 6 0x6dc28480f10056007c7038d4480470004003802b003e3a6403d80191d3d002e003801f00163a8462480511bfd002e003800b0056007c7418c4701ee01b2005c02b003e3a747038c4e800f00dc03f800b009e001c005803700fe00ac01a80231bdd00d6005803700fe013c0018ddd001e01e401a404f800602b40db802b0db6065c6f740378016045c001400b800600ac005804f003a00dc3d28d16809f007470d400b80fe39dc6f880690006002c027403780d23782015c02b006e08d400f805d1cde36740538de880bb00ac02e40579afa36dc13b8db480770c34086806c805700ec0158037046a015401f80731b5100fe00a800100da0c34033806f021a00fc1418edf16ed015602d806c8077007c02b803b1bca00dc6eb830d046602b400a80fb16f6043402a403b803e015c0b48de10b62021a015c02b00d201d4015803b002e00dc11a81e880773b7c76e81010a6208d41868119007616b476040758056029c0158037046a002c00b80a91885013e0ae814f002e02fa015c037011a08d401c82831dba00bc2d6802a806f08d400e8039006e01d40278081046602b4002816b16f50206637802f046a120401c404f806e007400f804e80eb00dc03a801d007901d600e803718de05e40174037803a00dc0008235007201b4073828316ca009c0c0848b14324162039c165004d00d656f800516f5001e001800b008201cc003402b87fe09f47df40078026016c6378035000d002e0398003061a002c015808118de01d2040d00b02f901d60098021098e3b740538bcc80e701ec00040418006005c001804100e601d40078ae1006a004c5384075803a01cc020830d00cd01ce020800300ea01cc00e89ec80e7000c0548074808301040398075815a000c01384f3031200ba039c0410002000c010801d017e07a401f8153045631043e08e7e808301cc00e800300e60084002800103d2402c3658edd175a01045d540738682000c0028b7d1426009a024c1930155010e00f830d00b2062a000c043003e01cc6be80730086007c1868001002637a45bf8049013101ce02180730102008400f830d0002003c0748005003a007c30c80748103010c00f830d00020112039c043003e0c34000801d03160112021c073026202042b0804300e600bc1198027050205b43a0818303f607e45108a1d039a0b140dd821f0409020609a800280ff005c001407d96de00e2039c073002e01b40088a9d002a01f2039c0731916328c6378b6f005e1204659407380e6008408080ca80fb00145a04045803e0f440388044808731bc013804300da01f4034808c80fb05b40364077803e00c203acde91df230d202ec01f01a9010e021830d003e000435c86fe8087009c63780431b1a35ec4668c8e808731bc013805b00d20a0436580210b5a31bc00f83ff0dfe3efc02e8435092e010c0538005175d01ce00e8c8e80e300746ce406b803e309a02ecf6b089e017202dd037000a01aa000c00100b501be000807680cf000408440618002030202ec001130d0166000811a800b0004002400b8002002a026cb7f06d637f201cc001009a00e400f8e05046602b40028d1d171a362c5098de6809b000401c801f1c0a2bbc0088df7046602b406280728073362c02c80391c0a08cc0568035009900e601c80599bee38444708d1c80a3066c03440399a3a007c80d8e10806b00040624009826e000601c80d3001200d402880011c0900260048001006a00e46be8099000200e404d805909e600ba02cc001006a343a004c001006a00242f48de880a3000401a80090bd2031c6f4404f8092004c5bf404d80262e32000c039000208a40a981b3000200e4114801d006a013401080090bd20202026c0090bd2000405c806d1b3a3694340813b081e3e246d44039801217a402680391b19013603480092036342a01cc069006a3764034800907a200e4196803c806b00242418000801302841cf8009006a05b445e403580120004466801d01ad00260348dda8003027c0048001006a331c0328066806b0134004c0090bd222c2004c001037200244f589e9191e230c63c8021090e33441428edd00f900260008cb50bd222ba000c01d0002013c645400180a2000401a801d001231d4653894b121901560348ca080130024028c01d01463282004c001003a00d4052800902d2061c04e8ca6809f328465587a5118101362f4804d027223ba026ccb9003e32da023cd7d008e343a024c1ab01ea37e2023c017203637a2022cd7f003e35f201ec00f15bd00e66ed85e91bad00de01b8ed906ba379c82c8d0a806f00dc13a8de0806f007c5d18dd8806301a46ec402f9b0e00bc00b80131be62e242e3830900620ff47008e0d090632bc1198033821a02b2018c00f065a2baa017cd191bc61e9470e4029831e037a012cf87018607ea002c11b004a00140238027061a0c2432f82910222267442c81e9050200ca012c047061a0c2c0128e61089a05840ed8845005237641168e02805300a42418918805302d46ed4025825e0094093830d06160d141a690c713190096023830d015a0094185844d03b6071c43987c500ba016440c875705b2024c0e04025804a00a4070803080530014023802f005201540448561061a0c2411f865f02220a444ce88590eb6224c0f48ed5022500a60128f4f005213a44c640298012) (ReplayFast.packedGroup 5 0x604d4000400380d2002c000c003003a0004001805f1afd000e02a80010006367c00088eb000201b4002808a800700340138009159a0194003800300d20a042438eed21e6369c64780250cbe36a2004c00300da006c0138487002600440078009000e3bb432f8da680270004013848700d20a04088829110b2006c033806c8007000c003830b00da0194033400f803a0212005c001001e002c071800680170c640058001001f04d46ed400b826a004c0038b7b1a16121c0118ef10159001e003800f00e2002c00a801e801f007400780170179003e0058029003d002e003801d001e002c6ce400f800e005c00c8005001e2c0200fcb7f003a062c5b5401980da02a461a400b80da00141c740078002011c6fc40018016001c054800b003e001c00c8001005a012c5fd401f800200ac005802d000e007c6168c6702be032200fc0070152002e0058001046602b2005c0070056007c6fe8d0f0f4a00c2003c06d0003002c0178001000e0084029813f003303dc0344001800200cc00380690002188c0058053007e2da2000c02f00a6000401a8b790032051c5bb4035801600bc0008015149a36a2019c00700d20a0c7f3802f800e0074015802f00a605ea017c02f0016014c0158017174d00be0058007004200ac01480151cf900a60a2806880170074003c02b000e377c0158053000e360c0148176800f016c029800b005e00e400c80071b1100be5b28c6f010600ba005c02b00a600a4013800b1f5600e2005c0010032014c0038a4d1715001e0a38001800e00040208069000e0004020803316f6002c6eb8c6f005e000c0158ddf031e275403e40338002002c00380411bc2000c0278023800a00f2005c001000e0104015800b1bbe00545bd8a35015a00440028ade80170004003804100d10006015801f00023a646ff80690252008407b8ea08003002c01180690002045c01d40238016007c015830d1bfa01dc0008e070065002e005802b003e37f45bf819306d2295c0bf400b8056007c0d440078056007c003800b1d323a446fe81b3209236ba005c01f000e002c011801d1bfd008e00380770046002c18780070089008e00f830d0f4a063c00981ad00c1002e003801f0016008c71d801f1c7e00ac71e857f061a016403581b7218615a2011c00b000e00ac00f8e3d1c522e4471f80491c75002e0058001000e00ac00f80231bf637fc6fe8de90afe03745bf804d0326150a011c001000e00ac00f80230c46008405b8129007636bc0758b6a8047007c00580070046010c02b40238002007c21e8063214212cc13481fb04363b9409184968017001c005802301e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33400 : (runProg 6 (evenMask 217) (s33400,get4 s33400 0) p33400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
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
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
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
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h100 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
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
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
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
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s33400 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4350,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1311,(R (R Z6305 u77 77) u89 89),Z1311,Z1311⟩,⟨Z2176,(R Z7085 u82 82),Z2176,Z2176⟩,⟨Z3061,(R Z7602 u83 83),Z3061,Z3061⟩⟩,⟨⟨Z375,Z4656,Z375,Z375⟩,⟨(R u21 Z1483 21),Z6732,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u37 Z2310 37),(R Z7302 u77 77),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3329,Z7766,Z3329,Z3329⟩⟩,⟨⟨Z695,Z5070,Z695,Z695⟩,⟨(R u96 Z1652 96),Z6839,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),(R (R Z7406 u77 77) u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3758⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5304,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1974 u101 101),(R Z6964 u83 83),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2843,(R (R Z7495 u82 82) u83 83),Z2843,Z2843⟩,Z4104⟩⟩,⟨⟨⟨Z184,Z4414,Z184,Z184⟩,⟨Z1364,(R (R Z6351 u82 82) u83 83),Z1364,Z1364⟩,⟨Z2205,(R Z7104 u83 83),Z2205,Z2205⟩,⟨(R Z3104 u128 128),(R Z7627 u83 83),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4734,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1531 32),(R Z6768 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R (R Z7321 u83 83) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3439,Z7793,Z3439,Z3439⟩⟩,⟨⟨Z767,Z5142,Z767,Z767⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6871,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R (R Z2649 u36 36) u50 50) u51 51) u180 180),(R (R Z7435 u77 77) u89 89),(R (R (R (R Z2649 u36 36) u50 50) u51 51) u180 180),(R (R (R (R Z2649 u36 36) u50 50) u51 51) u180 180)⟩,Z3860⟩,⟨⟨(R Z1145 u85 85),Z5732,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2022,Z6992,Z2022,Z2022⟩,⟨(R Z2887 u128 128),(R Z7525 u82 82),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z4166⟩⟩,⟨⟨⟨Z283,Z4486,Z283,Z283⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z6415 u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2233,Z7135,Z2233,Z2233⟩,⟨Z3165,(R Z7702 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z531,Z4781,Z531,Z531⟩,⟨(R u32 Z1574 32),(R Z6789 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),(R Z7350 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3540,Z7852,Z3540,Z3540⟩⟩,⟨⟨Z894,Z5213,Z894,Z894⟩,⟨(R u100 Z1860 100),(R Z6918 u82 82),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7454 u77 77),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z3984⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z5973 u82 82),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2064 112),Z7021,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7550 u82 82),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z4224⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4590,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1446 96),Z6553,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),Z7162,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u127 Z3249 127),(R Z7731 u89 89),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u74 Z593 74),Z4933,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1629 32),(R Z6808 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7380,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3617⟩,⟨⟨Z997,Z5260,Z997,Z997⟩,⟨(R u37 Z1927 37),(R Z6944 u77 77),(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2787,(R Z7477 u77 77),Z2787,Z2787⟩,Z4042⟩,⟨⟨(R u96 Z1229 96),Z6162,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2133,Z7066,Z2133,Z2133⟩,⟨Z3009,(R (R Z7584 u83 83) u89 89),Z3009,Z3009⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4362,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1322,(R Z6314 u77 77),Z1322,Z1322⟩,⟨(R u74 Z2181 74),(R Z7090 u82 82),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3080,(R Z7613 u83 83),Z3080,Z3080⟩⟩,⟨⟨Z380,Z4674,Z380,Z380⟩,⟨Z1489,(R Z6737 u89 89),Z1489,Z1489⟩,⟨Z2314,(R Z7306 u77 77),Z2314,Z2314⟩,⟨Z3339,Z7777,Z3339,Z3339⟩⟩,⟨⟨(R u74 Z716 74),Z5091,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6846,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2483 112),(R (R Z7410 u77 77) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3762⟩,⟨⟨(R u21 Z1099 21),Z5310,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1988 37),(R Z6968 u83 83),(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2865,(R (R Z7499 u82 82) u83 83),Z2865,Z2865⟩,Z4122⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4438,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1374,(R Z6362 u82 82),Z1374,Z1374⟩,⟨Z2212,(R Z7121 u89 89),Z2212,Z2212⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7688 u89 89),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u74 Z498 74),Z4751,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1535 32),Z6773,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R Z7326 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3455,Z7819,Z3455,Z3455⟩⟩,⟨⟨(R Z773 u77 77),Z5146,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u100 Z1846 100),Z6878,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2672,(R (R Z7440 u77 77) u89 89),Z2672,Z2672⟩,Z3864⟩,⟨⟨(R u21 Z1149 21),Z5744,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2026 u101 101),Z6997,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u113 Z2921 113),(R Z7530 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4178⟩⟩,⟨⟨⟨Z293,Z4498,Z293,Z293⟩,⟨(R u32 Z1418 32),(R Z6429 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2237,Z7141,Z2237,Z2237⟩,⟨Z3180,(R Z7713 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z548,Z4807,Z548,Z548⟩,⟨(R u32 Z1580 32),(R (R Z6793 u82 82) u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,Z7355,Z2401,Z2401⟩,Z3566⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5227,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u100 Z1866 100),Z6927,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2764,(R Z7458 u77 77),Z2764,Z2764⟩,Z3998⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z6046 u82 82),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2071 112),Z7029,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,(R Z7556 u82 82),Z2978,Z2978⟩,Z4236⟩⟩,⟨⟨⟨Z336,Z4604,Z336,Z336⟩,⟨(R u96 Z1456 96),Z6670,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 (R u100 Z2279 100) 112),Z7167,(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨(R u127 Z3253 127),Z7737,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z616,Z5007,Z616,Z616⟩,⟨(R u32 Z1634 32),(R Z6814 u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7390,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3675⟩,⟨⟨Z1005,Z5265,Z1005,Z1005⟩,⟨(R u37 Z1934 37),(R Z6949 u82 82),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7481 u77 77),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4062⟩,⟨⟨(R u96 Z1238 96),Z6253,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2141,(R (R Z7071 u77 77) u89 89),Z2141,Z2141⟩,⟨(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),(R Z7588 u83 83),(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4386,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1330 u10 10),(R Z6334 u77 77),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2191,(R Z7094 u82 82),Z2191,Z2191⟩,⟨Z3088,(R Z7617 u83 83),Z3088,Z3088⟩⟩,⟨⟨Z389,Z4694,Z389,Z389⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z6742,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2333,(R Z7311 u82 82),Z2333,Z2333⟩,⟨Z3395,Z7782,Z3395,Z3395⟩⟩,⟨⟨Z736,Z5104,Z736,Z736⟩,⟨(R u2 Z1730 2),Z6854,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u113 Z2516 113),(R (R Z7416 u77 77) u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3827⟩,⟨⟨(R u21 Z1104 21),Z5459,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1993 37),(R Z6983 u89 89),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2870,(R (R Z7515 u82 82) u89 89),Z2870,Z2870⟩,Z4134⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4452,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1380,(R Z6367 u82 82),Z1380,Z1380⟩,⟨Z2225,(R Z7126 u89 89),Z2225,Z2225⟩,⟨(R u127 Z3134 127),(R Z7693 u89 89),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4760,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1556 96),(R (R Z6779 u77 77) u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),(R Z7330 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3462,Z7826,Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5173,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u100 Z1851 100),(R Z6887 u82 82),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2708 113),(R Z7444 u77 77),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3876⟩,⟨⟨(R u21 Z1160 21),Z5840,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2032 48),Z7003,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2933 113),(R Z7535 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4198⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4522,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1425 32),(R Z6493 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2241,Z7153,Z2241,Z2241⟩,⟨Z3189,(R Z7717 u89 89),Z3189,Z3189⟩⟩,⟨⟨(R Z562 u67 67),Z4883,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1603 96),(R Z6799 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),Z7361,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3589⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5233,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u100 Z1870 100),(R (R Z6935 u77 77) u89 89),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2774,(R Z7469 u77 77),Z2774,Z2774⟩,Z4018⟩,⟨⟨(R u32 Z1209 32),Z6083,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,(R Z7054 u82 82),Z2083,Z2083⟩,⟨Z2988,(R Z7563 u82 82),Z2988,Z2988⟩,Z4246⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4626,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1466,(R Z6718 u83 83),Z1466,Z1466⟩,⟨(R u112 (R u100 Z2286 100) 112),Z7172,(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨(R (R u127 Z3258 127) u128 128),Z7748,(R (R u127 Z3258 127) u128 128),(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨Z634,Z5059,Z634,Z634⟩,⟨(R u32 Z1642 32),(R Z6829 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2462 48),Z7395,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3708⟩,⟨⟨Z1035,Z5287,Z1035,Z1035⟩,⟨Z1963,(R Z6954 u82 82),Z1963,Z1963⟩,⟨(R u127 Z2822 127),(R Z7485 u77 77),(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z4078⟩,⟨⟨(R u96 Z1245 96),Z6274,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2162 u10 10),(R Z7076 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u127 Z3032 127),(R Z7593 u83 83),(R u127 Z3032 127),(R u127 Z3032 127)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u10 10),Z4400,(R (R u2 Z61 2) u10 10),(R (R u2 Z61 2) u10 10)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z6346 u77 77),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2200,(R Z7100 u83 83),Z2200,Z2200⟩,⟨Z3098,(R Z7621 u83 83),Z3098,Z3098⟩⟩,⟨⟨Z403,Z4702,Z403,Z403⟩,⟨(R u32 Z1521 32),Z6747,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7316 u82 82),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3433,Z7787,Z3433,Z3433⟩⟩,⟨⟨Z740,Z5133,Z740,Z740⟩,⟨Z1765,Z6866,Z1765,Z1765⟩,⟨(R u113 Z2520 113),(R (R Z7420 u77 77) u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3831⟩,⟨⟨Z1141,Z5603,Z1141,Z1141⟩,⟨Z2010,(R Z6988 u89 89),Z2010,Z2010⟩,⟨Z2878,(R (R Z7520 u82 82) u89 89),Z2878,Z2878⟩,Z4148⟩⟩,⟨⟨⟨Z263,Z4470,Z263,Z263⟩,⟨Z1396,(R (R Z6405 u83 83) u89 89),Z1396,Z1396⟩,⟨Z2229,Z7131,Z2229,Z2229⟩,⟨(R u127 Z3147 127),(R Z7698 u89 89),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z512,Z4773,Z512,Z512⟩,⟨(R u96 Z1560 96),(R Z6784 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R Z7346 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3467,Z7836,Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5185,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u100 Z1856 100),Z6896,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2748,(R Z7449 u77 77),Z2748,Z2748⟩,Z3881⟩,⟨⟨Z1167,Z5943,Z1167,Z1167⟩,⟨(R u48 Z2045 48),Z7007,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,(R Z7546 u82 82),Z2958,Z2958⟩,Z4210⟩⟩,⟨⟨⟨Z309,Z4536,Z309,Z309⟩,⟨(R u32 Z1432 32),(R Z6506 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z7157,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3207 u128 128),(R Z7726 u89 89),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z586 u10 10),Z4923,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6803 u82 82),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2429 112),Z7369,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3596⟩,⟨⟨Z991,Z5253,Z991,Z991⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R Z6940 u77 77),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R Z2781 u114 114),(R Z7473 u77 77),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z4030⟩,⟨⟨(R u32 Z1216 32),(R Z6118 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7059,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2996 u114 114),(R (R Z7579 u83 83) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4262⟩⟩,⟨⟨⟨Z353,Z4638,Z353,Z353⟩,⟨(R u21 Z1477 21),Z6724,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u37 Z2304 37),(R Z7297 u77 77),(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨(R (R u127 Z3262 127) u128 128),Z7760,(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨Z679,Z5065,Z679,Z679⟩,⟨(R u96 Z1646 96),(R Z6834 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),(R (R Z7401 u77 77) u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3719⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5292,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1969,(R Z6958 u82 82),Z1969,Z1969⟩,⟨(R u127 Z2833 127),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z4094⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z6294 u77 77) u82 82),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u74 Z2169 74),(R Z7080 u77 77),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3054,(R Z7598 u83 83),Z3054,Z3054⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1312,(R (R Z6306 u77 77) u89 89),Z1312,Z1312⟩,⟨(R u74 Z2177 74),(R Z7086 u82 82),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3075,(R Z7603 u83 83),Z3075,Z3075⟩⟩,⟨⟨Z377,Z4658,Z377,Z377⟩,⟨(R u21 Z1484 21),(R Z6733 u77 77),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2311,(R Z7303 u77 77),Z2311,Z2311⟩,⟨Z3333,Z7767,Z3333,Z3333⟩⟩,⟨⟨(R Z697 u10 10),Z5071,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1653 96),Z6841,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),(R (R Z7407 u77 77) u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3759⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5305,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1977,(R Z6965 u83 83),Z1977,Z1977⟩,⟨Z2861,(R (R Z7496 u82 82) u83 83),Z2861,Z2861⟩,Z4106⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4422,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1369,(R (R Z6357 u82 82) u89 89),Z1369,Z1369⟩,⟨Z2206,(R Z7106 u83 83),Z2206,Z2206⟩,⟨Z3105,(R Z7628 u83 83),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z447 65),Z4736,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1532 32),Z6769,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R Z7322 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3451,Z7794,Z3451,Z3451⟩⟩,⟨⟨Z768,Z5143,Z768,Z768⟩,⟨(R u100 Z1796 100),Z6872,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R (R Z2651 u36 36) u50 50) u51 51) u180 180),(R (R Z7437 u77 77) u89 89),(R (R (R (R Z2651 u36 36) u50 50) u51 51) u180 180),(R (R (R (R Z2651 u36 36) u50 50) u51 51) u180 180)⟩,Z3861⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5733,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2023,Z6994,Z2023,Z2023⟩,⟨(R Z2890 u128 128),(R Z7526 u82 82),(R Z2890 u128 128),(R Z2890 u128 128)⟩,Z4170⟩⟩,⟨⟨⟨Z287,Z4490,Z287,Z287⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6421 u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2234,Z7136,Z2234,Z2234⟩,⟨Z3167,(R Z7703 u89 89),Z3167,Z3167⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4782,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1575 32),(R Z6790 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),(R Z7351 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3542⟩,⟨⟨(R u2 Z895 2),Z5217,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u100 Z1863 100),(R Z6919 u83 83),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7455 u77 77),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z3986⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z5977 u83 83),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2065 112),Z7022,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7551 u82 82),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z4230⟩⟩,⟨⟨⟨Z328,Z4594,Z328,Z328⟩,⟨(R u96 Z1450 96),Z6586,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 (R u100 Z2273 100) 112),Z7163,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨(R u127 Z3250 127),(R Z7732 u89 89),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u74 Z595 74),Z4935,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1631 32),(R Z6809 u83 83),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2434 112),Z7381,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3618⟩,⟨⟨Z999,Z5262,Z999,Z999⟩,⟨(R u37 Z1930 37),(R Z6945 u77 77),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2797,(R Z7478 u77 77),Z2797,Z2797⟩,Z4050⟩,⟨⟨(R u96 Z1232 96),Z6166,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2134,Z7067,Z2134,Z2134⟩,⟨(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),(R (R Z7585 u83 83) u89 89),(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4370,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1325,(R Z6322 u77 77),Z1325,Z1325⟩,⟨(R u74 Z2182 74),(R Z7091 u82 82),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3081,(R Z7614 u83 83),Z3081,Z3081⟩⟩,⟨⟨Z382,Z4678,Z382,Z382⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z6738,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u37 Z2315 37),(R (R Z7307 u82 82) u83 83),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3392,Z7778,Z3392,Z3392⟩⟩,⟨⟨(R Z721 u77 77),Z5093,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6849,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2485 112),(R (R (R Z7412 u77 77) u83 83) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3763⟩,⟨⟨(R u21 Z1100 21),Z5368,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1989 37),(R Z6969 u83 83),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2866,(R (R Z7500 u82 82) u83 83),Z2866,Z2866⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4442,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1375,(R Z6363 u82 82),Z1375,Z1375⟩,⟨Z2217,(R Z7122 u89 89),Z2217,Z2217⟩,⟨(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189),(R Z7690 u89 89),(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189),(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189)⟩⟩,⟨⟨(R u74 Z501 74),Z4753,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1546 96),Z6775,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R Z7327 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3456,Z7822,Z3456,Z3456⟩⟩,⟨⟨(R Z774 u77 77),Z5160,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u100 Z1847 100),Z6882,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2673 100),(R (R Z7441 u77 77) u89 89),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3873⟩,⟨⟨(R u21 Z1151 21),Z5745,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2027 u101 101),Z6998,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u113 Z2924 113),(R Z7532 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4182⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4502,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1419 32),(R Z6431 u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2238,Z7142,Z2238,Z2238⟩,⟨Z3181,(R Z7714 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z557,Z4808,Z557,Z557⟩,⟨(R u96 Z1599 96),(R (R Z6795 u82 82) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z7358,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3572⟩,⟨⟨Z941,Z5230,Z941,Z941⟩,⟨(R u100 Z1867 100),Z6930,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2768,(R Z7459 u77 77),Z2768,Z2768⟩,Z4002⟩,⟨⟨Z1201,(R Z6050 u83 83),Z1201,Z1201⟩,⟨(R u112 (R u100 Z2073 100) 112),Z7030,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z2979,(R Z7558 u82 82),Z2979,Z2979⟩,Z4238⟩⟩,⟨⟨⟨Z341,Z4606,Z341,Z341⟩,⟨(R u96 Z1457 96),Z6686,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),Z7168,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u127 Z3254 127),Z7738,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z621,Z5036,Z621,Z621⟩,⟨(R u32 Z1636 32),(R Z6815 u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),Z7392,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3680⟩,⟨⟨Z1014,Z5266,Z1014,Z1014⟩,⟨Z1943,(R Z6950 u82 82),Z1943,Z1943⟩,⟨(R (R (R (R Z2813 u51 51) u53 53) u63 63) u183 183),(R Z7482 u77 77),(R (R (R (R Z2813 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2813 u51 51) u53 53) u63 63) u183 183)⟩,Z4066⟩,⟨⟨(R u96 Z1241 96),Z6255,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2144,(R Z7072 u77 77),Z2144,Z2144⟩,⟨(R u127 Z3026 127),(R Z7590 u83 83),(R u127 Z3026 127),(R u127 Z3026 127)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4390,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R Z1333 u10 10),(R Z6338 u77 77),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2192,(R (R Z7096 u83 83) u89 89),Z2192,Z2192⟩,⟨Z3092,(R Z7618 u83 83),Z3092,Z3092⟩⟩,⟨⟨Z391,Z4696,Z391,Z391⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6743,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z7313 u82 82),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3397,Z7783,Z3397,Z3397⟩⟩,⟨⟨Z737,Z5110,Z737,Z737⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u50 50) u162 162),Z6855,(R (R (R (R Z1733 u33 33) u36 36) u50 50) u162 162),(R (R (R (R Z1733 u33 33) u36 36) u50 50) u162 162)⟩,⟨(R u113 Z2517 113),(R (R Z7417 u77 77) u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3828⟩,⟨⟨(R u21 Z1105 21),Z5476,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1997,(R Z6985 u89 89),Z1997,Z1997⟩,⟨Z2872,(R (R Z7516 u82 82) u89 89),Z2872,Z2872⟩,Z4138⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4454,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨Z1381,(R Z6377 u82 82),Z1381,Z1381⟩,⟨Z2226,(R Z7127 u89 89),Z2226,Z2226⟩,⟨(R u127 Z3135 127),(R Z7694 u89 89),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4763,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1557 96),(R (R Z6780 u77 77) u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),(R Z7331 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3463,Z7827,Z3463,Z3463⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5178,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 Z1852 100),(R Z6888 u83 83),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2712 113),(R Z7446 u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3877⟩,⟨⟨(R u21 Z1161 21),Z5879,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2038 48),Z7004,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),(R Z7536 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4200⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4526,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1426 32),(R Z6494 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,Z7154,Z2242,Z2242⟩,⟨Z3190,(R Z7718 u89 89),Z3190,Z3190⟩⟩,⟨⟨(R Z563 u67 67),Z4904,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1604 96),(R Z6800 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),Z7363,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3591⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5236,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u37 Z1873 37),(R Z6936 u77 77),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2775,(R Z7470 u77 77),Z2775,Z2775⟩,Z4022⟩,⟨⟨(R u32 Z1210 32),Z6090,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,(R Z7055 u83 83),Z2084,Z2084⟩,⟨Z2991,(R Z7565 u82 82),Z2991,Z2991⟩,Z4248⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4628,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u21 Z1471 21),(R Z6720 u89 89),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2287 112),(R (R Z7293 u77 77) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R u127 Z3259 127) u128 128),Z7750,(R (R u127 Z3259 127) u128 128),(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5060,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1643 96),(R Z6830 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2466 48),Z7397,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3710⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5288,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1966,(R Z6955 u82 82),Z1966,Z1966⟩,⟨Z2823,(R Z7486 u77 77),Z2823,Z2823⟩,Z4080⟩,⟨⟨(R u96 Z1247 96),Z6278,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2164,(R Z7077 u77 77),Z2164,Z2164⟩,⟨(R u127 Z3044 127),(R Z7594 u83 83),(R u127 Z3044 127),(R u127 Z3044 127)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨Z141,Z4402,Z141,Z141⟩,⟨Z1360,(R Z6347 u77 77),Z1360,Z1360⟩,⟨Z2201,(R Z7101 u83 83),Z2201,Z2201⟩,⟨(R Z3099 u128 128),(R Z7623 u83 83),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z404,Z4710,Z404,Z404⟩,⟨(R u32 Z1522 32),(R Z6764 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7317 u82 82),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3434,Z7789,Z3434,Z3434⟩⟩,⟨⟨Z747,Z5139,Z747,Z747⟩,⟨(R (R (R (R Z1787 u3 3) u33 33) u36 36) u163 163),Z6867,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u163 163),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u163 163)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z7421 u77 77) u83 83),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3832⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5658,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2013,(R Z6989 u89 89),Z2013,Z2013⟩,⟨Z2879,(R (R Z7521 u82 82) u89 89),Z2879,Z2879⟩,Z4154⟩⟩,⟨⟨⟨Z267,Z4478,Z267,Z267⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6409 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2230,Z7132,Z2230,Z2230⟩,⟨Z3156,(R Z7699 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z518,Z4776,Z518,Z518⟩,⟨(R u96 Z1561 96),(R Z6786 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),(R Z7347 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3510,Z7837,Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5197,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 Z1857 100),Z6897,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2749,(R Z7450 u77 77),Z2749,Z2749⟩,Z3974⟩,⟨⟨Z1173,Z5951,Z1173,Z1173⟩,⟨(R u48 Z2050 48),Z7016,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R Z7547 u82 82),Z2959,Z2959⟩,Z4212⟩⟩,⟨⟨⟨Z310,Z4538,Z310,Z310⟩,⟨(R u96 Z1440 96),(R Z6510 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z7158,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3208 u128 128),(R Z7728 u89 89),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z588 u10 10),Z4926,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z6804 u82 82),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7377,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3614⟩,⟨⟨Z992,Z5254,Z992,Z992⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R Z6941 u77 77),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R Z2782 u114 114),(R Z7474 u77 77),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z4032⟩,⟨⟨(R u32 Z1218 32),Z6142,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,Z7061,Z2110,Z2110⟩,⟨(R Z2997 u114 114),(R (R Z7581 u83 83) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4266⟩⟩,⟨⟨⟨Z354,Z4642,Z354,Z354⟩,⟨(R u21 Z1480 21),Z6726,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2305,(R Z7298 u77 77),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7761,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z680,Z5067,Z680,Z680⟩,⟨(R u96 Z1648 96),(R Z6835 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R (R Z7402 u77 77) u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3724⟩,⟨⟨(R Z1041 u82 82),Z5293,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1970,(R (R Z6960 u83 83) u89 89),Z1970,Z1970⟩,⟨(R Z2836 u115 115),(R (R Z7491 u82 82) u83 83),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4098⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z6297 u77 77) u83 83),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2170,(R Z7081 u77 77),Z2170,Z2170⟩,⟨Z3055,(R Z7599 u83 83),Z3055,Z3055⟩,Z4338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4354,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1314,(R (R Z6307 u77 77) u89 89),Z1314,Z1314⟩,⟨Z2179,(R Z7088 u82 82),Z2179,Z2179⟩,⟨Z3077,(R Z7604 u83 83),Z3077,Z3077⟩⟩,⟨⟨Z378,Z4662,Z378,Z378⟩,⟨Z1485,(R Z6734 u82 82),Z1485,Z1485⟩,⟨(R u37 Z2312 37),(R Z7304 u77 77),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3335,Z7768,Z3335,Z3335⟩⟩,⟨⟨(R u74 Z714 74),Z5077,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1655 96),Z6843,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),(R (R Z7408 u77 77) u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3760⟩,⟨⟨Z1095,Z5307,Z1095,Z1095⟩,⟨(R u37 Z1978 37),(R Z6966 u83 83),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2862,(R (R Z7497 u82 82) u83 83),Z2862,Z2862⟩,Z4110⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4426,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1371,(R (R Z6359 u82 82) u89 89),Z1371,Z1371⟩,⟨Z2208,(R Z7118 u89 89),Z2208,Z2208⟩,⟨Z3115,(R Z7630 u83 83),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z492 74),Z4737,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1533 32),Z6770,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R Z7323 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3452,Z7795,Z3452,Z3452⟩⟩,⟨⟨(R Z771 u77 77),Z5144,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6874,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R (R (R Z2652 u36 36) u50 50) u51 51) u180 180),(R (R Z7438 u77 77) u89 89),(R (R (R (R Z2652 u36 36) u50 50) u51 51) u180 180),(R (R (R (R Z2652 u36 36) u50 50) u51 51) u180 180)⟩,Z3862⟩,⟨⟨(R Z1147 u82 82),Z5738,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R Z2024 u101 101),Z6995,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2891 u128 128),(R Z7527 u82 82),(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z4172⟩⟩,⟨⟨⟨Z288,Z4492,Z288,Z288⟩,⟨Z1413,(R Z6425 u83 83),Z1413,Z1413⟩,⟨Z2235,Z7138,Z2235,Z2235⟩,⟨Z3176,(R Z7704 u89 89),Z3176,Z3176⟩⟩,⟨⟨Z544,Z4802,Z544,Z544⟩,⟨(R u32 Z1577 32),(R Z6791 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),(R Z7352 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3563⟩,⟨⟨(R u2 Z897 2),Z5218,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u100 Z1864 100),(R Z6921 u89 89),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7456 u77 77),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z3990⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z6005,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 (R u100 Z2067 100) 112),Z7027,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7553 u82 82),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z4232⟩⟩,⟨⟨⟨Z334,Z4598,Z334,Z334⟩,⟨(R u96 Z1451 96),Z6637,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),Z7164,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3251 127),Z7734,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z599,Z4971,Z599,Z599⟩,⟨(R u32 Z1632 32),(R Z6811 u83 83),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7382,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3619⟩,⟨⟨Z1002,Z5263,Z1002,Z1002⟩,⟨(R u37 Z1931 37),(R (R Z6946 u82 82) u83 83),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),(R Z7479 u77 77),(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183)⟩,Z4054⟩,⟨⟨(R u96 Z1235 96),(R Z6234 u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2135,(R (R Z7068 u77 77) u82 82),Z2135,Z2135⟩,⟨(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),(R (R Z7586 u83 83) u89 89),(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4374,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1328 u10 10),(R Z6326 u77 77),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2183,(R Z7092 u82 82),Z2183,Z2183⟩,⟨Z3086,(R Z7615 u83 83),Z3086,Z3086⟩⟩,⟨⟨Z383,Z4682,Z383,Z383⟩,⟨(R (R Z1514 u85 85) u89 89),Z6739,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2318,(R (R Z7309 u82 82) u89 89),Z2318,Z2318⟩,⟨Z3393,Z7780,Z3393,Z3393⟩⟩,⟨⟨Z724,Z5097,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6851,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u112 Z2487 112) u128 128),(R (R Z7413 u77 77) u83 83),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3764⟩,⟨⟨(R u21 Z1101 21),Z5391,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1990 37),(R Z6970 u83 83),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2867,(R (R Z7512 u82 82) u89 89),Z2867,Z2867⟩,Z4126⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z4446,(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1376,(R Z6365 u82 82),Z1376,Z1376⟩,⟨Z2219,(R Z7123 u89 89),Z2219,Z2219⟩,⟨(R u127 Z3132 127),(R Z7691 u89 89),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨(R u74 Z504 74),Z4754,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1547 96),Z6776,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R Z7328 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3458,Z7824,Z3458,Z3458⟩⟩,⟨⟨Z775,Z5167,Z775,Z775⟩,⟨(R u100 Z1848 100),Z6883,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2674 100),(R (R Z7442 u77 77) u89 89),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3874⟩,⟨⟨(R u21 Z1152 21),Z5796,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2029 u101 101),Z6999,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u113 Z2927 113),(R Z7533 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4190⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4506,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1420 32),(R Z6437 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2239,Z7143,Z2239,Z2239⟩,⟨Z3182,(R Z7715 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R Z559 u67 67),Z4811,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1600 96),(R Z6796 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),Z7359,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3575⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5231,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u100 Z1868 100),(R (R Z6932 u77 77) u82 82),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2769,(R Z7460 u77 77),Z2769,Z2769⟩,Z4006⟩,⟨⟨(R u32 Z1203 32),Z6062,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z7035,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z2984,(R Z7560 u82 82),Z2984,Z2984⟩,Z4240⟩⟩,⟨⟨⟨Z346,Z4610,Z346,Z346⟩,⟨(R u96 Z1458 96),Z6713,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),Z7169,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u127 Z3255 127),Z7739,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z622,Z5057,Z622,Z622⟩,⟨(R u32 Z1639 32),(R Z6816 u83 83),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2458 48),Z7393,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3684⟩,⟨⟨Z1015,Z5280,Z1015,Z1015⟩,⟨Z1950,(R Z6952 u82 82),Z1950,Z1950⟩,⟨(R u127 Z2815 127),(R Z7483 u77 77),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z4070⟩,⟨⟨(R u96 Z1242 96),Z6258,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2158 u10 10),(R Z7073 u77 77),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3029,(R Z7591 u83 83),Z3029,Z3029⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4392,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u74 Z1349 74),(R Z6342 u77 77),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2197,(R Z7097 u83 83),Z2197,Z2197⟩,⟨Z3093,(R Z7619 u83 83),Z3093,Z3093⟩⟩,⟨⟨Z392,Z4698,Z392,Z392⟩,⟨Z1519,Z6745,Z1519,Z1519⟩,⟨(R Z2344 u77 77),(R Z7314 u82 82),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3399,Z7785,Z3399,Z3399⟩⟩,⟨⟨Z738,Z5122,Z738,Z738⟩,⟨(R u100 Z1749 100),Z6864,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2518 113),(R (R Z7418 u77 77) u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3829⟩,⟨⟨Z1114,Z5534,Z1114,Z1114⟩,⟨Z2002,(R Z6986 u89 89),Z2002,Z2002⟩,⟨Z2873,(R (R Z7517 u82 82) u89 89),Z2873,Z2873⟩,Z4142⟩⟩,⟨⟨⟨Z261,Z4458,Z261,Z261⟩,⟨Z1383,(R Z6378 u82 82),Z1383,Z1383⟩,⟨Z2227,Z7128,Z2227,Z2227⟩,⟨Z3139,(R Z7695 u89 89),Z3139,Z3139⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4768,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1558 96),(R (R Z6782 u77 77) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),(R Z7343 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3464,Z7829,Z3464,Z3464⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5183,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 Z1853 100),(R Z6890 u89 89),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2718 113),(R Z7447 u77 77),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3878⟩,⟨⟨(R u21 Z1163 21),Z5883,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2039 48),Z7005,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2942 u89 89),(R Z7537 u82 82),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4202⟩⟩,⟨⟨⟨Z300,Z4530,Z300,Z300⟩,⟨(R u32 Z1430 32),(R Z6495 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z7155,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,(R Z7719 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R Z564 u67 67),Z4910,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z6801 u82 82),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2410 48),Z7364,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3593⟩,⟨⟨Z989,Z5247,Z989,Z989⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R Z6937 u77 77),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,⟨Z2776,(R Z7471 u77 77),Z2776,Z2776⟩,Z4026⟩,⟨⟨(R u32 Z1212 32),(R Z6110 u77 77),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7057 u89 89),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2993 u114 114),(R Z7566 u82 82),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4254⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4630,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u21 Z1474 21),Z6721,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2295,(R (R Z7294 u77 77) u83 83),Z2295,Z2295⟩,⟨(R (R u127 Z3260 127) u128 128),Z7753,(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5062,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1644 96),(R Z6832 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2468 48),(R (R (R Z7398 u77 77) u82 82) u83 83),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3716⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5289,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1967,(R Z6956 u82 82),Z1967,Z1967⟩,⟨(R u127 Z2827 127),(R Z7487 u77 77),(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z4086⟩,⟨⟨Z1255,Z6282,Z1255,Z1255⟩,⟨(R u74 Z2166 74),(R Z7078 u77 77),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3049 u115 115),(R Z7595 u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4406,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1362,(R (R Z6349 u82 82) u83 83),Z1362,Z1362⟩,⟨Z2203,(R Z7102 u83 83),Z2203,Z2203⟩,⟨(R Z3101 u128 128),(R Z7624 u83 83),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z405,Z4714,Z405,Z405⟩,⟨(R u32 Z1523 32),(R Z6765 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2348,(R Z7318 u82 82),Z2348,Z2348⟩,⟨Z3436,Z7790,Z3436,Z3436⟩⟩,⟨⟨Z748,Z5140,Z748,Z748⟩,⟨(R (R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51) u163 163),Z6868,(R (R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51) u163 163),(R (R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51) u163 163)⟩,⟨Z2628,(R (R Z7422 u77 77) u83 83),Z2628,Z2628⟩,Z3858⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5720,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2020,(R Z6990 u89 89),Z2020,Z2020⟩,⟨Z2882,(R Z7522 u82 82),Z2882,Z2882⟩,Z4158⟩⟩,⟨⟨⟨Z275,Z4482,Z275,Z275⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6410 u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2231,Z7133,Z2231,Z2231⟩,⟨Z3158,(R Z7700 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z519,Z4779,Z519,Z519⟩,⟨Z1572,(R Z6787 u77 77),Z1572,Z1572⟩,⟨(R u112 Z2386 112),(R Z7348 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3515,Z7847,Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5203,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 Z1858 100),Z6898,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2750,(R Z7451 u77 77),Z2750,Z2750⟩,Z3978⟩,⟨⟨Z1184,Z5957,Z1184,Z1184⟩,⟨(R u112 Z2058 112),Z7017,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,(R Z7548 u82 82),Z2962,Z2962⟩,Z4218⟩⟩,⟨⟨⟨Z320,Z4542,Z320,Z320⟩,⟨(R u96 Z1444 96),(R Z6529 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z7160,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3210 u128 128),(R Z7729 u89 89),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z590,Z4929,Z590,Z590⟩,⟨(R u32 Z1627 32),(R Z6805 u82 82),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2431 112),Z7378,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3615⟩,⟨⟨Z993,Z5256,Z993,Z993⟩,⟨Z1924,(R Z6942 u77 77),Z1924,Z1924⟩,⟨(R Z2783 u114 114),(R Z7475 u77 77),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4034⟩,⟨⟨(R u32 Z1219 32),Z6150,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2130,Z7062,Z2130,Z2130⟩,⟨(R Z2998 u114 114),(R (R Z7582 u83 83) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4270⟩⟩,⟨⟨⟨Z372,Z4650,Z372,Z372⟩,⟨(R u21 Z1481 21),Z6729,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u37 Z2306 37),(R Z7300 u77 77),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7762,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z692 u10 10),Z5068,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1649 96),(R Z6837 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),(R (R Z7404 u77 77) u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3733⟩,⟨⟨(R u21 Z1044 21),Z5298,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1971 u101 101),(R Z6961 u83 83),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2840,(R (R Z7492 u82 82) u83 83),Z2840,Z2840⟩,Z4100⟩,⟨⟨Z1307,(R (R Z6298 u77 77) u83 83),Z1307,Z1307⟩,⟨(R u74 Z2171 74),(R (R Z7082 u82 82) u83 83),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3056,(R Z7600 u83 83),Z3056,Z3056⟩,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4358,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1316,(R Z6310 u77 77),Z1316,Z1316⟩,⟨(R u74 Z2180 74),(R Z7089 u82 82),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3078,(R Z7612 u83 83),Z3078,Z3078⟩⟩,⟨⟨Z379,Z4666,Z379,Z379⟩,⟨(R u21 Z1486 21),(R Z6735 u83 83),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u37 Z2313 37),(R Z7305 u77 77),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3337,Z7776,Z3337,Z3337⟩⟩,⟨⟨(R u74 Z715 74),Z5083,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6844,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2481 112),(R (R Z7409 u77 77) u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3761⟩,⟨⟨(R u21 Z1096 21),Z5308,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1980 37),(R Z6967 u83 83),(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨Z2864,(R (R Z7498 u82 82) u83 83),Z2864,Z2864⟩,Z4114⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4434,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1373,(R Z6361 u82 82),Z1373,Z1373⟩,⟨Z2209,(R Z7119 u89 89),Z2209,Z2209⟩,⟨(R (R (R (R Z3126 u53 53) u57 57) u63 63) u189 189),(R Z7632 u83 83),(R (R (R (R Z3126 u53 53) u57 57) u63 63) u189 189),(R (R (R (R Z3126 u53 53) u57 57) u63 63) u189 189)⟩⟩,⟨⟨(R u74 Z497 74),Z4743,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1534 32),Z6772,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R Z7325 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3454,Z7796,Z3454,Z3454⟩⟩,⟨⟨(R Z772 u77 77),Z5145,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u100 Z1845 100),Z6877,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2671 100),(R (R Z7439 u77 77) u89 89),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3863⟩,⟨⟨Z1148,Z5743,Z1148,Z1148⟩,⟨(R Z2025 u101 101),Z6996,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2892 u128 128),(R Z7529 u82 82),(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z4174⟩⟩,⟨⟨⟨Z289,Z4494,Z289,Z289⟩,⟨(R u32 Z1414 32),(R Z6427 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2236,Z7140,Z2236,Z2236⟩,⟨Z3179,(R Z7712 u89 89),Z3179,Z3179⟩⟩,⟨⟨Z545,Z4804,Z545,Z545⟩,⟨(R u32 Z1578 32),(R Z6792 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2399,Z7353,Z2399,Z2399⟩,Z3564⟩,⟨⟨(R u2 Z900 2),Z5224,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u100 Z1865 100),Z6923,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2763,(R Z7457 u77 77),Z2763,Z2763⟩,Z3994⟩,⟨⟨(R Z1198 u85 85),(R Z6042 u77 77),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2070 112),Z7028,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7555 u82 82),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z4234⟩⟩,⟨⟨⟨Z335,Z4602,Z335,Z335⟩,⟨(R u96 Z1452 96),Z6665,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),Z7166,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u127 Z3252 127),Z7735,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z601,Z4996,Z601,Z601⟩,⟨(R u32 Z1633 32),(R Z6812 u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),Z7386,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3620⟩,⟨⟨Z1004,Z5264,Z1004,Z1004⟩,⟨(R u37 Z1932 37),(R (R Z6948 u82 82) u89 89),(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),(R Z7480 u77 77),(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183)⟩,Z4058⟩,⟨⟨(R u96 Z1236 96),(R Z6243 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,(R (R Z7069 u77 77) u83 83),Z2136,Z2136⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7587 u83 83) u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4378,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1329,(R Z6330 u77 77),Z1329,Z1329⟩,⟨Z2189,(R Z7093 u82 82),Z2189,Z2189⟩,⟨Z3087,(R Z7616 u83 83),Z3087,Z3087⟩⟩,⟨⟨Z386,Z4686,Z386,Z386⟩,⟨(R (R Z1516 u77 77) u85 85),Z6741,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2327,(R Z7310 u82 82),Z2327,Z2327⟩,⟨Z3394,Z7781,Z3394,Z3394⟩⟩,⟨⟨Z735,Z5100,Z735,Z735⟩,⟨Z1712,Z6852,Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R (R Z7414 u77 77) u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3826⟩,⟨⟨(R u21 Z1102 21),Z5455,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1991 37),(R Z6982 u89 89),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z2869,(R (R Z7513 u82 82) u89 89),Z2869,Z2869⟩,Z4130⟩⟩,⟨⟨⟨Z247,Z4450,Z247,Z247⟩,⟨Z1378,(R Z6366 u82 82),Z1378,Z1378⟩,⟨Z2223,(R Z7124 u89 89),Z2223,Z2223⟩,⟨(R u127 Z3133 127),(R Z7692 u89 89),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4757,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1548 96),Z6777,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R Z7329 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3460,Z7825,Z3460,Z3460⟩⟩,⟨⟨Z777,Z5172,Z777,Z777⟩,⟨(R u100 Z1850 100),(R Z6886 u77 77),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7443 u77 77) u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3875⟩,⟨⟨(R u21 Z1159 21),Z5838,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2030,Z7000,Z2030,Z2030⟩,⟨(R u113 Z2930 113),(R Z7534 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4194⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4518,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1424 32),(R Z6438 u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2240,Z7144,Z2240,Z2240⟩,⟨Z3184,(R Z7716 u89 89),Z3184,Z3184⟩⟩,⟨⟨(R Z560 u67 67),Z4854,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z6797 u82 82),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2405 48),Z7360,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3578⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5232,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u100 Z1869 100),(R (R Z6933 u77 77) u83 83),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2770,(R Z7468 u77 77),Z2770,Z2770⟩,Z4014⟩,⟨⟨(R u32 Z1206 32),Z6066,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2076 112),(R Z7053 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,(R Z7562 u82 82),Z2985,Z2985⟩,Z4242⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4614,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1463,(R Z6717 u82 82),Z1463,Z1463⟩,⟨(R u112 (R u100 Z2285 100) 112),Z7170,(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨(R u127 Z3256 127),Z7740,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z628,Z5058,Z628,Z628⟩,⟨(R u32 Z1640 32),(R Z6817 u83 83),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2461 48),Z7394,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3707⟩,⟨⟨Z1034,Z5281,Z1034,Z1034⟩,⟨Z1962,(R Z6953 u82 82),Z1962,Z1962⟩,⟨(R u127 Z2821 127),(R Z7484 u77 77),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z4074⟩,⟨⟨(R u96 Z1244 96),Z6270,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2159 u10 10),(R Z7075 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u127 Z3031 127),(R Z7592 u83 83),(R u127 Z3031 127),(R u127 Z3031 127)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4398,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u74 Z1352 74),(R Z6345 u77 77),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2199,(R Z7098 u83 83),Z2199,Z2199⟩,⟨Z3094,(R Z7620 u83 83),Z3094,Z3094⟩⟩,⟨⟨Z398,Z4700,Z398,Z398⟩,⟨(R u32 Z1520 32),Z6746,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7315 u82 82),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3432,Z7786,Z3432,Z3432⟩⟩,⟨⟨Z739,Z5127,Z739,Z739⟩,⟨(R (R Z1763 u66 66) u114 114),Z6865,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u113 Z2519 113),(R (R Z7419 u77 77) u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3830⟩,⟨⟨Z1137,Z5537,Z1137,Z1137⟩,⟨Z2009,(R Z6987 u89 89),Z2009,Z2009⟩,⟨Z2876,(R (R Z7518 u82 82) u89 89),Z2876,Z2876⟩,Z4146⟩⟩,⟨⟨⟨Z262,Z4462,Z262,Z262⟩,⟨Z1385,(R Z6386 u82 82),Z1385,Z1385⟩,⟨Z2228,Z7130,Z2228,Z2228⟩,⟨(R u127 Z3145 127),(R Z7696 u89 89),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4770,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1559 96),(R Z6783 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R Z7344 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3465,Z7834,Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5184,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u100 Z1854 100),Z6895,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2734,(R Z7448 u77 77),Z2734,Z2734⟩,Z3879⟩,⟨⟨(R u21 Z1164 21),(R Z5895 u77 77),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2044 48),Z7006,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,(R Z7538 u82 82),Z2946,Z2946⟩,Z4206⟩⟩,⟨⟨⟨Z308,Z4534,Z308,Z308⟩,⟨(R u32 Z1431 32),(R Z6497 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z7156,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3201,(R Z7721 u89 89),Z3201,Z3201⟩⟩,⟨⟨Z565,Z4916,Z565,Z565⟩,⟨(R u96 Z1606 96),(R Z6802 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),Z7368,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3595⟩,⟨⟨Z990,Z5252,Z990,Z990⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R Z6939 u77 77),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2780,(R Z7472 u77 77),Z2780,Z2780⟩,Z4028⟩,⟨⟨(R u32 Z1215 32),(R Z6111 u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7058,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2994 u114 114),(R (R Z7578 u83 83) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4258⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4634,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1476,Z6722,Z1476,Z1476⟩,⟨(R u37 Z2300 37),(R (R Z7296 u77 77) u89 89),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R (R u127 Z3261 127) u128 128),Z7755,(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨Z671,Z5064,Z671,Z671⟩,⟨(R u96 Z1645 96),(R Z6833 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3718⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5290,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1968,(R Z6957 u82 82),Z1968,Z1968⟩,⟨(R u127 Z2828 127),(R Z7488 u77 77),(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z4090⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6290,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2167,(R Z7079 u77 77),Z2167,Z2167⟩,⟨Z3052,(R Z7596 u83 83),Z3052,Z3052⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨Z158,Z4410,Z158,Z158⟩,⟨Z1363,(R (R Z6350 u82 82) u83 83),Z1363,Z1363⟩,⟨Z2204,(R Z7103 u83 83),Z2204,Z2204⟩,⟨(R Z3103 u128 128),(R Z7625 u83 83),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4722,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1530 32),(R Z6766 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),(R Z7319 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3437,Z7792,Z3437,Z3437⟩⟩,⟨⟨Z749,Z5141,Z749,Z749⟩,⟨(R (R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51) u163 163),Z6870,(R (R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51) u163 163),(R (R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51) u163 163)⟩,⟨Z2646,(R (R Z7434 u77 77) u89 89),Z2646,Z2646⟩,Z3859⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5727,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2021,(R Z6991 u89 89),Z2021,Z2021⟩,⟨Z2885,(R Z7524 u82 82),Z2885,Z2885⟩,Z4162⟩⟩,⟨⟨⟨Z282,Z4484,Z282,Z282⟩,⟨(R Z1409 u89 89),(R Z6413 u83 83),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2232,Z7134,Z2232,Z2232⟩,⟨Z3163,(R Z7701 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z522,Z4780,Z522,Z522⟩,⟨(R u32 Z1573 32),(R Z6788 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),(R Z7349 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3536,Z7851,Z3536,Z3536⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5211,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1859 100),Z6899,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2754,(R Z7452 u77 77),Z2754,Z2754⟩,Z3982⟩,⟨⟨Z1194,(R Z5970 u77 77),Z1194,Z1194⟩,⟨(R u112 (R u100 Z2061 100) 112),Z7018,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z2965,(R Z7549 u82 82),Z2965,Z2965⟩,Z4222⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4546,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1445 96),Z6533,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),Z7161,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3248 127),(R Z7730 u89 89),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z591 u10 10),Z4932,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1628 32),(R (R Z6807 u83 83) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2432 112),Z7379,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3616⟩,⟨⟨Z995,Z5259,Z995,Z995⟩,⟨(R u37 Z1925 37),(R Z6943 u77 77),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R Z2785 u114 114),(R Z7476 u77 77),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z4038⟩,⟨⟨(R u32 Z1221 32),Z6158,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2131,Z7064,Z2131,Z2131⟩,⟨Z2999,(R (R Z7583 u83 83) u89 89),Z2999,Z2999⟩,Z4278⟩⟩,⟨⟨⟨Z374,Z4654,Z374,Z374⟩,⟨Z1482,Z6730,Z1482,Z1482⟩,⟨Z2307,(R Z7301 u77 77),Z2307,Z2307⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7764,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z694 u10 10),Z5069,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1650 96),(R Z6838 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),(R (R Z7405 u77 77) u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3741⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5303,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1972 u101 101),(R Z6962 u83 83),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2841,(R (R Z7494 u82 82) u83 83),Z2841,Z2841⟩,Z4102⟩,⟨⟨Z1309,(R (R Z6299 u77 77) u83 83),Z1309,Z1309⟩,⟨(R u74 Z2172 74),(R (R Z7084 u82 82) u89 89),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3060,(R Z7601 u83 83),Z3060,Z3060⟩,Z4346⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33400 ok33400)
