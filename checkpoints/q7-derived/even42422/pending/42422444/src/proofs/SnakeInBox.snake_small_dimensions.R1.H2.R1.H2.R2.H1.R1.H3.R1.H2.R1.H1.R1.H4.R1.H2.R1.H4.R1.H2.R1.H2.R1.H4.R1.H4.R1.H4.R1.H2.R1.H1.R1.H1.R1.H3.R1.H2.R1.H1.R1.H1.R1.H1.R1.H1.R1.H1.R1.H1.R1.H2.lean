import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31110 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 963872585778118714) (lf 1589410) (lf 1589410)) (node (lf 1515577) (lf 8855337970971087274030) (lf 1515577) (lf 1515577)) (node (lf 778321) (lf 1107963581577871374) (lf 778321) (lf 778321)) (node (lf 3490145) (lf 1108016358136594468) (lf 3490145) (lf 3490145))) (node (node (lf 96766755192968) (lf 5756068777307456864272) (lf 96766755192968) (lf 96766755192968)) (node (lf 4228341791) (lf 8657616934) (lf 4228341791) (lf 4228341791)) (node (lf 1675407239156768820) (lf 1107966880112754708) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 878304191582781456) (lf 1098993765584617514) (lf 878304191582781456) (lf 878304191582781456))) (node (node (lf 86440483642843358226989070) (lf 6715389545532692463640) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 50033081294923) (lf 1044909887320260616) (lf 50033081294923) (lf 50033081294923)) (node (lf 139105067245757) (lf 134148203528214) (lf 139105067245757) (lf 139105067245757)) (lf 1116982328255512604)) (node (node (lf 104465417232526) (lf 7527109338470707314718) (lf 104465417232526) (lf 104465417232526)) (node (lf 16443416773) (lf 693631311784656908) (lf 16443416773) (lf 16443416773)) (node (lf 3326247) (lf 945840589646413850) (lf 3326247) (lf 3326247)) (lf 954857689941966892))) (node (node (node (lf 40134926082057) (lf 981894680869027912) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416622745) (lf 9298113886230101524552) (lf 12416622745) (lf 12416622745)) (node (lf 136355549880488) (lf 1071934784022298638) (lf 136355549880488) (lf 136355549880488)) (node (lf 3482023) (lf 137447141163046) (lf 3482023) (lf 3482023))) (node (node (lf 30238650343447) (lf 6346391609265000529936) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325167) (lf 630578717172793352) (lf 17114325167) (lf 17114325167)) (node (lf 69826975031351) (lf 1107966880112853012) (lf 69826975031351) (lf 69826975031351)) (node (lf 878288798956634136) (lf 135247849635890) (lf 878288798956634136) (lf 878288798956634136))) (node (node (lf 160532187643941) (lf 8855337958876459368472) (lf 160532187643941) (lf 160532187643941)) (node (lf 13758931085) (lf 1044909887320309768) (lf 13758931085) (lf 13758931085)) (node (lf 1148555360443678910) (lf 127550328553494) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 927831144039825438)) (node (node (lf 11879702697) (lf 6715425583125804515368) (lf 11879702697) (lf 11879702697)) (node (lf 1761481) (lf 1098955282677547020) (lf 1761481) (lf 1761481)) (node (lf 3391797) (lf 9224281848650087874586) (lf 3391797) (lf 3391797)) (lf 954858789453594670))) (node (node (node (lf 112710479126669) (lf 1144026468625399884) (lf 112710479126669) (lf 112710479126669)) (node (lf 94905178124558541550600218) (lf 693632416597884942) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16913105068) (lf 81366679207956) (lf 16913105068) (lf 16913105068)) (node (lf 3187075) (lf 1071967769371164710) (lf 3187075) (lf 3187075))) (node (node (lf 12416393353) (lf 6715389541134645952528) (lf 12416393353) (lf 12416393353)) (node (lf 104466222612656) (lf 9224011622776840503304) (lf 104466222612656) (lf 104466222612656)) (node (lf 13872528070710125199416) (lf 9003056024455457079316) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 918841536568459288) (lf 945863679390826564) (lf 918841536568459288) (lf 918841536568459288))) (node (node (lf 128104984289417) (lf 9297915703657241051164) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465229) (lf 8560199052099731406856) (lf 5436465229) (lf 5436465229)) (node (lf 3244301) (lf 945866977925742614) (lf 3244301) (lf 3244301)) (lf 878296496611885096)) (node (node (lf 31339638579237) (lf 7896125290236420390952) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626072629275) (lf 882783596853772302) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293509) (lf 115454224187428) (lf 3293509) (lf 3293509)) (lf 900827139937992756))) (node (node (node (lf 95668115996815) (lf 1144030866671910996) (lf 95668115996815) (lf 95668115996815)) (node (lf 8389107757) (lf 2416189462) (lf 8389107757) (lf 8389107757)) (node (lf 139654017433774) (lf 81367216193556) (lf 139654017433774) (lf 139654017433774)) (node (lf 3473791) (lf 127550328553514) (lf 3473791) (lf 3473791))) (node (node (lf 1286173) (lf 7822122132363240767512) (lf 1286173) (lf 1286173)) (node (lf 5839118407) (lf 74771488489480) (lf 5839118407) (lf 5839118407)) (node (lf 140204713140443) (lf 3355738134) (lf 140204713140443) (lf 140204713140443)) (node (lf 774708756574732316) (lf 1108013059601662022) (lf 774708756574732316) (lf 774708756574732316))) (node (node (lf 11879686285) (lf 6715371534432717832222) (lf 11879686285) (lf 11879686285)) (node (lf 117661972979906) (lf 8781289767206029213708) (lf 117661972979906) (lf 117661972979906)) (node (lf 3375389) (lf 84665751076890) (lf 3375389) (lf 3375389)) (lf 963862690173468712)) (node (node (lf 134153036538004) (lf 7822230229749414133804) (lf 134153036538004) (lf 134153036538004)) (node (lf 8389369941) (lf 78067876003854) (lf 8389369941) (lf 8389369941)) (node (lf 3162451) (lf 1071964470836232228) (lf 3162451) (lf 3162451)) (lf 918834390481076278)))) (node (node (node (node (lf 581641) (lf 1080966176089964602) (lf 581641) (lf 581641)) (node (lf 8120639543) (lf 7527091336166825705524) (lf 8120639543) (lf 8120639543)) (node (lf 1597603) (lf 909805195020812302) (lf 1597603) (lf 1597603)) (node (lf 3195235) (lf 3355787302) (lf 3195235) (lf 3195235))) (node (node (lf 46731190542357) (lf 6420151563962208682000) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 107756837699617) (lf 8523341879) (lf 8523341879)) (node (lf 139104933028021) (lf 909808493555695636) (lf 139104933028021) (lf 139104933028021)) (node (lf 918841536031588368) (lf 1108019656671526954) (lf 918841536031588368) (lf 918841536031588368))) (node (node (lf 86441664369572614550765582) (lf 7527055291976643887128) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 120410416455883) (lf 1125974681820889096) (lf 120410416455883) (lf 120410416455883)) (node (lf 2089087) (lf 107756703268886) (lf 2089087) (lf 2089087)) (lf 878294296917508126)) (node (node (lf 1450033) (lf 7896107270340352737310) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 1107962482066227212) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260715) (lf 84667093368858) (lf 3260715) (lf 3260715)) (lf 981891932693938220))) (node (node (node (lf 92369178460297) (lf 1135017068199903304) (lf 92369178460297) (lf 92369178460297)) (node (lf 16711622809) (lf 9298113888429124780108) (lf 16711622809) (lf 16711622809)) (node (lf 7449960523) (lf 8781596013080202592270) (lf 7449960523) (lf 7449960523)) (node (lf 3277173) (lf 1044942872669356070) (lf 3277173) (lf 3277173))) (node (node (lf 3691241495) (lf 7526983229984559317008) (lf 3691241495) (lf 3691241495)) (node (lf 516129) (lf 639585915353808904) (lf 516129) (lf 516129)) (node (lf 140204444672215) (lf 8560172037099036901396) (lf 140204444672215) (lf 140204444672215)) (node (lf 878296495538143256) (lf 1071972167417741362) (lf 878296495538143256) (lf 878296495538143256))) (node (node (lf 3691323431) (lf 8855364980474223640600) (lf 3691323431) (lf 3691323431)) (node (lf 61028197556295) (lf 74771488718856) (lf 61028197556295) (lf 61028197556295)) (node (lf 1056895) (lf 137447141163030) (lf 1056895) (lf 1056895)) (lf 963859941058854942)) (node (node (lf 11879686289) (lf 7896017203845363302440) (lf 11879686289) (lf 11879686289)) (node (lf 2040021) (lf 666610811652964366) (lf 2040021) (lf 2040021)) (node (lf 3359035) (lf 9003083049351756234778) (lf 3359035) (lf 3359035)) (lf 981880387217866798))) (node (node (node (lf 112160656195725) (lf 1080977171206242382) (lf 112160656195725) (lf 112160656195725)) (node (lf 137451705696443) (lf 78073982959630) (lf 137451705696443) (lf 137451705696443)) (node (lf 62129856700463) (lf 909808493555531796) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342715) (lf 1108000964973576230) (lf 3342715) (lf 3342715))) (node (node (lf 50029859676187) (lf 7822203192758487072784) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 666607514997129224) (lf 1613893) (lf 1613893)) (node (lf 16712130745) (lf 9076897043945958047764) (lf 16712130745) (lf 16712130745)) (node (lf 963859940656201752) (lf 9224281871739832057924) (lf 963859940656201752) (lf 963859940656201752))) (node (node (lf 127555161366664) (lf 7822320292945868685340) (lf 127555161366664) (lf 127555161366664)) (node (lf 5436448841) (lf 9003056017858387312648) (lf 5436448841) (lf 5436448841)) (node (lf 3457297) (lf 1098993765584617494) (lf 3457297) (lf 3457297)) (lf 878300894658461736)) (node (node (lf 29140480991253) (lf 7896161319033439420456) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407855771) (lf 1071934784021905422) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490121) (lf 135247849406500) (lf 3490121) (lf 3490121)) (lf 954862087988478004))) (node (node (node (lf 1187857) (lf 1117010366271782998) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 107760797122582) (lf 12685107357) (lf 12685107357)) (node (lf 111225898279995991730552880) (lf 945837291111481364) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 878285499884830736) (lf 107756837699626) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 85837127663781805736280076) (lf 6641539518842936737816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 1071931485487022088) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654890217690) (lf 127550328438806) (lf 139654890217690) (lf 139654890217690)) (node (lf 878300893853155356) (lf 1108019656671526982) (lf 878300893853155356) (lf 878300893853155356))) (node (node (lf 26941189349415) (lf 6641611579735509680158) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995624981) (lf 666609713215078412) (lf 51132995624981) (lf 51132995624981)) (node (lf 3490077) (lf 1098962979258662938) (lf 3490077) (lf 3490077)) (lf 1116985077504344104)) (node (node (lf 34638307680295) (lf 7527091331768779194412) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369885) (lf 1044913185855143950) (lf 8389369885) (lf 8389369885)) (node (lf 3293523) (lf 130849266253860) (lf 3293523) (lf 3293523)) (lf 963870386754863158)))) (node (node (node (node (lf 319511) (lf 1144016570873266234) (lf 319511) (lf 319511)) (node (lf 3825541145) (lf 9298113875234985246772) (lf 3825541145) (lf 3825541145)) (node (lf 66528037642281) (lf 1098956382188945422) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342691) (lf 107756703334438) (lf 3342691) (lf 3342691))) (node (node (lf 1243039680132481045) (lf 7379382255796850196496) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325111) (lf 127550328717345) (lf 12819325111) (lf 12819325111)) (node (lf 138555110105268) (lf 1107966880112787476) (lf 138555110105268) (lf 138555110105268)) (node (lf 963859940119330832) (lf 1044942872669356082) (lf 963859940119330832) (lf 963859940119330832))) (node (node (lf 12751986842) (lf 7896017195049270280216) (lf 12751986842) (lf 12751986842)) (node (lf 1679437) (lf 909801896485896200) (lf 1679437) (lf 1679437)) (node (lf 115457138711704186634616894) (lf 130849266024470) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 810737553727979550)) (node (node (lf 7583703087) (lf 7822194198753371848744) (lf 7583703087) (lf 7583703087)) (node (lf 47834326425623) (lf 1107962482066243596) (lf 47834326425623) (lf 47834326425623)) (node (lf 3457327) (lf 1107970178647736346) (lf 3457327) (lf 3457327)) (lf 1144008874291871788))) (node (node (node (lf 900812294652559497) (lf 954875284275494988) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 33539064487963) (lf 9298239993616737894484) (lf 33539064487963) (lf 33539064487963)) (node (lf 7181262891) (lf 8781695092272004923406) (lf 7181262891) (lf 7181262891)) (node (lf 3252619) (lf 111055641034790) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 6641584550441164013584) (lf 1253401) (lf 1253401)) (node (lf 1056817) (lf 639585917232857096) (lf 1056817) (lf 1056817)) (node (lf 139654621749462) (lf 909808493555925012) (lf 139654621749462) (lf 139654621749462)) (node (lf 878300893584719896) (lf 1099005860212703282) (lf 878300893584719896) (lf 878300893584719896))) (node (node (lf 26940786663461) (lf 8855401009271242670104) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929465358) (lf 1098953083654127624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 3187075) (lf 1098986069003108374) (lf 3187075) (lf 3187075)) (lf 1080953531370700830)) (node (node (lf 16174686353) (lf 7896026211044618059816) (lf 16174686353) (lf 16174686353)) (node (lf 2039961) (lf 7748299121773691174926) (lf 2039961) (lf 2039961)) (node (lf 3375425) (lf 4697931812) (lf 3375425) (lf 3375425)) (lf 1116988376039227438))) (node (node (node (lf 25840603766799) (lf 963886879429279828) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124085) (lf 1071934785297694734) (lf 4094124085) (lf 4094124085)) (node (lf 13503584176538449985582) (lf 1107966880112623636) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3441021) (lf 1099009158747635750) (lf 3441021) (lf 3441021))) (node (node (lf 102815008792731) (lf 7600959357463881646096) (lf 102815008792731) (lf 102815008792731)) (node (lf 178126521466949) (lf 8781316786604770230280) (lf 178126521466949) (lf 178126521466949)) (node (lf 1121531563521933496) (lf 84665750994966) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 1116982327987077144) (lf 9003083072441500418116) (lf 1116982327987077144) (lf 1116982327987077144))) (node (node (lf 58827026571307) (lf 7822338307344378200092) (lf 58827026571307) (lf 58827026571307)) (node (lf 7583965201) (lf 9076897037348888281096) (lf 7583965201) (lf 7583965201)) (node (lf 3326229) (lf 1108013059601661974) (lf 3326229) (lf 3326229)) (lf 878304193193394216)) (node (node (lf 64324987297813) (lf 9298122875837170237480) (lf 64324987297813) (lf 64324987297813)) (node (lf 137453652033690) (lf 693632410490978318) (lf 137453652033690) (lf 137453652033690)) (node (lf 3293515) (lf 111055640870948) (lf 3293515) (lf 3293515)) (lf 981883685752750132))) (node (node (node (lf 82209907429036952849055752) (lf 1144031966183538774) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091061) (lf 3355738145) (lf 16980091061) (lf 16980091061)) (node (lf 132507192074417) (lf 1125981278890655764) (lf 132507192074417) (lf 132507192074417)) (node (lf 756694357259911184) (lf 1098986069003108394) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 103914386186381) (lf 6641584554839210524696) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729796874249) (lf 8559982879317617229832) (lf 57729796874249) (lf 57729796874249)) (node (lf 2072701) (lf 2818883606) (lf 2072701) (lf 2072701)) (node (lf 918823944650850332) (lf 9076843034835289964626) (lf 918823944650850332) (lf 918823944650850332))) (node (node (lf 61026049810471) (lf 6715425577628246376478) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 8781316788803793485836) (lf 64327135043605) (lf 64327135043605)) (node (lf 3473695) (lf 84667093270554) (lf 3473695) (lf 3473695)) (lf 810742501865848876)) (node (node (lf 65425170161703) (lf 9298276000423524368428) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376087583) (lf 78068681326606) (lf 6376087583) (lf 6376087583)) (node (lf 3359063) (lf 1126010965704917028) (lf 3359063) (lf 3359063)) (lf 1116992774085738550)))) (node (node (node (node (lf 4899151881) (lf 954873083104755784) (lf 4899151881) (lf 4899151881)) (node (lf 12416639145) (lf 7822347338732888768584) (lf 12416639145) (lf 12416639145)) (node (lf 136905372803273) (lf 1071934784022134798) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309935) (lf 127550328553510) (lf 3309935) (lf 3309935))) (node (node (lf 98966516727957) (lf 7895891089861657165840) (lf 98966516727957) (lf 98966516727957)) (node (lf 12819292335) (lf 1098993765584617505) (lf 12819292335) (lf 12819292335)) (node (lf 2023543) (lf 945837291111596052) (lf 2023543) (lf 2023543)) (node (lf 1144003925214478352) (lf 115454224416818) (lf 1144003925214478352) (lf 1144003925214478352))) (node (node (lf 270361) (lf 7527172385566955733016) (lf 270361) (lf 270361)) (node (lf 12249052440094493409292) (lf 1098953083654029320) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140204578889919) (lf 107756703334422) (lf 140204578889919) (lf 140204578889919)) (lf 878304192522305566)) (node (node (lf 3288670225) (lf 7527055300772736909352) (lf 3288670225) (lf 3288670225)) (node (lf 12618104422856248573974) (lf 1107962482066341900) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227955) (lf 9224254827052323602458) (lf 3227955) (lf 3227955)) (lf 900815593925050414))) (node (node (node (lf 42334217707533) (lf 1080976071694614604) (lf 42334217707533) (lf 42334217707533)) (node (lf 67623924949035) (lf 1044909887320236040) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980222125) (lf 9076897040647423164430) (lf 16980222125) (lf 16980222125)) (node (lf 3449251) (lf 134148203790374) (lf 3449251) (lf 3449251))) (node (node (lf 10330428900450345582600) (lf 7822176171160722800656) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564849) (lf 8559928836122088685576) (lf 1564849) (lf 1564849)) (node (lf 2039929) (lf 8781596016378737475604) (lf 2039929) (lf 2039929)) (node (lf 878304192119652376) (lf 1108019656671526962) (lf 878304192119652376) (lf 878304192119652376))) (node (node (lf 57727112241161) (lf 7379454319987958022172) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893189774) (lf 8781532959386884407304) (lf 13893189774) (lf 13893189774)) (node (lf 3449251) (lf 127550328717334) (lf 3449251) (lf 3449251)) (lf 1135014319085289502)) (node (node (lf 168228903354419) (lf 7896107275837910876200) (lf 168228903354419) (lf 168228903354419)) (node (lf 51133398212635) (lf 78067741671438) (lf 51133398212635) (lf 51133398212635)) (node (lf 3506497) (lf 134148203528228) (lf 3506497) (lf 3506497)) (lf 819754099167117364))) (node (node (node (lf 96217938927759) (lf 1080980469741125716) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094074925) (lf 945837291111456788) (lf 4094074925) (lf 4094074925)) (node (lf 140203773255855) (lf 693635711173345300) (lf 140203773255855) (lf 140203773255855)) (node (lf 3359103) (lf 1126035154961088550) (lf 3359103) (lf 3359103))) (node (node (lf 102265185861787) (lf 9371846788543219826704) (lf 102265185861787) (lf 102265185861787)) (node (lf 116561924366530) (lf 74769341005832) (lf 116561924366530) (lf 116561924366530)) (node (lf 69827243499579) (lf 1107970178647539734) (lf 69827243499579) (lf 69827243499579)) (node (lf 734173611149213724) (lf 1044950569250865222) (lf 734173611149213724) (lf 734173611149213724))) (node (node (lf 1417261) (lf 9298113862040845713436) (lf 1417261) (lf 1417261)) (node (lf 185823237144659) (lf 639588115316588556) (lf 185823237144659) (lf 185823237144659)) (node (lf 3473689) (lf 1108019656671526934) (lf 3473689) (lf 3473689)) (lf 918841537642201128)) (node (node (lf 134702859460757) (lf 7379481350381815316524) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241869901) (lf 7453178238191565750286) (lf 6241869901) (lf 6241869901)) (node (lf 3359055) (lf 137447141163044) (lf 3359055) (lf 3359055)) (lf 1144013272338382900))) (node (node (node (lf 97316510998665) (lf 1144046257687216240) (lf 97316510998665) (lf 97316510998665)) (node (lf 9298010295745849426076) (lf 137447141048353) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68727597867093) (lf 945837291111497748) (lf 68727597867093) (lf 68727597867093)) (node (lf 878297594512916496) (lf 137447141326890) (lf 878297594512916496) (lf 878297594512916496))) (node (node (lf 103364630364300) (lf 7600815246673852039192) (lf 103364630364300) (lf 103364630364300)) (node (lf 13490495625) (lf 882780298319003656) (lf 13490495625) (lf 13490495625)) (node (lf 114852675792889672658288700) (lf 111055640772630) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 963859940924637212) (lf 9003083092232709718120) (lf 963859940924637212) (lf 963859940924637212))) (node (node (lf 91277957943850287122169870) (lf 7896017198347805163550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916741) (lf 882782497342144524) (lf 14295916741) (lf 14295916741)) (node (lf 3227941) (lf 1107970178647638042) (lf 3227941) (lf 3227941)) (lf 900827139401121836)) (node (node (lf 12752191671) (lf 7379517380278345973806) (lf 12752191671) (lf 12752191671)) (node (lf 8523604047) (lf 945833992576614414) (lf 8523604047) (lf 8523604047)) (node (lf 3375457) (lf 1126015363751493668) (lf 3375457) (lf 3375457)) (lf 900827140340645946))))) (node (node (node (node (node (lf 122889) (lf 963877535123947578) (lf 122889) (lf 122889)) (node (lf 3825655861) (lf 9371846805035894243374) (lf 3825655861) (lf 3825655861)) (node (lf 761889) (lf 1125977980355788814) (lf 761889) (lf 761889)) (node (lf 3514795) (lf 1108019656671526948) (lf 3514795) (lf 3514795))) (node (node (lf 96766755176584) (lf 5829855753602429288464) (lf 96766755176584) (lf 96766755176584)) (node (lf 8523341883) (lf 127550328455201) (lf 8523341883) (lf 8523341883)) (node (lf 1675405039931916340) (lf 1125981278890672148) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 900809545336029200) (lf 1126015363751493674) (lf 900809545336029200) (lf 900809545336029200))) (node (node (lf 86441664234464075638292494) (lf 7379472332187444281368) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1486246156383649867) (lf 1071931485487136776) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16980598973) (lf 135247849373718) (lf 16980598973) (lf 16980598973)) (lf 1134996726765027356)) (node (node (lf 130854635831471) (lf 7822257243650597011486) (lf 130854635831471) (lf 130854635831471)) (node (lf 14295802005) (lf 9076491715581447454732) (lf 14295802005) (lf 14295802005)) (node (lf 3424553) (lf 1071941381091835930) (lf 3424553) (lf 3424553)) (lf 954870334929666092))) (node (node (node (lf 92919001391241) (lf 981894683016511560) (lf 92919001391241) (lf 92919001391241)) (node (lf 16711622837) (lf 9371900862525073948744) (lf 16711622837) (lf 16711622837)) (node (lf 131957033337000) (lf 1107963581578133518) (lf 131957033337000) (lf 131957033337000)) (node (lf 3506545) (lf 107756837699622) (lf 3506545) (lf 3506545))) (node (node (lf 47830836387863) (lf 6420178585559972954128) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325151) (lf 630578717978099720) (lf 17114325151) (lf 17114325151)) (node (lf 1684415537923154006) (lf 1125981278890770452) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 756694357796782104) (lf 137447141326898) (lf 756694357796782104) (lf 756694357796782104))) (node (node (lf 160532187676709) (lf 9298059816646293913624) (lf 160532187676709) (lf 160532187676709)) (node (lf 112713499443340) (lf 1098953083654062088) (lf 112713499443340) (lf 112713499443340)) (node (lf 140204511772862) (lf 130849266090006) (lf 140204511772862) (lf 140204511772862)) (lf 927848736225869854)) (node (node (lf 11879702673) (lf 7379508369780556333096) (lf 11879702673) (lf 11879702673)) (node (lf 2040023) (lf 9076842996352382992396) (lf 2040023) (lf 2040023)) (node (lf 3424565) (lf 9002956948562189631514) (lf 3424565) (lf 3424565)) (lf 954870335063883822))) (node (node (node (lf 112711552868493) (lf 954876381639639118) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001394393243) (lf 78067741761550) (lf 138001394393243) (lf 138001394393243)) (node (lf 1957999) (lf 81367216078868) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 1126010965704917030) (lf 3219847) (lf 3219847))) (node (node (lf 101165338624136) (lf 7379472327789397770256) (lf 101165338624136) (lf 101165338624136)) (node (lf 1614019) (lf 666607513118081032) (lf 1614019) (lf 1614019)) (node (lf 136905775554793) (lf 9076843000750429503508) (lf 136905775554793) (lf 136905775554793)) (node (lf 927831143637172248) (lf 1071964470836248644) (lf 927831143637172248) (lf 927831143637172248))) (node (node (lf 128105521160329) (lf 6862999529118679597084) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465225) (lf 8560235080896750436360) (lf 5436465225) (lf 5436465225)) (node (lf 3375377) (lf 1098989367538040854) (lf 3375377) (lf 3375377)) (lf 783718705078321192)) (node (node (lf 33538661834789) (lf 9371864816135868874792) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357895706) (lf 78070023372814) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3342661) (lf 127550328487972) (lf 3342661) (lf 3342661)) (lf 918833290969448500))) (node (node (node (lf 113260302041231) (lf 981902377450422358) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107741) (lf 2550407190) (lf 8389107741) (lf 8389107741)) (node (lf 1974385) (lf 882786895388770324) (lf 1974385) (lf 1974385)) (node (lf 3506559) (lf 130849266090026) (lf 3506559) (lf 3506559))) (node (node (lf 15944730714125) (lf 6198817661073102192664) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 909801896485765128) (lf 1646665) (lf 1646665)) (node (lf 140204713140411) (lf 4697915414) (lf 140204713140411) (lf 140204713140411)) (node (lf 783715955829489692) (lf 1099009158747635782) (lf 783715955829489692) (lf 783715955829489692))) (node (node (lf 12684992653) (lf 7379454321087469649950) (lf 12684992653) (lf 12684992653)) (node (lf 119860996235458) (lf 9002650696090946486284) (lf 119860996235458) (lf 119860996235458)) (node (lf 3391773) (lf 909811792090529818) (lf 3391773) (lf 3391773)) (lf 963877533915988008)) (node (node (lf 1499191) (lf 9150395803058917769260) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 78068144439310) (lf 6241820701) (lf 6241820701)) (node (lf 3195219) (lf 1098986069003108388) (lf 3195219) (lf 3195219)) (lf 927841589735833654)))) (node (node (node (node (lf 188431) (lf 1080971125435793466) (lf 188431) (lf 188431)) (node (lf 3825639465) (lf 7822239241346715402292) (lf 3825639465) (lf 3825639465)) (node (lf 1589410) (lf 945833992576647182) (lf 1589410) (lf 1589410)) (node (lf 3228003) (lf 107756703268902) (lf 3228003) (lf 3228003))) (node (node (lf 46732801155093) (lf 6641512492847125954576) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243487) (lf 945863679390810145) (lf 4228243487) (lf 4228243487)) (node (lf 136905641074869) (lf 945837291111530516) (lf 136905641074869) (lf 136905641074869)) (node (lf 927831143100301328) (lf 1126035154961088554) (lf 927831143100301328) (lf 927831143100301328))) (node (node (lf 105014032031887) (lf 7822203197156533583896) (lf 105014032031887) (lf 105014032031887)) (node (lf 113263389532354) (lf 74770146443272) (lf 113263389532354) (lf 113263389532354)) (node (lf 69827243729007) (lf 4697964566) (lf 69827243729007) (lf 69827243729007)) (lf 774708756708950046)) (node (node (lf 3288719405) (lf 8855337962174994251806) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 76969169698828) (lf 1761367) (lf 1761367)) (node (lf 3309867) (lf 945840589646479386) (lf 3309867) (lf 3309867)) (lf 1080958479508570156))) (node (node (node (lf 109961364504713) (lf 1144024267454660680) (lf 109961364504713) (lf 109961364504713)) (node (lf 9150418326558640242840) (lf 8855392031758801862734) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 7449960491) (lf 9002956941965119864846) (lf 7449960491) (lf 7449960491)) (node (lf 3309941) (lf 1071964470836232230) (lf 3309941) (lf 3309941))) (node (node (lf 5838725143) (lf 7822131135164449013776) (lf 5838725143) (lf 5838725143)) (node (lf 499745) (lf 639585916293333000) (lf 499745) (lf 499745)) (node (lf 140204444672183) (lf 8781532965983954173972) (lf 140204444672183) (lf 140204444672183)) (node (lf 783715955561054232) (lf 1098993765584617522) (lf 783715955561054232) (lf 783715955561054232))) (node (node (lf 3691372583) (lf 7896161310237346398232) (lf 3691372583) (lf 3691372583)) (node (lf 43435743043599) (lf 909801896485994504) (lf 43435743043599) (lf 43435743043599)) (node (lf 1056893) (lf 107756837699606) (lf 1056893) (lf 1056893)) (lf 963877533244899358)) (node (node (lf 16174686381) (lf 7379517376979811090472) (lf 16174686381) (lf 16174686381)) (node (lf 1745049) (lf 666610812592488462) (lf 1745049) (lf 1745049)) (node (lf 3391803) (lf 9076870025646728658970) (lf 3391803) (lf 3391803)) (lf 981891932828155950))) (node (node (node (lf 112161729937549) (lf 1117005968225271886) (lf 112161729937549) (lf 112161729937549)) (node (lf 137451571470490) (lf 78073983025166) (lf 137451571470490) (lf 137451571470490)) (node (lf 61030076637231) (lf 945837291111366676) (lf 61030076637231) (lf 61030076637231)) (node (lf 3375485) (lf 1126015363751493670) (lf 3375485) (lf 3375485))) (node (node (lf 50031738724379) (lf 6715425569931664982032) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 7231790284410349322248) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712114409) (lf 9224470996535902896148) (lf 16712114409) (lf 16712114409)) (node (lf 963877532842246168) (lf 9076743947946906239044) (lf 963877532842246168) (lf 963877532842246168))) (node (node (lf 127555698237576) (lf 7896107269240841109532) (lf 127555698237576) (lf 127555698237576)) (node (lf 5436448785) (lf 9076842994153359736840) (lf 5436448785) (lf 5436448785)) (node (lf 3490065) (lf 1108000964973576214) (lf 3490065) (lf 3490065)) (lf 819747502097350696)) (node (node (lf 64324987412517) (lf 9298113868637915480104) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407790235) (lf 1107963581577740302) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162443) (lf 137447141097508) (lf 3162443) (lf 3162443)) (lf 954870335466537012))) (node (node (node (lf 82208726765350394861289480) (lf 1135024764781297750) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980091067) (lf 127550328414230) (lf 16980091067) (lf 16980091067)) (node (lf 13577380161131920359472) (lf 1044916484390027284) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 734172510832263184) (lf 909834881834975274) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 85837127663781805736230924) (lf 6862900447727854010392) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535120453641) (lf 1098953083653898248) (lf 44535120453641) (lf 44535120453641)) (node (lf 139654890217658) (lf 130849265975318) (lf 139654890217658) (lf 139654890217658)) (node (lf 819744752848519196) (lf 9076870052035007725642) (lf 819744752848519196) (lf 819744752848519196))) (node (node (lf 26941189349391) (lf 7379481342685233922078) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135158341) (lf 666609713483513868) (lf 64327135158341) (lf 64327135158341)) (node (lf 3359007) (lf 1125984577425539098) (lf 3359007) (lf 3359007)) (lf 1134999476013858856)) (node (node (lf 30239992635415) (lf 7822239236948668891180) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087639) (lf 1071934784022020110) (lf 6376087639) (lf 6376087639)) (node (lf 3342675) (lf 134148203790372) (lf 3342675) (lf 3342675)) (lf 963877534855512118)))) (node (node (node (node (lf 581655) (lf 918844286085726280) (lf 581655) (lf 581655)) (node (lf 8120639529) (lf 7822320307239519846454) (lf 8120639529) (lf 8120639529)) (node (lf 62129453998121) (lf 1125977980355821582) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211625) (lf 4698030118) (lf 3211625) (lf 3211625))) (node (node (lf 1243039680132513813) (lf 7526956208386795044880) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325103) (lf 130849266253857) (lf 12819325103) (lf 12819325103)) (node (lf 136355885252788) (lf 882786895388885012) (lf 136355885252788) (lf 136355885252788)) (node (lf 963877532305375248) (lf 1098986069003108402) (lf 963877532305375248) (lf 963877532305375248))) (node (node (lf 12751986830) (lf 7379517368183718068248) (lf 12751986830) (lf 12751986830)) (node (lf 42336231399437) (lf 945830694041731080) (lf 42336231399437) (lf 42336231399437)) (node (lf 115457138711704186097745982) (lf 134148203560982) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 878300893987373086)) (node (node (lf 3288703017) (lf 7895981175048344272936) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003799) (lf 76969169731596) (lf 65426781003799) (lf 65426781003799)) (node (lf 3522863) (lf 7453367395972985421850) (lf 3522863) (lf 3522863)) (lf 810743601377476654))) (node (node (node (lf 1155085) (lf 963882481382768716) (lf 1155085) (lf 1155085)) (node (lf 34638576115755) (lf 9298239994716249522262) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980517069) (lf 9003083042754686468110) (lf 16980517069) (lf 16980517069)) (node (lf 3375481) (lf 115454224416806) (lf 3375481) (lf 3375481))) (node (node (lf 13745439023113) (lf 7379454313390888255504) (lf 13745439023113) (lf 13745439023113)) (node (lf 96718788214909369626001440) (lf 7231763262812585050120) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139654621749430) (lf 945837291111759892) (lf 139654621749430) (lf 139654621749430)) (node (lf 819744752580083736) (lf 1108013059601662002) (lf 819744752580083736) (lf 819744752580083736))) (node (node (lf 31338833174565) (lf 9298239960631389061144) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929432590) (lf 1107960283043086344) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 3252619) (lf 1107993268392067094) (lf 3252619) (lf 3252619)) (lf 1116982328389730334)) (node (node (lf 8855234388183685070992) (lf 7527172394363048755240) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117010369560772760) (lf 8781316789903305113614) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3408193) (lf 115454224154660) (lf 3408193) (lf 3408193)) (lf 1135002774548742190))) (node (node (node (lf 43432789811215) (lf 963886881576763476) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124077) (lf 1098956383061966862) (lf 4094124077) (lf 4094124077)) (node (lf 140203907735759) (lf 693635708891643924) (lf 140203907735759) (lf 140203907735759)) (node (lf 3473789) (lf 1108016358136594470) (lf 3473789) (lf 3473789))) (node (node (lf 120407194837147) (lf 7822320286348798918672) (lf 120407194837147) (lf 120407194837147)) (node (lf 954875284611965122) (lf 9002677715489687502856) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2056315) (lf 84667093172246) (lf 2056315) (lf 2056315)) (node (lf 1134996726496591896) (lf 945866977925742662) (lf 1134996726496591896) (lf 1134996726496591896))) (node (node (lf 1342130966160048171) (lf 9298077833243826683932) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1728595) (lf 9224470989938833129480) (lf 1728595) (lf 1728595)) (node (lf 3375385) (lf 1099009158747635734) (lf 3375385) (lf 3375385)) (lf 900812295390167080)) (node (node (lf 93089501971846011145191444) (lf 9371909852132142661672) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 137453651968154) (lf 693632410759413774) (lf 137453651968154) (lf 137453651968154)) (node (lf 3391821) (lf 115454224252964) (lf 3391821) (lf 3391821)) (lf 1080962877555081268))) (node (node (node (lf 79724190736521) (lf 1117012565295038554) (lf 79724190736521) (lf 79724190736521)) (node (lf 12684992669) (lf 4697915425) (lf 12684992669) (lf 12684992669)) (node (lf 16175145137) (lf 81367216209940) (lf 16175145137) (lf 16175145137)) (node (lf 878294295977984016) (lf 111055641034794) (lf 878294295977984016) (lf 878294295977984016))) (node (node (lf 103914386137229) (lf 6715371531134182948888) (lf 103914386137229) (lf 103914386137229)) (node (lf 12101532526851584983048) (lf 74769341120520) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 68727732084797) (lf 3355754518) (lf 68727732084797) (lf 68727732084797)) (node (lf 927831143905607708) (lf 9003083080138081812562) (lf 927831143905607708) (lf 927831143905607708))) (node (node (lf 61027123585067) (lf 6862999530218191224862) (lf 61027123585067) (lf 61027123585067)) (node (lf 12544200348022960848916) (lf 9002677717688710758412) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3490079) (lf 909811792090546202) (lf 3490079) (lf 3490079)) (lf 819749701120606252)) (node (node (lf 65424633159703) (lf 7379508373079091216430) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054863) (lf 882783596853903374) (lf 6376054863) (lf 6376054863)) (node (lf 3424599) (lf 1071972167417741348) (lf 3424599) (lf 3424599)) (lf 1135007172595253302)))) (node (node (node (node (lf 22541666230281) (lf 954873085252239432) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639129) (lf 8855365006862502707272) (lf 12416639129) (lf 12416639129)) (node (lf 136905372803241) (lf 1098956382189010958) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375473) (lf 130849266090022) (lf 3375473) (lf 3375473))) (node (node (lf 116558702772373) (lf 9297843639466133225488) (lf 116558702772373) (lf 116558702772373)) (node (lf 12819292319) (lf 5239505895649074839560) (lf 12819292319) (lf 12819292319)) (node (lf 69827109511255) (lf 1044916484390141972) (lf 69827109511255) (lf 69827109511255)) (node (lf 734172511369134104) (lf 127550328717362) (lf 734172511369134104) (lf 734172511369134104))) (node (node (lf 270353) (lf 7600959361861928157208) (lf 270353) (lf 270353)) (node (lf 13758980293) (lf 1107960283042988040) (lf 13758980293) (lf 13758980293)) (node (lf 140204578824383) (lf 4698030102) (lf 140204578824383) (lf 140204578824383)) (lf 900809546275553310)) (node (node (lf 7583703081) (lf 7600842277067709333544) (lf 7583703081) (lf 7583703081)) (node (lf 16577650899) (lf 1125976880844259340) (lf 16577650899) (lf 16577650899)) (node (lf 3277107) (lf 909811792090808346) (lf 3277107) (lf 3277107)) (lf 918829992434565166))) (node (node (node (lf 42334217805837) (lf 1117004868713644108) (lf 42334217805837) (lf 42334217805837)) (node (lf 67623924949019) (lf 1107960283781840904) (lf 67623924949019) (lf 67623924949019)) (node (lf 16913400012) (lf 693635708220522516) (lf 16913400012) (lf 16913400012)) (node (lf 3473785) (lf 135247849635878) (lf 3473785) (lf 3473785))) (node (node (lf 101715094446217) (lf 7895963147455695224848) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548473) (lf 8781289765007005958152) (lf 1548473) (lf 1548473)) (node (lf 66528440393833) (lf 9002956945263654748180) (lf 66528440393833) (lf 66528440393833)) (node (lf 900809545872900120) (lf 1126034055449444402) (lf 900809545872900120) (lf 900809545872900120))) (node (node (lf 57727112224777) (lf 7600815248872875294748) (lf 57727112224777) (lf 57727112224777)) (node (lf 130855776895118) (lf 1044909887320539144) (lf 130855776895118) (lf 130855776895118)) (node (lf 3482023) (lf 134148203790358) (lf 3482023) (lf 3482023)) (lf 1144003926154002462)) (node (node (lf 168229171789875) (lf 8855337967672552390696) (lf 168229171789875) (lf 168229171789875)) (node (lf 67626072694859) (lf 78067875889166) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522881) (lf 135247849373732) (lf 3522881) (lf 3522881)) (lf 878301994975412276))) (node (node (node (lf 113810124972175) (lf 1117009266760155220) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094074909) (lf 1044916484390002708) (lf 4094074909) (lf 4094074909)) (node (lf 139654084813006) (lf 9002704743684521541652) (lf 139654084813006) (lf 139654084813006)) (node (lf 3383707) (lf 4698030122) (lf 3383707) (lf 3383707))) (node (node (lf 119857371906203) (lf 8855391997673941401616) (lf 119857371906203) (lf 119857371906203)) (node (lf 47834058006599) (lf 74769609441288) (lf 47834058006599) (lf 47834058006599)) (node (lf 13946306041455445753914) (lf 1125984577425457174) (lf 13946306041455445753914) (lf 13946306041455445753914)) (node (lf 878288799225069596) (lf 1108000964973576262) (lf 878288799225069596) (lf 878288799225069596))) (node (node (lf 26941055131685) (lf 8855401011470265925660) (lf 26941055131685) (lf 26941055131685)) (node (lf 185823505580115) (lf 639588115719241740) (lf 185823505580115) (lf 185823505580115)) (node (lf 3490073) (lf 1126034055449444374) (lf 3490073) (lf 3490073)) (lf 927833893154439208)) (node (node (lf 103366442524820) (lf 7527055302971760164908) (lf 103366442524820) (lf 103366442524820)) (node (lf 8389369947) (lf 7748326143371455447054) (lf 8389369947) (lf 8389369947)) (node (lf 3457359) (lf 107756837699620) (lf 3457359) (lf 3457359)) (lf 837769597188259894))) (node (node (node (lf 792713258540826760) (lf 1135043456478969976) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1564735) (lf 2818883617) (lf 1564735) (lf 1564735)) (node (lf 68727597867061) (lf 1044916484390043668) (lf 68727597867061) (lf 68727597867061)) (node (lf 810737552788455440) (lf 945866977925742634) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 103364630315148) (lf 7822176175558769311768) (lf 103364630315148) (lf 103364630315148)) (node (lf 15638012041) (lf 74771488604168) (lf 15638012041) (lf 15638012041)) (node (lf 14020102025499227422780) (lf 115454224154646) (lf 14020102025499227422780) (lf 14020102025499227422780)) (node (lf 963877533110681628) (lf 9224480056511715786868) (lf 963877533110681628) (lf 963877533110681628))) (node (node (lf 91277957943850287122137102) (lf 8043591150937750011934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416787) (lf 76970511745036) (lf 16443416787) (lf 16443416787)) (node (lf 3260709) (lf 1125984577425555482) (lf 3260709) (lf 3260709)) (lf 918828892922937388)) (node (node (lf 135252682408119) (lf 7822239238048180518958) (lf 135252682408119) (lf 135252682408119)) (node (lf 6375989279) (lf 1044913185855160334) (lf 6375989279) (lf 6375989279)) (node (lf 3408225) (lf 1071984262045827108) (lf 3408225) (lf 3408225)) (lf 918836589504331834))))) (node (node (node (node (node (lf 188425) (lf 981886984287633466) (lf 188425) (lf 188425)) (node (lf 3825655849) (lf 9298239972726016966702) (lf 3825655849) (lf 3825655849)) (node (lf 12987084340327048937504) (lf 78068681359374) (lf 12987084340327048937504) (lf 12987084340327048937504)) (node (lf 3539297) (lf 1126034055449444388) (lf 3539297) (lf 3539297))) (node (node (lf 1220629) (lf 6198790635077291409424) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 130849265991713) (lf 4228309039) (lf 4228309039)) (node (lf 1675407238955171892) (lf 81367216242708) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 900827137522073616) (lf 1071984262045827114) (lf 900827137522073616) (lf 900827137522073616))) (node (node (lf 86441664369572614550798358) (lf 6715398552731947221016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1486246157188956235) (lf 1098953083654012936) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16980549821) (lf 137447141064726) (lf 16980549821) (lf 16980549821)) (lf 1144003926019784732)) (node (node (lf 130853696299150) (lf 7600959365160463040542) (lf 130853696299150) (lf 130853696299150)) (node (lf 16443416725) (lf 9224065668171392303116) (lf 16443416725) (lf 16443416725)) (node (lf 3522857) (lf 1125984577425588250) (lf 3522857) (lf 3522857)) (lf 963864889196724268))) (node (node (node (lf 110511187435657) (lf 1080973872671359048) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524441) (lf 8855401035659521736776) (lf 12416524441) (lf 12416524441)) (node (lf 136355079848104) (lf 8781559984283183562766) (lf 136355079848104) (lf 136355079848104)) (node (lf 3539313) (lf 909834881834975270) (lf 3539313) (lf 3539313))) (node (node (lf 3691192343) (lf 6862900443329807499280) (lf 3691192343) (lf 3691192343)) (node (lf 9371806279240076607646) (lf 8559919828922833928200) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1684412239320891446) (lf 882786895523250196) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 878294296514854936) (lf 1071967769371164722) (lf 878294296514854936) (lf 878294296514854936))) (node (node (lf 30239724216359) (lf 9371846792941266337816) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 1107960283043020808) (lf 1695823) (lf 1695823)) (node (lf 140204511707326) (lf 134148203626518) (lf 140204511707326) (lf 140204511707326)) (lf 954852741804097566)) (node (node (lf 16174686383) (lf 7527082322370501181480) (lf 16174686383) (lf 16174686383)) (node (lf 1761433) (lf 9076897039547911536652) (lf 1761433) (lf 1761433)) (node (lf 3359031) (lf 9224317877447106904090) (lf 3359031) (lf 3359031)) (lf 963865988708352046))) (node (node (node (lf 112711552966797) (lf 963883580894396494) (lf 112711552966797) (lf 112711552966797)) (node (lf 138001528610971) (lf 78073982910478) (lf 138001528610971) (lf 138001528610971)) (node (lf 69826572574799) (lf 882786895388655636) (lf 69826572574799) (lf 69826572574799)) (node (lf 3244411) (lf 1071972167417741350) (lf 3244411) (lf 3244411))) (node (node (lf 1269787) (lf 7379481334988652527632) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 666607514057605128) (lf 1663171) (lf 1663171)) (node (lf 16712130805) (lf 9003083046053221351444) (lf 16712130805) (lf 16712130805)) (node (lf 954852741401444376) (lf 1126007667170000964) (lf 954852741401444376) (lf 954852741401444376))) (node (node (lf 101166882300040) (lf 8043591149838238384156) (lf 101166882300040) (lf 101166882300040)) (node (lf 7583965263) (lf 9076743914961557405704) (lf 7583965263) (lf 7583965263)) (node (lf 3408145) (lf 1126010965704917014) (lf 3408145) (lf 3408145)) (lf 878297596123529256)) (node (node (lf 33538661834773) (lf 8855364989270316662824) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407855819) (lf 909805195020648462) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424585) (lf 130849266024484) (lf 3424585) (lf 3424585)) (lf 918841538447507508))) (node (node (node (lf 113261375783055) (lf 981902379597906006) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685107381) (lf 2818842646) (lf 12685107381) (lf 12685107381)) (node (lf 13577380161132323209264) (lf 81368558370836) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3539327) (lf 134148203626538) (lf 3539327) (lf 3539327))) (node (node (lf 85837127537679366701088780) (lf 6346391613663047041048) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 44535120453701) (lf 945830694041600008) (lf 44535120453701) (lf 44535120453701)) (node (lf 139105067032763) (lf 111055640756246) (lf 139105067032763) (lf 139105067032763)) (node (lf 878297595318222876) (lf 1108016358136594502) (lf 878297595318222876) (lf 878297595318222876))) (node (node (lf 103365905588364) (lf 7600815249972386922526) (lf 103365905588364) (lf 103365905588364)) (node (lf 119861130453186) (lf 666609712141336588) (lf 119861130453186) (lf 119861130453186)) (node (lf 3440925) (lf 945840589646364698) (lf 3440925) (lf 3440925)) (lf 981877088682983464)) (node (node (lf 31339772796967) (lf 9297969755648862617644) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369933) (lf 78068681310222) (lf 8389369933) (lf 8389369933)) (node (lf 3227987) (lf 115454224416804) (lf 3227987) (lf 3227987)) (lf 954863187500105782)))) (node (node (node (node (lf 319503) (lf 1116994973108994106) (lf 319503) (lf 319503)) (node (lf 3825639449) (lf 7896026217641687826484) (lf 3825639449) (lf 3825639449)) (node (lf 1908841) (lf 1044913185855193102) (lf 1908841) (lf 1908841)) (node (lf 3260771) (lf 4697964582) (lf 3260771) (lf 3260771))) (node (node (lf 46732801187861) (lf 6715299469142098378768) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341871) (lf 945863682545041476) (lf 8523341871) (lf 8523341871)) (node (lf 139104664330421) (lf 1071938082556952596) (lf 139104664330421) (lf 139104664330421)) (node (lf 954852740864573456) (lf 107756837699634) (lf 954852740864573456) (lf 954852740864573456))) (node (node (lf 104464276209806) (lf 6715425574329711493144) (lf 104464276209806) (lf 104464276209806)) (node (lf 119860459299010) (lf 882780298319020040) (lf 119860459299010) (lf 119860459299010)) (node (lf 69827243728991) (lf 111055640805398) (lf 69827243728991) (lf 69827243728991)) (lf 878296495940796446)) (node (node (lf 3288719401) (lf 6715389554328785485864) (lf 3288719401) (lf 3288719401)) (node (lf 52232641470535) (lf 882782497342275596) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326251) (lf 1044919782925025306) (lf 3326251) (lf 3326251)) (lf 1116987276527599660))) (node (node (node (lf 109962438246537) (lf 1144024269602144328) (lf 109962438246537) (lf 109962438246537)) (node (lf 1531963) (lf 9298239990318203011150) (lf 1531963) (lf 1531963)) (node (lf 8255266891) (lf 9076743918260092289038) (lf 8255266891) (lf 8255266891)) (node (lf 3342709) (lf 1098986069003108390) (lf 3342709) (lf 3342709))) (node (node (lf 47832447049751) (lf 7895918111459421437968) (lf 47832447049751) (lf 47832447049751)) (node (lf 466993) (lf 639585916427550728) (lf 466993) (lf 466993)) (node (lf 136905775308983) (lf 9002893894868871446548) (lf 136905775308983) (lf 136905775308983)) (node (lf 878297595049787416) (lf 1108000964973576242) (lf 878297595049787416) (lf 878297595049787416))) (node (node (lf 1324087980348211239) (lf 8855392002071987912728) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 61028197556239) (lf 1044909887320375304) (lf 61028197556239) (lf 61028197556239)) (node (lf 1056889) (lf 945863679390810134) (lf 1056889) (lf 1056889)) (lf 981874339568369694)) (node (node (lf 11879653521) (lf 7527091329569755938856) (lf 11879653521) (lf 11879653521)) (node (lf 2040009) (lf 666610812726706190) (lf 2040009) (lf 2040009)) (node (lf 3506491) (lf 3355754532) (lf 3506491) (lf 3506491)) (lf 1080959579020197934))) (node (node (node (lf 112161730035853) (lf 1135020366734786638) (lf 112161730035853) (lf 112161730035853)) (node (lf 137451705688218) (lf 882783596853862414) (lf 137451705688218) (lf 137451705688218)) (node (lf 69826438094895) (lf 1071938082556788756) (lf 69826438094895) (lf 69826438094895)) (node (lf 3391869) (lf 1071984262045827110) (lf 3391869) (lf 3391869))) (node (node (lf 50031738740763) (lf 7379508356586416799760) (lf 50031738740763) (lf 50031738740763)) (node (lf 178125984563269) (lf 666607516339306504) (lf 178125984563269) (lf 178125984563269)) (node (lf 16712114361) (lf 84664945688598) (lf 16712114361) (lf 16712114361)) (node (lf 981874339165716504) (lf 9224317900536851087428) (lf 981874339165716504) (lf 981874339165716504))) (node (node (lf 1044936280432255112) (lf 8855337961075482624028) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7583965257) (lf 9224416946743304585224) (lf 7583965257) (lf 7583965257)) (node (lf 3178773) (lf 1126015363751493654) (lf 3178773) (lf 3178773)) (lf 878301994170105896)) (node (node (lf 64324987412501) (lf 9371900844932887904296) (lf 64324987412501) (lf 64324987412501)) (node (lf 137453652033738) (lf 1125977980355657742) (lf 137453652033738) (lf 137453652033738)) (node (lf 3244363) (lf 107756703334436) (lf 3244363) (lf 3244363)) (lf 963869287243235380))) (node (node (node (lf 82209907429036952849072140) (lf 1135024766928781398) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 135248588226582) (lf 12685058221) (lf 12685058221)) (node (lf 16175194345) (lf 1071938082556903444) (lf 16175194345) (lf 16175194345)) (node (lf 734173610343907344) (lf 945863679390810154) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 86322065875085) (lf 6346436649659320827928) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 1107960283042856968) (lf 57729259986953) (lf 57729259986953)) (node (lf 138555311210682) (lf 134148203511830) (lf 138555311210682) (lf 138555311210682)) (node (lf 837759151358033948) (lf 8781695129655400267858) (lf 837759151358033948) (lf 837759151358033948))) (node (node (lf 34637770743847) (lf 7527055295275178770462) (lf 34637770743847) (lf 34637770743847)) (node (lf 46734814781461) (lf 666609714020384780) (lf 46734814781461) (lf 46734814781461)) (node (lf 3408159) (lf 84665214222362) (lf 3408159) (lf 3408159)) (lf 1144006675268616232)) (node (node (lf 65424633258023) (lf 9150539918246993887276) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376087631) (lf 1098956382188896270) (lf 6376087631) (lf 6376087631)) (node (lf 3391829) (lf 135247849635876) (lf 3391829) (lf 3391829)) (lf 981884785264377910)))) (node (node (node (node (lf 581671) (lf 918844288233209928) (lf 581671) (lf 581671)) (node (lf 8120639513) (lf 7896107283534492270646) (lf 8120639513) (lf 8120639513)) (node (lf 66527500509225) (lf 78070023602190) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260783) (lf 111055640870950) (lf 3260783) (lf 3260783))) (node (node (lf 99516339658901) (lf 7600743184681767469072) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819325087) (lf 135247849635873) (lf 12819325087) (lf 12819325087)) (node (lf 138554908508340) (lf 81368558485524) (lf 138554908508340) (lf 138554908508340)) (node (lf 981874338628845584) (lf 1107993268392067122) (lf 981874338628845584) (lf 981874338628845584))) (node (node (lf 270367) (lf 7527091320773662916632) (lf 270367) (lf 270367)) (node (lf 12249052440094493458500) (lf 1044909887320277000) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 115457138711701987074490430) (lf 135247849406486) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 819744752982736926)) (node (node (lf 3288702993) (lf 9371720700947792756776) (lf 3288702993) (lf 3288702993)) (node (lf 65427317907527) (lf 1125976880844193804) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162419) (lf 7748515301152875118618) (lf 3162419) (lf 3162419)) (lf 819750800632234030))) (node (node (node (lf 24740957921293) (lf 963882483530252364) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638576115739) (lf 630578723279699976) (lf 34638576115739) (lf 34638576115739)) (node (lf 16980517037) (lf 9076870019049658892302) (lf 16980517037) (lf 16980517037)) (node (lf 3408249) (lf 127550328717350) (lf 3408249) (lf 3408249))) (node (node (lf 10330428900450345598996) (lf 7527028265980833103888) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564861) (lf 639585918575034376) (lf 1564861) (lf 1564861)) (node (lf 136356019486902) (lf 1098959680724058132) (lf 136356019486902) (lf 136356019486902)) (node (lf 878301993096364056) (lf 1099009158747635762) (lf 878301993096364056) (lf 878301993096364056))) (node (node (lf 22542605918217) (lf 9372062965723380514840) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717199) (lf 882780298453483528) (lf 131405532717199) (lf 131405532717199)) (node (lf 3318163) (lf 111055641034774) (lf 3318163) (lf 3318163)) (lf 1116999920575774750)) (node (node (lf 32439284441139) (lf 7600959370658021179432) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794139) (lf 9002677718788222386190) (lf 1794139) (lf 1794139)) (node (lf 3440961) (lf 127550328455204) (lf 3440961) (lf 3440961)) (lf 1135014320159031342))) (node (node (node (lf 43433863553039) (lf 981901277938794580) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124061) (lf 81366276644884) (lf 4094124061) (lf 4094124061)) (node (lf 140203907735727) (lf 693635709831168020) (lf 140203907735727) (lf 140203907735727)) (node (lf 3506557) (lf 1108019656671526950) (lf 3506557) (lf 3506557))) (node (node (lf 120409073885339) (lf 7896107262643771342864) (lf 120409073885339) (lf 120409073885339)) (node (lf 112163609419970) (lf 9076464691784659927048) (lf 112163609419970) (lf 112163609419970)) (node (lf 69827377979483) (lf 909811792090447894) (lf 69827377979483) (lf 69827377979483)) (node (lf 1144003925751349272) (lf 1098989367538040902) (lf 1144003925751349272) (lf 1144003925751349272))) (node (node (lf 1342130966965354539) (lf 8855364982673246896156) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 50033618231379) (lf 9224479997138087886856) (lf 50033618231379) (lf 50033618231379)) (node (lf 3408153) (lf 1108016358136594454) (lf 3408153) (lf 3408153)) (lf 900827139132686376)) (node (node (lf 93091568025198314593337364) (lf 9298239969427482083368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1126020317460381850) (lf 693632411296284686) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457357) (lf 127550328553508) (lf 3457357) (lf 3457357)) (lf 1116991674574110772))) (node (node (node (lf 97316511015053) (lf 1144034163059310682) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091053) (lf 134148203511841) (lf 16980091053) (lf 16980091053)) (node (lf 132507124957360) (lf 882786895388786708) (lf 132507124957360) (lf 132507124957360)) (node (lf 774708755769425936) (lf 115454224416810) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 86321998758028) (lf 7379454317788934766616) (lf 86321998758028) (lf 86321998758028)) (node (lf 12101532530700077023240) (lf 74769609555976) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 14020102025499227619420) (lf 107756703236118) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 954852741669879836) (lf 9076870056433054236754) (lf 954852741669879836) (lf 954852741669879836))) (node (node (lf 61026049810447) (lf 7379508364282998194206) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544308438262509879316) (lf 9076464693983683182604) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3522847) (lf 945840589646381082) (lf 3522847) (lf 3522847)) (lf 837764099630121004)) (node (node (lf 93696104730989123407855638) (lf 7527082325669036064814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604055) (lf 78070023503886) (lf 8523604055) (lf 8523604055)) (node (lf 3391835) (lf 1098993765584617508) (lf 3391835) (lf 3391835)) (lf 1144014371850010678)))) (node (node (node (node (lf 40133852274697) (lf 963880282359513160) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622839) (lf 7896161336625625464904) (lf 16711622839) (lf 16711622839)) (node (lf 136904835670185) (lf 8781532962685419290638) (lf 136904835670185) (lf 136904835670185)) (node (lf 3441009) (lf 134148203626534) (lf 3441009) (lf 3441009))) (node (node (lf 116560313385109) (lf 6198808649475800924176) (lf 116560313385109) (lf 116560313385109)) (node (lf 17114325175) (lf 5460866824533992112136) (lf 17114325175) (lf 17114325175)) (node (lf 69827109511223) (lf 1071938082557018132) (lf 69827109511223) (lf 69827109511223)) (node (lf 878287699444989976) (lf 130849266253874) (lf 878287699444989976) (lf 878287699444989976))) (node (node (lf 29140078370853) (lf 7822320290746845429784) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 1125974681820905480) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204310388927) (lf 111055640870934) (lf 140204310388927) (lf 140204310388927)) (lf 900827138461597726)) (node (node (lf 7583703057) (lf 7822203205952626606120) (lf 7583703057) (lf 7583703057)) (node (lf 16510542034) (lf 9076680866765797359628) (lf 16510542034) (lf 16510542034)) (node (lf 3309875) (lf 945840589646643226) (lf 3309875) (lf 3309875)) (lf 927837191689322542))) (node (node (node (lf 1207006484530069517) (lf 1135019267223158860) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 67623924883483) (lf 76974471168012) (lf 67623924883483) (lf 67623924883483)) (node (lf 16913399980) (lf 81366276554772) (lf 16913399980) (lf 16913399980)) (node (lf 3506553) (lf 137447141326886) (lf 3506553) (lf 3506553))) (node (node (lf 10268876937) (lf 9297915697060171284496) (lf 10268876937) (lf 10268876937)) (node (lf 1548465) (lf 9002650693891923230728) (lf 1548465) (lf 1548465)) (node (lf 13872528070710259515448) (lf 9224317874148572020756) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 900827138058944536) (lf 1126035154961088562) (lf 900827138058944536) (lf 900827138058944536))) (node (node (lf 57727649128457) (lf 7822176177757792567324) (lf 57727649128457) (lf 57727649128457)) (node (lf 15973605518) (lf 1098953083654291464) (lf 15973605518) (lf 15973605518)) (node (lf 3514795) (lf 135247849635862) (lf 3514795) (lf 3514795)) (lf 1144021518340046878)) (node (node (lf 168229171806259) (lf 9298059825442386935848) (lf 168229171806259) (lf 168229171806259)) (node (lf 50033349713947) (lf 78068144324622) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 3355787300) (lf 3547567) (lf 3547567)) (lf 837768497676632116))) (node (node (node (lf 113811198713999) (lf 1135023665269669972) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107765) (lf 1098959680723755028) (lf 8389107765) (lf 8389107765)) (node (lf 139654084812974) (lf 81366410887188) (lf 139654084812974) (lf 139654084812974)) (node (lf 3408255) (lf 111055640870954) (lf 3408255) (lf 3408255))) (node (node (lf 119859250954395) (lf 9298239956233342550032) (lf 119859250954395) (lf 119859250954395)) (node (lf 5302198343) (lf 74770146312200) (lf 5302198343) (lf 5302198343)) (node (lf 13946297033705294348346) (lf 2550431766) (lf 13946297033705294348346) (lf 13946297033705294348346)) (node (lf 756694358065217564) (lf 1126015363751493702) (lf 756694358065217564) (lf 756694358065217564))) (node (node (lf 33538124898341) (lf 9298239962830412316700) (lf 33538124898341) (lf 33538124898341)) (node (lf 185823505596499) (lf 639588116256112652) (lf 185823505596499) (lf 185823505596499)) (node (lf 3522841) (lf 1126035154961088534) (lf 3522841) (lf 3522841)) (lf 954855490918711336)) (node (node (lf 134153036562613) (lf 7822203208151649861676) (lf 134153036562613) (lf 134153036562613)) (node (lf 6241869853) (lf 8781343811501069385742) (lf 6241869853) (lf 6241869853)) (node (lf 3490127) (lf 945863679390810148) (lf 3490127) (lf 3490127)) (lf 900819991971561526))) (node (node (node (lf 79724123619464) (lf 1144050655733727352) (lf 79724123619464) (lf 79724123619464)) (node (lf 4228341815) (lf 3355754529) (lf 4228341815) (lf 4228341815)) (node (lf 66528305913909) (lf 1071938082556919828) (lf 66528305913909) (lf 66528305913909)) (node (lf 819744752043212816) (lf 1107996566926999594) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 1302559) (lf 7895963151853741735960) (lf 1302559) (lf 1302559)) (node (lf 127556839309448) (lf 909801896485879816) (lf 127556839309448) (lf 127556839309448)) (node (lf 14020102025498824769596) (lf 127550328455190) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 981891931620196380)) (node (node (lf 131403519221903) (lf 7379517371482252951582) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916693) (lf 1107962482066112524) (lf 14295916693) (lf 14295916693)) (node (lf 3309861) (lf 84667093303322) (lf 3309861) (lf 3309861)) (lf 918841537910636588)) (node (node (lf 16510288055) (lf 7600959373956556062766) (lf 16510288055) (lf 16510288055)) (node (lf 8523603999) (lf 1071934784022036494) (lf 8523603999) (lf 8523603999)) (node (lf 3440993) (lf 1108013059601661988) (lf 3440993) (lf 3440993)) (lf 927843788759089210))))) (node (node (node (node (node (lf 319497) (lf 981891933633462330) (lf 319497) (lf 319497)) (node (lf 3825655833) (lf 7379517383576880857140) (lf 3825655833) (lf 3825655833)) (node (lf 2900074) (lf 882783596853936142) (lf 2900074) (lf 2900074)) (node (lf 3162467) (lf 1126035154961088548) (lf 3162467) (lf 3162467))) (node (node (lf 29139004497941) (lf 6346364587667236257808) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309023) (lf 135247849472033) (lf 4228309023) (lf 4228309023)) (node (lf 139104933028053) (lf 882786895388819476) (lf 139104933028053) (lf 139104933028053)) (node (lf 918823943845543952) (lf 1108016358136594474) (lf 918823943845543952) (lf 918823943845543952))) (node (node (lf 86441664369572614550798350) (lf 7379481339386699038744) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1486246157188972619) (lf 1107960283042971656) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139105000128700) (lf 3355787286) (lf 139105000128700) (lf 139105000128700)) (lf 756694358199435294)) (node (node (lf 130854635823246) (lf 7822320294045380313118) (lf 130854635823246) (lf 130854635823246)) (node (lf 134704470204565) (lf 1098955282677268492) (lf 134704470204565) (lf 134704470204565)) (node (lf 3244331) (lf 882790193923768346) (lf 3244331) (lf 3244331)) (lf 963877534184423468))) (node (node (node (lf 110512261177481) (lf 1117002669690388552) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622825) (lf 9298239987019668127816) (lf 16711622825) (lf 16711622825)) (node (lf 8255299691) (lf 9224281842053018107918) (lf 8255299691) (lf 8255299691)) (node (lf 3178869) (lf 945863679390810150) (lf 3178869) (lf 3178869))) (node (node (lf 47832447000599) (lf 7379409277394614468624) (lf 47832447000599) (lf 47832447000599)) (node (lf 516145) (lf 9076428662987640897544) (lf 516145) (lf 516145)) (node (lf 1684415537855774774) (lf 7748515297854340235284) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 774708756306296856) (lf 1107996566926999602) (lf 774708756306296856) (lf 774708756306296856))) (node (node (lf 3154452519) (lf 7822347312344609701912) (lf 3154452519) (lf 3154452519)) (node (lf 52232104534087) (lf 882780298319118344) (lf 52232104534087) (lf 52232104534087)) (node (lf 140204243271870) (lf 135247849472022) (lf 140204243271870) (lf 140204243271870)) (lf 954870333990141982)) (node (node (lf 11879686313) (lf 7822230227550390878248) (lf 11879686313) (lf 11879686313)) (node (lf 1745097) (lf 9224479999337111142412) (lf 1745097) (lf 1745097)) (node (lf 3424567) (lf 9076843004048964386842) (lf 3424567) (lf 3424567)) (lf 963877534318641198))) (node (node (node (lf 94568470151309) (lf 981897979403911246) (lf 94568470151309) (lf 94568470151309)) (node (lf 104466222637210) (lf 78073982926862) (lf 104466222637210) (lf 104466222637210)) (node (lf 69826572574767) (lf 81368558256148) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277179) (lf 1098993765584617510) (lf 3277179) (lf 3277179))) (node (node (lf 32437673631771) (lf 7527055287578597376016) (lf 32437673631771) (lf 32437673631771)) (node (lf 1728707) (lf 666607514191822856) (lf 1728707) (lf 1728707)) (node (lf 16712130793) (lf 9076870022348193775636) (lf 16712130793) (lf 16712130793)) (node (lf 954870333587488792) (lf 7748542345840383574084) (lf 954870333587488792) (lf 954870333587488792))) (node (node (lf 127555698294953) (lf 7600959364060951412764) (lf 127555698294953) (lf 127555698294953)) (node (lf 5436465169) (lf 8781695088973470040072) (lf 5436465169) (lf 5436465169)) (node (lf 3440913) (lf 1044950569250865174) (lf 3440913) (lf 3440913)) (lf 810740302842593320)) (node (node (lf 64325524299827) (lf 9298086847040151207976) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410684874907) (lf 945833992576483342) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457353) (lf 134148203560996) (lf 3457353) (lf 3457353)) (lf 927840490224205876))) (node (node (node (lf 113261375897743) (lf 1080981569252753494) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685107373) (lf 107756703195158) (lf 12685107373) (lf 12685107373)) (node (lf 13577380161132323012656) (lf 909808493555646484) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 734170311808974864) (lf 135247849472042) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 85837127663781805736280084) (lf 6420178589958019465240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 1044909887320145928) (lf 57729259987013) (lf 57729259987013)) (node (lf 140204578660539) (lf 115454224138262) (lf 140204578660539) (lf 140204578660539)) (node (lf 810737553593761820) (lf 1126030756914511942) (lf 810737553593761820) (lf 810737553593761820))) (node (node (lf 1433647) (lf 7895963155152276619294) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 666609713080860684) (lf 1744981) (lf 1744981)) (node (lf 3473693) (lf 1071941381091786778) (lf 3473693) (lf 3473693)) (lf 1080956280485314600)) (node (node (lf 65424767508519) (lf 7379517379178834346028) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241755165) (lf 909805195020763150) (lf 6241755165) (lf 6241755165)) (node (lf 3277139) (lf 127550328717348) (lf 3277139) (lf 3277139)) (lf 954870335600754742)))) (node (node (node (node (lf 581647) (lf 1135009371618508858) (lf 581647) (lf 581647)) (node (lf 8120639541) (lf 8043618184630142189620) (lf 8120639541) (lf 8120639541)) (node (lf 66528037642313) (lf 1071934784022069262) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309923) (lf 115454224187430) (lf 3309923) (lf 3309923))) (node (node (lf 1243022086335823893) (lf 6862873421732043227152) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341855) (lf 1098986069003108385) (lf 8523341855) (lf 8523341855)) (node (lf 138555110105300) (lf 1098959680723828756) (lf 138555110105300) (lf 138555110105300)) (node (lf 954870333050617872) (lf 909834881834975282) (lf 954870333050617872) (lf 954870333050617872))) (node (node (lf 10671571086) (lf 7379508360984463310872) (lf 10671571086) (lf 10671571086)) (node (lf 119860593516738) (lf 74771488620552) (lf 119860593516738) (lf 119860593516738)) (node (lf 115457138711704186634747966) (lf 115454224187414) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 783715955963707422)) (node (node (lf 3288719377) (lf 7379472340983537303592) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003847) (lf 76970511876108) (lf 65426781003847) (lf 65426781003847)) (node (lf 3359023) (lf 1098962979258777626) (lf 3359023) (lf 3359023)) (lf 1135001675037114412))) (node (node (node (lf 109962438312073) (lf 954875282128011340) (lf 109962438312073) (lf 109962438312073)) (node (lf 33539064487979) (lf 8855401042256591503444) (lf 33539064487979) (lf 33539064487979)) (node (lf 8255266859) (lf 9224317870850037137422) (lf 8255266859) (lf 8255266859)) (node (lf 3211639) (lf 1107993268392067110) (lf 3211639) (lf 3211639))) (node (node (lf 5838921751) (lf 6420223621556246741008) (lf 5838921751) (lf 5838921751)) (node (lf 1056825) (lf 639585916695986184) (lf 1056825) (lf 1056825)) (node (lf 140204310192311) (lf 9224254823753788719124) (lf 140204310192311) (lf 140204310192311)) (node (lf 810737553325326360) (lf 1071984262045827122) (lf 810737553325326360) (lf 810737553325326360))) (node (node (lf 1384489) (lf 9298113859841822457880) (lf 1384489) (lf 1384489)) (node (lf 61028197523471) (lf 1071931485487251464) (lf 61028197523471) (lf 61028197523471)) (node (lf 1056881) (lf 1044942872669356054) (lf 1056881) (lf 1056881)) (lf 981891931754414110)) (node (node (lf 16174686377) (lf 7822239234749645635624) (lf 16174686377) (lf 16174686377)) (node (lf 1646745) (lf 666610813532012558) (lf 1646745) (lf 1646745)) (node (lf 3350935) (lf 107756703236132) (lf 3350935) (lf 3350935)) (lf 1080971124630487086))) (node (node (node (lf 1171471) (lf 1144027565989544014) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 1071934784021995534) (lf 1548349) (lf 1548349)) (node (lf 13503521126143666798638) (lf 1098959680723664916) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3416479) (lf 1108013059601661990) (lf 3416479) (lf 3416479))) (node (node (lf 1270064576834289691) (lf 7379517363785671557136) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 178126521434181) (lf 8559955857719852957704) (lf 178126521434181) (lf 178126521434181)) (node (lf 16712016057) (lf 84665214124054) (lf 16712016057) (lf 16712016057)) (node (lf 1080953530968047640) (lf 8781695121958818873412) (lf 1080953530968047640) (lf 1080953530968047640))) (node (node (lf 32438747504683) (lf 9298059818845317169180) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436416017) (lf 9003083039456151584776) (lf 5436416017) (lf 5436416017)) (node (lf 3293461) (lf 1071984262045827094) (lf 3293461) (lf 3293461)) (lf 837761900606865448)) (node (node (lf 33538661720085) (lf 8855401018067335692328) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410617757850) (lf 693632410356760590) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260747) (lf 4698030116) (lf 3260747) (lf 3260747)) (lf 963877534721294388))) (node (node (node (lf 82209907429036952849072136) (lf 1144031964036055126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058205) (lf 84664811528218) (lf 12685058205) (lf 12685058205)) (node (lf 16175194289) (lf 1098959680723779604) (lf 16175194289) (lf 16175194289)) (node (lf 878288798419763216) (lf 1071964470836232234) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 103914386186389) (lf 6420223625954293252120) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259970569) (lf 1125974681820774408) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654822838458) (lf 135247849357334) (lf 139654822838458) (lf 139654822838458)) (node (lf 900809546141335580) (lf 9003056058540317540434) (lf 900809546141335580) (lf 900809546141335580))) (node (node (lf 25841409253391) (lf 7822203200455068467230) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 7231790286609372577804) (lf 64327135158293) (lf 64327135158293)) (node (lf 3440927) (lf 84665751093274) (lf 3440927) (lf 3440927)) (lf 783720904101576748)) (node (node (lf 65424633258007) (lf 9298113870836938735660) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523604059) (lf 1107963581577854990) (lf 8523604059) (lf 8523604059)) (node (lf 3424597) (lf 945866977925742628) (lf 3424597) (lf 3424597)) (lf 1080963977066709046)))) (node (node (node (node (lf 1122313) (lf 927851485340483656) (lf 1122313) (lf 1122313)) (node (lf 12416639157) (lf 9371846809433940754486) (lf 12416639157) (lf 12416639157)) (node (lf 1621361843598065704) (lf 909805195020877838) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3285391) (lf 115454224252966) (lf 3285391) (lf 3285391))) (node (node (lf 117110136348821) (lf 7822104113566684741648) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325179) (lf 1044950569250865185) (lf 17114325179) (lf 17114325179)) (node (lf 1135043461982617780) (lf 909808493555761172) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 1116982327450206224) (lf 111055641034802) (lf 1116982327450206224) (lf 1116982327450206224))) (node (node (lf 270365) (lf 9371765728147973521432) (lf 270365) (lf 270365)) (node (lf 100344237589254090412032012) (lf 1071931485487153160) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140204578889967) (lf 137447141097494) (lf 140204578889967) (lf 140204578889967)) (lf 837759151492251678)) (node (node (lf 7583703085) (lf 7379481348182792060968) (lf 7583703085) (lf 7583703085)) (node (lf 65426780905495) (lf 1098955282677383180) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195187) (lf 9002893898167406329882) (lf 3195187) (lf 3195187)) (lf 837765199141748782))) (node (node (node (lf 42333143965709) (lf 981896882039767116) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439015923739) (lf 74769341095944) (lf 32439015923739) (lf 32439015923739)) (node (lf 16174915757) (lf 9224443971639603740686) (lf 16174915757) (lf 16174915757)) (node (lf 3424633) (lf 130849266253862) (lf 3424633) (lf 3424633))) (node (node (lf 10330428900450345598984) (lf 7600815242275805528080) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564857) (lf 7453124191697502322696) (lf 1564857) (lf 1564857)) (node (lf 139654554370230) (lf 1107966880113016852) (lf 139654554370230) (lf 139654554370230)) (node (lf 837759151089598488) (lf 1108016358136594482) (lf 837759151089598488) (lf 837759151089598488))) (node (node (lf 57727112241189) (lf 6641539521041959993372) (lf 57727112241189) (lf 57727112241189)) (node (lf 15973605578) (lf 8560172030501967134728) (lf 15973605578) (lf 15973605578)) (node (lf 3350935) (lf 115454224416790) (lf 3350935) (lf 3350935)) (lf 1134996726899245086)) (node (node (lf 1378133375436881971) (lf 7822320299542938452008) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 67626206978131) (lf 693632409685639182) (lf 67626206978131) (lf 67626206978131)) (node (lf 3473729) (lf 130849265991716) (lf 3473729) (lf 3473729)) (lf 1144009973803499566))) (node (node (node (lf 43433863667727) (lf 981901280086278228) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107771) (lf 882786895388745748) (lf 8389107771) (lf 8389107771)) (node (lf 132507191861423) (lf 7231817312605183361044) (lf 132507191861423) (lf 132507191861423)) (node (lf 3539325) (lf 1126034055449444390) (lf 3539325) (lf 3539325))) (node (node (lf 120409073901723) (lf 8855337954478412857360) (lf 120409073901723) (lf 120409073901723)) (node (lf 116561655931074) (lf 74769206788104) (lf 116561655931074) (lf 116561655931074)) (node (lf 69827377979451) (lf 1071941381091704854) (lf 69827377979451) (lf 69827377979451)) (node (lf 1144021517937393688) (lf 1126010965704917062) (lf 1144021517937393688) (lf 1144021517937393688))) (node (node (lf 1342130966965370923) (lf 8855392004271011168284) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1522266157846528083) (lf 5682236762817187397644) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3424537) (lf 1126030756914511894) (lf 3424537) (lf 3424537)) (lf 918826693899681832)) (node (node (lf 134702591025301) (lf 9372062974519473537064) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241869909) (lf 693632412638461966) (lf 6241869909) (lf 6241869909)) (node (lf 3490125) (lf 135247849472036) (lf 3490125) (lf 3490125)) (lf 1135006073083625524))) (node (node (node (lf 97316511015049) (lf 1117024659922944112) (lf 97316511015049) (lf 97316511015049)) (node (lf 16980091037) (lf 135247849357345) (lf 16980091037) (lf 16980091037)) (node (lf 2007157) (lf 81368558387220) (lf 2007157) (lf 2007157)) (node (lf 783715955024183312) (lf 130849266253866) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 103364630364308) (lf 7527028270378879615000) (lf 103364630364308) (lf 103364630364308)) (node (lf 15638012101) (lf 74770146426888) (lf 15638012101) (lf 15638012101)) (node (lf 14020102025499227619388) (lf 4697931798) (lf 14020102025499227619388) (lf 14020102025499227619388)) (node (lf 954870333855924252) (lf 9076897078030818508882) (lf 954870333855924252) (lf 954870333855924252))) (node (node (lf 61026049777679) (lf 7600869293167915466782) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509764628) (lf 76968364261388) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3178789) (lf 1071941381091803162) (lf 3178789) (lf 3178789)) (lf 900814494413422636)) (node (node (lf 93696104730989123407757334) (lf 7822230230848925761582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054815) (lf 909805195020779534) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 1108000964973576228) (lf 3318163) (lf 3318163)) (lf 900822190994817082)))) (node (node (node (node (lf 40134926016521) (lf 963880284506996808) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622761) (lf 8855392028460266979400) (lf 12416622761) (lf 12416622761)) (node (lf 136355549880520) (lf 9076680867865308987406) (lf 136355549880520) (lf 136355549880520)) (node (lf 3457393) (lf 135247849472038) (lf 3457393) (lf 3457393))) (node (node (lf 116560313417877) (lf 7379400270195359711248) (lf 116560313417877) (lf 116560313417877)) (node (lf 12819226783) (lf 630578717038575624) (lf 12819226783) (lf 12819226783)) (node (lf 66528440148023) (lf 1098959680723894292) (lf 66528440148023) (lf 66528440148023)) (node (lf 734173610880778264) (lf 134148203790386) (lf 734173610880778264) (lf 734173610880778264))) (node (node (lf 160531650773029) (lf 7896107267041817853976) (lf 160531650773029) (lf 160531650773029)) (node (lf 13758980237) (lf 74770146476040) (lf 13758980237) (lf 13758980237)) (node (lf 140204511772910) (lf 115454224252950) (lf 140204511772910) (lf 140204511772910)) (lf 918841536971112478)) (node (node (lf 11879702701) (lf 8043564134837543878696) (lf 11879702701) (lf 11879702701)) (node (lf 1761493) (lf 9224254819355742208012) (lf 1761493) (lf 1761493)) (node (lf 3326259) (lf 1125984577425817626) (lf 3326259) (lf 3326259)) (lf 927848737299611694))) (node (node (node (lf 95118293082253) (lf 1144026466477916236) (lf 95118293082253) (lf 95118293082253)) (node (lf 94905178124558541550665754) (lf 76970511835148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16107798700) (lf 81366410772500) (lf 16107798700) (lf 16107798700)) (node (lf 3539321) (lf 945866977925742630) (lf 3539321) (lf 3539321))) (node (node (lf 12416393365) (lf 9371702673355143708688) (lf 12416393365) (lf 12416393365)) (node (lf 1515697) (lf 9076437670186895654920) (lf 1515697) (lf 1515697)) (node (lf 13872528070710259417144) (lf 8781695095570539806740) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 918823944382414872) (lf 909834881834991684) (lf 918823944382414872) (lf 918823944382414872))) (node (node (lf 89464347826477860678582280) (lf 7895963154052764991516) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130855776895118) (lf 1107960283043250184) (lf 130855776895118) (lf 130855776895118)) (node (lf 3547567) (lf 137447141326870) (lf 3547567) (lf 3547567)) (lf 774711505823563816)) (node (node (lf 1482805) (lf 9371846801737359360040) (lf 1482805) (lf 1482805)) (node (lf 67626072694811) (lf 78068681195534) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178821) (lf 107756703268900) (lf 3178821) (lf 3178821)) (lf 900818892459933748))) (node (node (node (lf 113811198828687) (lf 1144030864524427348) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009373) (lf 1107966880112713748) (lf 4094009373) (lf 4094009373)) (node (lf 131957436039342) (lf 81366679322644) (lf 131957436039342) (lf 131957436039342)) (node (lf 3441023) (lf 115454224252970) (lf 3441023) (lf 3441023))) (node (node (lf 119859250970779) (lf 7379400274593406222360) (lf 119859250970779) (lf 119859250970779)) (node (lf 5839069255) (lf 882780298318888968) (lf 5839069255) (lf 5839069255)) (node (lf 13946306040904549089338) (lf 2818867222) (lf 13946306040904549089338) (lf 13946306040904549089338)) (node (lf 878294296783290396) (lf 1071984262045827142) (lf 878294296783290396) (lf 878294296783290396))) (node (node (lf 24741897609229) (lf 6420223629252828135454) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953392339) (lf 7453124193896525578252) (lf 120410953392339) (lf 120410953392339)) (node (lf 3244315) (lf 84665214205978) (lf 3244315) (lf 3244315)) (lf 954870334661230632)) (node (node (lf 134152768102548) (lf 6862999537914772619308) (lf 134152768102548) (lf 134152768102548)) (node (lf 6241820749) (lf 9224065669270903930894) (lf 6241820749) (lf 6241820749)) (node (lf 3539279) (lf 1044942872669356068) (lf 3539279) (lf 3539279)) (lf 900827140072210486))) (node (node (node (lf 96766755192972) (lf 1144052854756982908) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228341807) (lf 4697931809) (lf 4228341807) (lf 4228341807)) (node (lf 68727329169461) (lf 1098959680723795988) (lf 68727329169461) (lf 68727329169461)) (node (lf 837759150552727568) (lf 1126010965704917034) (lf 837759150552727568) (lf 837759150552727568))) (node (node (lf 17044242358287) (lf 9371702677753190219800) (lf 17044242358287) (lf 17044242358287)) (node (lf 1663051) (lf 945830694041714696) (lf 1663051) (lf 1663051)) (node (lf 16980599029) (lf 130849265991702) (lf 16980599029) (lf 16980599029)) (lf 1080953531236483100)) (node (node (lf 131404458745999) (lf 7379535385880762466334) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704470319253) (lf 693631311247785996) (lf 134704470319253) (lf 134704470319253)) (node (lf 3326245) (lf 909811792090578970) (lf 3326245) (lf 3326245)) (lf 927836092177694764)) (node (node (lf 16510337207) (lf 7822320302841473335342) (lf 16510337207) (lf 16510337207)) (node (lf 778333) (lf 1098956382188912654) (lf 778333) (lf 778333)) (node (lf 3473761) (lf 1099009158747635748) (lf 3473761) (lf 3473761)) (lf 954865386523361338))))))
set_option maxRecDepth 524288 in
private def p31110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae08d806a897b14b425e44f78a5613da038c11b00e101b608d806c88cb14bc232446b8a5e11aa05cc119017102d608c80b4816f046405b44f98a5613e227ec52b09f913d629584f489f714ac27d44678a5e119a2c9c5bd0b25172630185dc8b5f180c2e445738c0615ca2cfc5af0b3d15462d785508a9f17dc2a745db8c42176a2eac6210ba9164631085908be718e42f945c58c7217122d3c6390b4d17d632785f48ba7193c2e945ab8c9e16aa307c6170c51150631885408bff190c30945fd8c82189a203c60f080d10162ff84048bf717f420245f98bf610122dcc5f908090ace2dc82b28b6f16dc1594103822a040a082c1150209041e08a810682030454080406f823601ba084c11502113f5e1a68fd69f8b09747e24fbb82363eea7cac52f1f293fae10f8f8285ab0b0c16a430b858a0c2a1b0c2c706c13d7e21883049dfb14bc77e42d385860b4a1b1c2c706c50d961638364861b0b1418645b584e63d7a2c1c13f056616d431c85828c0b06f42c481548b770acc20286050b7516c62d882b28b370acc2de85ba8b1316242cd4fe98022339a7f3c07300953e260a98127023d3c1603980608cb70eec1838f4906b9061e0bb81751c1906160c282b9030d114621384508b1f196c2c745778aee047a187c3c7061d191e30b86468aef101c7c485768c8b3c143224fe5877e18327f1c15f02a91836306835c9fc310bc7844fdf83d63c5a228c50b08a1184630884069fbb10c47804fdb822e022410880b89fb300740ca80351f5d3f5e297819b082611aa30cc26f01f5113e0d4807e860710a422783030ba218627eac0bb01393f4e0d8808088d314bc2344fd1891a141a7e7c26309f53f3620183ff01463f2c0828f858ad6154a18cc2cb06920c62328c4050ca204222bac25d0a56062c7c285751f893f2e05180b49f93045c12f803501d53f1e15e804101053f1629583e108fe13f27e1c1cb03a232527e0c2c706fe0d8a7dfc08907c63e927dec6230a97180c2a54fbb833a0d44036453d822e14f232ac119042a02d47d484c08b6719542b4c6030ad115d632685b28a7f14fc2ba461b8c3611aa7dbc1171f6d3ee608b821501123ede05c856301cd3ed613183e909f23e3c25e4fa582323e927d9c2b3016e16d42abc6390aad3ec62da82b29efb3df41594faf823202e40388fad8aae18e42a345a58cb616927b0cf6101d13eae10a84bd01723ea631e855b8c06156a7c9c47b1f2519462b585f88a9301cc19c453b8a7615222b5c65b0ad517be32885ee9f4f017422e42d985860b627d2c0b90ac603aa2cbc5970c5f190c3174fa385be0b3a7d0c097091d3e7e7cd82cc9f3b0b447cdc57d02413e662df82d08c0f181c2034f01880e3c041814f97812e076a2b1c5630c9e155230fc53b0c3d171e31d86210b8d161629f85849f2b06741a8846a9f27097427e4f9184c60fa426084fd1f1f18d4326c64f0c993e3623c83e109820dd42f686349f173e2c1684531880e14c43034f8b8b8615fc091457d8afa17062fb85c08ca318e4328455d8a7e15722dfc4070b7e3e2632086068a7b0fa413180e70ad214f432a84fc9f0f08e47944f85850a080c1594f83834e05127c0c52d04120a1424f8f7f856612fc7bec5390b693dee7b080ea9ebb10147ae83769ef314a41eb84d91eeb10147ba85109eef10147a18f759bf217e27b1c20f0a5a3d8a32cc6590cb6192a7b1c25109b23d8a7b9c2691ee30a441604f6f853207e27b6c361079d3dae15f8f69856e06027b3c2c306720c241d382d8971707bc0f98b8a9ecb0c2419c4f038b660aca4fec4071e06054a4c2c98500aa014c4b54985930a01444fe42d785860b5a7b1c5111eaf3d5c15949d783d6320249ac5290a5a24d2302c53f0c0918de294852d13ad14e629c86369ec310142b1864f0bf50dce1eb83eb06e5074e13e81d29ebf011407c437386aa10141b98f5d8bf617b632785ec8c0314f430084049eb737b41c88df68baf180c2eb4f59840612841598f431eaf16c46fcc65b0cb137c618483ce8b4337e41de8df083a7094410181b50566074c2d0864f0b65157e318855e9eab069c7a9c26d02c9168e31c85a29ea309b40ee4f4f84da069c1604f4d8522091a2c4c6170b113c4e78981549e970a540864f498af217927a3c2c5061d3d1628b84b68b53196c2d445158a520fe428a4f438a5214527a0c64f0ac53cfe29784690c370acc30f86210b6d18262f285f18c6219122f4c65b0be1176630d85cd8cb6176229ac5e9090a14d4315458d8c12101a29bc5370b19161e21883071e26055a2c0c5370b0115e631885cc8a67161c08f85330af115fe29b857e9e7b10ac7844f3b86220b42298c5310aee048a79cc35b1e6f0b4479acf0d0bc11536320854c9e6707b41c78f289e6306ec793835a9e5f17dc2f4460d8c1a101a796c47f1e57101c1ad860d8c1a179e30b85e69e530d740de8f278bd217dc2ce4f17880e3c5c0de409381c6024a792c60d080d3c8e09185951e4319042bb4f1f9e363c7678b84069e37072c0dd4f019e02173278cc40703763c5e3068f158c2e166a787cf0f060d3c4e2c585d18bee1742788c3051e1f3c142e64f0d8c8216fa785c07300c93c262038f0302ad3c1e31885869e0b14cc305c60b080d3bfe77f84071e07161c780c6310c153bfe0b881569dfb0d340cd841308d1) (ReplayFast.packedGroup 6 0x4276130909c8a7b14ac29e446786a2119a0a5c3e921b505260a582bf0291000e00780028bef0fa42fb51378536044287ec27321f944d61518522a2670a8c08950bf852e42fa898c46d084144be15c82bf03f144b61a8806d1f7a119a895c40f097d44a60cf818088d3064423445b784a2080c2db5127889211a2892c1a122470a640c05121857e0af40ed511f851a029c2508125223b02dc0fb85a50aa517b610a84be86ef022405c83770bda155288dc557016d16be311854b0b5e01bc00782f49f6708547d9511988a6149227ec3e909f9186e0ce83510c35445e06487198e321c5c20546db8db21b6c2054945818e251288ac23703da1f6a29ac1cb0a6a0d62889c04708720122298c15f0a6127f621589fca22307e425b510f88da1172886c3351e8d119e0ce8466a21716cc0744f63833a0d447b15109863e0c322b3c56700e1437e10890dea20f0eec7885105841a3efa7bfc2151efd42261fe90888c6b18d426050df8036066486f80b8a20714ec2db4de38142081c805810897572eac61e4a83947231bc1b68de294730dac1b78c62946f2a0c51c8137146d2a0e09a813b1505440606980f8a1ff00bc04050fd808a03ea87dc1a9010543e618d830ca1ef09b40ed50f589fe13b2879c42b080d0c3e162830ea1e3123c1118494a1df0d941cf8362a1db0db41ad4609885a0eec1ad860909b916b614082410b5a041a875c18300c143a628b845aa1cf0e4c79450e5872207ac7944f239e4606ea871c4c309213c4e7af84311e25438605a90df8aae3ec286ec3fd051e041a86dc26309f1314e136827108812eae5d580ff18a543661d0802ea1af06b40d08064a1ab06741a88468a1a70b14868c453066d433e14f84550a4d3eb67d6806ea19b014414581088bf70d2c1ef85faa197085425e4003801a000a864c3bf06b5431e1b590c586b23cd679a82cea1870a7425785269fa309c47e84ea5866a0c2a74ec39106b1170e2a885c2982b305474e832d065e3a5a74ecea506563a7260bc47b1a49305660c8c150652305a860c1a300ba01fa85fc4e70a4541461509050a17b0a7429150bb843607e285cc475087942de14485ba9d233a6c1748e90a16b12cc859c3a3096d42c61e28364a15f0a5408950ad834e099c16050ab86e20b3a854c457034a11d282bc42f20ad429e28b84b0a14b0a5406b8110a14701cc7f38049214309cc07b4fa79f4e116a84fc08701693c0e13e82031e0542761f4803b01d216cc27d509b841e11ec25e5099853a12bc291509786360c2a84ac1b10105424e0798098a123158c05a508f85ee1092846c32105a9422e236841f091210f268cc2a108b53156236845e849b347c1b58d18849708e411e8c5483c3092c15a824c83bf078415d81de9fc308e47f0462b890a0d6c797862a8c8b191426e4f1984723c627cdcf9b059d3dd61fe828f1ee942261478512a10f37e428950858792036a841c35f079d420627480d709d541fe039802aa0fb03a47dd85678a76159a83dc215097e41e6234861f0c7541de797835aa0eb11a47de806ea0e70f0411e8586a0e33c84090506f877a0d6a836c5390bf541ae78a81b8a0d303b40265067837e4196076809e863b0c741855063803a3eba830c0fb01b13d8608b825f00763d8282fc1d10241047e0978159023d41763db84450f5914ce2998154a0b719342fc50599f2a3ef47dd45bf8b7e0b3a82bc2391e2d41561dd835c8c1b0eec3064f1d9e3a06e22ffc3090799163626a8638882f12ec218858d0bfe105a4fec17113f9414e18f830a8aef057c2bb460584721812828c4590a4d413e08d84050bf614ec2ab806f055a02e2826c0f501f209bc04e504b84d203e2824c29f0219411e1e48362a08b086c0fd50438346020a820c00700222b8281fc25709f240f63268f02a0770a54123503987920d9281bc1f3177d40d60f781bca0670b1c000503184da067c16045c98b920aca817c007165140b61b58c7ea05733d41b58d00a053004471950279eae144a812c1b100c9000e0018b0ea0470d9c1da835aa043004c67d501f82aa16240dd41ff8fd207f60ff82b703f940761da901b86223d7a80cc1ed15b9405e09b8aa4a02b01d4023501383ae124a7e5c0ed1f1a026c04f8243048a3f2a253c509094d3d267a48306a023068c0c1500f8022338a806c2150b75402e2b982b2a01307b467050078a72197a2d6c5730b5907c60038afa83cf07c40f385baa00b36c4801c01319b940061b38f909fff16ac78144a3894a128c29482891f6a144a7fec07300593fee188836705b13fe625d84829f233e442034ff7848609141604ff5876202727f9c27701f518d631a864d09f13fc62fe85949fdf0a6c0894fed837e06ea7ecc38f0726338a7e7cf2303713f2e11082c09f730b0c0004fb58c02198a7d5c01319e53e4e0098cf49f233cbc1ac4f8d81da03727bdc3bd060d3de61de835c9ec7119c30f84049eb30e1c16c4f4f85123d6232ac1171ef5193e1418f788c870a0c7b14641869e3f6231cc52b1f6918c62958f908c5314b47d5462784323dba310c3e31f71185e2958f8c8c2714b432a460382323f2a18cc3df063117de2958fce8bbb14b47c945bd843e3d3a260c52d098112fe29684be81d3045c07440e7822e039a072c11701c903ae08b80ea8a2314a428845138a52144a287c5290a1d)) (q (ReplayFast.packedGroup 6 0x30ae0e58f31227e3c6a324d1c706d6004471b8db11c1a072c11b842b1e6216241da815f22122e3a2f8d21b0c9239dc7738ed489b7130c11d83bf219230ac2f285eb037e17c42cf90e3037a13c40f1915d09b53f7e07f872e9dcf130c11d8e3103d644f40de838b0b3a12d42588f2f0a3a43240fc8367042e47d276ac23b1daa0dac86485eb0b3e06f40f58e309cef08ec1df80c506a60b1420581e107a22012324c6491dce192411d83bf1fbe0d9c1b58ee31cee13727efc23b219217ac2cf81bd03d638da324d21b1fbe460a26ed1f5244e06fc27881bb0c9213727f2c2c500013f7e11d84271fbe0d9c7f2838b246a130c8fa84b5096248f610b91ec9fcb109c7f25183a306486a900c23b2401451e0e49146a47713fc220523988da107a91bc2e71d6514c62158530a21b13fc21e50e7a40641ba81ac2e7071e43127f6c3671fd9129e71d8e39072607bc89684ff06b208b42f184eb0c5e129a2cbc00b17e9129624a848f037e12e40dc859709492ec67068e3b046e40d4873800b0b3e0ed41de8bf5176238c48868e36a46b0dac71c42418b520902919d1b91a3548c61b68fa2a45f0db48a5522d873e12d27c8c42f1f2148ae0098cf0a453004c00a8cf0941f33dc5078e0ca44f130c24752258022346a911c0111c75439e0f790e6a443471c69d51cba396346a7d1c6071f223c347d14e77885e109c73b521f9a1610bc69f521d8026347290dc0111c7948660098cb69daf0efc76b5217802a34f290acd032427004c71d521189fe10ea907c2b90a4d4836218842d1a2d482e10c81faa4130a8c2934f3b9e761102903c02f005606b40a352059e2a10ac7925203886233c279bc36d06163d1c18883b51e6d43b627f84949e6f3cdc8764a0f941e3f92900c1bd0152033a789c31302be3c4a8ffc2390b0d390e1de8e42a3fb10ac2178d56a3cf479c0088d48a3f7004468751a383de478a2bdc57b234547e60068bcca34f469c2584b0984722c228fbc00500162ab27f6cfed092944b61c9912d206914fe29f8664a3eb130c24951f3801a2f128f8c4c3096147be11c8d7aa3db0a740fc51eb852e149a8f4cc4d002231f28f3cbf9001633ea8f2c0111a81478e66c81eb1af1372e11b823b1b95478667b800d178537ae0e68deaa3bf0a8422c8524a3bb07cc65045c7897e171c17a409383a20dc41898092a3b72b1c7f38b68a3b30dc464551d787964422167c36b03960b3c2ca85e123ad47462cf91d0a3af0d6405781b8941f283c30851d587960c328e9cf2f21e5474604880a50371473e0088c72a39b002c60d51cb8022384a8e4c0111c61471e0088e38a38b004462e415782ea055a8e1c0111b6147060088e0ca37f08ec73c51a7896a0a7429245d5879e13ba202c5d50809465e8d3861097b310c45ec4589846e465c2c48f1a8b1f163c0bd42dd8bda3ea405b42cd85ba0b32837c3bd080e3c3c79782e11ef1170e1b5906e8127170c04951bd802633e261dc0131875400e00a9002a377004c8dcc01519e546de14a8110a36b06b403f51b380fe00a28d7c36d235d3c8e1b6836b19813bf60af8f228abb157432b462583922dca2c2cefd027f04fc2c28624a363072c0e48c8ea35f0dac64751ad874e0eac83f51ab802a31ca8d4c0131a01469e2bf91a2a34b0f2c7a351a3839204828d0c0131a0d467e1da8f2c9e4f3c9c1ae519d80e600a28cdc073008d466600a8c7ea32f08dc0aa4fbf84aa3efa8cac2e71601464e0098ad8a323375409c8daca31f004c56e518d81523ca28c5c36d03923e72324c59f0c9142ae17490aaa31315fc82f45c38b860b428c3d17b005146160028b3ea3070efc2138f2aa30305647f3517f89e213a28bec29f022145ee0619179875e00b28bbc0ed013545d60d581b1009545ce0ee826f013545c615e826f04da02040234f3584ca077274ece9d05d23cd2896cf2706b13e6e1748f9a976310ac3084a0f846e167c05781bc92f703548b74945854212ca4a1d12d176124de4a18945126e032c4bd4945819a25124a1c943141e03244b9516f84d203da5ecc2371e3d10a62148c2508563022214c4290862303a5ebc29f08c1283616d8bc292e328344b880a3121924465ec8bdd06522f5a474c8e912f20284488516d977e2ef411b8bb6a2d711bc22d48e9815a029c4745169809209cc0255167853e044a8b2c1a30101456e8ad8bb50392306a835c1210af741ac2bd5163854214928b0c53f0c7d457e0b181610581457628484b2a2b7072c0e88bae859f3c8478685fd02420b3c20a84829fe33fc424251598a2e12ca5d4c0111751455e1d58098a2ab02ec017430788620c1a600cc0100222f2a1abcf3706ad454e1d2809ca2a30f14877514f97c200445dc514d8022336a8a5c3bb085a3caa8a4c12520ad451e09b82e71f35451611c842f1e3d450e26384b0a283072c608513f8b3a0ed42e08f3b061944f611d83bf1e5144ee0098bba985708ec1df8f3097632ec41b88c2aa27300445e14f3986163d1c18883b51e7144b61b5836d1769403608c900c9bc704646f14f4f8a523d3a7d9c1191f65186e08d861a9ec7046c7b14f7f82323dfa86fc11b21bd3dd608a8f749ec30f9c7b0464f87de193a321c3ef0c8516de13e85b6a23f081488f45fb823617ea781c2511e0518a608c8628a24f067489650db8322449a84fc20d213d) (ReplayFast.packedGroup 6 0x36c12348978042225a4b4c3a91fe925961d1896387520d824afc3a507560d82472c1ad010522b65fb8bfd06522fd2455c23d115308e46b048a5856e0ad40ed488f84e2141a39cc4b50a45196627185228beb138c89a440387ea135c288865909f10f661ec8d9b1dae3b4a1ecc3d91dba0f046ce43d9877a0eec6cf43c386020f642fc85f507850aa6201821b14b20aa217ac2db05e91c4e16d83328db712640fe469d834a448a154c2a9022e045436d4403822e0464154869b0d3a0002154c40314b20aa2201c7390e26100c1548a7b057e08648d9888f11470344825488f8052016408c86ad8b5219be33786ad0001220e4448887029e223a39cc2a90536100c13981f9057e0592389ca5d05511c3616282c30e130c8c220440385520a6c85d81190236100c03986690cce0002201c2a90536100c03c8709058203c4086470994f60aa42018079151e00fc14d81190b521c2400081810cdd1c267b586ad8d4e053c355466f8d52053c35645a98d6e1ae4000440385520a6c53d811902362a440148887224a22240a78def111d0aa608a811912fe02f415442d3852207e2154c2d31fe60aa4169811501f609cc38642ab83520592154c2d30c322394012802305a60e9410d871314f604541558269055225d44bc8973029e25a4860870912ed0aae16980fa8553045415487370e720002154c269022a1c6413482b5018a100c15582a9029e19bc27d864b0b5208fc441811d14aa29e40e68a7503f6124425584ea910704544b1895f12ce43044b2870985b628fc0af8a728cdf045411c8a71023a1c1c384800085a7046c08a866f0e26086c45488ab01e201cc012807900823dcc1608299022a29ec4b588a305a60eac45242d386ce0b2c16988829157045438648a9874a046c08a8045007e22a433688ad075e0eac45382d3206622ac1658a6715160e4454447138e26045438688e5130309cc0d4803f02c925fe34f86a10001239e13790c88e271c4c473807311c9239e473821b1c8e03e2393c7270e4a0002475c71b0e3a0002473c115023229ec6cc88eb029e239c14c80f912db0aec0fc496b92fe053c4b548a59306053c4b748a392da053c4c048a184e60592441ca4d0016299a389cec91106228401188a3012a045438688a50e12290c38948a5822a3b2444188a111461c340118095043629ec00087110e0e44bc08e8f7314de29c411b87189147220c85d82b501ed1c36385870d0001228608d81151142366445248a19d92046c08a88a1110629ec0a788a3224a45e2764cec711cb046c08a866f8cde19b400048838232046c08a888311ca3b1e139803f01f1239608d81150232220c53d88e51b3223ac0a788e70532392e0d18180953309a4123444f807e113a54bc04101f12a4601482191b252a3e14d80d1021929867c784c094870474530800b1485297614d90ba94b30a6c0fc4a5794ae2a2c52c83711531295e52e8a5706de2a3a52ec36b06da2972535ca9114d60e4454b4e47856a07e2721c26f03b5364e13982c1034e364a6f7c0d11b3309a47a64d93835200a253dca65002229ea6b2c28b020d25c610b8f7089bf0f3c87a445188a2142c26f48e991d225c26b1cd631aca0ef41df8ec89acb3b341e08ec69ac736646ca83bb1b2516862d08d6b1aca0eec6b145a18b420f041df8dee9aef3d6c6774d739ae6392c6ba83c11c7d35ce6bb83bf077635ca6bbce431af5191e18483d28c2b35dc07f8cfe89bf137c32386149c5b391c7138e2d06de31d2723ce47205a31e2723c37106da391a89ec11100c144b612890daa1c7127c67750db841616c2864c09501ed3fb602d810e8b27164c3324fe7836201fa7cbc299034a0b027bcc3ad091d3dd6247827103b53d8e1d082d69e9f3fd42494f3b89fe124279bc4251dcf107c0d781449dab0a6c0fd4e778922123c25a826f042e3e5a737c2350969398e0f08e4584920a5406d4de384320512615c21f044610925d8c3671e752a063df87c705b61f3253fc39f05ad283e9158e0c8c9339bc0bb8e0a8c3705bc0ba8e448c0b0dac8ec45f182de05dc73145e584723cc22cbcf85020d160e1438de28abf0fd47a7437787c60dda26ec52f1ec5136e297861a894f14a47ba44a5885e1812241c34521b50b3e07680d8846308840ee411f823e3f9a057c013015d06f61338246819f13fc27440af8462472426d83bd059e033c2af85990bca06f40578f78859f02ac8c6423180222ec48e18483002208c471a8e0d059e38e411b84ff094e38dc2528596894f43cc2158f2f0c223c5c057859f1fda0d62252c3351e6e31dc262838509fe123a241d21b002238342178a0e8463004c11884dd09060e4c0f7913d002207bc1c984771c7a129c27f8367094913768e3836b0462488c89684db846e4702241d223046300441188db0846b085c0fc42318462136c76a8c2a846317c420691c3077a471c1b585c3039617847988011000a3c842fe8235046229fc54081210246120c10981930b05136e2f883bd09b6471c2e185e50bd600442af859f240238f226dc3bd09b60d9c0088e3d047610b426e44db89b6486a2f8c5f12392470c3248e771dab0d9c27f92269cef1924615c4c309fe489c87181bf1856078c9164c2b83723f3c2ce81590b823cea324c6490a2e48841b592212386072c615822d09de13ac1da84f10c55))) (q (q (ReplayFast.packedGroup 6 0x133c93d8aeb00224aba80cd2c520322bb2968c79d1092111c42752cf9e8e211c9528c14a59b2c2c965d2b115b14b1695881f316654aa63f181250f39499e93386b2a4f74b1400b8aeb099a089c111821d045213241d183ad0752133c4b482d706c24aa4010927aa553464435986c5255238b2964c25104ba203a963c45503054b16575822304521abc01083ad0f7d41d615f82b71ed6060c027844320e94b0e355801b0ced4b065f08f1f17fd4afe726813b1b6d4a063f790590cf9350e5858b1903962bca575d2810446089c3a384cd043a08a41d183ad005e2baa672cd4319ca072c68e52bd8ce200a43ad86a30e961c1c03180a100a62aa2575c6a324fa2b5e56b8add03962baa95dc1ed2573346c1c78d1ea503005c11382290d4608741d183ad0752133c93e875305ae4a04697c2e905da34ba95bcd2719de072c6ac52b58ce24ace00e8752a56307bc0f58b1aa55f4abc57352ada55a29ec957cad7026e2b62956d19125523374955c13b19f94aa609a92a8960f2c1c579919503da1f72954c13903da37f28c8d191026a04ec70c52a7803e1aea635cc5d027231aa952c7ed0fa206d440252a3826e2bf2950d2a125462b540e4874b026e2b3a951c01515f54a863dc874714f607b409b8b06964f2c9c1738b2895ab07240f68ad4a52f4a448ca929f252e2c5294fc137161a0b9c587529d826e2b1a8cacafb232a2be2946d28d15ed4a6e3ad875305b61d8294cc01b00421a0a948d2911d224a327dfc7470f7e1b9c3e480211f7d4a3e124928f0f721d1c3de87bf00422c249468b1d026e4a5e0f68b4a963b283c11c8b1ca51f4a3c3a587530e9e06d494ace91164e2ca41738b2c9d233a44949c2ed05de3a32948caf71b9e0bb46ea528fa51e1dd43ed87f7023a008457b8b0703da2bca947d28f250a00840da8777023a4642947cb09023a1dcc0da928d961604dc5964b0995ea2c2457b528b818e3342944c743023a1dba943c1eb03da3142942c74b00421f72941d27b0f7d4a0693a927d004249fe0088b0ea4fb1d2c0538760a4f71f743a9881d1032029c934808b158647d293cd27b05b61d6c93c877ea4f71d843c292798042047456b5273873a49dc93a9272a4ef49dc3f480a10e5149de05180a70e2949d66958d3905de2b82939c39d12ea1d4c40e926919c604d45704ac3826a2b0a938c1b5188532ce37786f905b61bca64ac08b010e1bd262ccca51966311c64a80af18b149be02e8f6aa4db01fc935c44f00821102934ccf71a060e3c67d52678d4604943554fbf8d5e3efc3de52658ee600fc37552638ede00fc37149df84aa097c12d89de938327241ef89c0a4c308cc1fe82370472497e082853f0a214976297819b0b61496e1fb83fd10dd496623e820f0979495e04a81daa4ab0e4477a525380221512928c0151d41493e0f0829314dd49360f58794a49700540068c22a49314fc7a1524786fa0d82648cb251b92399c64881c9141e07f468a81eb01661ee453986b2a48b44844528182a4870e7c920d047022148fe3f482db0fb948d60d08180a4570e9c1d08360a44f283c911c0111a292a3619082d88a8b485c68144fb86960f9403684fb0c9a15121b9c355151a0dca910c08d01161a6a90dc87b10ba11f43eb4f7583be08847ba5117a22e2012902cc5d002230f2900c0bd01353b9e0a483af044a3b9a8facc5d18c62b1463582ef02721d4a871c85b10a21b143f280a721c5476617e91c723b22be457d82e7239147668e381391b5e0bbc8e4c827082220928e3c7670ed2103c3a951c390960b6c4134ddd84d609226e5c811089a1e5a455c8ab1b952a0e5418ddd1bea0dc46344dcb9bb2372c6b551c18b66039a8d7c3c1047a20128c6ce6503a23212736cda5088118163028e6d06de321a738d1af1ce1316e62d81c91b1d460e10a84790c6145e60d3915d84ce0592758c225009a01240d38cc18046051264dcc9b039207447584c9b9982072c64d4a61811602e22eec20f0bba11ec5304ca39946072c665513f833e060a892c011189d432615c8164a0d7099c06e504ba2461ea2816c495013e31fa7fad20503753e6e237845e9f1f0a8c0884f718b66052a7a6c2651cc52e6e5c08b9b046e2e125c0c23d04722e0276ec00d02113b5e09b86348ad30acc2b480e69b0300541ec4a4394863602769c80f101a11e43ff4ecd8dea0b2c3784ec98f0200ec4174def806a00dc3bd4da5887606ac0b24d9b802e02da6ccc1350e9d362e02d845306752c161f683c386820f0a548c45703052a3e6278c7f03d6327a545d17703b52a260a4873f0d4e1e343c087710926027423e808b14ba31bc09d8cc094f72c545a581ed165929e61098411097d29d60ce806e94e708840614a71a1321182537c0db04d20922533c27701ed297652c8af7160a07345624a5994b22cc40e88ac894b3072c0e48ad294ab2d2458081cb165929361dd8f0e9487369411c8d8a8cdf19bc2d48613101919be521866f029e184c3c64a438d56184c3d848159ec60d82409c813102a102a51fc52905123ec250ac4d70c71265e0ac923a8cb710b432d4989810e24724c1cf85020125fe0e5906a91df14a42dd48af932e22bc00e88ee8af707242bd497d86360b524bcc36b1f350246010809092ef057c0e4877092eb25d450a80a312f925d605380a1131125ce218815292d7) (ReplayFast.packedGroup 6 0x222c8ca82ef05d2379a445caf91bbe04e46d74889823a2b1444489490116237a444c08d1311221e567929d158922161a483df25bd17ee294828d1f61169e01c83df0692418c18c88ff0ba614a41fa85f88b4b264c47e89a90b4a22ea2acc529204d07de1138146839f0d241ef92df039e16ea0fac03103ea07dc44b85fb0ab2169c48e45fb93d6284c505811d2329169e2ac8a23143a447c4ff4559a32a4a7c58a812513ba04744fb41f78ab217ec0fb801b0b4e465494f8b15166e049416589db023a27d22d3c01b0b4e27cc4ec8a0301160964294828921bd169e1088285024a242c88e41f78422046444288c3118a233446c88d504b20a140538a3f0b4e07da442c021232a4a7c58a8b37024a0b2c46345fb8bf6230446588cf023a00848ca45fb803617ec50389e713f2285c0458259051a14a486f45fba32a4a7c59b82cb141204744f445598ab224144868915111a24044898917051a082c1ef83490236096447745598ab2221c44588891122224c08e8125059636ba2acc205023615644878907124a240c48c82850a5209641ef834b0b75156600f9195253e2c5459b8125059624220fac031117207d447688ff11e623c447b88f5110a0964294828904060f7c1a4811b0b7507d62ac81f5131a26b44d089ab0b4b00e48314559823222c445a88bf1166022c1ef8349059614a47ae41f5840e04642ac834f03ea029c4e98993138226a4294828904b216ea2acc2070232263c4d189b3137e09641ef834b0a5242da0fac34f003a357c8ca85530ab2155c2d2853b00e207d44ca8039138507d610381190a520a2451f85fb03ea070c4d248b9932227244d789cd11f626dc45c89a7014e04641038d5f04b2155c51f489792de225c469496f803e006c48e490b80262c3a464c03113fe267448589fb12de232400f80a115c22b9c1738ade933304d409b8b2091c7238c4cc8cbf2056186a4ccc031115e266c4cf899906022b8a65fc17102ee2ef25e0cb4f257e2c5a5a7c135026e2d1a4a1c0311c5a18145688b39027222bc471816f12862f022fecdc11b8e0dac6df44818bfa1202441c8af0042007c4414b399df232fc1b78eec95a32ce45688371169d18163028e711d01329e64c8c9f06d6324a51cc2cb192632b465381cb147131a656582ed19492e5e5418c9b026e38b25c3cc691976072c64c4625970e18945cb437386920b2c0458372a10f14a4141908722594bbe01080b8a5db0d2452b840586320f7c2024489844612240ee5189851e14427b8cf7101d13fe61d083a3247118b60e88ff9026e46243164c5385ce1d4a24bc50518a6125a975c4b325d30a5c29250e981da02622b3c1950acd428602490a1009529960098a64949b10b4526469da1d21a74230503586d640d278cc42f1e314b9e148829b01b13c0e0e48eab06da3a4a2d5c251036a3c0c2d5823ea5cb38b409a8a82a5c70ebc1d5909f85ae0c8a2f7c207014e02d21bac4f90bde0dd24b8c2932159158e132897081cf021c12d909f0ac6039a916c3a92459404e15a82bd03011336266838520254b6e1cd8360a5af037c06d826901f5459602e91649f9f072c0af8fce9ed306847b48144a2e7085c0fd9157856a077286ad1730139424606d90af01b9413e15e82bf03b93e7e17481351f3d40fe177813b1f3d401e826809a9f930e9404d43c5878a0d8a7dec3f525b525861fa89609e97180c14083f70146154c2b581049b4702241f1909101cd159e7e480350acd365e28b845c9b2b14ac140903e9b0f012c07c4d6b81a23d2a0fbc205024a07da389c3430e25083e23e820e9ad3016c899413f9fae007c209813e8b273d0c2c9817a8bb308940a24333868a112424185d9066535861f78289093a144480384be81d30fa413180e89abf007496b4b85a50e275c61f4b818542148a5bfcb7f17022e12454c011188d1cbe16382c3010a0e243978d951b2e0dbc3e581cd1b0d1cbe042872f05860b1c1c488a906e21f2c0e68d6098b70a448564c5784d60b02454cd690e5f0b0c163808507121cbc4548da306da316c3e548a983a20dc43e5472f85860b1c1c48c571b2a365c0e8836f0f951bf68ab809e8b43036416382c50b42201c39786fd018e35ac4548d5e9f5f0d3c00e820d010e3eba53ac037010e2a72158d0d51f7a29d2157d04f055e0ac47d6cfad017125d623386230ab602d405c801d12e94b8604380890f950dfe1bf836089fb098c27e505b822e0fa482d85f6a5bf0b2c7ae4ec584ee2a5a17bc2f705ad083e10784c09d1b0c2c1e74e699d1a3b1411c8e68a5bb0a0408352db8936144296cc0a125af081c05b49b1822a0d1c029896787f619424b0c4a10a21238e471896111fa02b447949618142028c4d848e392ce238c05389608e270fcc3894659852e196253ac35114e929861068a60a0c7022c83152d5814602da831c34f041a418a30dcbf90c36383a969c26505260b027b3d09721f23d9c4be52c5865205c42c352a7a4d233746798d011a87072c3e64ad795ae40646a188e915b12b5e35987b924ee2b5a94cc6af0d9e1aec2098a54a4f74a64953866693af07bc4eb4aeba5624a32267caeb24f6133c96292d3251a132495892aea5a7089c11492d29ca34b5472852c5a4f613341138223043a08a43dc92c525a6350a96ac1cb1c354b161148227258a4b4e1d6802ea58b)) (q (ReplayFast.packedGroup 6 0x8721bbc47f011a14f21b9c37306ee0f841f1895286ef0dcc4a883e914510dce1ef83e507ce256218ac01d14e90876165831483ef090c275414d858a016c19c410383ee12242fd8969075a0ec41d483a3020610cc21a82c7005e08740d88083009a299c4bd80d1029a1f043bc875510361af440f882311d60474051835519cd05362fd83b1075a00bc1d482c30866122421a8685020608740d884890bf625a421a82c308660ec41d6802f0106013453383730752053429f868f06ee07241ffcc6919510dde1618c631116022c352437384d613142648ff70a0d08761d883ad0bf600bc24489690752040c219843500960dcc7f984010b420ddc2d2821c86ef00bc16382c30b4e05341ff84770e921d6454181c91471087610e84d108ee0ffc3a486730d4a1b7c10683768b4b0eb41d483b112d2012c7f985a108020dcc01783a304d60b1c16184c50992141c52b84e3096e0a4416083ff03121d243ac85a50e81169e1ff87490ce61d3435286df04060dde00e83768b4b19cc2d385a487ff0b0c17783ff253e2cda1ffc01f004219a21b9c04b005a0b0c04e8ff3080216841b983ff0596465400f86888d0b0dcc1ff82ee8b43027401687c10ef21d54342888900361af21ffc37307fe04743e582cb0f890ffe3c182cb0ef90dce3af82cb0eb105361619294820717ec24483a307520ec41d68969020616840a6881b0d7a1fe404581fd0d7a207c35887de829b16841ff8103091217ec4b483ad07620ea41d182c705860b140fb802f03fa0534219843509fe1a3c1e686b5146e047435487870efa0dcc3c446b58ec61d44352874d01161ac60539270829b0b0c1779195029a1a92347c2c30f0622d43af45a1820614fc0fbc1af03ed14fe2fd83b109121ac41d687c107460b0c0178749004246540fe86b10e9200843e782c30f76029c94f8ae687ff040c24485fb12d20eb41d883a907460b1c16184d1044e0874219802f07fe1f043e787cb0d621f143dd87490596029c9728ade87ff00bc1618a5d07fe3a440a686b5036a1ae21ffc2c70586206c5cb8754829b0b0c74880210ea206d43a64103891217ec4b483ad07620ea41d182c3098a1324219810309560ffc0a687c10f9e1f2c35887c50dd21eec97082cb014e31121ffc43304ee3fcc28391750a2e11d20a6c10321a610d421982c705860b1402683ff0a0e053428c851709c200bc16080dd212a29740d2811100c2100497288e312850ffe16382c5056a140c1e683fe820710cc16382c50206141c1e682b504ee0ffa200c02f0dee206c36388310f961d7c347802114e90ffe06e82c7058604442d083ff126e14fc20086052362214c72d83911cbd14fe16382c3058a339490684a718b241bc5c344a7839207446924401880207240e880131d3d100616382c318b2328c5c3824b0722200a1ffc2c705861cbc61d8c5882070b1c16284ef079e031426990b50932140c7cb8401066e0ce4221846f009e0b0413d829b07fe040a200c461225e11d21ffc11502321a820a6c49909a60b1c16281af08ea0b0422185171e8a09ec14c829105361184277814d06720f3c154804f018a040e08183ff10e20fdc39e43ff88020ffc25383f50e55040e29f86d70d82214c393886102061b1a36bc81f11d620b408186bc8d830f7c161834905961964438873d0dae028c53486508cb314a47bb453f906a1b0438f88410207028c8c4853f020517ee2fd848984e212222fdc96903ab102c267820b086a07542fd83a907620eb435786a70d460b5c35d802f116917ee267820b086a0e8c1d483ad11721d1c3ae85fb0116131432c81fd0e9e49f4938874a917302c41d6802f07520b5c0fa88190f021f2445ac11d05dd07d605883ad005e0ea416b83a306c207d40fe88b500424a0a45ac1fd110e4a34957808b25621ee20fac0b1075a00bc1d482d707460d8425584c5172e22c471692af0f7207ac94641d58816133c10581d503ea02c41d183a9075a13141b082d7005e17ec4588a5d0f921efc541929f166e3c8c5a148b185ae008497288188bf70b5c1b087470eba1d4c0458a3908661d5a2d1c08701121f22282c0b1256a4af20fac3b10816075421a90b50daa126425681f507ea1b22105c1af028d07d626783b103f244bc35786d50d4e09ec14c829b08ea051c29482590d561a7c22186a3031604547a1820b1ead075621a84cf07620ea41d184d1075a259423b81fd0a0a42a441081d50d921abc35986d50d4e1aac1fa84a104b2062c0fa855f14ee2a1c0e48a5e83eb0b5c21a844308ea06c40d7843303e907560fe8435023207543f2878110a21f2442f87a1014e0964250818b24d2157c0b88d1483ab04640fe8435116221bc3c287e90f9a1e9412c82070116062c2fd8b850b460752458c11903fa10d445880a70f721fd4045852907ea221421987e0916304640fe926911621dcc3ca87b90fea09640c5828d041a022c29490e09163224c045812b0f25224e9438c42904307f441588190f7e1f7435d881d0116029c2508c508a0b07f421984ff06160f342828821102620643ee88170d7620741808355014e3502282c43306160b5c28286c50d921b3435f86c306020b2c16d8ebe8a0b07f421a850509fe224c15c81b1035e00c4947489383fa11d40a382c108c200bc14f927324ee49e4540488d868614a41fc840485df) (ReplayFast.packedGroup 6 0x20b40188f5508ce110c8648526806316d409780310ca613f408c80210e5e16bc40d855d07e60d0c2fc82af11b915764aa855d14590abe08c83f30bf2257450283e301120154157481b92b628cc2aecfdb0aba17da2d7c8db12ae28c45178a2b069e14ac2d7472f804208442098fd716862bc45968b370c4602bc2ad80b689fb206c1a784fd11c224b4497892b124e14bc2d7c3f320b513f61a7811b0b5e24cc49884fd125116be00f834f0332104c2d78fd68ca716d4397881b123a248c48f89211236046c329482d835201fc16082a300cd1cbe08c85b50e5e3e3c4168a1f11a6287450c8a2113fe261c29783e9106120b61f18089105a235c5128a27143628044c5852b10630a2c05189b0905b14bc41688c511a2229c1a2828b00ae235408c83f301461942416c19b0422006c4c283511f591cbe44f894d128e252c4a789490ca70d4427ec3f30bf113765568ab9026e2aaa233c83108ce22cc4de89b9137626d41f484dc88cf1cbc416834f0a5613f482d86530c3e119c4e783f313891cbe45d88b70e5e22f2418c93b1272227449e893f12820fcc1a1811b0bf120b64e589d1138e27541f184dc8e7b0fcc39e44dd87e6137240dc89911022254448872f113516f627f8f79091e0ec421d85bd09da0c243efd0ed03b209b427f848f04460b5c19180450136076a2dec0cf09fe123c87682230ff23de41d183b108761d440ec826d052e16f48af82c10a4e06a4221840b0062076c84f8085013607ec19a8d6b0fbe49ec0b08aeb24ee1aca3efc74b0ce21d9c351820712e9058693d92ae819f13fc0ec843b09d63de40b087df21da13fc24781d908760e8c0678f7902c2206c7a94161819e13fc27590ed03b2123c11183cb1fee0b5c0b0832290370c7c1b083ce8ff313fc262848e8f9f004c59d4685910e1a1463546ff8dfe32cc37786e30de611242098ede8f97014461840fd81fa0e2c93b80ad0d6513d61f084f48bf314ac1f085f88ea343b40ec826d09fe123c16282c70ea21f2c3e787df857206f23e7c22305820a5c1e780ce8f970f3c27647c5835611d23e0c0151b391eee294878987fa22123c1c52b06920f942fcc5f90efb193427a4755854240c23a8c4ff091e43b411181d904da1d4421d877d05860b143aa82b9052e0a8c0b2804501b11df616182c509fe13ac1228755a2be0c8a3a8c4ff03563fdc160870d89d6146c37bc4cb08e9076637b84ff03b213ac85280ce83b31bdc0ec84ff087a123c876822321a63e3c899870d1fee1d360d290248e1b1bdc7c780c509fe123c91d81d907460b0c162847709a613b4069832300661c344368f710df51c3687686f709fe123c899923b03b20b1416183231f1e13b406980470762026c03984c509960c440df877d0e991bde87684ff091e088c91d843d03b21bdc16382c509fe1c343a884eb0eaa37c419b846f1fed1d56033806303464b4a3a8c2c505860c8c16390d309ce018c1e7804101b11c3606790f521a6099414b806700c6068c16046f789fe123c26584ff091e43b4111875109fe123c1d6870d0ded1d4627f820b08791c361d8802e8def076416382c3058a48ec27f843d091e43b411183b11fa61bdc19183cf22e21a3c0ed46f783b213fc21e848f21da088c06790f504ca0a5c0ed82c1013611bc38680ed0ded076627f848f099607623a0c39303e61fa21bacc4d188230fc62392c51891076691d81d9019e43b427f84eb04ca0dd41a9843d091e088c0ed87550ea107661ba923b09fe10f4188848f21da088c0df84cb07620eb41d184c50e82102c28d846f05ae07ec0a382c1005e09bc0ec877d0ec21fa4364881d10a21be494892ad0112275a3bec77d07220e4c8c2477d86a614f43bc838f1fb22b8469c8d1b1a5604ec8c5477995da33bc6a8903f1a650dd63a683748eb30e5c814475581aa0ec404d4751848e37c437b829308c11d361c58361247613fc21e8311091e43b411181bf09960ec41d684c5041600bc16b874d20520e5c5a28df71de240fc765474d99ce33ec3a4cd371a5a3e7c5724741a41e11d239ec34320b51cbe1f983430a56416a38fc0151a6d1ba613281da86eb13fc24790ed08ee134c1d883a30dd209bc205885106ea1b2404486f88dd343b427f848f0dd2088c0ed46e9810a13fc247847709a60e8c37446f788ea0ae412346e988160dd6428886b0f0a09841f083748dbf222c59b813716191b5e66d851719ad1b1e2f686c19f5202d235ec2370d73072c7f88f1a88a30c6c4be83a705b1109e21384508d6b0c6c35846258c4a07340e58b668d630e0c16c46a9858e33ec1618cf519ee1aa47d182c5240633e2354c2c719f633dc1628cf90d52439c66646a9858a33e490182c319ea33dc1628cf90c16101c30386110af21704790859f0d522ddc166c313059a3c02354c2c719f60b0c67a836d187e0d9c1628cf920ca06fc6798cdd0376048c11681591f1a41a41da901b19e1161620985848d4b01cc89e457da15615f482f468f81da011a344c06322fa0192342c135027631ea339cdf5039a374a29ecc470a7a3142334c669189e34c41b68d488cd3169462583711a5917ee09d8c9a8b4f33b467081cd187916961b7836b188908761ef821c8b4316844f7825914211686130825d13c114fe16d92748a7b0e3c62544c994c215747e2440184b608347db421d8692)))) (q (q (q (ReplayFast.packedGroup 6 0x120c04782af1a4e1fa407e8ea10722257c756408f8906070404780ab090607040548544811f120c92d81c109a6023c07091e3037234546818237100220448c4865f0be60e6600a8398837302b40f58801046e283a070c1c109ee120c04780d901c22004056854481c306d42a280a1015a1b243e6809507623dd2047c1c124a60704241866109ee13bc3aa881b076a36ec6bc80d901c220b45c880ed190207240dc859d0a9e3cbc047835d0146340a416cfcf0062395240dc3611c92005476d47f99af2004466c4755846e1ae60fe87da8cc3070491345ef801e042227bc483038213dc2f782af0fea1fa43ed8661075603f2330d2611a2919362788a0f1b761af427f8e548bdf13dc24181c10157134c0fe87e90156496c0fe87f52312198c2b9828f1a0634543aa8109018a013c0b787f90f2913de241925b022a0704143881b10de02b46818a6d1a2a33bc0f286610c9a031435c879102b613dc0ae92b70b620acc3ec856b0ab617bc0b7810889ef3454677815b14da134c23b84ff10fe098481e84f68d7334546818267037a0adc15c829302ca1edc092816f0eda2f2c78281448c9b08b41b3925b19b2041481c856d0ade352c32685390d7211dc4168487097a21f2416c4d309d221fc06a814b0e091ae66778d59256e3cc435c83b522fd198668a84eb102206d411b86610fb1206e269881b014202b41d586c89037496c8c486630ae60a1c76e8d028ff30a4c80982468bdf09941d58247056e0a4c0ed87a50d56021430144838382134c394873b09061c940fe8715051212844b0865f0aae1fe440d882d0d3e49dc10385ef016e340c6778085026a07243838711043e1ba2416c48307561c9240dc72903fa1c54250881b1a4d1fe6394873b038207f438a84a109061c9427587f9103749dc1d5869e8ff31c640fe87151a4e34540da82370e22198666c848d03be025c06c44838e761ca40e0836706c21984241872d06aa07f4394871509423ab472481eb1a95198639d87290382134c27587370ff2133c0678715051212844b0865d0cbe19342ab866108ee11fc79a87108cc3033c38a873706ce198424a82650296076c36c8085012a17bc34f47f98e6e0d9c394848f0e6611e424d86619d7239540fe8d5903d61c52241c36706c21ca439d81c109a6139438c828309061ccc24d8fbd0cbe14e42ab92590e22198434f81fd24ee432c10a8d4b06de02d2330c271044213fc0ee44838e761ca40e08483094207f438a448389121c44272871906ce0d8439481c1055e1c540da8d2708d33ab41c88ea0855f07f40e0c4d3093212dc25884cf0ff212240e087290e761c441fa846906c21c9415784e50e320eb414182d70a22197c2ab83b1098e13144b4869f150638b48978a61026a051c3834469875212c20e0c4b1099e12dc7b784b1099e12dc72384b1099e12dc169846909621fe40e0848324b613bc1d68489099e12dc26383a9098a25a419b810306c20b5c184912f087e051c0b2876d0ea61d743ab80330a524bb2234c7f9096211a4263810288d3070425884b7099e07e414883ad04f604bc3fc8483084612c427783ad025e496c08a84890932134c19b90b106120ec41d484c512d20b5401784690a5246246fc881b031a198430292e51c5a05c456846618ffe44b43e444839b2e11b4081446985aa20fc415885f05eb0b2c0ec41c18962133c25b81c1055f0b4c27741c189621fe424484b70932134c272882d04f60ae414c846100ce070438c87290e761c84388870f07ea144422686610c3e0abc383818d210e2a4c5328a4f02de2a12157c4cf028e103420d84830e61070623084cf24b607040a28147002e103420e841b0ca60abc8c4865f0cc2198c2e2861f0ae60bd43ce881710920d3423442f590621e943cc834305e920c641a848310110abe92d886f109e1edc415887900ae0aba0e0d25b022a118424481c110de204442787d90eda1edc0c68057106244b42b5810901460ec436a4831948a29245238a51023a27f20e0c1150a5246243318df90ae620c440d8057089a20d45f58bfd18321ef43a781c3026207042d8481b8f261d0c40d819b03261eb421a876e906b015c22692dd181e08dc60c48318ffa1f1c3ad879d031a44b2416c4b1099e444240dc797225a1d0a3fcc4b1099e12dc16984ea8fbf035454c4755a4b60a3c92f47518ece20943c588b50fa5194e968905d089a112443c44f5a282301218cc26722be3692065d1170196031c39642238a5e14b443b41d985de076409d81351c5107662de8b36806311dc26984ff21da123c11181d904da1d44018843703560b0413d85f90ca60a5c14a85630816076c0b282d900661bdc1d6844308da0ec41d184c5028e026c017803f06321f743a9881d0d76029c95643198eaa13d432e83190eba232442887e50d8a225c88f47558eda1fd493d929689eb144c84483f50e510c6632685d309ea0c6441e472f936a22dc00e88f88e1b102c0b287570eb61d743a9876d00662232329c4ff0e1917e6150829309d516f694f91948b6b0d3c1a88347143516be14a80d7021915760098c7689fb30fc5618c3c88cf04942248bfc8667010c155403189fe123c2658030855f0b6c19940cf852207ea018c4ff087643b40ec826d091e088c23b84d30ff20ec41d18f79019e1d542de82d70fbe0c7c85891a50b6a) (ReplayFast.packedGroup 6 0x1ca404782af0382138443180df02d603348d141c1897207f43f4880110d60b943e68491036a11ec0e042e590d61ca40fe87e901421b2425c880107560d64428848f01b21be423c80c72346363a157c4b903fe055c4008729011e0b94270849b055e0d6406c928b0df10abe43584b9055e1f3224dc1fd0fd2200439481b50f9a0d6406c86f9018e09521acc26f03b63e840ee42e583fa1fa4400872910c6037c0b580cd04ab33340f68cd883ff1ca40ab88010502045404782b7057e0aec10084cf10d207fc36482e50f9a085c10f87e924ee12d43b0838706b2095412982570df21e144358165007e10d4014842125590e1e0c6819b0f4a4b1c43343598a5a0acc2cd8fb30ab618fc00b80b5255a021420681df08ee1302172c1ff0d92133c434852d057e0adc394815710020a04047825105ca07f410c84990a2e1d840c187a5031a3dfc206841108ea219a172c1bf03fe1b24267886902ae200404787e924ee12d40da816b09c221ac157c491182d07fe267886902ae2004047821b04421fa425a87cd036a05ac270886b092211ec69281c19c3a07cc75c416b90021ca443180df019a364466881f31add055e04784e310d6055c0b581ff24ee1b2415784cf04420702157c08f09c621ac0b584771e6a1f3423f847b10a20ea4434416b85ca055c394808f052e139c431835907e2138c43583db09a60abc43484cf03f21fa493b82870d920e1c3e6825d040605aa1c3c26524ae25aa157c2e502ae1ca4047829709ce218c1ac83f109c621ac1ed84d3070e1fa493b828704121b2424d816b049e097413187cd24ae1be20b5c52b022a13e432586570ad6166c0838189009e05ac157449b8a56045411082250f9a1d8412e84f90c96195c2b5859b020e06340c9804f0f4a44a43c2438789c621ac2958297022a07f489781f90432126428b85630306080410d87610f9a1e94364825d051606347be90ca85cb055c047829709ce218c271886b07b6134c50782e5070e21a424187e9225e07e410c856304021d843e6849104ba3b5c6e34483941e078c0f581f3096a399a1c3c4cf03f20dfe93b83b10d910b965078157011e138c43581ff0fd249dc0f581f30d92399c1d884b483ff07f489784ab0ac60706434847b0f99055e394808f052e139c431835907e2138c43583db06ca08b426981571a1e341c66f8ccf01b6070423b81fe838321ac68981c10fd207f42558e7683830a1c1bf41578e52023c14b84e710c60d64271886b0382055c3f4847705c90d6606280c9048e09a437c42e5850e0fc41ed84d306fd055e047872903821fa40ab84e310d6139c14b8d2505ca1f3479a826503be133c123886901b611e404b885085cb338469284e310d606fc253847b188625a443441c189ce218c271886b07b60a5c08a84d303fa44bc0fc84ab0a2e158c0c1820110d21f3424887a508f6097414584831a01055e14381e309ce218c271886b07b60d9414b811509a607040ab81e505ca0e1c3e692b704ba145c24181cb08fe339c67591d306b1120e29584f91aa6195c0b8859b0f4a06240c143879e6a077c2678221043e021425a88690d921d8467781370d8d0b961f8886b07b611dc17287cd04ca091c062837f820a1df42b642e588ee21ac2958115037e097424884f9099e192c32b856b0b3604240c48169009e0abe16090130f49055e273836509c608b46818cfb096a145c2678cff08560abc0ab81bf20021252157ccdd1a023cd46a141c1850e139c1b284e310d608b40f68cdd19f6070468081ff83963c6c3e6859d1e6a3cbc267835908f221a20e0c4e706ca33ec43183f109c621ac1ed822d09a611dc0ab825d09f2192c2b585ef19ed055e0dd859d1e5e0d641b38030811f0704241811524b6023c157815710de07fc0fe87e903da07bc24e8869099e0b943e6848909d613a41168f35076a122c1b08cfb1e4e06ea172c86f03fa1fa424e81ef03da337426981bf0392072c5c28d0106fe33ec27f84e910d612541da8367070e0d7467b8cf50bc63cbc1ab90c50c5e43cc1f282e5094507fe0ab808f055e070450781ed03fd055e0e081fd02ad0906408849b101906de12085b082af023c0ab85f30a9e0ea41b081b70a270e3c1c98d0a836f343c1cb8e7482af0abc0478483038207f42f9854f108221842508157037e20d427f81fd0be6153c43084a102ae06fc41a83a90929055e250828f045a17cc2a784cf24b6134c3dc81b71e6a1224245859908ee1fcc1b087e51e0e21b432e856d0a2610ac0ab81090eb30e4c3ac486d87c21df2430c1fd0be6153c26787f503da07bc43087d91e6a122c1b0926890c333740e481cb170a34041bf92689083023c0e081fd0be6153c15784eb091221043fa8811036a1f62420c08f038207f42f9854f09d6122424184a109fe20d241ec1fd0fca1ee407e86b3013a022c29e483583fa0ec41d680fd12d20ea416b83610cd21f92418c8110f6e053c3c8482d901a053c3d846618cc207240e58cb48cc337ac63244f7970e19cc0e48b86855f023c27b8661055d206e3ec849b0fa91d5600a8e168cc30e5c8dc42af89ee023c24181c1055d17ce24d849f0fe9153e43e84a10fe10abe0fe8d1b055e03f43fa849b07621fc227bc08f038246ec0fe87e9055f346c0f98e1281c340dc5f840ab843e3cd2047c4830382023c69380a90382)) (q (ReplayFast.packedGroup 6 0x1c7c3f2838f06aa34ac3f6836b09c2123c69d45f1876212d44af85efa4a60e4a2f4c2e90ea515ee24980bd1ee90e4e93483931c760e44724439387260e5c71944fd83da07cc95c44bb875e0bda1bfd2692576151217bc17306fe0e640ab80fd09fa15ec27e84bb06fe0bdc20f808f02e60e640ab80fd0be217a493485ef19ed17c625d837f05ee107c04781730732055c07e8d271a364ae42f7d1c3216243422f4c1ed05ca34f48e1905108a61ec40b88d548af7127c2a244fd82e61acc25d87f1042a055c38a83f705ee1f741bf8425083e06bc097808f0732103407e84fd0fc6414422987950a4e0cf414582b7009e05140848017223615ba27ec2db1a36338c4bf857b0c250bde25d808f02e60dfc1cc840d02ae03f4269922b09fa138427383a705ee0bec2f486b30fe21f943f987db042a095c1f084790c6917a624792690b3240642f1824d10b6438c42e849f026a11ec69e89791a6509362cc824d06d607b469945e39a4a07b46ac44fd82ae05cc07e808f06fe0e6491592690976103427e8f47061a0e9c17b82fb20a20c442f18599203217bc1aa86cd10e61ea4103849f024a349c2f48cee8bdf216c87186c5093e082409a8d270bd31b1c8c58d328bc749a438a87ed0fca20f41aa81bf0e92339a27ed2690a8a4ae40f687150fda13f4828833708a60ce41d382fb0842018441e821f0b3b06b40a245999a9607b468f44fda4d21c543f183a705ee0bec3f2883d06aa06fc6738d411a6e34b457283011f3d12ee0b9837f0732055c07e849a8947060c0c281a300c5126e26783a905ee132c1b090d50a7a077c33487c9094e169a1ccc4c709690dfe0ab817301fa0dfc2678399098a48b41d6836105ae435490386690292070c3ae4399899e03f41d68965075249a416b92070292070c1cc87531d222b721ccc14903861d2c3518753203207b493982e91a650dfe0ab817301fa12d424d837f02921d2c38387690d46127c1048d271a0633bc1cc85530c6602d425e8085039211dc0ef874687330fdc2f4839886ff05cc25a815701fa023c26984a3141e298c6818cf319ba0dfc9348cf7207242c41b28395199a33e41da84e109ce08dc2188f11101e2f643c187f6894705cc25a815701fa485c00b849b02e612d40ab80fd011e12ec91592b903da1c5435987f10e960fdc10a92d5004e3e1425144bb82e6126c25d815701fa023c017802b035a051c10f84fd1a3634841c78d1f06ca0d8427083670922491c692862d188513f60f687150d661fc43ee87b90392072c309840f0fde11d422a84530f2a019c3f18057141912ee00b84b502ae03f40478cef19c233a40f687150d661fc43a583f7042a4b5425d855319da15ac25181ad028e087c7ec849119ce13841b244a38e2a19f48668795054241440d080630301126e0b984b502ae03f4047812f038600a4017837f093633bc6708cdf19d207b43f884110fde06c423a845308aa1e54033816f1771126e09780fd038600bc25a81371aa248ac69c838f1a8d0dfe0ab922b24d1070e95781c3094503f607e92770d3d05ce0ab808f053a0dfc15f8201099e086410b821b03fa126428b818309fa48ac017842508ea05cc24d44fd8b3a423c21283a705f6027424985990cd21f243ae85a7094e13f22ccc4f90b322a0c716860502e22b4409a870701461a8a2cec475093605cc01782f9074e027424984db09f21664716860502e22ce409b8a828b331c9405186c489b7124c33487c910b621642d38411193505ce26d8bc102e64abc0e1c135255505ce51b822309f206342cc8a0f02e6167405187330e221cc42088e1903863dfa2cec2230d5e1b44367841114f2386431f81c30b3516660b8899889f31c3c05186aa89b7128c27c80a30e661c3c26d873089f31b4436786ab09b710446e18dfb02e236d2251d2af19ba04e4674449b8e0e1a8c3a180a30936337c675817119b9126e35187470ed2126c8e383a7013a124c3ae84a708fa313a24dcd2103921b1a1bfd1ed011d076624982d703b22a0c177881883b31a1424982d703b21efc2fd8a5c83b3124c94881d903921f243ea837106da1054777435d85ae181440c87c90eba0bbc8d89290855f266457a81391b8507fe0ff813902762f82140c16f02ea39320ffcbe9026a2fea0e0c1ff03822fc20ffc16f02ea386a0b5c281141d055e394808f03fe05ac28c81f90fd202a40ab42818be230120e0c1711831055e0ff808f02d614640fc87e90a2e1ca40ab8801050207046838ce119e6348c0b887a5030644fc0d081a3034a1e143b0869110ce0574102813709b507060b581ff011e14640fc84b50fd2055c400872909a606d43e6848910d6070411b80c7141e1be40f282ae838305ac0ff808f0a3207e425a815710021fa40da87cd091221ac39484d30382283c66781e5055e03620e0c157100205ac0ff808f0a3207e425a87e9036a1f34244886b04ae14ac27685170e520a0408a84d30382079415780d90df21b5c1f481710f4a060c9228189010a15a2157c11504de076c0ee82c1012e11dc0c4885107c236520e0c3b5199a33dc67f9039079610ac67d8cf906ba0ca47a4416b83fe055c40081fd0fd205ac43481c1055e06d43e682e5046e095406c826f03b6077404b803085cb283c0f68d14855f05ac4349233038307f41bf416b83fa1fa40ff81571002) (ReplayFast.packedGroup 6 0x1b747b8876a8e7b133c100868503862bac8c880b303de1b4434d86390da517d62e484cf045614fc0ef84ff011e229c89982b7096a149c221804f084a00bc81c82bb057e1cf229fc08f114e44cc15b84cf096a149c22185c904560ecc0278425005e40e415d82bf09a60e0c04b85f50a7e1cf66b48453106a10f40b28033224e219c47887668a7f12d4212802f070e16d435187610ea61d6c93e853e8b6b070c575919103de07ac90943878fe21f743f486eb0fc61fcc296873c803f0adc26784b50a4e110c0278425005e0afc0328835219e1d242da8761070e23b4433801f20e9229e2e482b7011e226446284ff0226133c25881fd0456077c04d854f084a00bc1c1890500b6241c453927b11d62d2a482c4cf096207f411581df0a9e0afc15b890500b2060c22d8907886a10cc34788d18cea2342482c4cf084a00bc15f846108ea229c329889e8b9340e426782b7011e086410f85c9113223142a784ff0132240c1d3838905aa044c219841f1082016c02c88d2920712d447f89030da21abc36286b308fa2384547490392021fc43dc87e508fa022c6644901814e340c44992b70b461b9a47fc8690fd221443e6847d24422a3a2e4c219099e12d410f90390b920e9c018809d0bbe0e5c43487e910a21f3423e808b151d0e5e41e87f10f721f9423e808b196a313c1cb8cc891470cd48d245df896a1b2436886af0d8a1acc1c9847d093e3ba477b83910bc5172604782b7099e086425a85272266013c221821f04020aec91c8149108241fc02d80590556177c36486d10d761a9c35786c30d661aac296849f05b61c4c12c828503162a542e445df8576133c04782b7043212d42939239108244cc0a4907f0556016402d804f0886087c81c80c50402134c08c88a3072623fc3f887dd0ee61e543dc87e30a5a0b6c38982590316177c2cd816d244e144c73a48ff872623e427e80a7099a23f669e92b71501228e08c8017043e0864267820110d21fa43e687850f4a14b412c828503160acc2d5855b100202e445180870df123ee3f887ed0fc214b458287e291f30e4c27e80a71a7a33bc69388b5112523de47b86c924ce0e4a47bc11911ee21a4431884511ea20ca47bc11907264aa441e87f10fda1f8447ac52d160923ce351874b0ec249f41bf48f1a266013c22184b5084223bc6b480290cda20d2477c04f088612d4210845f00b200a43a4883491db21a4208886691d710848ec929f2391238e26782010dea217442d83e908f618d2470d221192a1b1246fca5d01661a1246ec4b103f9236e2538c4291ab169c46a8dad0e82374a46ac5a709ee23543a08c5c91b31f343dc88d789fa0e4a46ac6730b4e07343a08db891a7117c25a854f0ca622da468cb9100222df2467caa1202e2a7a44cc2bb056e13ac27480d7048d16be27582950b5d04e65e088991b6e04e46fd48cd918a299a2d7c4eb09d2035c2d7903b00ca232e15e81829193484488688c7887213ac274829501ae06f2378d0ad034e13ac13a82c08ceb1bc433a877a918b034c06884ee9187212c208884891833b8400a8e4e917f011c379868b102e212c424877f006a103c5d148bd80be061245dc82b104a111c3cc45f3853641122a7c5f30a9e21a245bceb71c023b9466388b583922a02459c29f2021227e5e0889e914f107c25887690d46471c2f9927d1aa1227e8ec8dfa8be717cc437849d0fd1195e14f8656913b227443b8413104d2276208841510491b1e10a86c6913749ec44c889b06522c3c59d813715f5226e5a092a3162122665818b4f162d225e208907a912319c43ab88910ec9220627084e301b91b863708771010e1a9a33ac6f10cea1b82378c6f1006a2202378c66b00721bc244ac67d036a19fa448c11b16092236345811b101d1a1e3b3874b0e9e1d1c29785b685eb0b64343868305ea1a320e9c2d91066207417a8850839f1d0c33887670ec21d2c3a787530e8e1d5c3ae8765050a046c29783eb03a6080c0e74889962a221e00a8b3a90c3034c43048818d0e19d66f7803b0ce921fe33a801d0d4d21e60d68cc090e71d743b586dd06ee1d1a438c1a5030521b6899808e803f207400f876090c303442764841844a00ac0a4483d814e0dfa41cd07909811d2633687690e961a8c24f80a70a8919b61c981c30cda084c3f887490fdd20d6348867d0ce2199c05381c28f071f8441c87fb0f061f0a2fac5f509c203720a5c6eb02961fca407c7e310921ff43e387838a5e16ae13e85aa8b0b1054727419d833a0494102801f0b091df60f491028e9310447278dfd026a0ac237fc753238e0b6c77046d790d21d8443386910386104400b82b0847f023c81c80c5054607ec26982bd049e090c0a381310fd220044348761041209f42968387046607cc0f7823f14fa3ffa119d213042707ac6eb81371d6504c61c9866d244e3d6c23481eb0fe21f6c3a5852d042608cc09b8131097e29ac7be466d8e820e5c27e8de51db204dc3a5414b82960fa48e0465d8dda1b9c3758cb3036a3a8232bc1a10305192e5de8bbb02e22f2231fc63f0e1e0154336463f80ae014c33b462f8ea614fc3ad45058a0a1a8a20dc4cf0836082a25dcdbb0276393a17bcd151a0605bc5e541738dfe1b720abc3e107ca20ba047c157011e05cc17b84bb0762257c25a83930be20044316c95f072613f41d582d70762))) (q (q (ReplayFast.packedGroup 6 0x62481c80c509a613ac32e8433022e277c329841f101e195c45992070262058437f45139fee0b0428184ea86831fc43f187f50dd61dcc3f0852d07f20d047b04387811e05cc085801f03f212d4293869d0cb20b041c3826d0a2610f2441c4fd0e932df40f58b988daf1be44358785213a20ca289c38703be021404781730216007c0fc84b50a4e1964160826d049e3fdc34e88612072031486785df0a5a144c3f486f910d620043d287850412045c1f4827d0ad3062c2b44513a072023c0b9810b003e07e425a85270cb23fdc1c382c104da433c289846d047d178e0f584688a2712d42f187db0f2a1dcc0a78d150a26343a2f1c4b506fd177e25a88690fe21ec4406878d0726053c27e84831a290e1e00f8173011e042c0fc84b50a4e19647fb90390bbe0e1c43487d50fe220341c981b509fa11a495b45df82e6023c085801f03f212d429386590d3a218422f80590bbe0ebc1d5841f013e051c8bd45df82e6023c085801f03f212d4293845f00b21964160869d10c2110c027903901320e5c1d3841f028e08fc47786d6872f12d41cb85de870f023c00f8173021607e425a85270d3a218432c8ff7058209e48678065086e40e42698c5522be082c11f9095254e0e1c04c9267005e0e9c1cbc39711fd0e1e25a92a7075e0eac05e82d5070e19a42f187c908f6217234ec88104ee0b0432cc17d1f3505ce047913302e517ce1c2803082ef05dc0ba8a0e89ef061427b884b0d861e7423e808b120e323c0ba8bb489ef305427b866106ba241c1b785af839631b21aec32f0652456c5f34173a072007c0478409118a17cc25b84b1098a1a741d884c7075a0ea4903809b0292077c1ae817303aa3f4c2d741738292026c0c2865302e6168c3428c7d0a7e2eca2d1c8e10b461aba2f9c5f3011e231481c801f1daa044c857827b056a0ae414f84eb0cb21d24441848d03b9220e1d383a9011e231481c809911a63cec21982d507111d2604d81db0e920eb424989028e93026c23082d7076622dc4108653086a106c37b843321fe00bc158804d0cea32445538171110519661d783ab0be2207442886f910de21143d2811707c60d0c1fc844d0cb117ce04788c52072007c24c909101ae13ac76a80c10932153c0898489075225a415c829f11b2118447085f30ca631f46268741197117ce1d488e1075a0b5c2448969086a106c37b843321fe2e1c158804d0cea1d045b240c189320ec42f9854e803f007c1d780c089b7492c72940c189b640e400f87490182133c112842504420eac05f81d88e93136c81c84cf003e086c25a82250e961da43b0849f0bdd18e62fa8621a4f619c495986a28bf71a1417786bb0f7e021c37742ef80420bbc2fd86ae8beb109452e87d50e8e1efc3de928d082a2c8411b8af08b933a448c88752803f007c26dc08f056e0442158ca0f1c5a1ffc3c0814f0f41078e3ea86af0fae1f248c186e6803f007c0f183a70061078e00f83a703c6085c26784b503be007c2e49039018a0afc15b808f09a6026c46280d310c203b42939133088644c402788a311e60c8416c82f90866020c47888350d9223b4433801b05610c8625a88f322660bf4191802900b235a447b41e3803e172481c80c5099e0afc15b808f04560e9c04e84db0642078c3b887c90c42181406887bd029e1e4c0c190a703f9078e31c91d70b92007c04784cf09b60c841d3809d2072031426985f5118a034c3a4804b087e362c0f186c510b620bc4218855023223d20f1ca57114e1da43b087650eae078c3ad4749874e0274020802914ba1a340038e2c8d1b1b143ae801b0d1917d631c85c9003e023c267822b09b60c841d3809d207203142698047009a17d48cd805903fa12c428b82fd110223ac20685a111c517d61d388e1013a133c10082bf056e06040408411002e0bec21985f50b4221741e186f507d23eda31cc5c9003e133c11584db06420e9c04e9039018a0aec07d86210c720c8c220888111b918e681c83a711c22e1c1e586390ec21d741aa87648c730e9c47088a70f0204749024621813a1f5435787470ee21f2437392e504be1882190c3a7013a133c15d82bf211e0b6417c8a890642020c07d86390d5e1d1c37385a30d0918e647086850ed21d7433886dd08fa00d45b944db803e0e9c15d82bf02ca2a3415d82bf02ca007c04784cf0b9208ac1d3809d2072080415b84d303fa1264258851703061d2447586c50eba216c26d886110ba1bd423d863889b702744408435007e108401488df09b5241e6628eb5120b07246ff48eb8c0a38b445386a30ed21d0c045847d02e23312453ce2d15064b9409b8a5d05f6326a3a4c3a70e8e1e4c3e492e515061814716813702e22ce417d8ad0882310842fa875d10b61e8442c8411193636d46e1816f17d117d654186051c5a326c8ad81370a7f05bc3a143c38d5e1b1434d83770da5039e351874701ce1b720f1c3f30a5a0f0a00fc4cf0b9210940179039057e023c45383b3003e078c10b81fd0a2e11d479d853f110217d4874838301061cf493d88eb251a2a945808b211f9e2d2239ec425005e1a8c3a38753238e19c400e8a548beb0e248468ff28a7f133c79d82bb057e218421e843b013205941908388803f023c4539133099e1724212802f2072031415f84d3096a08ac29f81df08ee13fc43085f5003e0e1c04180330e7a) (ReplayFast.packedGroup 6 0x21435881f5005a07ec1d581d511b2084c3ae876908fa073a109c02d03a619b417a41fb805a108439e88f10b6a1fa20fac3af064106de047808d22662312073c51703f5023607383a7075a007c0b9808d013643dc11f40e782e604c404780e7075206dc1f5810b03ea149c19b9081087247520fac08f0262023407383a907d6017c02d801f036e3b540b9903903ea2204229821309220e1487b421380563e0c2128f5101321cf447881c30d92237c3e641f58a221172073c01f02e6023404d90f7076604c4062808f07d6042c02d81f900563e0c10984b70732131407386af0f9207d43a340e781362384073868524fa1a8a109c173003e0234098808f07d6016c0158f8302160ecc01884d1084614442298526811b05cc00f83ab011a00c47a8408d875e0eac1d89039013e06dc04640e78136238452e86850d1a1b741f180e682e705cc00f8213075e0eb41d38351047e09e60ef81db0a02123a11fc01f011e0fac08581f92072124c1cb4213803e023c0b983eb021607e4098805b018a084c1a8802b047e06dc25b8399245a1314440814903be0f0c45c8872847f084c1a881730262023c1f5805b008e042c81c801f1daa08fc1d482d7090603741218ff703b606241bf86750bbe0c8c2b388a30062149c2688821081a11cc13c834d08d6188c2ad849b12021be43c280350d21126e10388d911c22e1c5c280b50e8231ca1bfc02b008e126c1bf856711b223845c28b6c890704c4047817307d6016c11f83a905ae007c76a821300560d44023903907960c8c33a849b06fe120c5c585678dd61dcc3ee87e50cfa0d3c04483e3003a159a241cb7b002a2dda1f5c13106720f2c848423f811e08fc840801f1daa153c109835102e640e4023802b1922140c0ed837f0bbe0fac6778d2712ee31421f5c3eb0905177e34d86a7006a199a241c01116350fae059921886ff126c5be8aa701662dd211fc08f02e604c41518881047d0d460b98131003e026404d83a9070a06dc0ee8f35056a09c4275823f8a4e114c21e421382e604c481c80c5003e023c26983b107560b5c0db8ed5011a027c9008ee7084a075406082a3110244cc6b48527091e011c45181dd064608fc31686d683ab0ec477384250be221a43f4881d0ec24ab420a82131c9d06de00f84b10a3207e425a408d87560ec47ba849305ae007c0478ed5011a0e4c2f883510c5a0302046c49310d21fa437c88510f9a02340d9c47d151d05ce0989039003e023c46280d10a260a8c1608189036e0ec41d783ab24ae0b5c24981f9022635a425a804f00be149c2ef84431146114c0b9843f1dce4b8c05e8033056207541a885f10fd22074428886714ae103c0d9435191b223540f98741170e074478187e483ab0ec404782a3003e07e425a83af07560b5c33488510c5a17c20dbc08f118a44cc0ea83a7075a023c46282a3003e144c160818901a2034c0989039018a134c02d805f03f212d429384530bbe088c1c381b706fe1b220dbc21506a220f43c288010f4a094c13e814f036d0d463f487730fb61e543f787ed0cfa1f94129827f07d60f5c1a8900c86ff12d435986ad09060dfa24dc6c90d6611964418392870f046c1c341d5811e2314151801f0a260b0443080d1026221b402d81f9005611941d9848903a9119615183a9245a149c229841f029205ca0eac08f0546007c0fc84090766027407d803320fe119422981d50732149a232c08f0546007c0fc805b009e0b040c48173029210341cc852708864a0413c905903660e1e08c866684f3219c36780a7093506ce297846520b2187c33d85b70cfd05ce02d805f036504c6062801f011e134c8d28173009e042c0fc813107620eb41d482d7070e09e416081890cb208cc2938399098a481c86a81df029218bc068886101f6040c01980750ea2223441a8fbb1136046c29d86868c5f04c400f83a9011e05cc085838704f20b041d6823305ae469444090150e1109e61c38131011e05cc085801f234a0af4289888104f20eb41d482d70762457c191843b083600bc04192c700c909e609883a90762023c289809b070e220412182790062077a289c27710c10e1e098808f02e6042c00f81f9234a231425b90810a060eb41d482d7003e0b041199015064613fc21f847309a108ce0d4819f00c904c60478131046613fc8404233846604c404781730216007c0fc84b50a4e196416085010922123c1d383872116051a1c3c131011e05cc085801f03f212d42938659058214042478381074e0eac0178425047e070c3178760846704c404781730216007c0fc84b50466149c32c82c104ea09b424842338262023c00f8511119104c604781730216007c0fc84b52072134c1c3854f02621bc47a882330a22116c89f86531dca49546aa4511886a06ac7fb84ea846712d42a788690fd221bc42287610f9a082414483f9256e144432f82330a72103425f4131811e05cc085801f03f20e1c2a788c509a604c443487e90df221bc42287850a5a082408b828907f2097c28886650b3606242894131870e023c0b9810b003e144c098874d087d04c60b9808f070e231400f810b0a26405432c904f03f2153c25a91a525c6026448183a7116e04c485284e90866194c20f86571166481c39e889b117d04c60b9801f011e042c289865903f212d42a788c5234a40549718099116e)) (q (ReplayFast.packedGroup 6 0x1a1439e40b7810e04fc05b83978572044209fc08705ea07ec3b9802b033204fc39f839901320e5a09fc199003e04fc102c1df073e401a0ccc01f073e00c209fc77710fe00ac04c86e10ee20e5c3428ac715922b1479d84c315a902de038808705ea00ac00f80b702ca457404c82bb028a04fc1d185f524f64ad209fc01f07463cea038c08705ea00ac1c381fb09a61acc35d86670d3601c435380b70d5e080c12d813f02ca457415d85030d6e0514369827d0d4614ac2fb8199207904fe0c481a7033e06ac3519267027e1b3a05bc26d02ca413c2f9912080e31aec333834f0d3600ac1c38035016e0e64351927b040a01c21ccc21f0262051482791210916401a05bc6670d3600d40ca81590d760d3c015838701321abc05b927b0d460e640a282b70576133c086903b0da2013c35b852d00da14ec2db4399857a068481d86ad0d6e06d45c940878266021a1cbc02b0eee1dc443f8a5c847f3e0c21e41338746007a038ca3500e102de1f58a9f03922a72043c0c505ea00ac0fd84d3016e04cc1cc8131029206bc15d821f081a059404c83e5047e209c35d87dd0dde1a0c3df8035010e126c2418b68847f07ec17a84d3018a02dc0998399005604c410f8149081a06bc15d816507ca08fc36886970e020e5c3ea81951f5d08fe0fd82f50056134c06280b702660e640988201043e052420681af057605941f2847301320e1c296846b09a2199c2ef86af032a16ac35b80d70d9a358436a8881047e11ec36944d1803a19ac33d80870936120c5078b6902be317224dcb6d18c2057c642448383d607b436344738d6619f437587b9010e1902235c46b07d614b41c382dd0cce1a6c1a7807088d7283c579815f15410fae57b8b1f02be2a8a16ec1eb03da0b721f2c09900561dcc3c687770dc21dc4353887f158a2b1c56481cb03d6184a1ccc02b070e1da43a587530d4619c436e852d042a00741a7807107321cfa038c25f032a00d40388aa10efa2a8a1ccc435086e1dac3ab83e504c617dc01b910a826702dc17a802b025e49ec21288cf02660e5c20a86ef0d0600dc01a8813086e1dda1cbc6970e0200dc01a883b086e1e321bfc7f1082a1f72099c2f5005604bc212927b119e02dc0fd8b211602057c099867d0dd61dcc01b84370fc104ce17a802b025e109493d8129162902de17a802b03f6107c1a0835124f6227494688cf162a2c84580813302be0e5c1bf8fd7016e187436886b30a7207b4895437f962a07ec3ee877714f60494463851706fe1e621cbcb1503f61fbc3c58a7b024a231c28b87ad06ff0a8c89f40b79fae188c2ad8011016d0d46015841f02921d2c3a986a30ce2471c3b3801d1f2a2c54596862303d6156c6af43418056107c0a4801f0876484421f850302ca413c04c873d0d0a0e7c1774321a09a027428980fa85eb0e8400f42ef91c2168c373424d91221d6a11fc6d31ee21a6a109c29f030507ee00f83a1003e44dc0fe84af118a0a6c0fc821b042e026410c90d9095a023a049c1c324f60044550408f884a0e7c1cd8493011b07640608746803f007c049808d011e043c7c791b703f60cd42ea41fb9f1e2f5c088401f8126023400f808f06c2257c915837b248e0d9c1d490a71daa04447c791b7056a0a7c22e854f09d603dc2308435086613c402692391fda481c33a8c9117062e245cc86bd174907d63308e9f1f86373a0e9c1df0d921b4435786bb0da61b0c23d82db0cc23a7a0e7c24704d2099404c41b7842a1b048654131828a05240d7841e81c7005c010801d0e8e167433d40c18292077c16b8a5d0b921984060881905de1d72060ca8325ca326c1768752812702340478f8f022246dc27582b505720a6c14f84ef096e0ed404990b1039e3fb46f880e3018204c47568e1f1cce3a84693817107221e92098c08f011a46dc7c784eb02220ad415c829b09de024c85883b5039e3fb46f880c101c612dc09888cd1b0e1ac40ac843524221fe4047808d1f1e044414d84b7036e283c6dd8e55085616220dbc01f011e023408882b503ba3e3c8db84ef076a0a6c25b84eb09e2004495b8d591a961ee4126862a826301240b288d081833e3c25b80c10a9e0eb41d48489013a03dc85081650cea0dfa071c0932162023c0468f8f236e13bc1da8111053612dc27580e3036e03042a781310752122404e88cc839f3e3c088829b096e0a7c087868906163b14219865301c604c40dbc1b71b5504c6060854f0752122404d8130836f394c7728d551d0e3bd411b90e4826312dc060854f11b20ea447091e881c73adc6918ea90e82386a049c08f011a3e3c088829b096e46dc277829f056a13ac00f8409079e0cdc7b6922b06f6491c1bc83670752077407b854f11a622dc32e843508660134098817301c6375c75c8ea717323a540498ca081c7038c32641738fc61e5422687f481c72e140718748826333646c891a306810236047813102e60234430843923aa0cdc047808d118a0a8c00f81b703f2013c0b982730582069c0d4818910c210d421c80d1207203142698f45039e0ec41d683a90912364c1c38423013a1e0c41a80fb069600cc036853b0d0e074c93d839325424a320e7c08f011a2314151801f036e07e47a2804f02e6218421c91d501a2034c81c80c509a613fc21a82a304e60b040d38421088607e40cf81a9031210e47a8915f01f6) (ReplayFast.packedGroup 6 0x4a3444e929914ba233c5908b4916022c5410887d505ba3f3a09fc1ab086e007c1cf83a3074a0e84018809f083e0bbc1a090fb029204fa1a0d20700560aec15541ab80e2007c1a08435035636948ae88a1056a0aec13684eb01b215541e28fe7212a0e7c03383a324020e941d082d90062114c17792070a4e10341cd81e318b248148d581cb2331155622a913e878b13ac276807100c20f14185845306790f16038806101b2007c1e790830062027c1d1839b0a4e11b40a383a5074246cc31c40518c7e1c8434580510f390d0621d827502ca0afc1e29211003e0e7c1d183a507420d04235d0d501f5100631f81770f390f966198c25181e2f645f5432183fe2ae20fdc423005a07ec44e8bc11bf507ee21180610e0e19c43a191c70f9501de03884e309c2037a038c07700e207ec00f83a306420f241f240e58aaa156c7a0863d01ca1b9c380820f0de90f961ce913309650c86038810e8633206442c85a10f92216c20788e284bb0e9412e407780e244cc03b425d80fe01f40d690d880ef01c485784ee80e301c403b832104ba0f94020831887cb007c0fd807100b6016403b8321074a0e8483f825d09c613841f282a3248629fc1d1839f09a6100420f8425098610d40988493009a0aec15880f71ff2031423585350ace1b1435686048acf124c7a381190b12159c41745898cd2329c059808b165e2cac59483290f8d159e421885511ea216a29ac1eb0cd21f240da87fe880301c402d807704ba13847a384e3003e0e941d0832120fe29fc1d1839f09a6052420087690ea61d6c351875d0e9e1d5c3b2852d02320b2c1808b051d1e08dc7354401803e0e941d0832120fe01dc12e84e309c20f94151924307460e7c0ec90f503bd0f967c68f8e849b499c126425d8642007c03b82a324860e941cf807100b6097404d886107ca010474684ec84bb007c1cf83a3091e0e941d0832120fe01dc151924303be097409884250119097600f83a107460e94190907f073e123c0ef81fb0456052420680770546490c53f84d31f1e031443082ef0297078c0a5825d04b61c0a0a5c8e3150638b46538669039607ac0a54321803e01dc151924307420e941d1839f00e2016c0fd8321091e14d487d82ab035222848ae801721b20aec136809b09da051c177840d083e078c21b830b06e60f3c06283c308021bac381870108f62a3a29ac01f074229fc03b832100e2016c2208323234a3e3a289cc5f0c0a46c43e445118a221dc21e2c27505550c861e2801f00ee138427183a507460e7c190827921ea4352235c6b3023223ea190c077003e0e941cf8320878b01c400f8077074a0e7c15f808321b2087c190c321063322047c7407780e2016c00f83a1074a0e8c1cf805908c211ac86c807300ee107c32992070576087c7ea80fb091901de038846b00ee01cc00f83a521b2005c02d805908c20e8453f83a3073e0e2c23a840d028600c486a81df06420bbc18c8323086610dc1e28f4709d6078c1da822d170e140431285110a261b1437a885d10b611ec31882071e51144e541815f0c091446353878f09921e02280c49b194e1e0218cc46b003e0e9486c807100b60164230807708ea050c28084eb08820a5418c450180e2016c185801f073e11ac03b805908c200c41d290d908ea050c86a81df00e60c8417783a303f612cc1d08a7f086a14040b98b8519262db464b849b06261dea280ccc5193a31b46468b71189a275c7e7446b80e2016c02c8461003e0e8453f83a507460e7c0fd846b0362425423a8425098604c404e8899119a10d4219804c88d712cc230841f0ca611aa268c099091b0bbc8f4446b8292227c3b6874b0ed2471c24e88c0849b1ab45074071803e0e9400f807108d612341d1824c891b09bc04b80f703be1234430424d88d601c4137824d056e00c40ee424d80e209344628110849b490412644c398563cda126c2f505ae01c4235826f037e00ac0fd801f071600c482781df03ba087c61584c301f24404062886109e209341a8927b113a4a345a48b01166e2d0c1b58534849b00ac1c3801f0716134c21984750a2e114c22a88fb00ca1344280824d24f622bc39780550ce109360158b0714f609345868b1316362c6481a8b0e849b07b409b8a3b049914062e4918f1651134601584d10a021724558450183da2fcc5fc8bf5155a2ffc17490c689a300ac61c8abf185a307c6118bef24f625e2261c0ed0221122e21a84330095120e015835124f6227453d928088d701c417a802b03f6007c23582770906231415180b7013a0c8482383a323ae122c7fc814904560b0423781d906a1122e90482a30056023c32b8113066e0192241c07108d6007c5338473873e02720dbc6a3036e1da2235c07105ea007c430839f04090f9614a81cf22dd0816015801f013a125407b916f057a0aec0a283a30c7101c617a81fb003e01c40248047040a11ac05b8495086e0bbc04c83e488d7444c038420580e2011c0248439003e0e7c1d180878136123c0ef4071803e021c038819904090fae0af8b0080e30bd40fd801f013201c405b82ef00620f9601583a3083e0e641cbc149045502de1cf801e80e3007c1cf803100e202dc0ac81fb05ea159c103809905de126c1cb802b07ca0adc14a82a3028a13ac21986750c4a3efa1f2c08702210e5e0438396873300ac0988425027f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c30f816382c605dc1408e8482c71e5c94481b51ba901de0388019003e058c03b843f00ce067c0268fe700a219d45ae8b6316b22d6c5ab8bd916bd067e134916f048e0adc79a839f22a501de03b816300e2019c00f839f07460e941d08567078a067c0b984b3039e091c15b8f3521aa03dc0d441cf84ca09a484981a985de2e120cfc01f07420e7c16b83a50746006414b91eb09c6091c0e7839b087a0af4132826908ea0bbc2068c5903c60d7427b884282c7058c00f4077803e01dc0b1d1511e8e139c075c3a302c501de03b82f500e2019c00f83c501d601440cf8567073e0e9402083a3010e13420cfc067078a03ac0d4826b048e0adc79a819f027d06a60078de8833f072c0078ee2827f1e4c3e380570e2103ae1f28bdc80ef0bd403880670032007c09f80eb09ca10fc0cf804d1fce01da0cfc43f09e2091c15b8f3505720c2c16a8067078a08b48b780f9009611d41cf8363013a21e421284b90352067c6f08ceb1be602bc6b341a99aa636a476880af1de5067e78d81cb09021652075c30b027e091c15b8f35052e007c274908301d6454c8b7413f803209ac22040eb813e0e94246407780a219d45b04019803e0e8400c40438e2a1f8c02b87948033007c1cf8117003200bc07592070432067c0d4821f040204fc01f80430266005c0ac809b05de083c1ba84b300ee145c23a843a80ef006408b802f01d6481c10c813f033e00fc02182d50266007c04d821f05de056400b8201041e124c1ba84b3073601cc7b584351b2e13842718077067a442462c83c50a6a004c61f4375970a096e8e78c42841f00cc93287e10d661ee41f3825b1f49058e259839c822f0e9400f40eb803e03ac1d1841e81d7103409f819f003201cc00f8435074610940a1811702c6457c19e801f027e067c00c83a5073e0e8c01f808703c60bbc9008073002e010c019815900e20c2c075822d18b60a5c25984e9076a0dd410789d7078b30540b5879c841f1fc493287e50d66460c3f940eb810e0bbc2498373259203aa0b1cff9003d03ae16a816301d6318c64981cb1959058e35d86ef220a2062075cecd01d615842b2856b0a72058c39287a110861ffc02b83fb018e4b720b1c2cb041d045e0c2845707fd006600c811702923e0c1e282b7099e48e44384117803e045c1d18424822f04fc0cf801922ca010c16a803f035201c400f8409022e11d489f82b5056e0a4c15085f909fe03641d18f51073e187c04f85f5074a0bbc2fd8a5b0e19045e09f819f0032010c16a803f003e10dc36e87530eae045c1cf83a3074a026c3ae861f0d4602241658ca8822f04fc0cf803f003210dc36e811722ca010c0d4801f081211540b1839f0e1910de0cf916507fe05fc09f803f003e10dc21a915f099e0e7c1d2809b010e0bbc3424437827e067c01f8043003e0e7c1d2809b0d0a0bbc90881de87ff16dc0c24019827e067c01f80430066007c269839f07460e9404d8019086e10941ff868505de021c0ef843524210ffe04d82d50dba1d7435187530eae022416583fe886f0e941cf809b07460b540a48f831fd6168c1e2840d05de10d41b981e3082e10dc41385dd1051105e20b8c74886f0dcc766825b01d6238c2b282cb0a72083e107883a882f32ac0b88c86803300fc04d804305aa0564931879b0f321e8435582cb0112006456543c582923e0c267841e83f705c4603419f827e01c400f839f07460e941d08a7f0056067c0b38061082e07ec212841f098604bc7c184370926027415d8219009203dc8eb90470676014432583c515762fac60e8c33184215f45d943c582d60f14241817103d618143f244838c3638b45f98e9d17e90f165578171155907ee0b3806102921f140fd861f02ee0f1220bc071033e059c030801f07420e940158a7f07460e7c2d184250c4213242d5861f086a120c247843708c20c2c0288517155e2ad45598aab156e2af455f82e7026e105a2d5cb2102de2ae2264c01f074a0e8401585a30c420e8c2128071033e059c0308b15155a014430f8483803e0e8c1d2839f027e10d4229848f086e13a427580490fbe25ec15b90d4833f007c1d083a500560e8c1cf8071033e120c2d185d5084a18842d58b14890700ac24184250c42188c58a44838056120a0cfc01f07420e9401583a3073e04fc01980710c3a067c241c1491f063fac20f82b7086a21c43d986770f321e843558793003a13220cfc4250c46177c0cf913f030a11d414c82a1009e12cc2414623884a16d40cf84750c3f22748e3461d803e0e841d2802b074601c42d185d50c3a16ae2d585b5113a115c03185b68c3b007c1d283a10056168c31083a3084a221a309c0110385177e2128621005601840068ab88bab007c1d083a3074a00ac2d1842500e20c9403185b70e8618fc2da83208b6f44a42fc851b086a116a2dac7990f6210543a145ab8eb61d0c22b91c68b473fe40a445a197c605c45f041c1982205c45ff416b838205aa2cec321001a2c522c4d0890a1e1ccc24e8714878b2fec6188171181906ae27487df09d504fe09f81ab08720bd421b801f073e0e8c1d28031078a021c82788a0878b007c1d2802b07460e7c04e83c4827f06a415588a104da04fa200c061067900b60fd802d0842018420085550e861d9c224875a8acf29fc1914555913a0c821e2cf3b0683107c0a4873d0c42) (ReplayFast.packedGroup 6 0x9403b80c501b2411c06d84e506120cec2b3901520fe3fdc0a4840d029501de00f802307420e94012839f0136077c17783a314fe006403b832322a24814280851300f6005c01581ad21820e7462c84b30a32031c12384e3057614440a3815f081a18940f140c7802a0ac203dc01f074229fc191830903be0e941d188e502620d0415b82bb0866091c2764077863e0cda036c31f067500961cf83a50136077c17783a321b21094047868506ea1d2a011c071003e008c0c284a300c60ad415b8293054217e40ee84ef074229fc1cf83a3074a03ac86a9151079203dc1778025064610cc039841f026200d634291f50c3e326c3a34025874a0bbc1d184b30742096c5c287150fc61ee43fa87dd0fca1fc43f0811507f614a423e888480470064038806700ee0314011802500f61dbc387879d0f2a19dc08a828707f60d1c0ca81070ae215ac29d806d006a1b8c06381630f26096410185b114a6292c0e58a44818f1e5438786ab033e02840af8bbc80f7008c03b91a500e20064269807b045a019c0e080c680f7019c063815100f605ac06280d90266009c13781dd043e058c126864b02ba07ac0508a0f029e1c2a013c7bd0f8e1c44013877082c709bc1184025804601dc8d280c500e2019c00c801f09a6009406f80d9076a0f140e78163018d073e1d087950f2e06d43c981df209e09bc0ee821f1856025426790d90e8611d42aa4163885205440998163115a3c3c5fb41638852058a0bcc1fb183904ce38a87730fc61f6c013c3fb04a6053c2d6402580e2019c03b91a5004603141168243004a08042678179004e08c40cf8133038301ec0aec06702d610a478f413380e2019c0cf80190ede1c3c3ce879502661ec435583fb0a5a02842c1815d1779067e5f08be5018e49345dc4179845a01c40338077234a008c214817917c6031c7844179804a133c011807700e2019c00c81510ede1c3c3ce879502661ec4944825907f614b411285830d5505460b581cb00f5009e038806700321e4c3e387110f721dc43ea80c7022a0a1c1fd818b0a5a35942b8856b0b2216c4130815d0fae05e4271844d0fb100960118077018a01c403380191e6a3fdc0d681b1004a009c03d80c703961f4c3e387b908ce1d1a063c5a117d501ee0e08c32804f1dbc387879d0f2a1e4c3a187ad022a0a1c1fd820304b249742b58106804b2f940b592890f25008e03b91a500e2019c1e280710086014403b8067004608b40da80d9027e077c827826f04620774076821f236601ea011c0710086014403b80670032008c387879d0f2e0a1c12180c70266009c012820104063cd409f40278ede096401380ab027d04ce00c876f0312064c0cb8ff70e861eb47e9814308e9031e3ce91a5065e0cb479e8e72804f1dbc028806704be0964371813f03be413c118808101da46ca012c0710e1e0fec08a801f09a615643db84e309ce0e843d987a90f3214ac1ed83430b75008e038804300ee469400c8177050a031c01187210e16062c0128707024a39041958e36804b0064038870b00a2134c0d68ff70402133c112821f0e661a7c09f852d023209642d88fb11bf214e42c4873b23d6138c24c909b0e6d008e0bb80710086014403b80670032015c3bf8025109204cc7fb84cf02a20204267884b004e008c0a188170d86103c0508d4e82a31d6c210812511863932099c17700a206b4827875b027e049408e8db6804b3f4c0d884751fee133c0a184250eb6009409286c3014233fa063c1510e2d01de0388067003e01dc063813300a2010c7e981b11fce0e8423a9053073e0e8c1d283c5084a050c86a8279027e06d438b879702a3015c3fe413380e2019c00c813317ca05ac602876f02be2d7482983c4826701dc038806700320544099819f0ede1c3c3ce879507f6073c50781eb22d9073e143811504a608dc5e88bcf1482041c0f2815b2015067e0cf823702e22f420cfc071003e0e2c6088be317a6072c0cf844b08521c843e39151061603340ef86b518160c44603836b06ad067e5078be31e3a058e303812520e104ce3cb87fd08964b040b88c111e3e2f8a063c07700e2019c00c81630266067c14080c7039e05465ee8c0f17d630cc11b81cb03761dd43cb8f1502a23c920e7c1cf041e1dfc3ce87e3029e06d450787c7024a087c3ad428180e2019c00c8c1902d62f540e7870f019a1ea40d4c4e10879031e03b8163026601c403380190352073c107877f0f3a1c843f1814f036a2f4c3e380c703ba09bc379420f8446083c39888770f161fbc3d6811507f60a1c10482530316053c1598a0f0ae607ac084420f88921dbc38787b10f2a094c0cb811507f60a1c10481b50566160c3c985730d56077c0838095018e1b8a0e7c8090f2e11243fe41a980322f746078beb186608dc0e587bd087a140c0ee419f8ca612cc5ee8c19181e2ff488a8c3482c7007c1d1819f003e01dc03880510742010c0338019083e058c0d68149028e008c10f813f035210fc762809900fe0e7c82988e1078a06d433087fd06ba47a20d4c071003e006403b80510742067c0b181ad083e051c10f813f0292008c15b804309a613ac2938a7f073e0e6c04e80f705620c644708535194d058e20f804300a2019c30f8163027e08c482790fe833f00640cf82710879067e00f807700e20e840218019027e0e8c15d82bd083e)) (q (ReplayFast.packedGroup 6 0x3f2201dc01f074a00ec1cf809a8077007c03683a1074a0e8c27784eb00e20364012802300320e7c01a81a9035600ec1e741ab803e454407541a98432065e7fc814680770e8c1cd81970076159c2198fa7008d00ee0fe81df009a00ec0d487fe807701340fe81df039e00ec3b9878d03661dc201dc1fd03be126c5c287b90dd600ec31241a98f021f243f281b50935065e19c846108b63dac7fc820a812f077c2898c8480db007c00c80230a2e01b41cf839d03520d8a036c01f00e2008c012851b0a2e0e7c90583a50136114c22a806700da0dd4021406d97522eb201ac1df057e06b40d78398804f14ac296887a804b007c01381df006a009c0ef808500da008c038801f0402133c110915921b200941d08c2b012e065c3a5837f0d664a143e781c2832f045400c828703261cfc3b486a30a5a028405a855b032e0acc13082530ed6138c3a74197832e062c3b384550e85064e0e18aeb0142464436886bb03de07ac2c240978e0e1c54110869f18561c6c0e1802115d50096013801f04424364038806d0046133c8ac820103be021422184d3004a025c38387330e761c5434f849d0512143c32f83a10aae4bbc38d409784420ff43b687f50daa0e840508c2b25590096013801f044243640368023056e413c04b804f030211742308fd307420e7c01281ab091610cc82691d50671025e26980230886009c03681df010a08042678221012e078c00f90d905760adc00c8203018a091c89883a103261db43fa86d50142070a0c9c115051e4224084865f0aae064c05092850171064e35186a70d6e064c1298558812f009c00f822100e201b401184cf22b208040ef84430032134c38587070e761c5434f8193051204642ac826104a6097c39b87170db2139404b820586c60e72101c1e3020e437414387f483c715bc2b985570cc642243fa86d5014202d2013c01f0742009a03ac47f2435009e01382bf057a01d400f81e30746007c01191590739078e00f839f074a009486a80b7a08e03da013c11700ea007c0f18027073e4352013c02700ea078c160801f004a09dc1d1802f011e02dc00c839d208e08147e3844083f709dc0d541e3899e08aa013c01f073e009a0ecc43309d1009e011851b00ea42d4011851b056a01c4221801f09a60e8c013808d81ee411c1ce40758046110c038801f09a60e8c2128075056a0adc28d8035073e0e94013802f01ee411c0464075803e01d41d280b7013901d600f839f003e0e9401780230746109403a87470ed21a8c3ae808b08fa039e8928c7e80eb007c1d2868503b20bbc8238a6701ee06ac15d80e6804f0b5c017842505de1a148fa87470ea61c1c3b686370eba1b7452c8c9b05e204541fe908907c63ed2011c0270046086c10c801f00da0e8c03a41c18f8e11343c94075803e0e84017839f013a023c0fe4027803e008c861912f003e009c01ac39f074a4352013c07500460b0414884eb09de0a64036801f0746006403884d3074a00d407b80fb018a0f2c1e481c1087e012c1d08475073e10940a2807306760f1401384f70cc21e84421872506ba078c02b8bb283c7073448240278f2604fc01341c1874210cc020841f00c2051c19d802c806b0e941d1839f05de07041d0843305ae107c0a392070069070606c83a505de0b640fe839b0562005462c407787fa042203ace47004501b600f904f042e45cc2b181dd095e09c4275402380460cf400f801900da01dc1d283a3009a0e8483f8075056a0aec1378277212604c40d5808f0a4d01d603b801f07420064036804b074a41fc03a83a30382130c07c41c1804600640368077003e0e941cf804d013a03dc8ea833682c70744781415b8f021e8439287e50d8a216c42f825903160a1c24e852d1efd04ce38887b90f921abc050866881f311d421f40c780ba061203bc01f0742031c03b904f0266060c615915680ef134c00f8019004601b403b80c701f20e9404c40f9830a013c86083a103be03e41cf83a505dd03e60ef867505aa2dac5b68b7316e22d9c5b7842b0c4a3c943b8867b0f7e1b9c3e1860f04be056c16584fb0909031e03b801f074201b400c80c7002e0e7c1d183a5240200ac0ef825d05de03e416a8163082e070476481cf059600ec3bb41cf83be1f0c3f081b31075070676686ee82c71dbc371803b0f3503e68ed801116c9031e03b801f07420094011807111ca100203bc06d003e008c1d0801900e201dc06388e502ba018407c8131083610fa07cc2bb01f2475419d415d8342051415b8182818f01dc0368019018e007a0a8cdc502de36da063c3a1073e0e9401581ad018e051c15d821f1faa03ea063c14321aa3fcc2204077803e01dc03dc3a521b101de00f83a3003e01ec063806d07420064212813300ee052e13b844080ef01b4011807101f2475403b413380da008c00c90a9087d031e041839f074a0af4235407b80da008c03882b7057e0aec0c180f923aa020c03bc061067501b600f8023074201c453f839f07460e9403b806d209a0c8c18480df25ae091486a809d057e087c615818308ea436430f80830c4201842ce835080db01dc038801f00460e941d1839f07420104015806d21aa09e40988621084a023c52e87110f721d1c35780a1255901b603882b7057e43ac036407780e2007c01183a507460e7c1d08a7f0032134c04d81df05de) (ReplayFast.packedGroup 6 0x13d207bc4d109ca096c184823d00320f441d1835f02ce05ac22f8461074a4b6c29182b5056e03dc0ee8433091d03de07b823c84b7139400c83d106be205411e84d10742257c12d8ea5092e100c0a492070576087c07bc09d01ee0cfa201d0d90b92100a19fc2ef067d125e7fc825a83c7078c0b3814f0d5a10a63ff808b0f790cfe6428c7302de2eba12dc4d109ca00641e8835f047a4b6c0fe895f06160e841d1816703c20cf428f833f095e11d4212842900b60a9427b86a50286401c82682c1092e077c12d44f789a2139411e801907a20e8c18583a1067e059c19e84af08ea10944af835f0986051404e82bb01ee13d61778c8518e605c464e4429a27a00ac21444af857206c489e433f89a2139400c83d106be08f496d851f06160cf40fe895f07420e8c0b381e1083e090402d82a5067e187c0a486a5240e401c826821f04b70bbc12d433f867e00640f084af1d663abc28588108483107c01581490c3e1884596423d84820e8c11e801903c22034272824100320f440f0823d0f2e0e6c5c081fd10221f6c24e848084830064272824107520d841e842418032078411e88010f2e1394406824123be458c22a83d10ffa20241b083a70fee107c16d840f1d35090600c81e1047a20043cb84e50962090427a83d106c20de4915895f1d2a1fdc27592371d4113d640087fd05c23a82277c49d1c3d13ae20f842508ae0574063802a89d310cc20f44c9893a349a242c79b0f420b2c3cc423d80320cfc2158485047a1322242c0190909139e00c84e507a20d842688309074e00641b0842b248e0dec0ef824b1501139627290ef067e00640f084c909ce201411e91a089cf0efc3aa44e5a1de0cfc00c81e11b1210ac74c84e1877e2012268c33f0032078423884d11d2e138440283c11b11138600c842a89a311c419f801903c213248d091af2439132600a8d6e895f0cfc730823d1b19126e3fe884f09ae2132240d2531c3d092e24d833f231a08f4240824a893700644558dbc891b077c3de8719100216a40518c43094e3382242ce0909070054215448183a2363a238c01907a511ae0ef801903c210ac233c1f50f7908ae230822a867f006419f8e2088972c4c5a1813715fd112602c9048885710ac72d91bf1af910ae224842b047a3a8a224cd890472367a222c05b005510de59f80b3196d10ae11d82371cf110a615b814487cb0b0c1f24417858e0f92204d133216904ee36f888b081204ec714440b83a219ca204c1351115100e58f8ab102de2c2a200c02f010503a62fb85b301d10ffe0af84f4827b14e42ab85ed027a02e21f3c01116f50f9600c840a87c70dac7d143db8526315a1e4c7450e8600021e2c3fb020d0e665d88494872f0c7c752435da26a0d5e1e680de868f01a489e434186820d1c4f6847f13e10d1e23e847b13dd0d064f289e308f2278219fc0111a51000e001801123ed000e0018bbb000e2aa219dc01123e50c860088d2486330e9483f42f5802234220ccc1eb03310bc60088c7482f30a54030417582ea05e45f941758c9205bc0ba8e2a850311c4210427997362dfc5c9823b17290986222851484b30a342c9425784ae100a12ac3851e9d025e1c4809684570cfc1e2420fa3460952101c42d220d07fe9498b2680770d9c01d4077851e01da0fdc1a5152106ae1448960833307bc717419383922faa0c5c1df072d05460159207018e115c20f40b7802e00740109165026219c2046c1cf0d3e1aec36289350daa1e2435f4075840e08543f8407183fa1a7c0c986b2806b187c3a987690ece08541a68838804b064c38d40238e7e1ddc19081ff0b79007e0bb81508033066401a808503be0094011801f073e0e941d082ef00ea146c28b808d005606b400c8181073a01cc82380f48033006401a808503be007c1cf83a503c601c40e7808d002e008c03a8517004a146c90582ef07420b5c0d5818b0266093c05b41e38ee21a9c0458780839f045408c869e811b007c1d2802300ea145c0128035010a077c1cf82ef07420e8c09882bb0119062e01180750a2e009428d920b003e0e941d18035010a077c03881ab0e221ee43ea86af0f260a1c050852d03163eca0d5c071003e0e9401180750a2e009428d920b006a02140ef839f05de0e841d18a5d00560e748a8904701ea299c3528041004e0ce40d586b30da61b142ba86aa8357022c39287e51032210c3d0885d050e02841a1805702ae259a0d4c041087d01d601a808503be007c1cf83a505de073c07b904701d601d40128023003e482c15c81a880eb007c1d1802500ea008a01ac0250046007c01a83a300eb456489781a8806b00d403a81ab039f0ad40fd41ab803e0e841d28075004a008c7fc81490356116c903802b24de11720d5c025003e008c0d58ff902920e841cf83a300ea00d403881af0866051c10f8fd501ee03ec823803303520b5c1ba87150fe21f743fa87e50fc20ff429692ec8357007c1d2839f00ea00d401284e909d625ec055809c80eb00d40128023003e145c03a82bb044a087c1cf809d011901d600f8023074600941d283a102623fe4903403b80ea486c23c87d4806b008c00f803b006a145c2738117873e081201ac01f00e2009401d83a3006a0adc15d8219048e12cc842839c806b008c00f80250356045c1d083a3006a065a0d9c293246906ae00f806d873e))) (q (q (ReplayFast.packedGroup 6 0x7843ed80a5006e04ac5078cff1fea33740588037037e07242398c3e816f00640f080cb021e0efc2d4871905be1f6c05080b7030a1e5c325817702de185205bc0cb003207841df85a9019a043c38c82df0fb6028407b83a10fee0e8c17b87971ed6477c0a880b70966406456c42f7803207841df80cd01ee0e7c3ff83a3074229fc06585a9021e1c6416f87db01421fdc01b834d073a0bdc87781ed0c8e33d416587fa869b203422184990966114c404819106990b7e065801903c20efc2d480cd021e1c6484c833f03fa12b440887970932203414683fd042a0b7c2218f430cbe0e7c29c87ff097a496423b8ed3111e1ef216fc33d01ed05be0b78d10819b032c00c81e1021e03341b083a7077e200405187f705be4782226c011141d0efe00c842b00261132066c0cb021e00640f080cd0146004c21540a3814616a2066c0f70196043c06683bf09060cfc00c83d1067a0784226879721f216a424c8443091a12c440684530a3a20240fc8191042e08641a6874f08421fdc0e183a71faa1ffc2498668869b0d34207907a891b133c1d484c50ffe43543344483a45a12d426783ad098e131416b920721aa077c235c0c102650efe00c83d10196043c01b81e103fa0cec22688050fb6200410783930b3207b41df8d5c867749dc07e86c8863f0bbc12540a39002028c38c43158b521fdc00e867e8197032c18f8315141e00546be431f819603dc01b8019030a477c22b83a5075e0ec420f84b1067e083c3f8854f0fde1f742078da6862b032c2358315001a0c7a18ac01903c21e5c0b7831521de20146ba83a507560cea235c0cb006e00640f08bdf04720c548778805074a0eac5ed833b90020d543ff431f806e00648f78a0e819b0ce407b40cb92be00dc18f8237003207841e88805074a0eac1d888010ffe20341aa810f01961bb447380cd092611f48f3431f941e0c7c18a801903c220144af801903c20e941d588010ffe0d54605800f1ce90c7e00c8482819b1ef438880cd0fa10c268098f6b03b503de07b83091e8e0c5600c895f07a10c2600c83d301ee0e940878365061103de07b801903c20c5418f85a906760f061e98804867700640f0810f0e321ff419d879700ae11ac6098bd307823022235c01903c21ff4087871906761e5c02b83b506ca11ac24b87db014212348d78bc4892f00640f087fd021e1c643cb805706ca42642308dcb122246bc612446b8ffa1e5c02b8019179a300c05081710fb629c461b433b876a00640f0810f0e320cfc3ed80a108d6123419d91f91a09123666a8bb70656334a19dc01903c246bc19d8cf888d700646868ccf0782345a18fc315021e03dc01b8019063e1134246833f092e283c0f587e30e2a03346bf846b17a5125e01b8019046e08e46d08bdf1af607ac23587e2891b00dc00c848d046e08e46d08bdf1af605bc235879c891b11341da8365021e00dc00c8a0f03d6123411d84d917a6010c84c84610f6e05dc6c1448d821e006473f8c131b0a0334390846b865610aa226c0370032113411b823b1a2d113601b8019199e08e466d431f862a043c07b831f22da11c4423872d00a61a5422680570f5111360c2844d1a32392a226cf6b202600dc00c81e1034a3e5c0c092a5114a3f040ee44038032355c11c8d10863f03dc00c83d3063d0d7e27c87a4867f44bc891431f862a043c07b803700320d9442386cd0e5a02843f6912f2132448c43a84610f52015c2268911046e303a18ac0f7021e0c2613c801907aa078418488050e320c5418f83c1077e479218fc31f077a30bc07f8d4c863f309c07f8d44862b00640f083d5100a09e48a687c10776004466a430980320f5401b8309062a08ec73f8e831a2e304c1de80ff0e590c56184827900320f5401b8a431b0a333c6bf8bd3077607ac423872d0fda015c897904a861309e401b8019046e08e48a6427980320f5401b81e11ae6283c402823723dd03de00c8f4701ee0f4212dc019184230dc6148bc9181e2ff411c90e484971a145678acd18a62b2a11ec621155103de18580f706fa0c7c80340f7821e48ac18580f706f60d841d18493091e448413881db20a610cc10f8f6b00fe117c01640f7a456006407a842b006e077c07b836115020ea40da811103fa44bc258829d03f2086401790ff0c422972088d23f0fc503de0ef8f47021e0c2c1af839b01ee0bbc18f904c81ef07f40ef8019006e2e1438a87b91756328c82b91b081eb48ac7a38037003207843fb85a90ffa03d40ef846b0f7a0b6c400835f07361ffc0fe808b170a1f6a07ac037003207841bd836125b61ffc1d181fd091e1f6c5338b8501121bb201bc23d006e03dc272801903c20f441b0895f248e0dec08781df091a092c3e686af0e22028c6798d0702de2efa01bc4e500320f444af80f709ca00641e88111248e0d841bd81df074e191c0f0825b088a016c85080f5006e1fec3fb85a90cfe1ef418a86ec806f03dc272801907a204449238647214203d41b0837b03be092c13c87c30dce00dc33d425b81ee139400c83d109a20444923836106f6077c1d48335234e147c0f081fd091a153c12588e91a4d044607b84e500320f441b084d103c20c2c27383a70fee1ff440082db248e0dec23540f7847a059c27284d100320f441af825b061203dc03380651f1e11841d28111056a0adc54b806d03b6) (ReplayFast.packedGroup 6 0xdc06a806d027a05240cd805d0526041a0cdc7990d561e5493a81f3086d04f626184eb092607d43c940f7873e0e941d18a7f0192042400c84b323be1e5c3cc879525d603dc229841f24e9032600c80c9052225b412440c9822a44bc0fe84ad074a006484c839f073604f40cd80c9053213ac083c62103f6041a0cdc1fd093200dc3cc87b10d56018433b821502160d3c00e81f90b8e08642da413d809e00dc062801900ba016c04187990f6e1c3c3d080df01b200cc02090dd079a1e6c242856d05fe0d241ef85d3062d045689781fd095a0e9424c80192132013c01b80c5088a00bc3138219028e1ec435587b70e1e103410a90dd22c212fa084c01101e9041e30f8b3a81ef032c02e805b0d56028438740f58032346c68582391a7d032e01580cb0c42052426184eb0f26027424981f481972ca40f58ae08193189c25940b78032116c20f80a9898e148a052c27104de021a03bc1c10fb100de1df80b70032078405280cb01ea00dc40484531f1e019a01bc01903c201dc06480a5016e03d491687ff0fb61e5c1428499009e00dc231819108be0cd4238880506c609e40f581250e9e03dc33f805b035a1c641f88109015215bc267821f0a72203492c87bc81ef029405b80f500ee032c28e834681eb03d400c81e1014a032c22c87fd01ee20041f980770192147439c87db088602dc0278719050e02b408485710bb61c4c1d687f681ef00640f080a5019611643fe845510120d14297807701921f6c24c8443016e013c254880d041203d438c811507f60a1c1d087f7225618cc31e85cd0ad61804198810705fe0ee41e040f59f1e032e06490b500ed032603b8499014a110c05b80370032078407b82a7055a032440680f5213244dc408871901960ff43cb8f4302fe197c29c81f90c4e086c10b874f0b521ef409e81cd2195032603b801903c212ac064881081eb03dc03b80a50032078425c84b101ea477c22987970322202207ac077014a12e4258851d01ee02dc00c81e101ea07e4033821908aa1d3c0cd880881ef00640f080f710223e3c00c81e100ee03dc40880a50a3a07e400c81e10e3201dc07b8811095620342969099100212640528443016e013c01b82010436085c10c85a901461ef43a7817b05161e5c22c84550ffa20241a2889682f70fdc08a81090ade15ac2ab85b1038a180a07bc0770932029422180b7006e00640f0852901961e5c0bf80c9101a44dc38c811507fa0a3c7a1865f1bf214e40fc82010436085c2d885a90f7a071c86540c9814a02dc00c81e101961e5c0bf80c88197142403b8499014a110c05b801903c2059c146846108ba0cd4238880507de3d0c32f853901960e8c26783ad083625941d883a9098e1314400874f005e16a43ff90d511620d5422540cb8032078405280b7066a11c440280770932203425883a1074a29fc1cd87f70b52358c1ec82e70bd901de00c81e100ee032c89b87da819700640f08077226a204405280cb08c202dc19a8471100a0fbc3cb805b0cfe063c08d828d08ba14a4221803701ee07b40f281251e861d3c32f8665083606bc29c859b101a12fc25e840d038e051c10f87bc81ef00640f08077226a204405280cb08c202dc19a8471100a0fbc3cb805b0cfe063c221804f04b209e424e89651019032e03b80b700be016434440c786ca12842f740778032078403b8811170200640f0807710221c6405280b7006e1e5c0338061066a114c23890bd0a46202440287db056e0ae40c883f10152468c05080cb037102a600c81e10fb61e5c14580a5088602dc0278037021215bc2b885570b2205ec0f281250e9e21e40a28d9b0b5101de00c81e100ee1ae400c81e10942127440083a3101901de00c81e10e320a3c1fe80a5088602dc0278f430cc615cc03b81fd01521f6a052c0a5003203dc06391a7096e149415183b102df0ea41b08482818f00640f080a5100203dc3ed851f102212840b7801903c21f6c06380a5006e0ea41b0820f1aba352c1e884e082df00640f0816f10190b766dd8e0102e237220b7c01903c2029440080f70fb6127c063803705ca340c6aa91fd1dfd03de05280f50032029407b81fd0192469a07bc01903c20294400871907ee031c05b804f04f60ad415b82b9053a0a6408487970ad615cc33181fd102214a440083f7022a006424c91a71e86111c4048475083647c43a781dd0a0e06343de92c921b503d60fe8f8f053612c4064c4cf03f1031e00c81e1006e031c0f587db03fa02948d384cf076207e414d80a2818f0294063836100320784400895f075216a48d380a70d71031e052801903c220041c991a7099e0ea426283b1075a1ffc16b90d51c59029600c81e1014a1e5c01b83a507460e842d4880d0fee085406487db01ea031c45e84eb0cfe00ac38c90a9003a0524050861f05ba2b6207ac01903c20e94052879722c603241d184b3073e02dc344839d08920d8c25183d3056a03d41858a9700d9032600c81e1014a1e5c14c80f6814b02940fe80a5016e059c89b806701ee0adc15a801903c20e942d483a3101a08541cf87ff0e32045484c8811051a14a4030839b066e0f441868805152e0ccc1eb809b0dda1dd40ed80c90112277c2b440f787460e7c1d283a103fa07e410b8219019b027486c808e814b00640f080a501970e9435b40b19cfa05c477540a58032)) (q (ReplayFast.packedGroup 6 0x1d405c4259806e0b04856826901b63d94026421d806e0364152825881930e8c01282b7022608740648148855311b419e42a78f321aac00e8676843b0aec00c839f0746087c2498507006e041c06c80fb24d600aa105c39f074603340128a7f006e00641cd84b3067a10248ef8453083e0524903802b020e087c12e80d90926027401f82b10266042600a81f4819b00940fe912f095a08640a380c9a4720cf2012c037003200940fe912f213212b40ae8499074a032410c814503f2005c154844520fe0ad406f80d9073e0e6c2ff80fb010a435423b808d0c5221f4399882710b61eec41d40c9804a07f4256912f074a03240b38037073e02ac10b81f9056a042c0ed806122ee1002055c39f019901ee30f862111110096055807b0156005c01284990212013c01b8019054e106c10584b3081a0e941cf839b08a64464222907f066e4bac15a82ff01be03642ff80fb010a435423b82d30d761acc36886c5041212fc31e86bf0bae0872169c037018a18a4399813d0fe10ab63568629105a1e32153c0ab02120e8c1d2841f240d0a3e0f5928081570e8c055428b8fba1d2c20987ee8157009408484b3026210940558205820206c630f88888203006422984750572446205ad28d00322c545a69149164102ae0848131084a0e94064816714fe1884143805b00e202ac3a98707014234bc93a40ab8042070c050871a80e3109435d86d124ce1a8c20a8e2905d238d2012c1090192013c1d183a5073e02ac0988425040a06c413c8287050a009403886a2804b04c41438425006e031403a80250eba1c1c05081010ade155c05a808501161ba43a3402580420092143d2850d6509e6212801904de1d2c1bf928d169a415c590420582120e8c0558131074a29fc02d8621040909be80c92cc840b0e8c0988425073e0e9401b839d06c6034c036824b05de076c1388086836302ac08480c902ce00dc00c806101be03641ce83c7066e0814291845d0362425412cc0f10581081601b80d905720a940418453038300fc0d440ab874a0e8c08480c902ce00649038445083e070405582a50337114c28f40ab856a0e8c1d29207083e00bc206907f002e0e7c0278037018a0a5c0cd80ab03b611dc24780850866023403a80b90aa6156c2b5863d098221f486e873283370e7c1d283a3009e00dc0628019013a124c07d850701b60bbc1ce8353078e159c10780750172066c2a9813d0ad643743fa41c1874a00bc08492070282103483f8445002e0e7c1d1804f006e006429182c1049e0704132826b04d2036c177839d06a60f1c2b38373040a083e362803b0119081601b80c500ea066c7db813d0dd5070608483a5240e006429184450192059c01b80df073a0f1c887833683371ccc38887270e6e022c30b4109806e0aec0838109074a0e7c222802f20fe036410f809d01f5042626782b70032042425981c12232107c0a44109899e0e9408486d10d66041c35b82b70192059c00c85230daa12741cf86c50336087c3578493036a11f475c419b884a499c35184bb163504261d28107099e0afc0648167006e066c21281c102120e7c0f2806d22ee100403081f381a608120f2c6850e9e1d2c0e281148213066c0e083a514fe04220e0c4cf084a0e9408382b707160c9401b80190966149488c83350c3e0e6c1e680df00b618845a08b4d0cb62d0a084c109010a133c2128107056e006429181c103ca1f6c3a586130229079680c92ca8383133c21281070c424a14059805b03860b94383874f0ed21db424e9260821302142678425056e04240e384b303ca464494281c10ed1079680c928d0e95071e2678425056e006488c861f0b922cb20e0c0850212006429190190eda02cc264419b874a041c26782bb056e032400c8149043e103420f911909660e7c04e84930a0e066c0e09019038a06e40598d0702e2168c69141c5a50e477444941c18576006426784930a0e041c10087f10fb61ee43fa87e50fe6094423e84d707c218d20dcc019085206e43dc87d90fae07ac0f684d71ab906e60da808b0fc9066e08481150fb61ef43ff808b170904560848a0f00322c7411c8d050166320a084ccf3161602cc63940c9803204243cc80c9022a0e9435581b90f2a066c0a481c1056e133c10f81070f62107c3c98797223206d43db84b309dd066e1d1819a838300640a282b9057a06b412486770f2e007458e8b0a837307f489784ad1bc6066e3cc83c9084a16d40108b1482bb041c16941158212013c01b80c5002e0e9422286ab0e1e04f408a8794827b0a1c050898325b1032600a80c88213032400a805d019204f41d280cb0c42464a065c149034213ac26781448193032409e80cb019203dc084833500ba0e94587815d0c4104261da8a0f064a00647098e3d23fe38c207bc05f006e03dc06f40c981961e6408480c90f2a0e943558cf7161e028400e870f00b619da084c3a50196283c00c844520fe1aac3878e1319ee38f46d88b8f0142057c25240cb8196005c084804f006e031400c813d0f2e1e641d286ab088a1c3c1d1839f0f621e8410a8107240e10347fc92e90f6e43742b785390aae171426080b906e20bca083c019020d04f602e83a50055041e15b82bb049103de00c805f249d032e1cf83a50746032408480f70f2e1f6c02e80ca81ef0e7c07b839d06c60e941d18a7f0192) (ReplayFast.packedGroup 6 0x2004080814187562142080c691103a0d3c41982d5006e03141ef82cb02021e140d38f5502ca228413a87cd0df20ddc43541018a52046c00c8039032a094c5ce8b8d173e14340f340cb8006016c01280a983fa0ec4258406f80b6000c012805d8762257c1d5842509620b5c0fe854f03aa17c405e876110d220744288f75082a124c3e68dfd02c6330a02dc003004a00dc00e82b5056e0a74151829701b2495c1d883ab003200dc06f895f0bfe12d40cd84930a0e10ea00ec019076242ec39c4003804a000c00e805b035a051c02e806f052e02a2037c05d003a000c02d81ad028e01bc19e81b3221d01be02e815d004a12dc00e800300b606b40a3814500de111419d80e30193153c2a2405d803a000c02d81ad028e05140378025006e0064064914303fa017416080cb088a037c06c85ff1b26052a071d14303fa0cec1d484cb05ae43540ef80e2819706b408991b50302087202ec0c900b6007400181ad028e051401b81fd00ba054420f82a502160aa202ec1fd056a032402d801d000606b40a3806f004a106c1d484cb05ae43540ee80cb00ba459c19d80e3826619a495b88510fca128442f40cb806e0a9422e810b0679032602d801d000606b40a3814500de009401b801923be35a406f80d90bfe0b5405482b5053a120c19d819b0a3e107c07183a90996113c86a81dd0cd20ac409988510fca13f495b40a9803207e4054873880b70074001802b029204c4263801d000600ac0a282b900320af4124912f035e06240a4840d02623e0c065806f004a148c02d80f7091210f202dc02b00b609bc1538315005609bc1c381b504a2032443f814f141e397c73387411a0d0326415881d104a111c2af405b870e1e543ee86b30fb61fd433e87ef069e083413f8251088e3cfa00ec003004a006415b84cf0432041c10f84b50a46153c06481fb00b600ac420840d01ee00741378b3316aa1f6c11c8b24803b0a9c08087dd0d66007433e4101870e040436486670da21adc0c78140820312d4080801d031e207441387f7028309447c041018d2222540538d2681ef00ac3dc87bf0d5e19ec00e826e80b7000c01284cf0432006415b8107096a148c2a7821f057e00dc080814311ca0204874805b19220cec6288d271aba33bc0e480f68203032401284cf020e000c1d983670432006415b84b50a46153c15f806f006e052423a80e302260ce47f3833b12fa0b3c6288d331aa234f46818d27228e33ba071c0370032111419a83568193009426780030766086400c82b7096a148c2a7841f02922104937845d019241fc222816906760e146aa92b71a2a33bc2988b7c80df0404012800300de086425a821f01c60d9401b83c706c20ce4923837b02d209bc0a04169820e0aec01b907f088a4182037c101004a0d9401b83c7000604c40379206820300944b140e3804a258c0018017029200941b28037078e01be20f846d066d000e0128037005e000c03781fd225e057407181690c42016c041896301b21094258803f0082040421f416981c600944b18425004a038c1b0806f02ba07f40178019234e12c428e8101248e0de41bd81f90c3e071c0ef8a5d169a2c8407bc2390f79038e037815d225e07f4001802f004a00dc07180f701be042c0fc84cf084a081425840f7804a000c03781fd225e0574071802f00320f342ff833505aa469c26784c70752131444490d503be29743a385bd0f7d038e01780370032188402d808301be036416783cd01e20cd48d384cf098e0ea426281db01821efc07186ae80df000c027802f004a00dc062806f00b60cec07b81c30d461d2c383813d02d205bc25a4169804a1d843a98169093e1da44b188d682d335441768d3c81ef0094001806f00b60cec0e7805d009e00bc01b80c50032109426380f7050e258c0b6839324ce166427e820714da34f468a8d271aba33bc1c681e9047204d43a987430e0e0bac0b4865102f63f341db83691e6105b63b086c90042207207bc33b15c22b649338ad915b600dc062826f15da1d2c3ca87e90e2a0e54108816d0b2e4b52037c003005e009419280190c4201bc2128423031a018419d816723be03dc22b8add15b62bbc25b83b515d208e42138aec831b133c01b8019021644640d8406f8c42000c027802f004a00dc00c883503c60184085806f096a12dc26791190a4a110c91684c521aa077c52e87b90e8e1efc3c9819d0fa501be3108387005e006413791350e961e543ee87f50d664a340c68211069e14a4146806f0a8e152c2ab82b30172093c04282490fb62c2411789990229078e001802f004a00648ef805f215212dc19d826f05162b9a0d8c4b709960ea413790d503be050652e87b881cb1884017816115b62b6429f8aa88193006419e873908b9009601280c9074a000e0178002819b18840178425036103261d28025006e0e8c1cf80c922ee027412e821f005604c2064c20b073e0e8c0668025006e031400c80c90262005c903802b081a0974019814102260ad40ed84930a0e078c84882ef1eca0dcc07282d30785078e0f9803682b7078c35687a101161e4a0a0c01904160e8c0648131240e107c0cd8025005609740198141081a054400b839f019a29fc10e8259056a076c2498507041e25ec22783630266056c33480111c59083e1cf83a3006e031406d82ef1eca0dcc10780e505a7)))) (q (q (q (ReplayFast.packedGroup 6 0x141c15c82b701160e841cf802b09262a2c03f401b80320ad400182a3053e118401b829b011612cc14a810b031a141c15c82b7028a020400d83a10325006e0a284b308ee00dc2a78193074e48ac24981db010a026c8bb88a1049a151493e81952586006c16e8691026a0e4a0cac2ad1649064e3108278831b006415a8507056e022c0c682a3074a0ebc0c8813100b9063600c82b50a0e022c0c68191875615ea0c6c2b9056e00dc0a283a507560ebc2498f75012a017414b80d881170eb41d8808a82f700dc00c829706b9040e0c98bb2811705ec265808a813f000c137811115c1022e0ca848902f6121c04e809f032203ec26792070292040c0c681c103fa03dc310826f0fca022c3594195898a05ea0c8c17b098a12240bd848705de063604e84cf00060e8c2658361240e052434281fd0ec21a8c47c874a813f05ec2438489099e00dc13b826b013e03641d683b1098a132c1778ed5240e052434281e50d4505ee24484cf000600dc00c8507056a0af413b826b04ea03741d683a307620ea44b4836105ae0bbc1e6830b20a610cc280817b016e131c29081830ca6058c2d78cc482f7481c0a480830c42092a0b8c45d08461d4c45d813882df0a44124403b8076046c3e44169843204c20b1c7c90f7a1e4c3b8814f0c09055e53780de82a304e45a38ecf0bd23b7a0a5c2b9057a09220a0c01904ca092208dc03b243611ec42d40fd991e39940e48dc680b7006475c8efb04723a22012c7cd0f7a1f243c9881b0fb21f5c01d827f07c2095a001c01900060e8401281fd02ba12641d684b1234e0ebc1d391df053a114c0fc82230402086410b805b0e9e1da43ae87670d461d0c3a38191023209fc1288f7d24b1016e01281fd00060e840ae83ad09620a740fc82bb00320e9c10b84930a0e0ebc04e91a708a6086421091df00b60bbc07d80fd0202056c022843a82030abc50740fd874e0ebc1778493013a48ac17c8029007e01cc0ad84110c0a1f2202dc05b004a07f400183a102ba0eb4258829d03f20aec00c83a7042e124c28383af013a469c22982190842477c9158499006e1a1400b82f90052025c6b480d906be028c07d814f007e0d04156405b804a07f400183a102ba0eb4258829d03f20aec00c83a7042e124c28383af013a469c2298219084208049158037018a016c0e182f9005219a46b487ff0e4a1f2436285a7094e3d2c428405b892602743ae86a30e8e00ec0458c4e804b000c1d08025075a12d2012c003074200dc00c805b025e00941d7922b075a153c291819b0a3e44d414b84210676036406f835d038617fc19a8029089e10fa012c0250005032e6818cef015a04dc17d8d50815b340c677813515d9016e00183a100b61d2c1d680ad0a9e00962a28025245600441c940ad803200e4291405b804a000c1d08019015a44d402d85452456031e2f18392815b009400183a100320eb41d780fd0a8a153c24f85230ed200e615b82b90071009600183a100321fa4012886f23be0eb43d283af096a1ce4364819b226a0adc15c9277015a00e43b040ad825e0494476842119f9009600183a10a12009402dc3ad0a9d009600183a100b61d840128509096e02b44318037003203747a68e630f9a099c135878510d6047426a8e0680b7009400183a10a12016c1d6854f015b0ebc037c8630a1212dc3f4801900de200426c8ebd1cb207ac6ae406f90c60fbc28484b70fd20a2401b80c50032034419d924f0e52345468181050f4a05c4924405b806e006406e8e63020e0af401cc14505f6051a012c0030742142425b87e9075a153c1d783a70d922144012809b0df2022465092871901009628484b7006e0354069880106761ca468a92611a4d000e01b80c5004a000c02d806f044a21e40658101029645e40a880ad103a1a4443788330f0a0d2c294803901ae035439486f924b63d8201cc22510f21a4441980390a520d2c08d886307de10140a040ada2f212dc1128879018e1fd441f882b0d321e441a48039015a0d9423240ad806e031406b80d50e761c141fb80ad147a3d82063d179096e089443c803702ae128406380d50cea1d245c8415787ea14a43ee867d0fc21dcc1a4811b007210140b4414b82960546065800300de089443c805b004a00641d8895f07563b9c05e854f0bfe3dd42f8881d0d2221bc43488510f9a218c1a7811b0a5249641eb83ef20d9052e080800300de089443c80371d62012c06880d512e2018418683388203032c001806f044a21e402d80250032052c0808eb122d2012c92b81a707560ec424981470a9e141c20685f110d621a43e681570bb9052e065800300de089443c805b004a00641d8895f07563b9c05e854f0bfe0b5c7ba85f110c6124c40e869110de20044288a57069e193a080c05b004a032c25b800300de089443c82d50202058c1b38361072605440bd814b0d0619f416584a102dd05ee1c987f5105613f41658e9503d634ca0a5c4b706ce0d841c9814b02f61fda0a5c11b06960f7c29483f50c02198c25b836706c20e4c0bd87dd094206ac0a5823903d634520bdc4b705960ec42a7816f802234ca0a8c05b004a032c00187e102a220fa0b1c00300b6058c1d5885e82c7032c001816302d30eac3f2416382020094065800302a312842f8414b89421202080c05b004a032c25b800300de089443c87e910de) (ReplayFast.packedGroup 6 0x187c3108241169a2c845a08b430472182201fc03700320f3406f849904020864089802f009e01c401f81c280e3000c3ad87690ea61d8425e87130bb618ea01fc02f0d0a040403886210166016401f86ac80e3004c93f40358116006c02180190a4609dc2838057006a14940658003006e124c737909907423fe403882c1099a087c30c90d920a60f3406f8113009e02e402c803f0082093424280cd016a070a066c75d0ea60b2c3ab40b585921a14059844b016a0db42de8818817300cc245862104820d4430f8161051e2c52038c0190036010c292808b000600dc15f91210cb211bc9039177029201f406640358032010c00d85230a4a032c0458003006e00d403880dd04ee141c23b80b91fa2042416086590225042600c8523093214940018201043e088410b91310e723d8c1d090d902761d6c3b486a30eba1d4c3b283430a5a12f408c83d707da41b205cc0190036032c01b807101ba09dc283808b0086148c29280350006124c12a83a707023fcc089839f245a0eac91c907f02d204ec94d8e690e9d01c605c801900e20f3205cc08b0036010c00c85230736015c25a896d0a0d01c6045801b00860064291852500e20af415d827103f21ce41d083a5014b065c05540718032006c021852500060c2c0458523006a114421981130006006400d80430a4a117c283808b0a4600d432c8059058201c4249922d074e0eac31392390056188430f8b3680e3087c1108217084200a417e813b06a100d60658003006e006405c80d904ee141c02b83cd20a600d407d865904aa075c1604057a4560e6c4af837b076500d600c82770a0e11dc22180030616414c7b3843301f6117c12a81811c9602540c481a1050200a417e813b006a1a8a021c01b0116010c02b8173032a0e841d28f630966032c01b839d02260d8c069809b033601c408480a503b604f4615802f04f20a1c0f685c88213026c259849305de071408487b880e3026c038813d05de157461f413d814a087c0ed4071896600bc13c82870c4204f402c811500e1066e9299214832b05cc04580570966006c06583610a9e494c0c6406f80de21ba0b9c05701160e7c2a784b30a8a015c045839f0a9e000c00c8fd10966006c0658173074e0eac2838277013202840828a81032a387c6dd81cb1ca906560e281eb1d7207446eb418d8032283c1c98e1f1cb208e4400417380060d9c00c8255074e0dec0508105150205cc6938ead1d7a399c2348f9082e72e140da81c91aee2002082cd3d1c7607ac75040a180061ee40888cb71d4207246f640578036022c0fc8053073e2372029c0190576085c24985068087006c065808b006e006406c82770a0e04141cf8493046a006401b80cb01b209dc2838493020a0e941d08477000605cc021813d0142014c425849d109d014e0018053009e015c03b818122d60612050c733093a1cea029c27d014200dc06283c522c2014a09ec80d093a2042050c827093a20aa029c037018a014c368813d002e008426181490ed1014e01b80c5093a082426086d5014204f417680f48087073c00c80370196036413b850708ee000c06287e30d661fc43ed87f50e2a1f943ee83f900ea14b41a1804325ba15bc2b585390b7213041ef840f0319010e38a80030fc6013c02980431c9619f20b9c4b3003200dc06580d904ee141c0e7800308ee02e41da84f1242a05cc3f186b30fe21f6c3fa87e50fba0fe429690cb05060d0c319863d0c0237e41ef8261031b1f8421987ee82e7494400c81eb1aba345421782390c89041623b8003006e031400c84b103fa153c081833b1aba34546938d030472203435b88010fb61c643fe90cb07e607a48b0810482070ebc0c881d4819700646ee40b9806e006406d80df04ee0922056c07f00a2067c0568c01016301dc07081ef0c9502b600181730ee62d840af8c0e811b000c03387b902e6010c08140778f6e1ec424e8794809b07bc01cc1c90f7100b600184db00ee494c70f8dbb0392320200dc01b031a006415a850705720adc0458003006e00b41d3839f070a3f441bd803920a60f3406f83db05220a5c033822b245a0cec2a78cef1a7a22d46284039831a006c01b802d073e006415a8507070a0ae415b808b000603ec06c83db05220a5c033922d0676153c03f8051179500b600d818d00320ad4283847705720adc0458003006e124c0ed808522ee00e41d9804d00fe00ac0a284c30c4200b4150909900a21374282402d856e0ae401581450c42000c046829908c211d4016408d896609e2026c18d006e0ad415b808b0032141c24981db22ee021400d8477057209ec00180c5009e018c033808305320a8400b9207081a13a404680750172154c2ad856b0c7a130442583c50e6500e6001922b074200e4026806705320a8425b833b0a9e032c0db404d806e000c15c801900fe46cc02682a1053a0a5c028833b096a037c5e68bc317762f2c5de8bc7177e0ed411c8f32809b12c40fe833b0a9e02b40db401b831a006415a850705720adc04580370216006c02683a70072124c54591b2809b0a6c04582a3032a153c001801b00320ad414f8461006e12cc14a810b031a141c15c82b7076600ac90383851fa20dec03f841f09d2414c21a83cd009a4b3c91380030d5a20c403788f907261f8c3ca87e1060202c20cac01b006e042c0c68019056a)) (q (ReplayFast.packedGroup 6 0x15141d380c708d23d6c01c8056808b000c00c84b3096a14941d08455015600ac05b818b0261009600d8491003e00d4012802d245a00ec1779125205900b62488003003244d408b83650a9e240c1d381d3004e01d4434886b10de1be43e6886308f61632012c01f006e034400d8491006a000c01284b3096a48b41cd913300763d8c0328981008644941584025806e034400c9135022e0d942a7806f004e15141d384691eb600940e48056804f000c24881d311f2028200fc0350036000c01b8019004e036c06f924f020e09a403383590492124414b829109661184016800308c2019c03b816b011a02c40f6813f003e05dc728404383be058c0ad80fc804f00d400d8043073e123c0ef83a10076009c07382ef000600640fe912f01560e6c3138169079a019c015830b008201fa013c043073e006c01a848f03be00ec073801b006a010c1cf83a1004e123c7b181df0076000c01b801905de0354049804507360f34099830b01fa43f40ad916308aa10f2022c1df000600645c0805b00ce013402291cd1a49011602281df03da08e407e87b8808b02545074027891e077c01d8f63004e000c01b8019096603ac187804500ae024c04580a3941e395c04ac2391c39024e21486b68117016c19081ed03721aca026c0191d76356c0268e0480af12cc24781df0032015c0e287f10fe61f6c3fa87b908f6135c6654057891e00645078c7f18e6320c11c8ed2808b077c1da8037045a0354177804500660dd400187e30fe61fd43ee86eb04c60fa41fc83430ca90116022808b238a015c226408b83be2da45b68625038a1ee202bc2f11e26004c6584045989230f46208b651e263112021c0350086011419d84b5019212d401b8019217e036439c82b501f5011602b80368087006c01a8043006e000c022815d03fa44bc06c84b11cee03c414e83a703a60b0410c8425005e01ec0e180a30022045203dc1df00061d1c94d81f4808b006c01a8043006e000c19d84b5008a036408390bf0a9e34f46288d2719de0e9c0e486e91501011625a833b003600d40218037003203540788045074e1ce415b81db092201c407a846680e3000c0888a810b4e236c2538b8480a7000c47e4045896a0cec001801b0032153c69e8d151aba349c1d3823909361fdc16d88008087000c00c848f06c2077c0298045067612d402180710a9e0f346a592b71ab20c742d287c880e300dc06a81df000600641ae8b8106160c740338041026601448ad85a6808b123c0ef8361000600dc00c815d03fa44bc06c84b101e20a741e682c106160c74022804100c63dac02881630236456c5f64053806e014c02bc15d03fa036425880fb053a25b2029c03700320cec25a804301f6035415a827300ad010e25a81df006e036448190bf0a9d00d600d8037003200d407780ed0086014c069807100f6123c04e90d5209e085c15b816507420cec25a805780ae148c2a7407b874e01c601b803500a6034c076801b000601c4017842500f6018c310808b00a23dac1ac809d09220e7c19f84b515ad022e00c8aaf15362ac45558ac1155a2ae40af8137085e08e4299407b800601f4821806680e300dc01a805301a6010c07680ef0036000c03881ad055601fc033807b073e123c04e821f21a901ee00c8627067612d402b8b810a9d01c601b803500a6034c02180ed01de02140018063005605a47b481310292014415f821f081a059404e839f067612d45df8bb9177a19bc0e580f680a7010c01b80df00a60a8c089801900a600dc02180df0546149489a80031e8e00d407680ef003619640b28071096a0e842b3844080e300dc01a80ed01de000c00c80530086037c15185250cb205941608f470036085c04e83830e11014e01b804301be014c03884b1096607e410c8217074202aa038c0370086037c029803501da03bc00d800303fa044c08b92470a9e01bc038823300ae062415f80c706b21acc3f887db0fea1fb43dc81190c8501c60fe801905820594266805708d23d6c06387f30fb61fd426b805b1d163f3c5d340578032357468a8d2719de2df411c815f0ee9014e01b803501da006c15b82b902160a6c1ac807f096602741d3802b0262064a021c037006a03b407780030032034406a8249249e0ae414b829100ce11840b284b3015900d604d8367006e02640df8003003201b41d3838506fa0e0c01a917300860adc0838c2b043e1ce406e802f0a9e0f340c6830b00220c443bc4043a2e606fc01b801903ba3cd415a80dd0e720ed42a7818d244600446ae8d270bca352a01ac4b1247a48b200dc0190116006c0218523006a00fc02980991fa2026a029c08b0036010c00c8523019600dc01a80d9007e037429284430932000c0298fd1245a0e7c1d38113225e07e402782bb040208642839131005e11dc02b8071079a1a14080830b072e10e4219808301261b8430f862107d5014e045801b0086006429180cb006e00d406c803f01ba149400181130cb2025415d80530a0e1ce47fc805709260e841e6813d06160e5c86c8433010601ea04ac0190a4a148c16081f904e21ce41d080a4807f0e9485d84b4806b022c00c82770a0e00d41d581910926025453940358116006c02180190a4609dc283805708ee149422180cb09e2000c01a8367245a0e7c1d3838524723fcc829803f0582481c23781690382) (ReplayFast.packedGroup 6 0x19a012c3b1003f006c00f84cf005a00d420d8039028a051c20e802520fe457421e4025803e0e8c0218003003e00d420d802d0366117c2678039028e009414b82950522194c19d84cb1aa5010e016801f099e00d420d801b215a10f201cc019029500d60168025003e133c00d8003007200bc1d183a9006a0b5c022804d00ce057402184c5098e3cd486a846a809b0114017803700320a4c927814101aa01ba022c02f006e006406880d71e9a01ba021c01f074600b426780cf075200d401c802f000600dc857833b013e18840b6828700fa02041c991770346499c89088f880730eb400f402d804a007c0168039006e037c06e84cf000600641d683a3075200ac903802f06ca0b5c4c084cb098e106c86a913508b6195c0218076807300b4001801f099e00e40a281a1035a019415c80370226037a01cc037005a037c06e80031e8e009400f801b075a0e8c1d4836505ae00e48bb80ef009900e62678e43075a0ea416b80030746006424a807b007244d40fe8821008a07d452e811100e20ba40cc8e92808b07f416b80030f921abc46c8a81086e19a201cc3ad07520e8c26380c10d0a00e43de402d806e00b4069801f0752026c1d683a3004a006c02b807522ce016492286570056188402240758036007c01283a3005a00dc06980570752026c1d684cf0006006403a9207005e132c263841b03be44d417780778ca6331203ac01b003e00941d1802d006e034c02b84cf00ea106c11f40758752026c1d682d70006133c00c806f03be448487b84c5099611d489a81fd0ca605c41268151027207fc93e84030e9d01be04d849505de011403d8c7f026a31ba02bc3a901360eb416b80030032015c230845f226a106c26284c7005e077c03d85fb063d015e1d4809b075a0b5c2678003053e459c02c81f90cb200ac0a28621008a077c26284cb04de092c35987e501121baa022c09b092a0bbc569402d80ae007c1d184cf005a07e419d8025000600641d683a9006a0f34022852308c2116c071841b034a481c0e190530106141202bc01f074600dc267802d03f20cec06c80030032128c0338525075a0ea401a83cd01c60c2c903814901ca010403e404d864639b2016c03701b2000c15c802d00ce05fc150800300c6260400f83a3099e006c1d683a9006a038c85c402d8572007c1d1802500060064016829d05420cec1d683a9006a011428f845f083643fc0178051047901161d683a905ae0064262848d1ab6344c11c8d24805b0ae400f83a3000600b414c818508b6007c20d84b706760eb487f802f0c42027a016c2b9006e036400d8003005a49b4028402d8006118415c8025003e00b460d8c190dee194a016c00308c20ae41da801f099e00dc01683c7075a0e8c071825b08ea194a016c2a50006118415c827b003600dc0628019005a303c61b8c21184a08e424d83270e3220441e285730cc61b6c7a1402d8006118400f801b0032194c20d8475083200bc87f862115822ad455b83290935009600f83a9005a11dc00f84cf003600dc062801921aa00d40ef804d0fae1abc3e48057197a31e46458c9909e608e43de804500de1b9c0ae8025040e07ac6d1406f83be00dc00c80d104d205bc099405788ee077c3e4800306d601bc02b8c851926425c21782d9192e0c44883405788ee077c01a87c906d601bc00180570c0a0b6484b831104063222037c019008a32ba02bd1450032317c6388f1918c1013600f8035099e11dc86a802d0036013402b804518c5015e0e580451925013623b8019170e000c164836b012e217402681cb194610bc7cc83110616015c64b83bb10a9015e1da84771e5a2e1a026c01918e210bc8cf801918e2000c7a388550776319a016c477003e000c00c808503be0ea401a802d0f9207340e88dd91ba601146e68f3922963742022c3ad05ad00b600f8477010a0ea401a81df06e20dbc205801f005a00d61d18360805b007c00183ad07460b5c5408ec0804b1ee43f9847f0fc9007e00d8003006a007c012829b02ba07f40fc84990576086410b84911fde011401d839f074e1094017807b03a61a140e180b311be1f543df841500590116248849900060134022839f074e1094017807b03a6070c05988df15022cf2026c019193e323c63f8ccb18de08e440686b70e9e04d43144045806e0bbc04980d301f60d8c8ce80390742023a01cc03900320134003804516a501366928e9f1d562cc41c880b30d91011601c800704722c8a01cc019014500b60018a810f8e1f543df8027842a0d0c2e34025803e00d400d8037003200941da80d3004e124401684b5245a0e6c1c5803b05de323c6658a8f193e3e1c65d402d804e007c012803701a6429401a801b003244d4016839f05de015a016c4910006153c48183a703a6014c05080a7100221a443587cd08f6016a013c01f004a00dc06990a5006a006c001801903be021c23b838106f60d9c1cf922d079a44d42a7818d004e00b42cc8f391a6500b60c68019018e07ac400886b10de135c75e40278d661fc43f987f50fb61bac03a8a14804b007c01a801b006e006401281df091e0dec1cf83a7245a44d42a78545004e3d3406e40278a9e01bc1ac80c7043e30ac3f887dd005e0a1c3a584151695009600f8025053e006c2488035006e00648b38059008a44d408b802d06ca153c068806f004e))) (q (q (ReplayFast.packedGroup 6 0x3cc25a83a1063100b61138229233900460089253058e07f438f80cd058e0e740168d1b19c607b401c87eb1e2e3c7469f8f25045a08ec0df81c90bce007c038853c805b0e3c01687eb00724022011c0a724a603340218057058e029c02881fd073a0b0c1628011016200b468d8d3f19c634ac69a81ed245e008c3f5853d01123c72016c2c5071e1fac0f68d1d005a34a2058c2c70e3d029e16280b101c6029c00680731e16018408581f9216a024c28b8336812703d404940a781c602c401c804300e63c2c030810b03f203d485a809381ee446407a82c10152024c0ed81a7235a10f4053850681eb0b1c16283cc81c702c402180d580e61a9403080e31f1e42d2047c2c7058a03ec04740b181fa0384047801f01aa01f411b80f4811f06140588181225201e40d0808e81630a6428e90b3016103f616382c500ae014407dc0fb01fa04040858356820301cc0c1915f0d1e030207ec2931196092207dc2c7058a05f40bf83cd058203de078906b2335015e16382c3003e01f406a823701ea00e400a80571bc903d616282c707aa07846c0880681ab0b1400f82c70586014406a91fb03c20b1416383d5077a201c072842a81df03bc079c21b04324672077c2911ee60b04133919a81d701cc13280e725a605e416040e78442087c8ce40e5819a41ba071c2990536018202cc05922cd021e04380cd080d038601c800c81ab343472e8e6b015e39ea067c39d1c5a0e4c42940cd819a01440668011002a487a066ca0f0862006e00d80b8816702cc71e40cb882e38ca037c06f00f903266b68cf1015e382a063c00b018744ec5fa400b801e002a060c2bf0342024a05cd1bd1c610246308855103920db48cb80910b7d02de20385c1059902d671c80311c79002e0058cf68167004c68240238c2215fc7cc85bf06220b8c0114077802201dc5bd40b185322512056c75f0fce04943d140ab86560cb476140a981da39147c640a7898a124a045c1cb0115029600d83cc811710bc0454097885e025a051d17704624192045c2390115028683283ab21d1027e28181f6812f08e47f14095a0063792049c073230d01360268db2811b08dc1de858680b7016c802408b82be407a043c3b520ed01be7f0812b20ad001e0038afc80cf00440038aee801b453c006800b19b9014600880150072338a026cfe90073000c008871f006e01f4049806700a204dc01c804d0862004400a8007232e2de4652808b1669013617a8039802a019c049807d008a10c404384070c22072c2e8808300de01f421886110106056420385d10b82021c0e581bf000e00e4045804d1679022e218861101060564021807301161a3c0464039886200e4330406f82b210c45d08039807201ba028c0150022014469c4093802a019c03b8044811f1a3c8c3408d877a007a045c4311e2218441889181010501fe0a1915480f7057c1898f8a80a30054028904080bb001c02e405180ce01fc03d8077002a010c02883e681130d9c833407b802a01ea043c43100e901ee03380450862489403d88a880cf006c00a8066810715fc29b8f888103006c033407f802a011203ec015244901d630880751e3901ee0e4919702523c7203bc15f086218442bb8537024e25ca03ac57f02520482038d06520463e32037d0f5203a48ea033c0111a6901760088ada80b700548074043802a010a02bcddb015e338a029c367006217f2028c2fb017a41fa026c4ff073101160088d0a8087003489c403f81e6011a01dc2e120a900e6116803106ce182c7cc8f070622265c0aa4003800640ca01bc0031f71000600180008047047c7fe401f8046007a01ac2031ff6452a016c42d071e1832012c3131f31008e00a801119a5007e6b88013199900760a7812c8037000c7f2401987560e9c015400380460074001803f004a007c01b8019005a0ec425a8035007244cc291895f07560ebc0c8801b056a0a5c0bd8f7505ae236406c830b03ea03ec87e804102220ac402881ed01c100e601f8023003e0ec42a7801b807e008c00f802d076212d400d83ab075e040c7ba803b00a6028472a81eb1d7100d601f8023003e00b41d884b5004a006c00c83090756257c24883af00762e0402e82d70a9e06cc0c680a10a6a3ae2016c01d017a007a011c03f003e02a401a801e803b00fc00f801d076200e200ec01f0756000c01f8025003e006c01b801906c207f41d8848f005a0ebc06181d51dce0b5c2a7801d084a44d45c082b505720a5c16781dd0102059401d88d900a2008c5b183ff17d900b600d801f0762123c0fe803f056e041c1108225005a00ec2a78b511c06016c6cc8e54807f0e9400f4025803e0e9400f83af003e0ec400f8025007312d42588035843647b2012c003006e00d4012810b00cd009601a82990542009201ac02d03fa00962a78024805b00642914025803600b4012801f006a200443483ab091e214423c805a806b17c400f402d8006213443588290fe600e443d4025804a00b401a403985b6127c0824025804a041c00f80030032019c032829510f2017401f9134806b00e400182930426128a016c0250072041c00f801b000600dc00c815d096a00b4230854f05264b4c124849104d2099c01a80d700b23d1c02383ab25c600ec33a8ba4806b000c012815d096a00b4083801f00c621e402e402d8006006489a90bf249e) (ReplayFast.packedGroup 6 0x2400980e5003e2ddc01b800b0002010c5864007800a001c00780b301ca0052007c3bb012e162c2e88f2f00760c1a003c04b006e3842002c005004e003c6d88e0d02be005c711802506263f7401485411e0e001a012c00f0035005e001800f002e383423b8db11c66009463b805f239500960018017001e0f940598e331eb200d418d80b8802f003c6d883e5016600140138e0d002e022c8e5400fa01e02040228077000b00140078025000a00e4037800b00cd00960128004804f0f9c5c7402580160172010c04900210056006801e801f002c0f84001954200045634005800a33da006c00f00a20034709400f802a3eac00a800d0042003c0188367007e105c810800c801f0034007802380064082010c00d07ca3e4a006c00d1b61001e192803d004601a402a8167000d0036065801b1c1a0f9471184d3001a02d402f836718ee00040128b8e801b0f9471181cb06d601ec5c7800118ee002c0278b0e800f019406140018006000405080a500023e3413280a88003000c026906900420f2c1da831100020d9c0178039005a02e2000c00300ae01348348021079600dc2f980ed001a405400580a100da0ed4188868f22ee028c1d885d904ca0b3c02c8001096a009c01c80ad00a600a42bc8f5f000d009e1c98a0f10061e1c0a787a6801b00dc02690690622000c01083cb01c202e41da80270b963c3405081bf01da17cc030806b06ce0b44031822d0019008605080211f1a0914076811301b500860388f8d048a090c076804d000600cc042901500020b047e5856300da0e9c10080bf043e48b41c988650f0e1bec3b186cb103e0f7412f802080e33e3411680a1037e00442cf81bb00f901ae15b82b503ba0282026c06b014209b40df85f301460d9c026402180423e92026c00b02b201c2017c02f009901c6001801100e215fc11681231f1a021c04a4071802215fc2cf8123200a400c0dd902e80d7000c050826d014a02a2031ce271e623842007c00f002d018605180ed20ca0ad4132800c80bf33dc0e4801700be08b411c8e3d016a43d41b383b506b617842f5854d23a1017e0e48efd171e0016002800b161d015e07692e703f2086c10b90e8809f0334048404b819a02da012c0cd004901260668082808f033403a4043819a48c2020c0cd1e1100fe0668fa2805f0334795402d819a3c42015c0cd1e4900a6066860a804f03341824023819a054a00cc0cd1e2d005e8d48e3880230334308400f819a0f8a005c00b0001003608980d880170034008800a801b0044061800d001e3c2c0bf807300c6005c02b81f9216a145c0478f8e802f004416386a9073a07f41c987eb0026384c0f78e3a801f0b1400c800f002e035419c40178032007c007800d088600441638033002e0e740fe83930f4e008c02780730055008e1638393073a1aa406180ff021e1caa00cc2c50a920064007800d088600440198017004e013c030810b004600a40fc802b216a145c049402b858e0e741c986930fd6063c03582850b1e150a014d1ad0059008e007802700c2042c347915f0176039c8744019858a0ce400c802901ba03c4006800f01be3e34011867900220b1c1618033009e042c8d687a31c5a00ac025802d0582069c8c3402d81ce00b402b80708057110c89387af086611bc87882c08053008c062800f058e0b14019802700c20f3406984d30dca011c024843901d21ed2013c2c50671008e162854880330b142a4800f001a006416280610671006606282c50066053414a80d701a219e402380490f561b9413383dd04920ce4027801908ba1ebc271907d04c61ed200cd0d303b1003e192800d02ce115c00c800f0046013c039817d02fe009c07682cf01d61bf2013c00d0886004416382c3058a00cc00f8027005600a40de803f048d00ae16382c51c7e385405786a880530b1c0148e0f1c2e08dc3409127101500a606682c505860b1c0138f7b0b9e179c2e1802901923822014d073011a388426f8e1c804f389c7128e0b011a3842011c011018d0066162805f0671003e1628549058a0ce4007800d08b2004416382c502fa05fc01183cd013e0b0407391ad005a03cc00c4023a35a004406f815701d603bc7fb802d003312cc038400f801a0b141638011067205fc22b83cf214646b4007804714ce10f2007c2c7058a10e48af81bd09da43c46b98042801b00341628336801b004400682c50032003c061401980e63c2c031829f0182060a006c0bd0019003e0c280190f3e003c0c38e3680330064718832d1c6d0066197832b1c81003603f8011058e0b1419b8099001a0064015802922ee435417d801f079e123c0a382b921ae13fc011400d80f2022416280730022030c006807900fe026419b82c3002e00bc0978147081a107c231804106ce0e141cf802721d206fc7a8906906223e7471281751c5602ac181402781860b1c00f810f0d5203fc350872b0e461cd438e875905b6009a020c185058e0b0c1629177013643541e780410be635cc3d5883710ae208c165817481330eb41d4802f0056435403c84cb028d01fe15f807f043e00a40178089874e0bec8bb809b08ea022203fc2bf21d2026404e8019074e3b1c020807f01f1022676381a8804735cc0114071858e0b0c24980ce80870b1c1618e2d0712215a011c0c30d5204347ef4011804600440218057805a)) (q (ReplayFast.packedGroup 2 0x400180110b02001c0238009023a007400c400980b600040028003008e04ac0da8040800f000402d80210005001603e80018002016a001d229000900060008007001a02cc00d802b0bce293482a82e1000900060018000800f000c00380018002383a003c01b003e03940024001803600140118005000e) (ReplayFast.packedGroup 0 0x5b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31110 : (runProg 6 (evenMask 217) (s31110,get4 s31110 0) p31110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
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
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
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
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h69 h73 h75 h82 h83 h85 h89 h99 h108 h110 h111 h114 h115 h117 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s31110 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4530,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z1413,Z5547,Z1413,Z1413⟩,⟨(R u48 Z2458 48),(R Z7105 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3762,(R Z7562 u82 82),Z3762,Z3762⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4733,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1575 32),(R (R Z6415 u83 83) u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7225 u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z4008,(R Z7670 u85 85),Z4008,Z4008⟩⟩,⟨⟨Z745,Z4954,Z745,Z745⟩,⟨Z1873,(R Z6800 u82 82),Z1873,Z1873⟩,⟨Z3191,(R (R Z7329 u75 75) u83 83),Z3191,Z3191⟩,Z4178⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5259,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u108 Z2176 108),(R Z6935 u89 89),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3506,(R Z7427 u85 85),Z3506,Z3506⟩,Z4342⟩⟩,⟨⟨⟨Z161,Z4570,Z161,Z161⟩,⟨(R u96 Z1451 96),Z5772,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7141 u99 99),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3830,(R (R Z7587 u83 83) u89 89),Z3830,Z3830⟩⟩,⟨⟨Z518,Z4769,Z518,Z518⟩,⟨(R u96 Z1607 96),(R Z6718 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z3018,(R Z7246 u89 89),Z3018,Z3018⟩,⟨Z4056,(R (R Z7703 u89 89) u99 99),Z4056,Z4056⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5017,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u118 Z1969 118),(R Z6823 u85 85),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z3259 u128 128),(R (R Z7347 u75 75) u89 89),(R Z3259 u128 128),(R Z3259 u128 128)⟩,Z4222⟩,⟨⟨(R u96 Z1232 96),Z5340,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z7006 u99 99),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3564,Z7467,Z3564,Z3564⟩,Z4394⟩⟩,⟨⟨⟨Z288,Z4620,Z288,Z288⟩,⟨Z1490,Z6111,Z1490,Z1490⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7176 u75 75) u85 85),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z3866,(R Z7608 u83 83),Z3866,Z3866⟩⟩,⟨⟨(R u108 Z611 108),Z4801,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6747,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z3078 u44 44),Z7280,(R Z3078 u44 44),(R Z3078 u44 44)⟩,⟨Z4088,(R Z7734 u99 99),Z4088,Z4088⟩⟩,⟨⟨Z1034,Z5086,Z1034,Z1034⟩,⟨(R u48 Z2032 48),Z6857,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3375,(R Z7370 u75 75),Z3375,Z3375⟩,Z4256⟩,⟨⟨Z1309,Z5384,Z1309,Z1309⟩,⟨Z2315,(R Z7058 u75 75),Z2315,Z2315⟩,⟨Z3639,(R (R Z7505 u82 82) u85 85),Z3639,Z3639⟩,Z4432⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4672,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),(R (R Z6237 u75 75) u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7204 u82 82) u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3884,(R (R Z7637 u85 85) u89 89),Z3884,Z3884⟩⟩,⟨⟨Z671,Z4914,Z671,Z671⟩,⟨(R u3 Z1783 3),(R (R Z6770 u75 75) u99 99),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z3134,(R (R (R Z7309 u75 75) u82 82) u89 89),Z3134,Z3134⟩,⟨Z4130,(R Z7785 u99 99),Z4130,Z4130⟩⟩,⟨⟨(R u118 Z1137 118),Z5196,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6897,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3451,(R (R Z7400 u82 82) u89 89),Z3451,Z3451⟩,Z4290⟩,⟨⟨(R (R Z1358 u82 82) u89 89),Z5436,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u48 Z2360 48),(R (R Z7082 u82 82) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3697,(R Z7527 u82 82),Z3697,Z3697⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4538,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1420 32),Z5589,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u113 Z2520 113),(R Z7110 u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3767,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3767,Z3767⟩⟩,⟨⟨Z472,Z4737,Z472,Z472⟩,⟨(R u32 Z1579 32),(R Z6533 u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2985,(R Z7230 u85 85),Z2985,Z2985⟩,⟨Z4016,(R Z7685 u85 85),Z4016,Z4016⟩⟩,⟨⟨Z749,Z4970,Z749,Z749⟩,⟨Z1899,(R Z6805 u82 82),Z1899,Z1899⟩,⟨Z3211,(R (R Z7333 u75 75) u85 85),Z3211,Z3211⟩,Z4192⟩,⟨⟨Z1201,Z5271,Z1201,Z1201⟩,⟨(R Z2187 u110 110),(R Z6957 u82 82),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3522,(R (R Z7435 u89 89) u99 99),Z3522,Z3522⟩,Z4352⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4582,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1458 96),Z5800,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u49 Z2693 49),Z7154,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3847,(R Z7591 u83 83),Z3847,Z3847⟩⟩,⟨⟨(R u3 Z529 3),Z4775,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1630 32),(R Z6732 u75 75),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z3031,Z7251,Z3031,Z3031⟩,⟨Z4064,(R Z7714 u89 89),Z4064,Z4064⟩⟩,⟨⟨(R u3 Z944 3),Z5032,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1989,(R (R Z6830 u89 89) u99 99),Z1989,Z1989⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7352 u75 75) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4230⟩,⟨⟨(R u96 Z1241 96),Z5346,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z7037 u75 75),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3589,Z7483,Z3589,Z3589⟩,Z4402⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4634,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6123 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2797,(R Z7180 u75 75),Z2797,Z2797⟩,⟨Z3872,(R Z7616 u83 83),Z3872,Z3872⟩⟩,⟨⟨Z622,Z4819,Z622,Z622⟩,⟨Z1712,(R Z6753 u89 89),Z1712,Z1712⟩,⟨(R u108 Z3088 108),Z7290,(R u108 Z3088 108),(R u108 Z3088 108)⟩,⟨Z4098,Z7747,Z4098,Z4098⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5150,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u48 Z2041 48),Z6871,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3395,(R Z7380 u75 75),Z3395,Z3395⟩,Z4264⟩,⟨⟨Z1315,Z5397,Z1315,Z1315⟩,⟨Z2340,(R Z7064 u75 75),Z2340,Z2340⟩,⟨Z3658,(R (R Z7510 u82 82) u85 85),Z3658,Z3658⟩,Z4442⟩⟩,⟨⟨⟨Z353,Z4682,Z353,Z353⟩,⟨(R u96 Z1548 96),(R Z6255 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2865,(R Z7208 u82 82),Z2865,Z2865⟩,⟨Z3976,(R (R Z7643 u85 85) u99 99),Z3976,Z3976⟩⟩,⟨⟨Z695,Z4924,Z695,Z695⟩,⟨Z1822,(R Z6775 u75 75),Z1822,Z1822⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7314 u75 75) u82 82),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,⟨Z4140,(R Z7794 u99 99),Z4140,Z4140⟩⟩,⟨⟨Z1149,Z5222,Z1149,Z1149⟩,⟨Z2143,(R Z6904 u83 83),Z2143,Z2143⟩,⟨Z3456,(R Z7408 u82 82),Z3456,Z3456⟩,Z4302⟩,⟨⟨Z1371,Z5445,Z1371,Z1371⟩,⟨(R u48 Z2364 48),(R Z7089 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3704,(R (R Z7535 u82 82) u99 99),Z3704,Z3704⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4550,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1430 32),Z5636,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2646,(R Z7115 u85 85),Z2646,Z2646⟩,⟨Z3774,(R (R Z7578 u83 83) u89 89),Z3774,Z3774⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4741,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),(R Z6577 u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7236 u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z4026,(R Z7691 u89 89),Z4026,Z4026⟩⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),Z4985,(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,⟨Z1924,(R Z6810 u83 83),Z1924,Z1924⟩,⟨Z3234,(R (R Z7339 u75 75) u85 85),Z3234,Z3234⟩,Z4202⟩,⟨⟨(R u32 Z1210 32),Z5320,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2204,(R Z6969 u83 83),Z2204,Z2204⟩,⟨Z3540,(R Z7442 u89 89),Z3540,Z3540⟩,Z4366⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4596,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1472,Z5848,Z1472,Z1472⟩,⟨(R u49 Z2700 49),Z7159,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3854,(R (R Z7597 u83 83) u99 99),Z3854,Z3854⟩⟩,⟨⟨Z565,Z4786,Z565,Z565⟩,⟨(R u32 Z1640 32),(R Z6737 u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7257 u99 99),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z4072,(R Z7720 u89 89),Z4072,Z4072⟩⟩,⟨⟨Z990,Z5043,Z990,Z990⟩,⟨Z2001,(R Z6836 u89 89),Z2001,Z2001⟩,⟨Z3318,(R Z7359 u75 75),Z3318,Z3318⟩,Z4238⟩,⟨⟨(R u96 Z1247 96),Z5357,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z7046,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3614,(R (R (R Z7492 u82 82) u83 83) u99 99),Z3614,Z3614⟩,Z4410⟩⟩,⟨⟨⟨Z308,Z4650,Z308,Z308⟩,⟨(R u32 Z1520 32),Z6155,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2813 u51 51),(R Z7186 u75 75),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3876,(R Z7627 u83 83),Z3876,Z3876⟩⟩,⟨⟨Z647,Z4860,Z647,Z647⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6760,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R Z3100 u128 128),(R (R Z7296 u75 75) u89 89),(R Z3100 u128 128),(R Z3100 u128 128)⟩,⟨Z4110,Z7763,Z4110,Z4110⟩⟩,⟨⟨Z1046,Z5158,Z1046,Z1046⟩,⟨(R u48 Z2050 48),Z6881,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3420,(R Z7386 u75 75),Z3420,Z3420⟩,Z4272⟩,⟨⟨Z1327,Z5406,Z1327,Z1327⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7069 u83 83),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3668,(R (R Z7514 u82 82) u89 89),Z3668,Z3668⟩,Z4450⟩⟩,⟨⟨⟨Z379,Z4692,Z379,Z379⟩,⟨(R u96 Z1558 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2873,(R Z7214 u82 82),Z2873,Z2873⟩,⟨Z3986,(R Z7649 u85 85),Z3986,Z3986⟩⟩,⟨⟨Z705,Z4939,Z705,Z705⟩,⟨Z1837,Z6787,Z1837,Z1837⟩,⟨Z3158,(R (R (R Z7320 u75 75) u83 83) u85 85),Z3158,Z3158⟩,⟨Z4154,Z7821,Z4154,Z4154⟩⟩,⟨⟨Z1161,Z5235,Z1161,Z1161⟩,⟨Z2156,Z6913,Z2156,Z2156⟩,⟨Z3464,(R (R Z7414 u83 83) u99 99),Z3464,Z3464⟩,Z4318⟩,⟨⟨Z1378,Z5506,Z1378,Z1378⟩,⟨(R u48 Z2405 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3716,(R Z7545 u82 82),Z3716,Z3716⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z4562,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u96 Z1444 96),Z5761,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2671,(R Z7124 u89 89),Z2671,Z2671⟩,⟨Z3824,(R (R Z7582 u83 83) u89 89),Z3824,Z3824⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4745,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1603 96),Z6641,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2999,(R Z7241 u89 89),Z2999,Z2999⟩,⟨Z4046,(R (R Z7698 u89 89) u99 99),Z4046,Z4046⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5012,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1950 u54 54),(R Z6815 u83 83),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3250,(R (R Z7343 u75 75) u89 89),Z3250,Z3250⟩,Z4212⟩,⟨⟨(R u32 Z1218 32),Z5331,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2214 u44 44),(R Z6990 u89 89),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3557,Z7452,Z3557,Z3557⟩,Z4382⟩⟩,⟨⟨⟨Z263,Z4606,Z263,Z263⟩,⟨Z1484,Z6005,Z1484,Z1484⟩,⟨(R u118 Z2780 118),Z7170,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3861,(R (R Z7602 u83 83) u99 99),Z3861,Z3861⟩⟩,⟨⟨(R Z591 u44 44),Z4792,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 Z1645 96),Z6742,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z3052,Z7274,Z3052,Z3052⟩,⟨Z4080,(R Z7730 u89 89),Z4080,Z4080⟩⟩,⟨⟨Z999,Z5078,Z999,Z999⟩,⟨(R (R (R Z2025 u99 99) u104 104) u111 111),Z6844,(R (R (R Z2025 u99 99) u104 104) u111 111),(R (R (R Z2025 u99 99) u104 104) u111 111)⟩,⟨Z3333,(R (R Z7364 u75 75) u99 99),Z3333,Z3333⟩,Z4248⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5376,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2304,(R (R Z7054 u75 75) u82 82),Z2304,Z2304⟩,⟨Z3618,(R (R Z7498 u82 82) u83 83),Z3618,Z3618⟩,Z4422⟩⟩,⟨⟨⟨Z334,Z4658,Z334,Z334⟩,⟨(R u32 Z1530 32),Z6205,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2833,(R Z7193 u99 99),Z2833,Z2833⟩,⟨Z3880,(R Z7632 u83 83),Z3880,Z3880⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4867,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6766 u75 75) u83 83),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z3121,(R Z7305 u75 75),Z3121,Z3121⟩,⟨Z4122,(R Z7776 u99 99),Z4122,Z4122⟩⟩,⟨⟨Z1095,Z5176,Z1095,Z1095⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6887 u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3436,(R Z7395 u75 75),Z3436,Z3436⟩,Z4280⟩,⟨⟨Z1352,Z5421,Z1352,Z1352⟩,⟨(R u48 Z2350 48),Z7074,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3680,(R (R Z7521 u82 82) u89 89),Z3680,Z3680⟩,Z4466⟩⟩,⟨⟨⟨Z391,Z4718,Z391,Z391⟩,⟨Z1570,(R Z6397 u82 82),Z1570,Z1570⟩,⟨Z2958,(R Z7220 u83 83),Z2958,Z2958⟩,⟨Z3996,(R (R Z7659 u85 85) u99 99),Z3996,Z3996⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4944,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u108 Z1859 108),(R Z6796 u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3181,(R (R Z7324 u75 75) u83 83),Z3181,Z3181⟩,⟨Z4166,Z7837,Z4166,Z4166⟩⟩,⟨⟨Z1172,Z5241,Z1172,Z1172⟩,⟨(R u108 Z2164 108),(R Z6922 u75 75),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3491,(R Z7421 u83 83),Z3491,Z3491⟩,Z4332⟩,⟨⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5522,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2409 48),(R Z7100 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3758,(R Z7551 u82 82),Z3758,Z3758⟩,Z4516⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4532,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1414 32),Z5550,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2464 48),(R Z7106 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3763,(R Z7564 u82 82),Z3763,Z3763⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4734,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1576 32),(R Z6425 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7226 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z4010,(R Z7672 u85 85),Z4010,Z4010⟩⟩,⟨⟨Z746,Z4956,Z746,Z746⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6802 u82 82),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 Z3193 118),(R (R Z7330 u75 75) u83 83),(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z4182⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5261,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u108 Z2177 108),Z6944,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3510,(R Z7430 u85 85),Z3510,Z3510⟩,Z4344⟩⟩,⟨⟨⟨Z184,Z4572,Z184,Z184⟩,⟨(R u96 Z1452 96),Z5773,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7143 u99 99),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3831,(R (R Z7588 u83 83) u99 99),Z3831,Z3831⟩⟩,⟨⟨Z519,Z4770,Z519,Z519⟩,⟨(R u96 Z1608 96),(R Z6720 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7247 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4058,(R (R Z7704 u89 89) u99 99),Z4058,Z4058⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5019,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6826 u85 85),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7349 u75 75) u89 89),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,Z4224⟩,⟨⟨(R u96 Z1235 96),Z5342,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z7025,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3566,Z7471,Z3566,Z3566⟩,Z4396⟩⟩,⟨⟨⟨Z289,Z4622,Z289,Z289⟩,⟨Z1502,(R Z6113 u82 82),Z1502,Z1502⟩,⟨Z2787,(R (R Z7177 u75 75) u89 89),Z2787,Z2787⟩,⟨Z3868,(R Z7611 u83 83),Z3868,Z3868⟩⟩,⟨⟨(R (R Z612 u75 75) u80 80),Z4803,(R (R Z612 u75 75) u80 80),(R (R Z612 u75 75) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6748 u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z3080,Z7281,Z3080,Z3080⟩,⟨Z4090,(R Z7737 u99 99),Z4090,Z4090⟩⟩,⟨⟨Z1035,Z5116,Z1035,Z1035⟩,⟨(R u48 Z2035 48),Z6863,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3392,(R Z7374 u75 75),Z3392,Z3392⟩,Z4258⟩,⟨⟨Z1312,Z5389,Z1312,Z1312⟩,⟨Z2319,(R (R Z7059 u75 75) u99 99),Z2319,Z2319⟩,⟨Z3641,(R (R Z7506 u82 82) u85 85),Z3641,Z3641⟩,Z4434⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4674,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),(R (R Z6241 u75 75) u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2840,(R Z7205 u82 82),Z2840,Z2840⟩,⟨Z3885,(R (R Z7639 u85 85) u89 89),Z3885,Z3885⟩⟩,⟨⟨Z676,Z4921,Z676,Z676⟩,⟨Z1818,(R Z6771 u75 75),Z1818,Z1818⟩,⟨Z3135,(R (R (R Z7311 u75 75) u82 82) u99 99),Z3135,Z3135⟩,⟨Z4134,(R Z7791 u99 99),Z4134,Z4134⟩⟩,⟨⟨(R u118 Z1141 118),Z5198,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6898,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3452,(R Z7403 u82 82),Z3452,Z3452⟩,Z4292⟩,⟨⟨Z1360,Z5440,Z1360,Z1360⟩,⟨(R u48 Z2361 48),(R (R Z7083 u82 82) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3699,(R Z7528 u82 82),Z3699,Z3699⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4540,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1424 32),Z5591,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R Z7111 u85 85),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121)⟩,⟨Z3769,(R (R Z7568 u83 83) u85 85),Z3769,Z3769⟩⟩,⟨⟨Z475,Z4738,Z475,Z475⟩,⟨(R u32 Z1580 32),Z6541,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2988,(R Z7231 u85 85),Z2988,Z2988⟩,⟨Z4018,(R Z7687 u85 85),Z4018,Z4018⟩⟩,⟨⟨Z764,Z4972,Z764,Z764⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z6807 u83 83) u89 89),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z3222,(R (R (R Z7334 u75 75) u85 85) u99 99),Z3222,Z3222⟩,Z4194⟩,⟨⟨(R u32 Z1203 32),Z5273,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2189,(R (R Z6960 u83 83) u89 89),Z2189,Z2189⟩,⟨Z3524,(R Z7437 u89 89),Z3524,Z3524⟩,Z4354⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4586,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1463,Z5819,Z1463,Z1463⟩,⟨(R u49 Z2694 49),Z7155,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3848,(R Z7593 u83 83),Z3848,Z3848⟩⟩,⟨⟨(R u3 Z530 3),Z4777,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1634 32),(R Z6734 u82 82),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z3032,Z7253,Z3032,Z3032⟩,⟨Z4066,(R Z7715 u89 89),Z4066,Z4066⟩⟩,⟨⟨(R u3 Z953 3),Z5036,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1990,(R Z6831 u89 89),Z1990,Z1990⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7353 u75 75) u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4232⟩,⟨⟨(R u96 Z1242 96),Z5353,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 (R u108 Z2281 108) 112),(R Z7039 u82 82),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3591,Z7484,Z3591,Z3591⟩,Z4404⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4638,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6127 u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2803,(R Z7181 u75 75),Z2803,Z2803⟩,⟨Z3873,(R Z7617 u83 83),Z3873,Z3873⟩⟩,⟨⟨Z628,Z4826,Z628,Z628⟩,⟨Z1723,Z6754,Z1723,Z1723⟩,⟨(R u108 Z3092 108),Z7291,(R u108 Z3092 108),(R u108 Z3092 108)⟩,⟨Z4100,Z7752,Z4100,Z4100⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5151,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u48 Z2045 48),Z6872,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3397,(R Z7381 u75 75),Z3397,Z3397⟩,Z4266⟩,⟨⟨Z1316,Z5401,Z1316,Z1316⟩,⟨Z2341,(R Z7066 u75 75),Z2341,Z2341⟩,⟨Z3661,(R (R Z7511 u82 82) u85 85),Z3661,Z3661⟩,Z4444⟩⟩,⟨⟨⟨Z374,Z4686,Z374,Z374⟩,⟨(R u96 Z1549 96),(R Z6269 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2866 u54 54),(R Z7209 u82 82),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3978,(R Z7644 u85 85),Z3978,Z3978⟩⟩,⟨⟨Z697,Z4926,Z697,Z697⟩,⟨Z1825,(R Z6776 u75 75),Z1825,Z1825⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7316 u75 75) u82 82),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,⟨Z4142,Z7813,Z4142,Z4142⟩⟩,⟨⟨Z1151,Z5225,Z1151,Z1151⟩,⟨Z2144,(R Z6905 u85 85),Z2144,Z2144⟩,⟨Z3460,(R Z7410 u82 82),Z3460,Z3460⟩,Z4306⟩,⟨⟨Z1374,Z5447,Z1374,Z1374⟩,⟨(R u48 Z2402 48),(R Z7091 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3706,(R (R Z7536 u82 82) u99 99),Z3706,Z3706⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4554,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1431 32),Z5665,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2647,(R Z7117 u85 85),Z2647,Z2647⟩,⟨Z3794,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3794,Z3794⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4742,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),(R Z6585 u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7238 u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z4028,(R Z7694 u89 89),Z4028,Z4028⟩⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),Z4992,(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,⟨Z1931,(R Z6811 u83 83),Z1931,Z1931⟩,⟨Z3235,(R (R Z7340 u75 75) u85 85),Z3235,Z3235⟩,Z4204⟩,⟨⟨(R u32 Z1212 32),Z5321,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2205,(R (R Z6971 u85 85) u89 89),Z2205,Z2205⟩,⟨Z3543,Z7445,Z3543,Z3543⟩,Z4370⟩⟩,⟨⟨⟨Z247,Z4598,Z247,Z247⟩,⟨Z1477,Z5858,Z1477,Z1477⟩,⟨(R u118 Z2774 118),Z7167,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3858,(R (R Z7598 u83 83) u99 99),Z3858,Z3858⟩⟩,⟨⟨Z567,Z4789,Z567,Z567⟩,⟨(R u32 Z1642 32),Z6738,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7258 u99 99),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,⟨Z4074,(R Z7721 u89 89),Z4074,Z4074⟩⟩,⟨⟨Z991,Z5052,Z991,Z991⟩,⟨Z2002,(R Z6837 u89 89),Z2002,Z2002⟩,⟨Z3322,(R Z7360 u75 75),Z3322,Z3322⟩,Z4242⟩,⟨⟨Z1250,Z5373,Z1250,Z1250⟩,⟨(R u108 Z2292 108),Z7049,(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨Z3615,(R (R Z7494 u82 82) u83 83),Z3615,Z3615⟩,Z4414⟩⟩,⟨⟨⟨Z309,Z4652,Z309,Z309⟩,⟨(R u32 Z1521 32),Z6159,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2821,(R Z7188 u82 82),Z2821,Z2821⟩,⟨Z3877,(R Z7628 u83 83),Z3877,Z3877⟩⟩,⟨⟨Z648,Z4861,Z648,Z648⟩,⟨(R Z1759 u114 114),Z6761,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z3105,(R (R Z7298 u75 75) u99 99),Z3105,Z3105⟩,⟨Z4114,(R Z7769 u99 99),Z4114,Z4114⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5163,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2083,Z6882,Z2083,Z2083⟩,⟨Z3432,(R Z7392 u75 75),Z3432,Z3432⟩,Z4274⟩,⟨⟨Z1328,Z5407,Z1328,Z1328⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7070 u85 85),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3672,(R (R Z7515 u82 82) u89 89),Z3672,Z3672⟩,Z4454⟩⟩,⟨⟨⟨Z380,Z4698,Z380,Z380⟩,⟨(R u96 Z1559 96),(R (R Z6365 u82 82) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u118 Z2879 118),(R (R Z7216 u83 83) u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3988,(R (R Z7652 u85 85) u99 99),Z3988,Z3988⟩⟩,⟨⟨Z714,Z4940,Z714,Z714⟩,⟨(R Z1842 u44 44),(R (R Z6793 u82 82) u83 83),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z3165,(R (R (R Z7321 u75 75) u83 83) u89 89),Z3165,Z3165⟩,⟨Z4158,Z7827,Z4158,Z4158⟩⟩,⟨⟨Z1163,Z5236,Z1163,Z1163⟩,⟨(R Z2158 u44 44),Z6914,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3465,(R Z7415 u83 83),Z3465,Z3465⟩,Z4322⟩,⟨⟨Z1380,Z5511,Z1380,Z1380⟩,⟨(R u48 Z2406 48),(R Z7097 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3719,(R Z7548 u82 82),Z3719,Z3719⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨Z158,Z4564,Z158,Z158⟩,⟨(R u96 Z1445 96),Z5764,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2672,(R Z7125 u89 89),Z2672,Z2672⟩,⟨Z3826,(R (R Z7584 u83 83) u89 89),Z3826,Z3826⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4749,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1604 96),Z6713,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z3005,(R Z7242 u89 89),Z3005,Z3005⟩,⟨Z4050,(R (R Z7699 u89 89) u99 99),Z4050,Z4050⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5013,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u118 Z1956 118),(R Z6816 u83 83),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3252,(R (R (R Z7344 u75 75) u89 89) u99 99),Z3252,Z3252⟩,Z4214⟩,⟨⟨(R u32 Z1219 32),Z5332,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u108 Z2218 108),(R Z6991 u89 89),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3559,(R Z7453 u99 99),Z3559,Z3559⟩,Z4386⟩⟩,⟨⟨⟨Z267,Z4610,Z267,Z267⟩,⟨Z1485,Z6023,Z1485,Z1485⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7173 u75 75),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3862,(R (R Z7603 u83 83) u99 99),Z3862,Z3862⟩⟩,⟨⟨Z605,Z4793,Z605,Z605⟩,⟨(R u96 Z1648 96),Z6744,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z3054,Z7275,Z3054,Z3054⟩,⟨Z4082,(R Z7731 u89 89),Z4082,Z4082⟩⟩,⟨⟨Z1005,Z5080,Z1005,Z1005⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6850 u99 99),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3335,(R (R Z7367 u75 75) u99 99),Z3335,Z3335⟩,Z4250⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5378,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2312,(R (R Z7055 u75 75) u83 83),Z2312,Z2312⟩,⟨Z3619,(R (R Z7499 u82 82) u83 83),Z3619,Z3619⟩,Z4424⟩⟩,⟨⟨⟨Z335,Z4662,Z335,Z335⟩,⟨(R u32 Z1531 32),Z6209,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2834 u115 115) u117 117),Z7199,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3881,(R (R (R Z7634 u85 85) u89 89) u99 99),Z3881,Z3881⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4885,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1770,(R (R Z6767 u75 75) u85 85),Z1770,Z1770⟩,⟨(R Z3128 u57 57),(R Z7306 u75 75),(R Z3128 u57 57),(R Z3128 u57 57)⟩,⟨Z4124,(R Z7780 u99 99),Z4124,Z4124⟩⟩,⟨⟨Z1096,Z5179,Z1096,Z1096⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6889 u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3437,(R Z7396 u75 75),Z3437,Z3437⟩,Z4282⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z5422,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2351 48),Z7075,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3684,(R (R Z7522 u82 82) u99 99),Z3684,Z3684⟩,Z4470⟩⟩,⟨⟨⟨(R Z400 u80 80),Z4722,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1572,(R (R Z6401 u83 83) u85 85),Z1572,Z1572⟩,⟨Z2959,(R Z7221 u83 83),Z2959,Z2959⟩,⟨Z3998,(R Z7660 u85 85),Z3998,Z3998⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4945,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u108 Z1864 108),(R (R Z6797 u82 82) u99 99),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z3182 u54 54),(R (R Z7325 u75 75) u83 83),(R Z3182 u54 54),(R Z3182 u54 54)⟩,⟨Z4168,Z7852,Z4168,Z4168⟩⟩,⟨⟨Z1173,Z5242,Z1173,Z1173⟩,⟨(R u108 Z2165 108),(R (R Z6923 u75 75) u99 99),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3493,(R Z7422 u83 83),Z3493,Z3493⟩,Z4334⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z5525,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2410 48),(R Z7101 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3759,(R Z7553 u82 82),Z3759,Z3759⟩,Z4518⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4534,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u32 Z1418 32),Z5582,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 (R Z2471 u44 44) 48),(R (R Z7107 u85 85) u89 89),(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,⟨Z3764,(R Z7565 u82 82),Z3764,Z3764⟩⟩,⟨⟨Z459,Z4735,Z459,Z459⟩,⟨(R u32 Z1577 32),(R Z6433 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7227 u85 85) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z4012,(R Z7674 u85 85),Z4012,Z4012⟩⟩,⟨⟨Z747,Z4967,Z747,Z747⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6803 u82 82),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 Z3202 118),(R (R Z7331 u75 75) u83 83),(R u118 Z3202 118),(R u118 Z3202 118)⟩,Z4186⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5269,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u108 Z2178 108),Z6945,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3515,(R Z7433 u85 85),Z3515,Z3515⟩,Z4346⟩⟩,⟨⟨⟨Z185,Z4574,Z185,Z185⟩,⟨(R u96 Z1456 96),Z5775,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7148,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3832,(R Z7589 u83 83),Z3832,Z3832⟩⟩,⟨⟨(R u3 Z520 3),Z4773,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨Z1624,Z6725,Z1624,Z1624⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7248 u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4060,(R Z7708 u89 89),Z4060,Z4060⟩⟩,⟨⟨Z941,Z5020,Z941,Z941⟩,⟨Z1977,(R Z6827 u85 85),Z1977,Z1977⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7350 u75 75) u89 89),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,Z4226⟩,⟨⟨(R u96 Z1236 96),Z5343,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z7034,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3572,Z7473,Z3572,Z3572⟩,Z4398⟩⟩,⟨⟨⟨Z293,Z4626,Z293,Z293⟩,⟨Z1508,(R Z6115 u82 82),Z1508,Z1508⟩,⟨Z2795,(R Z7178 u75 75),Z2795,Z2795⟩,⟨Z3869,(R Z7614 u83 83),Z3869,Z3869⟩⟩,⟨⟨Z618,Z4816,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6750 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 Z3081 108),Z7287,(R u108 Z3081 108),(R u108 Z3081 108)⟩,⟨Z4094,(R Z7740 u99 99),Z4094,Z4094⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5122,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u48 Z2038 48),Z6867,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3393,(R Z7376 u75 75),Z3393,Z3393⟩,Z4260⟩,⟨⟨Z1313,Z5393,Z1313,Z1313⟩,⟨Z2338,(R Z7060 u75 75),Z2338,Z2338⟩,⟨Z3654,(R (R Z7508 u82 82) u85 85),Z3654,Z3654⟩,Z4436⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4676,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1546 96),(R (R Z6245 u75 75) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2862 u54 54),(R (R Z7206 u82 82) u99 99),(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3886,(R (R Z7640 u85 85) u89 89),Z3886,Z3886⟩⟩,⟨⟨Z693,Z4922,Z693,Z693⟩,⟨Z1819,(R Z6772 u75 75),Z1819,Z1819⟩,⟨Z3141,(R (R Z7312 u75 75) u82 82),Z3141,Z3141⟩,⟨Z4136,(R Z7792 u99 99),Z4136,Z4136⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5200,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6901 u75 75),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3454,(R Z7404 u82 82),Z3454,Z3454⟩,Z4294⟩,⟨⟨Z1362,Z5441,Z1362,Z1362⟩,⟨(R u48 Z2362 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3701,(R (R Z7532 u82 82) u99 99),Z3701,Z3701⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4542,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1425 32),Z5592,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2628,(R Z7112 u85 85),Z2628,Z2628⟩,⟨Z3771,(R (R (R Z7569 u83 83) u85 85) u99 99),Z3771,Z3771⟩⟩,⟨⟨Z478,Z4739,Z478,Z478⟩,⟨(R u32 Z1581 32),Z6543,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2991,(R Z7234 u85 85),Z2991,Z2991⟩,⟨Z4022,(R (R Z7688 u89 89) u99 99),Z4022,Z4022⟩⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4979,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6808 u83 83),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3223,(R (R Z7335 u75 75) u85 85),Z3223,Z3223⟩,Z4196⟩,⟨⟨(R u32 Z1206 32),Z5315,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2200,(R Z6961 u83 83),Z2200,Z2200⟩,⟨Z3525,(R Z7438 u89 89),Z3525,Z3525⟩,Z4358⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4588,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1466,Z5833,Z1466,Z1466⟩,⟨(R u49 Z2698 49),Z7156,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3849,(R Z7594 u83 83),Z3849,Z3849⟩⟩,⟨⟨Z531,Z4778,Z531,Z531⟩,⟨(R u32 Z1636 32),(R Z6735 u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z3035,Z7254,Z3035,Z3035⟩,⟨Z4068,(R Z7716 u89 89),Z4068,Z4068⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5038,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1993,(R Z6833 u89 89),Z1993,Z1993⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7355 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4234⟩,⟨⟨(R u96 Z1244 96),Z5354,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z7040 u83 83),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3595,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3595,Z3595⟩,Z4406⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4642,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6129,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2807,(R Z7184 u75 75),Z2807,Z2807⟩,⟨Z3874,(R Z7619 u83 83),Z3874,Z3874⟩⟩,⟨⟨Z634,Z4828,Z634,Z634⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6755 u99 99),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u108 Z3094 108),(R (R Z7294 u75 75) u83 83),(R u108 Z3094 108),(R u108 Z3094 108)⟩,⟨Z4102,Z7753,Z4102,Z4102⟩⟩,⟨⟨(R Z1040 u83 83),Z5153,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u48 Z2047 48),Z6873,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3412,(R Z7382 u75 75),Z3412,Z3412⟩,Z4268⟩,⟨⟨Z1317,Z5402,Z1317,Z1317⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7067 u75 75),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3665,(R (R Z7512 u82 82) u89 89),Z3665,Z3665⟩,Z4446⟩⟩,⟨⟨⟨Z377,Z4688,Z377,Z377⟩,⟨(R u96 Z1556 96),(R Z6287 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u118 Z2867 118),(R Z7211 u82 82),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3982,(R Z7645 u85 85),Z3982,Z3982⟩⟩,⟨⟨Z702,Z4937,Z702,Z702⟩,⟨Z1828,(R Z6777 u75 75),Z1828,Z1828⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7317 u75 75) u82 82),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,⟨Z4146,Z7819,Z4146,Z4146⟩⟩,⟨⟨Z1159,Z5226,Z1159,Z1159⟩,⟨Z2145,(R Z6906 u89 89),Z2145,Z2145⟩,⟨Z3462,(R (R Z7411 u83 83) u85 85),Z3462,Z3462⟩,Z4310⟩,⟨⟨Z1375,Z5491,Z1375,Z1375⟩,⟨(R u48 Z2403 48),(R Z7092 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3708,(R (R Z7537 u82 82) u99 99),Z3708,Z3708⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4556,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1432 32),Z5666,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2648,(R (R Z7119 u89 89) u99 99),Z2648,Z2648⟩,⟨Z3822,(R (R Z7580 u83 83) u89 89),Z3822,Z3822⟩⟩,⟨⟨Z497,Z4743,Z497,Z497⟩,⟨(R u96 Z1601 96),(R Z6593 u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7239 u89 89) u99 99),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z4030,(R Z7695 u89 89),Z4030,Z4030⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4993,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1945 u54 54),(R Z6812 u83 83),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z3236,(R (R Z7341 u75 75) u85 85),Z3236,Z3236⟩,Z4206⟩,⟨⟨(R u32 Z1215 32),Z5326,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2206,(R Z6981 u85 85),Z2206,Z2206⟩,⟨Z3553,Z7446,Z3553,Z3553⟩,Z4374⟩⟩,⟨⟨⟨Z261,Z4600,Z261,Z261⟩,⟨Z1478,Z5955,Z1478,Z1478⟩,⟨(R u118 Z2775 118),Z7168,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3859,(R (R Z7599 u83 83) u99 99),Z3859,Z3859⟩⟩,⟨⟨(R Z588 u44 44),Z4790,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1643 96),(R Z6739 u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7262 u99 99),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z4076,(R Z7727 u89 89),Z4076,Z4076⟩⟩,⟨⟨Z992,Z5055,Z992,Z992⟩,⟨Z2019,(R Z6839 u99 99),Z2019,Z2019⟩,⟨Z3326,(R (R Z7362 u75 75) u99 99),Z3326,Z3326⟩,Z4244⟩,⟨⟨Z1255,Z5374,Z1255,Z1255⟩,⟨Z2295,Z7050,Z2295,Z2295⟩,⟨Z3616,(R (R Z7495 u82 82) u83 83),Z3616,Z3616⟩,Z4416⟩⟩,⟨⟨⟨Z310,Z4654,Z310,Z310⟩,⟨(R u32 Z1522 32),(R Z6177 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2822,(R Z7191 u89 89),Z2822,Z2822⟩,⟨Z3878,(R Z7630 u83 83),Z3878,Z3878⟩⟩,⟨⟨Z654,Z4862,Z654,Z654⟩,⟨(R (R Z1761 u66 66) u114 114),Z6762,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z3108,(R Z7299 u75 75),Z3108,Z3108⟩,⟨Z4118,(R Z7773 u99 99),Z4118,Z4118⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5168,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2084,Z6883,Z2084,Z2084⟩,⟨Z3433,(R Z7393 u75 75),Z3433,Z3433⟩,Z4276⟩,⟨⟨Z1330,Z5413,Z1330,Z1330⟩,⟨(R Z2347 u111 111),(R Z7071 u89 89),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3675,(R (R Z7516 u82 82) u89 89),Z3675,Z3675⟩,Z4458⟩⟩,⟨⟨⟨Z382,Z4706,Z382,Z382⟩,⟨(R u96 Z1560 96),(R Z6389 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7217 u83 83),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,⟨Z3990,(R (R Z7653 u85 85) u99 99),Z3990,Z3990⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4942,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1843 u44 44),(R (R Z6794 u82 82) u85 85),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z3179 u54 54),(R (R Z7322 u75 75) u83 83),(R Z3179 u54 54),(R Z3179 u54 54)⟩,⟨Z4162,Z7828,Z4162,Z4162⟩⟩,⟨⟨Z1164,Z5237,Z1164,Z1164⟩,⟨(R Z2159 u44 44),Z6915,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3467,(R Z7416 u83 83),Z3467,Z3467⟩,Z4326⟩,⟨⟨Z1383,Z5512,Z1383,Z1383⟩,⟨(R u48 Z2407 48),(R (R Z7098 u83 83) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3735,(R Z7549 u82 82),Z3735,Z3735⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨Z159,Z4566,Z159,Z159⟩,⟨(R u96 Z1446 96),Z5768,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2674,Z7133,Z2674,Z2674⟩,⟨Z3828,(R (R Z7585 u83 83) u89 89),Z3828,Z3828⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4752,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1605 96),Z6714,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z3006,(R Z7244 u89 89),Z3006,Z3006⟩,⟨Z4052,(R (R Z7701 u89 89) u99 99),Z4052,Z4052⟩⟩,⟨⟨Z894,Z5014,Z894,Z894⟩,⟨Z1957,(R Z6817 u83 83),Z1957,Z1957⟩,⟨Z3255,(R (R Z7345 u75 75) u89 89),Z3255,Z3255⟩,Z4216⟩,⟨⟨(R u32 Z1221 32),Z5333,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2241 u75 75) u99 99) u111 111),Z6999,(R (R (R Z2241 u75 75) u99 99) u111 111),(R (R (R Z2241 u75 75) u99 99) u111 111)⟩,⟨Z3560,(R Z7454 u99 99),Z3560,Z3560⟩,Z4390⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4614,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1486,(R Z6039 u75 75),Z1486,Z1486⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z7174 u75 75) u82 82),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3863,(R (R Z7604 u83 83) u99 99),Z3863,Z3863⟩⟩,⟨⟨(R u108 Z606 108),Z4797,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u96 Z1649 96),Z6745,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z3075 u44 44),Z7277,(R Z3075 u44 44),(R Z3075 u44 44)⟩,⟨Z4084,(R Z7732 u89 89),Z4084,Z4084⟩⟩,⟨⟨Z1008,Z5081,Z1008,Z1008⟩,⟨(R (R (R Z2028 u99 99) u104 104) u111 111),(R Z6853 u99 99),(R (R (R Z2028 u99 99) u104 104) u111 111),(R (R (R Z2028 u99 99) u104 104) u111 111)⟩,⟨Z3337,(R (R Z7368 u75 75) u99 99),Z3337,Z3337⟩,Z4252⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5380,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2313,(R (R Z7056 u75 75) u85 85),Z2313,Z2313⟩,⟨Z3620,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3620,Z3620⟩,Z4426⟩⟩,⟨⟨⟨Z336,Z4666,Z336,Z336⟩,⟨(R u32 Z1532 32),Z6221,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7202 u82 82) u83 83),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3882,(R (R Z7635 u85 85) u89 89),Z3882,Z3882⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4899,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u3 Z1772 3),(R (R Z6768 u75 75) u89 89),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R Z3130 u57 57),(R (R (R Z7307 u75 75) u82 82) u83 83),(R Z3130 u57 57),(R Z3130 u57 57)⟩,⟨Z4126,(R Z7781 u99 99),Z4126,Z4126⟩⟩,⟨⟨Z1100,Z5188,Z1100,Z1100⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6890 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3439,(R Z7397 u75 75),Z3439,Z3439⟩,Z4286⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5424,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2352 48),Z7078,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3686,(R Z7524 u82 82),Z3686,Z3686⟩,Z4474⟩⟩,⟨⟨⟨(R (R Z401 u80 80) u104 104),Z4726,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1573 32),(R (R Z6405 u83 83) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2962,(R Z7223 u83 83),Z2962,Z2962⟩,⟨Z4002,(R Z7665 u85 85),Z4002,Z4002⟩⟩,⟨⟨Z724,Z4946,Z724,Z724⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6798 u82 82),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R Z3184 u54 54),(R (R Z7326 u75 75) u83 83),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4172⟩,⟨⟨Z1184,Z5248,Z1184,Z1184⟩,⟨(R u108 Z2166 108),(R Z6930 u75 75),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3495,(R (R Z7425 u85 85) u99 99),Z3495,Z3495⟩,Z4336⟩,⟨⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5543,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2411 48),(R Z7103 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3760,(R Z7555 u82 82),Z3760,Z3760⟩,Z4522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4536,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1419 32),Z5588,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7108 u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3765,(R Z7566 u82 82),Z3765,Z3765⟩⟩,⟨⟨Z471,Z4736,Z471,Z471⟩,⟨(R u32 Z1578 32),(R Z6525 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2984,(R Z7228 u85 85),Z2984,Z2984⟩,⟨Z4014,(R Z7683 u85 85),Z4014,Z4014⟩⟩,⟨⟨Z748,Z4969,Z748,Z748⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6804 u82 82),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R (R Z7332 u75 75) u85 85) u89 89),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4190⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5270,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2182,(R Z6956 u82 82),Z2182,Z2182⟩,⟨Z3521,(R Z7434 u89 89),Z3521,Z3521⟩,Z4348⟩⟩,⟨⟨⟨Z186,Z4578,Z186,Z186⟩,⟨(R u96 Z1457 96),Z5784,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u49 Z2692 49),Z7151,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3842,(R Z7590 u83 83),Z3842,Z3842⟩⟩,⟨⟨Z522,Z4774,Z522,Z522⟩,⟨(R u32 Z1629 32),Z6729,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7250,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4062,(R Z7710 u89 89),Z4062,Z4062⟩⟩,⟨⟨(R u3 Z942 3),Z5029,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1988,(R Z6829 u89 89),Z1988,Z1988⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R Z7351 u75 75) u89 89),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,Z4228⟩,⟨⟨(R u96 Z1238 96),Z5345,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 (R u108 Z2279 108) 112),Z7036,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3575,Z7477,Z3575,Z3575⟩,Z4400⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4630,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6119 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2796,(R (R Z7179 u75 75) u99 99),Z2796,Z2796⟩,⟨Z3870,(R Z7615 u83 83),Z3870,Z3870⟩⟩,⟨⟨Z621,Z4817,Z621,Z621⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6751 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z3086 108),Z7288,(R u108 Z3086 108),(R u108 Z3086 108)⟩,⟨Z4096,Z7741,Z4096,Z4096⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5149,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u48 Z2039 48),Z6870,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3394,(R Z7377 u75 75),Z3394,Z3394⟩,Z4262⟩,⟨⟨Z1314,Z5395,Z1314,Z1314⟩,⟨Z2339,(R Z7061 u75 75),Z2339,Z2339⟩,⟨Z3656,(R (R Z7509 u82 82) u85 85),Z3656,Z3656⟩,Z4438⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4678,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1547 96),(R Z6253 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2864 u54 54),(R Z7207 u82 82),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3974,(R (R Z7641 u85 85) u89 89),Z3974,Z3974⟩⟩,⟨⟨Z694,Z4923,Z694,Z694⟩,⟨Z1821,(R Z6773 u75 75),Z1821,Z1821⟩,⟨Z3147,(R (R Z7313 u75 75) u82 82),Z3147,Z3147⟩,⟨Z4138,(R Z7793 u99 99),Z4138,Z4138⟩⟩,⟨⟨Z1148,Z5202,Z1148,Z1148⟩,⟨Z2136,(R Z6903 u82 82),Z2136,Z2136⟩,⟨Z3455,(R Z7407 u82 82),Z3455,Z3455⟩,Z4298⟩,⟨⟨Z1369,Z5444,Z1369,Z1369⟩,⟨(R u48 Z2363 48),(R Z7087 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3703,(R (R Z7533 u82 82) u99 99),Z3703,Z3703⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4546,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1426 32),Z5603,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2645,(R Z7114 u85 85),Z2645,Z2645⟩,⟨Z3773,(R (R Z7571 u83 83) u85 85),Z3773,Z3773⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4740,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1582 32),Z6557,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7235 u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z4024,(R Z7689 u89 89),Z4024,Z4024⟩⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),Z4981,(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z6809 u83 83) u99 99),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z3233,(R (R Z7336 u75 75) u85 85),Z3233,Z3233⟩,Z4198⟩,⟨⟨(R u32 Z1209 32),Z5317,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2203,(R (R Z6962 u83 83) u99 99),Z2203,Z2203⟩,⟨Z3536,(R Z7441 u89 89),Z3536,Z3536⟩,Z4362⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4594,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1471,Z5839,Z1471,Z1471⟩,⟨(R u49 Z2699 49),Z7157,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3852,(R Z7595 u83 83),Z3852,Z3852⟩⟩,⟨⟨(R u3 Z532 3),Z4785,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1638 32),(R Z6736 u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z3044,Z7256,Z3044,Z3044⟩,⟨Z4070,(R Z7719 u89 89),Z4070,Z4070⟩⟩,⟨⟨Z989,Z5040,Z989,Z989⟩,⟨Z1996,(R Z6835 u89 89),Z1996,Z1996⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7356 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4236⟩,⟨⟨(R u96 Z1245 96),Z5356,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 (R u108 Z2286 108) 112),(R Z7042 u89 89),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3613,(R (R Z7491 u82 82) u83 83),Z3613,Z3613⟩,Z4408⟩⟩,⟨⟨⟨Z300,Z4646,Z300,Z300⟩,⟨Z1519,Z6153,Z1519,Z1519⟩,⟨(R Z2810 u51 51),(R Z7185 u75 75),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3875,(R Z7621 u83 83),Z3875,Z3875⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4839,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6758,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u108 Z3098 108),(R (R Z7295 u75 75) u85 85),(R u108 Z3098 108),(R u108 Z3098 108)⟩,⟨Z4106,Z7755,Z4106,Z4106⟩⟩,⟨⟨Z1044,Z5155,Z1044,Z1044⟩,⟨(R u48 Z2048 48),Z6878,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3418,(R Z7384 u75 75),Z3418,Z3418⟩,Z4270⟩,⟨⟨Z1324,Z5404,Z1324,Z1324⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7068 u82 82),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3666,(R (R (R Z7513 u82 82) u89 89) u99 99),Z3666,Z3666⟩,Z4448⟩⟩,⟨⟨⟨Z378,Z4690,Z378,Z378⟩,⟨(R u96 Z1557 96),(R Z6293 u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u118 Z2870 118),(R Z7212 u82 82),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3984,(R Z7648 u85 85),Z3984,Z3984⟩⟩,⟨⟨Z703,Z4938,Z703,Z703⟩,⟨Z1834,(R Z6778 u75 75),Z1834,Z1834⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7318 u75 75) u82 82),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,⟨Z4150,Z7820,Z4150,Z4150⟩⟩,⟨⟨Z1160,Z5228,Z1160,Z1160⟩,⟨Z2146,Z6907,Z2146,Z2146⟩,⟨Z3463,(R (R Z7412 u83 83) u89 89),Z3463,Z3463⟩,Z4314⟩,⟨⟨Z1376,Z5492,Z1376,Z1376⟩,⟨(R u48 Z2404 48),(R Z7093 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3710,(R Z7539 u82 82),Z3710,Z3710⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨Z141,Z4558,Z141,Z141⟩,⟨(R u96 Z1440 96),Z5671,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7120 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3823,(R (R Z7581 u83 83) u89 89),Z3823,Z3823⟩⟩,⟨⟨Z504,Z4744,Z504,Z504⟩,⟨(R u96 Z1602 96),Z6629,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2998 u114 114),(R Z7240 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4038,(R (R Z7697 u89 89) u99 99),Z4038,Z4038⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5001,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1946,(R Z6814 u83 83),Z1946,Z1946⟩,⟨Z3248,(R (R Z7342 u75 75) u85 85),Z3248,Z3248⟩,Z4210⟩,⟨⟨(R u32 Z1216 32),Z5330,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2209,(R Z6989 u89 89),Z2209,Z2209⟩,⟨Z3555,Z7450,Z3555,Z3555⟩,Z4378⟩⟩,⟨⟨⟨Z262,Z4604,Z262,Z262⟩,⟨Z1483,(R Z5977 u83 83),Z1483,Z1483⟩,⟨(R u118 Z2776 118),Z7169,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3860,(R (R Z7601 u83 83) u99 99),Z3860,Z3860⟩⟩,⟨⟨(R Z590 u44 44),Z4791,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1644 96),Z6740,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7263 u99 99),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,⟨Z4078,(R Z7728 u89 89),Z4078,Z4078⟩⟩,⟨⟨Z993,Z5060,Z993,Z993⟩,⟨(R (R (R Z2024 u99 99) u104 104) u111 111),Z6842,(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R Z2024 u99 99) u104 104) u111 111)⟩,⟨Z3328,(R (R Z7363 u75 75) u99 99),Z3328,Z3328⟩,Z4246⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5375,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2301,(R Z7053 u75 75),Z2301,Z2301⟩,⟨Z3617,(R (R Z7497 u82 82) u83 83),Z3617,Z3617⟩,Z4418⟩⟩,⟨⟨⟨Z320,Z4656,Z320,Z320⟩,⟨(R u32 Z1523 32),Z6193,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2823,Z7192,Z2823,Z2823⟩,⟨Z3879,(R Z7631 u83 83),Z3879,Z3879⟩⟩,⟨⟨Z660,Z4864,Z660,Z660⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z6765 u75 75) u82 82),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z3109,(R Z7303 u75 75),Z3109,Z3109⟩,⟨Z4120,(R Z7775 u99 99),Z4120,Z4120⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5174,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6886,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3434,(R Z7394 u75 75),Z3434,Z3434⟩,Z4278⟩,⟨⟨Z1349,Z5416,Z1349,Z1349⟩,⟨(R u48 Z2349 48),(R Z7073 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3677,(R (R Z7520 u82 82) u89 89),Z3677,Z3677⟩,Z4462⟩⟩,⟨⟨⟨Z385,Z4710,Z385,Z385⟩,⟨(R u96 Z1561 96),(R Z6393 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2946,(R (R Z7218 u83 83) u99 99),Z2946,Z2946⟩,⟨Z3994,(R (R Z7656 u85 85) u99 99),Z3994,Z3994⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4943,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u108 Z1858 108),(R (R Z6795 u82 82) u89 89),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z3180 u54 54),(R (R (R Z7323 u75 75) u83 83) u99 99),(R Z3180 u54 54),(R Z3180 u54 54)⟩,⟨Z4164,Z7830,Z4164,Z4164⟩⟩,⟨⟨Z1167,Z5239,Z1167,Z1167⟩,⟨(R Z2162 u44 44),(R (R Z6919 u75 75) u83 83),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3488,(R Z7419 u83 83),Z3488,Z3488⟩,Z4330⟩,⟨⟨Z1385,Z5514,Z1385,Z1385⟩,⟨(R u48 Z2408 48),(R Z7099 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3756,(R Z7550 u82 82),Z3756,Z3756⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨Z160,Z4568,Z160,Z160⟩,⟨(R u96 Z1450 96),Z5770,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7135,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3829,(R (R Z7586 u83 83) u89 89),Z3829,Z3829⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4758,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1606 96),(R Z6717 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z3009,(R Z7245 u89 89),Z3009,Z3009⟩,⟨Z4054,(R (R Z7702 u89 89) u99 99),Z4054,Z4054⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5015,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u118 Z1960 118),(R (R Z6818 u85 85) u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7346 u75 75) u89 89),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,Z4220⟩,⟨⟨(R u96 Z1229 96),Z5335,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z7000,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3561,(R Z7460 u99 99),Z3561,Z3561⟩,Z4392⟩⟩,⟨⟨⟨Z287,Z4618,Z287,Z287⟩,⟨Z1489,(R Z6065 u99 99),Z1489,Z1489⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7175 u75 75) u83 83),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3864,(R Z7605 u83 83),Z3864,Z3864⟩⟩,⟨⟨(R u108 Z607 108),Z4798,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 Z1652 96),Z6746,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z3077 u44 44),Z7279,(R Z3077 u44 44),(R Z3077 u44 44)⟩,⟨Z4086,(R Z7733 u99 99),Z4086,Z4086⟩⟩,⟨⟨Z1014,Z5082,Z1014,Z1014⟩,⟨(R (R Z2029 u99 99) u111 111),(R Z6854 u99 99),(R (R Z2029 u99 99) u111 111),(R (R Z2029 u99 99) u111 111)⟩,⟨Z3339,(R (R Z7369 u75 75) u99 99),Z3339,Z3339⟩,Z4254⟩,⟨⟨Z1307,Z5381,Z1307,Z1307⟩,⟨Z2314,(R (R Z7057 u75 75) u89 89),Z2314,Z2314⟩,⟨Z3632,(R (R Z7502 u82 82) u85 85),Z3632,Z3632⟩,Z4430⟩⟩,⟨⟨⟨Z346,Z4670,Z346,Z346⟩,⟨(R u32 Z1533 32),Z6225,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7203 u82 82) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3883,(R (R Z7636 u85 85) u89 89),Z3883,Z3883⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4911,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u3 Z1774 3),(R Z6769 u75 75),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R Z3131 u57 57),(R (R (R Z7308 u75 75) u82 82) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩,⟨Z4128,(R Z7783 u99 99),Z4128,Z4128⟩⟩,⟨⟨Z1101,Z5194,Z1101,Z1101⟩,⟨Z2110,Z6893,Z2110,Z2110⟩,⟨Z3445,(R (R Z7399 u82 82) u85 85),Z3445,Z3445⟩,Z4288⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z5432,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u48 Z2359 48),Z7081,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3688,(R Z7525 u82 82),Z3688,Z3688⟩,Z4476⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),Z4730,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1574 32),(R (R Z6413 u83 83) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2965,(R Z7224 u83 83),Z2965,Z2965⟩,⟨Z4006,(R Z7666 u85 85),Z4006,Z4006⟩⟩,⟨⟨Z735,Z4951,Z735,Z735⟩,⟨Z1871,(R Z6799 u82 82),Z1871,Z1871⟩,⟨(R u118 Z3189 118),(R (R Z7328 u75 75) u83 83),(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z4174⟩,⟨⟨Z1194,Z5258,Z1194,Z1194⟩,⟨Z2172,(R Z6934 u85 85),Z2172,Z2172⟩,⟨Z3496,(R Z7426 u85 85),Z3496,Z3496⟩,Z4338⟩,⟨⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5544,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2456 48),(R Z7104 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3761,(R Z7561 u82 82),Z3761,Z3761⟩,Z4526⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31110 ok31110)
