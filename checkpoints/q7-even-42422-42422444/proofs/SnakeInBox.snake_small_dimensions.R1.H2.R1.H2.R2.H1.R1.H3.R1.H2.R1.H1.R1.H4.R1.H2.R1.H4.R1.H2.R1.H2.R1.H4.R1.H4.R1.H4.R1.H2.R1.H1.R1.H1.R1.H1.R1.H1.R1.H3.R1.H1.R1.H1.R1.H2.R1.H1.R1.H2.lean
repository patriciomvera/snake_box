import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s25825 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 7583703087) (lf 8043699236229295472668) (lf 7583703087) (lf 7583703087)) (node (lf 16309248147) (lf 1318962) (lf 16309248147) (lf 16309248147)) (lf 1144050661371592886)) (node (node (lf 113811198713999) (lf 900806791725080606) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624193450035) (lf 8855220876281263800364) (lf 67624193450035) (lf 67624193450035)) (node (lf 16846135515) (lf 9127690248) (lf 16846135515) (lf 16846135515)) (lf 115457138711704186097745982)) (node (node (lf 50029859676187) (lf 1117009263874179139) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548465) (lf 9372026955618059157562) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 137449289236506) (lf 1777873) (lf 1777873)) (lf 3473689)) (node (node (lf 1319071) (lf 6862900447727854010392) (lf 1319071) (lf 1319071)) (node (lf 8560262138234951729288) (lf 1157559253780561928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 131407411798191) (lf 3391821))) (node (node (node (lf 92369178460297) (lf 3506559) (lf 92369178460297) (lf 92369178460297)) (node (lf 32439284441139) (lf 6715398556030482104350) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482325) (lf 1157560357318737988) (lf 16443482325) (lf 16443482325)) (lf 9445854496202495295672)) (node (node (lf 79724190736521) (lf 918828887084392492) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107771) (lf 8043618181331607306286) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 135249326424076) (lf 14832853205) (lf 14832853205)) (lf 2105597)) (node (node (lf 120407194820747) (lf 6346364587667236257808) (lf 120407194820747) (lf 120407194820747)) (node (lf 1459212463588810818) (lf 9298276018015710412876) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1621361844068098088) (lf 16778215474) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309863)) (node (node (lf 11678318759) (lf 9372080980121890029592) (lf 11678318759) (lf 11678318759)) (node (lf 990906280989720716) (lf 88520215658510) (lf 990906280989720716) (lf 990906280989720716)) (lf 1153054011731804336) (lf 3375457))) (node (node (node (lf 24740957921293) (lf 711652308504789016) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 7527109338470707314718) (lf 65424633258007) (lf 65424633258007)) (node (lf 16577716439) (lf 2105452) (lf 16577716439) (lf 16577716439)) (lf 9372081034555501134042)) (node (node (lf 1243039680132481045) (lf 1116991671687995444) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228341815) (lf 8043618184630142189620) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 13153894420) (lf 6376054815) (lf 6376054815)) (lf 3449251)) (node (node (lf 846764701413228684) (lf 8043492064049366286352) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13826064583) (lf 9150666044325327929434) (lf 13826064583) (lf 13826064583)) (node (lf 8255299691) (lf 134155988795496) (lf 8255299691) (lf 8255299691)) (lf 3506479)) (node (node (lf 15637815465) (lf 9371657643955939688476) (lf 15637815465) (lf 15637815465)) (node (lf 1071971074416623758) (lf 1157559254183215118) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1675407239156768820) (lf 3342697))) (node (node (node (lf 918828891648401546) (lf 711654507528044572) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639529) (lf 8043708244528061857822) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 137449758998636) (lf 8120901657) (lf 8120901657)) (lf 114852675792886373586534460)) (node (node (lf 963870386017198226) (lf 1080973869248479299) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819226783) (lf 9372062982216054931510) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 134150485868566) (lf 778321) (lf 778321)) (lf 3457297)) (node (node (lf 86441664369572614550798358) (lf 7600959357463881646096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 110514274869385) (lf 1157502079175065608) (lf 110514274869385) (lf 110514274869385)) (lf 69826572574799) (lf 3522881)) (node (node (lf 11068532865974057410572) (lf 6863008536317934354460) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16174948559) (lf 1098966829831716886) (lf 16174948559) (lf 16174948559)) (lf 69827109511255) (lf 3277173)))) (node (node (node (node (lf 1122313) (lf 3309947) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 8043744272225569259548) (lf 7583703081) (lf 7583703081)) (node (lf 133055538430098) (lf 17247862834) (lf 133055538430098) (lf 133055538430098)) (lf 66528440393817)) (node (node (lf 927837190414786698) (lf 963857187447791646) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8254873651) (lf 8043618180232095678508) (lf 8254873651) (lf 8254873651)) (node (lf 16846119067) (lf 137448081276936) (lf 16846119067) (lf 16846119067)) (lf 140204578824383)) (node (node (lf 32437673615371) (lf 1080981565829988419) (lf 32437673615371) (lf 32437673615371)) (node (lf 1515681) (lf 8855355999663247949896) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 127554489745446) (lf 1712289) (lf 1712289)) (lf 3244315)) (node (node (lf 12148121769) (lf 8043492068447412797464) (lf 12148121769) (lf 12148121769)) (node (lf 59928551661581) (lf 1157503178955145228) (lf 59928551661581) (lf 59928551661581)) (lf 1080995317913600174) (lf 3440975))) (node (node (node (lf 900812294652559497) (lf 711647910458277904) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 168229171806259) (lf 8043564129339985739806) (lf 168229171806259) (lf 168229171806259)) (node (lf 65426915254343) (lf 13288611910) (lf 65426915254343) (lf 65426915254343)) (lf 69827377979451)) (node (node (lf 7674566190327676371080) (lf 810743594935025710) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107757) (lf 9298077843139431333934) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 91268994875406) (lf 16980353237) (lf 16980353237)) (lf 3187075)) (node (node (lf 8043618172539944263818) (lf 5829873768000938803216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 116561924391109) (lf 9298113889528636407886) (lf 116561924391109) (lf 116561924391109)) (node (lf 136905372803241) (lf 130855037943876) (lf 136905372803241) (lf 136905372803241)) (lf 3506473)) (node (node (lf 57727112241161) (lf 6641539521041959993372) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879407095878) (lf 747686058359308302) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 16577896691) (lf 3490145))) (node (node (node (lf 9887797121270329483274) (lf 810731500307120152) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 855785096552431766) (lf 8043618172535514284062) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16577650839) (lf 17248977012) (lf 16577650839) (lf 16577650839)) (lf 9298289549712696230074)) (node (node (lf 47830836387863) (lf 954863182198366262) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 9298086853637220974644) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 15972810772) (lf 14967070935) (lf 14967070935)) (lf 3383707)) (node (node (lf 990895282853224588) (lf 7895981161854204739600) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 57729259987013) (lf 9372081016405773746266) (lf 57729259987013) (lf 57729259987013)) (node (lf 16779165931) (lf 16509747308) (lf 16779165931) (lf 16779165931)) (lf 3277107)) (node (node (lf 3959808045) (lf 7379472334386467536924) (lf 3959808045) (lf 3959808045)) (node (lf 1712209) (lf 1318932) (lf 1712209) (lf 1712209)) (lf 139104664576181) (lf 3244399))) (node (node (node (lf 43431850270731) (lf 900805692213452828) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416639129) (lf 9150566932148176764958) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 1157562559563251828) (lf 14564384921) (lf 14564384921)) (lf 9445872513900345000124)) (node (node (lf 13745439023113) (lf 1080976068271767619) (lf 13745439023113) (lf 13745439023113)) (node (lf 516153) (lf 9371864826031473524794) (lf 516153) (lf 516153)) (node (lf 1056857) (lf 882790193923768346) (lf 1056857) (lf 1056857)) (lf 3195157)) (node (node (lf 122606218076303) (lf 9298239956233342550032) (lf 122606218076303) (lf 122606218076303)) (node (lf 119310502125705) (lf 747686057956655112) (lf 119310502125705) (lf 119310502125705)) (lf 13503584177088541573198) (lf 3293509)) (node (node (lf 1433647) (lf 7379535384781250838556) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 10335035418) (lf 14027432081) (lf 14027432081)) (lf 1684415537923154006) (lf 3211639)))) (node (node (node (node (lf 40134926082057) (lf 3473789) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702673) (lf 9371927859933582409756) (lf 11879702673) (lf 11879702673)) (node (lf 51132995510293) (lf 1157533969039278148) (lf 51132995510293) (lf 51132995510293)) (lf 113643749955258445950812216)) (node (node (lf 9346855575561) (lf 1134993975838007326) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705696443) (lf 9371864818334892130348) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869901) (lf 693631311784656908) (lf 6241869901) (lf 6241869901)) (lf 9445881521099197104318)) (node (node (lf 10404224882845128286218) (lf 1135026961187029059) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105505) (lf 9372026963314640552008) (lf 2105505) (lf 2105505)) (node (lf 1990891) (lf 13153894450) (lf 1990891) (lf 1990891)) (lf 3440925)) (node (node (lf 1368103) (lf 7896017195049270280216) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 891801246301208588) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856946281) (lf 3539285))) (node (node (node (lf 122891) (lf 918813493921603600) (lf 122891) (lf 122891)) (node (lf 11363716799950966136852) (lf 7896017198347805163550) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12617996333166656798742) (lf 108862456561734) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 13946306040904549089338)) (node (node (lf 10403111059) (lf 963865983540813870) (lf 10403111059) (lf 10403111059)) (node (lf 16980091067) (lf 9371873826633658515502) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 127552879132686) (lf 16980353181) (lf 16980353181)) (lf 3252619)) (node (node (lf 33537051025429) (lf 7600761199080276983824) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 9372081009808703979598) (lf 1630279) (lf 1630279)) (node (lf 136355549880488) (lf 127556637229126) (lf 136355549880488) (lf 136355549880488)) (lf 3244331)) (node (node (lf 11879653543) (lf 7526983236581629083676) (lf 11879653543) (lf 11879653543)) (node (lf 131405666967751) (lf 17248141326) (lf 131405666967751) (lf 131405666967751)) (lf 2023667) (lf 3195235))) (node (node (node (lf 112710479093899) (lf 927825091357073432) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653869361651826838) (lf 9371783745845017919518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 17249026170) (lf 5973401685) (lf 5973401685)) (lf 68727732084797)) (node (node (lf 1252047977422454807) (lf 1144014369366499382) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341855) (lf 8043618185729653817398) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 84672461881366) (lf 14967038159) (lf 14967038159)) (lf 3293449)) (node (node (lf 52228882915351) (lf 7527055287578597376016) (lf 52228882915351) (lf 52228882915351)) (node (lf 57729259970569) (lf 9372081032898448162936) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 137454926381166) (lf 62129722466349) (lf 62129722466349)) (lf 3424565)) (node (node (lf 1342130966160048138) (lf 9297933718055750565916) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 5436465169) (lf 141303753916436) (lf 5436465169) (lf 5436465169)) (lf 136905641074869) (lf 3408241))) (node (node (node (lf 25840603750411) (lf 1080949679992627228) (lf 25840603750411) (lf 25840603750411)) (node (lf 16711622837) (lf 9372080983420424912926) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 9126969352) (lf 16711885001) (lf 16711885001)) (lf 69827243729007)) (node (node (lf 84628054252200188107210760) (lf 954876376337989699) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 466993) (lf 8043744288718243676218) (lf 466993) (lf 466993)) (node (lf 1827033) (lf 9224254827052323602458) (lf 1827033) (lf 1827033)) (lf 3162391)) (node (node (lf 8191210140627843104918) (lf 6346382606463792283672) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906181) (lf 1157533965012746248) (lf 128107668906181) (lf 128107668906181)) (lf 140203907735787) (lf 3260743)) (node (node (lf 91277957943850287122137102) (lf 7896044218846057807900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309215445) (lf 1157552657918656538) (lf 16309215445) (lf 16309215445)) (lf 140204444672183) (lf 3342711)))) (node (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686381) (lf 8043537107742221467678) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400518164) (lf 17248583748) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905641238713)) (node (node (lf 82209907356971112272592904) (lf 1080956277062393896) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1548349) (lf 7600878309163263246382) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 107761535320076) (lf 6241820701) (lf 6241820701)) (lf 1056893)) (node (node (lf 120407194837147) (lf 1135043453861691459) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 9150566957436944203852) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 15570108466) (lf 66528037642281) (lf 66528037642281)) (lf 3490079)) (node (node (lf 161631833489447) (lf 7896107267041817853976) (lf 161631833489447) (lf 161631833489447)) (node (lf 990906280989720716) (lf 141296640294924) (lf 990906280989720716) (lf 990906280989720716)) (lf 111225898279995991998988336) (lf 3359067))) (node (node (node (lf 10403045515) (lf 1116971880478695440) (lf 10403045515) (lf 10403045515)) (node (lf 65424767508531) (lf 7896026205547059920926) (lf 65424767508531) (lf 65424767508531)) (node (lf 16577667287) (lf 1157562556476244038) (lf 16577667287) (lf 16577667287)) (lf 139105067163835)) (node (node (lf 46731190542357) (lf 1135002771931029550) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 10066509844) (lf 8523604059) (lf 8523604059)) (lf 3318163)) (node (node (lf 51129237020685) (lf 6346391609265000529936) (lf 51129237020685) (lf 51129237020685)) (node (lf 1468216364308684866) (lf 9372081013107238862932) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1925227) (lf 135253218738246) (lf 1925227) (lf 1925227)) (lf 3375405)) (node (node (lf 128104984289447) (lf 8043492070646436053020) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405532684431) (lf 141296774512654) (lf 131405532684431) (lf 131405532684431)) (lf 68727597867061) (lf 3342691))) (node (node (node (lf 112711552868493) (lf 1080947480969371672) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 7600977379558972555294) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 1126027460996972648) (lf 8120901717) (lf 8120901717)) (lf 68727329366077)) (node (node (lf 118209782161559) (lf 1080966172667043898) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325179) (lf 9371873831031705026614) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 108861718052886) (lf 14966972575) (lf 14966972575)) (lf 3293455)) (node (node (lf 34636696838159) (lf 9371765723749927010320) (lf 34636696838159) (lf 34636696838159)) (node (lf 99135754527527676485861384) (lf 141302814277665) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13429734148749316948012) (lf 3408193)) (node (node (lf 3288702989) (lf 7600842270470639566876) (lf 3288702989) (lf 3288702989)) (node (lf 5436416017) (lf 1157552657650221078) (lf 5436416017) (lf 5436416017)) (lf 1117027414004367540) (lf 3506545))) (node (node (node (lf 9961593097067841052682) (lf 783713201077731358) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1531963) (lf 9298239969427482083368) (lf 1531963) (lf 1531963)) (node (lf 67626206978075) (lf 9127215112) (lf 67626206978075) (lf 67626206978075)) (lf 69826975227967)) (node (node (lf 7969822190145161576584) (lf 1135020364117164099) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564849) (lf 9298140900131284402234) (lf 1564849) (lf 1564849)) (node (lf 1810649) (lf 10335649818) (lf 1810649) (lf 1810649)) (lf 3293463)) (node (node (lf 270367) (lf 7895909108658213191704) (lf 270367) (lf 270367)) (node (lf 128107668906121) (lf 1157552656710696968) (lf 128107668906121) (lf 128107668906121)) (lf 140203907735727) (lf 3424585)) (node (node (lf 1071961176731410574) (lf 9297996768450533867548) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16309198995) (lf 17248337958) (lf 16309198995) (lf 16309198995)) (lf 140204310192311) (lf 3449251))))) (node (node (node (node (node (lf 17314627594) (lf 3219847) (lf 17314627594) (lf 17314627594)) (node (lf 3288702993) (lf 9371864809538799108124) (lf 3288702993) (lf 3288702993)) (node (lf 133055538446548) (lf 2105394) (lf 133055538446548) (lf 133055538446548)) (lf 1144050111280234678)) (node (node (lf 96217938911371) (lf 918821190502998046) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228341787) (lf 9297942734051098345516) (lf 4228341787) (lf 4228341787)) (node (lf 14832853147) (lf 130851011411976) (lf 14832853147) (lf 14832853147)) (lf 115457138711701987074490430)) (node (node (lf 32437539397643) (lf 1135023662652096579) (lf 32437539397643) (lf 32437539397643)) (node (lf 1548449) (lf 9298276008120105762874) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 11140481062) (lf 2105561) (lf 2105561)) (lf 3490073)) (node (node (lf 1319069) (lf 7379409281792660979736) (lf 1319069) (lf 1319069)) (node (lf 8560262142083443769480) (lf 1107974028146950152) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203773255855) (lf 3440973))) (node (node (node (lf 109961364504713) (lf 3539327) (lf 109961364504713) (lf 109961364504713)) (node (lf 1378133375436881971) (lf 6862972508620426952734) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16443416773) (lf 1157562556342026308) (lf 16443416773) (lf 16443416773)) (lf 2056315)) (node (node (lf 114908697059465) (lf 1080958476085649452) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094074909) (lf 9297996778346138517550) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 9529622542) (lf 14832853197) (lf 14832853197)) (lf 2105593)) (node (node (lf 6862900449933387776138) (lf 7526956208386795044880) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1459212463857246274) (lf 9372062994310682837068) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1621357445551554600) (lf 108864805060676) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3326247)) (node (node (lf 12215189671) (lf 6198817663272125448220) (lf 12215189671) (lf 12215189671)) (node (lf 1695823) (lf 141296773791758) (lf 1695823) (lf 1695823)) (lf 1153054011731607728) (lf 3408225))) (node (node (node (lf 42333143965709) (lf 756688304778575896) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 7600896314765679738910) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038103) (lf 15973228654) (lf 14967038103) (lf 14967038103)) (lf 9372081034555501134010)) (node (node (lf 1243039680132513813) (lf 1135006070465912884) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341807) (lf 9371864822732938641460) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 13288128532) (lf 8523604047) (lf 8523604047)) (lf 3482023)) (node (node (lf 990879889489084556) (lf 6420241635954756255760) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14362935495) (lf 9298239996915272777818) (lf 14362935495) (lf 14362935495)) (node (lf 909419) (lf 137454523727976) (lf 909419) (lf 909419)) (lf 3162419)) (node (node (lf 15637881001) (lf 6862945485923151052828) (lf 15637881001) (lf 15637881001)) (node (lf 1071978771065200782) (lf 1107974028549603342) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 1675405039931916340) (lf 3178861))) (node (node (node (lf 918828892453707914) (lf 783712101566103580) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639513) (lf 8043735266125826129950) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 141304022384748) (lf 14564384981) (lf 14564384981)) (lf 139105067245789)) (node (node (lf 963870386419859607) (lf 1117002666804314179) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325167) (lf 9372080996614564446262) (lf 17114325167) (lf 17114325167)) (node (lf 761945) (lf 135249997512726) (lf 761945) (lf 761945)) (lf 3490065)) (node (node (lf 86441664369572614550798350) (lf 7600977371862391160848) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128107132035271) (lf 725157614459142152) (lf 128107132035271) (lf 128107132035271)) (lf 69826572574767) (lf 3547567)) (node (node (lf 11879686285) (lf 7896026204447548293148) (lf 11879686285) (lf 11879686285)) (node (lf 14027448465) (lf 1157559254720086038) (lf 14027448465) (lf 14027448465)) (lf 69827109511223) (lf 3309941)))) (node (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703057) (lf 8855419025868775440412) (lf 7583703057) (lf 7583703057)) (node (lf 133055538446482) (lf 141303619682354) (lf 133055538446482) (lf 133055538446482)) (lf 66528440393785)) (node (node (lf 927837191354318991) (lf 981871586225709086) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67623924949019) (lf 7527172396562072010796) (lf 67623924949019) (lf 67623924949019)) (node (lf 1126021967399051418) (lf 78074720927756) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 140204310388959)) (node (node (lf 50029859659787) (lf 1117010363385823299) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105529) (lf 9298077857433082495048) (lf 2105529) (lf 2105529)) (node (lf 9445732885817342951584) (lf 130853024677926) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293467)) (node (node (lf 1409192) (lf 7527046284777389129752) (lf 1409192) (lf 1409192)) (node (lf 59929625468941) (lf 141296639574028) (lf 59929625468941) (lf 59929625468941)) (lf 1144046262788145326) (lf 3457359))) (node (node (node (lf 1138699) (lf 810727102260609040) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 8855220868584682405918) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 17248600134) (lf 52232641372183) (lf 52232641372183)) (lf 68727731871803)) (node (node (lf 7674638256168252850316) (lf 819750794189783086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107741) (lf 8855364992568851546158) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 9529868302) (lf 14832803997) (lf 14832803997)) (lf 3195139)) (node (node (lf 8043618172539877081226) (lf 6420169578360718196752) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13691846853) (lf 9150666037728258162766) (lf 13691846853) (lf 13691846853)) (node (lf 132506789159081) (lf 134153572876356) (lf 132506789159081) (lf 132506789159081)) (lf 3522857)) (node (node (lf 57727649128457) (lf 6715326497336932417564) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322848423588720590862) (lf 1157516373229092878) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16846332147) (lf 3514795))) (node (node (node (lf 95117487743115) (lf 819738699561877528) (lf 95117487743115) (lf 95117487743115)) (node (lf 1107989974287311014) (lf 8855274911780210950174) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804116066455) (lf 16510099574) (lf 135804116066455) (lf 135804116066455)) (lf 9372076526007534436538)) (node (node (lf 47832447000599) (lf 1080963973643788342) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341879) (lf 8855419039062914973748) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 16375513108) (lf 14967070927) (lf 14967070927)) (lf 3178761)) (node (node (lf 1302559) (lf 9371720687753653223440) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 9298276037806919712880) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930667) (lf 16778215532) (lf 68727060930667) (lf 68727060930667)) (lf 3309875)) (node (node (lf 7181131823) (lf 7527046286976412385308) (lf 7181131823) (lf 7181131823)) (node (lf 5436465229) (lf 141302814277652) (lf 5436465229) (lf 5436465229)) (lf 134706483601589) (lf 3285391))) (node (node (node (lf 25840603766799) (lf 927827290380328988) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622839) (lf 9298140884738121613342) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 1126035157578367094) (lf 14564368585) (lf 14564368585)) (lf 1153060609606779068)) (node (node (lf 48929945346069) (lf 1117004865827602499) (lf 48929945346069) (lf 48929945346069)) (node (lf 516145) (lf 8043708259921224646714) (lf 516145) (lf 516145)) (node (lf 729121) (lf 891797393312727066) (lf 729121) (lf 729121)) (lf 3227925)) (node (node (lf 122606218043535) (lf 9372026932528314974224) (lf 122606218043535) (lf 122606218043535)) (node (lf 128106595147913) (lf 88519813251080) (lf 128106595147913) (lf 128106595147913)) (lf 13503584177088541573166) (lf 3342661)) (node (node (lf 3154436111) (lf 7527109337371195686940) (lf 3154436111) (lf 3154436111)) (node (lf 16174948553) (lf 10805788698) (lf 16174948553) (lf 16174948553)) (lf 1684412239320891446) (lf 3252619)))) (node (node (node (node (lf 1188972293469110281) (lf 3506557) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686383) (lf 9372026939125384740892) (lf 16174686383) (lf 16174686383)) (node (lf 64327672045589) (lf 13153894433) (lf 64327672045589) (lf 64327672045589)) (lf 113643749955258445145505848)) (node (node (lf 26939175837705) (lf 1144001175226966046) (lf 26939175837705) (lf 26939175837705)) (node (lf 1126004373065261210) (lf 9298140892434703007788) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369947) (lf 9224065668171392303116) (lf 8389369947) (lf 8389369947)) (lf 9445881518900173848766)) (node (node (lf 10404369013426501148682) (lf 1117024657037197379) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9445588753034933305504) (lf 9372081006510169096264) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1982698) (lf 1126007667169984562) (lf 1982698) (lf 1982698)) (lf 3490077)) (node (node (lf 30239724216359) (lf 7600878297068635340824) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724033677) (lf 10805673996) (lf 114912724033677) (lf 114912724033677)) (lf 62129856946257) (lf 3359063))) (node (node (node (lf 221195) (lf 927820693310562320) (lf 221195) (lf 221195)) (node (lf 16443187381) (lf 8043591150937750011934) (lf 16443187381) (lf 16443187381)) (node (lf 12618104422856315822102) (lf 141300532609094) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 140204713140459)) (node (node (lf 1237139) (lf 981880382318731310) (lf 1237139) (lf 1237139)) (node (lf 12685058221) (lf 9150666020136072118318) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 9530343438) (lf 1826911) (lf 1826911)) (lf 3260675)) (node (node (lf 51129237069845) (lf 7895909104260166680592) (lf 51129237069845) (lf 51129237069845)) (node (lf 47834058006599) (lf 9298239993616737894484) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957033337000) (lf 13288439878) (lf 131957033337000) (lf 131957033337000)) (lf 3260715)) (node (node (lf 12416524455) (lf 7600770212876601507868) (lf 12416524455) (lf 12416524455)) (node (lf 114912858267791) (lf 1044923633766301710) (lf 114912858267791) (lf 114912858267791)) (lf 2056435) (lf 3228003))) (node (node (node (lf 112711552835723) (lf 954846689523949592) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974220062870) (lf 7527172388865490616350) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401673) (lf 141302814310504) (lf 5973401673) (lf 5973401673)) (lf 68727732019293)) (node (node (lf 1252047979033067543) (lf 954865381221621818) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325111) (lf 9371846809433940754486) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 91269531746326) (lf 17114587351) (lf 17114587351)) (lf 3178765)) (node (node (lf 34636696870927) (lf 8855220860888101011472) (lf 34636696870927) (lf 34636696870927)) (node (lf 99135754527527676485877828) (lf 88520216551438) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68726792233005) (lf 135256305746036) (lf 68726792233005) (lf 68726792233005)) (lf 3359031)) (node (node (lf 1342130966965354506) (lf 9371720694350722990108) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 5436448841) (lf 10805755926) (lf 5436448841) (lf 5436448841)) (lf 139104664330421) (lf 3441009))) (node (node (node (lf 43432789794827) (lf 1134992876326379548) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416524441) (lf 9371765736944066543656) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 82472499068936) (lf 14564270233) (lf 14564270233)) (lf 69827243728991)) (node (node (lf 84628054252200188107194376) (lf 981897974504865859) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788214909369626001440) (lf 8855401027962940342330) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 108861986488346) (lf 1827025) (lf 1827025)) (lf 3211543)) (node (node (lf 8191210140627843104910) (lf 6715317487938654404632) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119310502109321) (lf 10805641224) (lf 119310502109321) (lf 119310502109321)) (lf 132507192090831) (lf 3293511)) (node (node (lf 131403384938639) (lf 8043618171436002656284) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150803) (lf 1157559254988521498) (lf 14430150803) (lf 14430150803)) (lf 136905775308983) (lf 3375481)))) (node (node (node (node (lf 110511187435657) (lf 3408255) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653521) (lf 6862963501421172195358) (lf 11879653521) (lf 11879653521)) (node (lf 14564368581) (lf 1157552660737228868) (lf 14564368581) (lf 14564368581)) (lf 9445854497302812360920)) (node (node (lf 82209907429036952849072140) (lf 1116985074618228776) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 8855256906177794457646) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 108861046964236) (lf 8389369933) (lf 8389369933)) (lf 1056889)) (node (node (lf 102814874558611) (lf 1144050653250650179) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 9371927886321861476428) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129453998121) (lf 884786) (lf 62129453998121) (lf 62129453998121)) (lf 3211559)) (node (node (lf 161631833538599) (lf 9371864807339775852568) (lf 161631833538599) (lf 161631833538599)) (node (lf 114362968211596) (lf 1157559254048997388) (lf 114362968211596) (lf 114362968211596)) (lf 111225898279995991730552880) (lf 3440987))) (node (node (node (lf 84671925944459) (lf 1134986279256612880) (lf 84671925944459) (lf 84671925944459)) (node (lf 65425170161715) (lf 8043600158137004769310) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564384919) (lf 15570575464) (lf 14564384919) (lf 14564384919)) (lf 139105067032763)) (node (node (lf 46732801155093) (lf 1144009971319988270) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 10334978068) (lf 6376087583) (lf 6376087583)) (lf 3326211)) (node (node (lf 51131384569877) (lf 6862900443329807499280) (lf 51131384569877) (lf 51131384569877)) (node (lf 1468220762355195970) (lf 9150666042126304673878) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 7449976939) (lf 137452242026566) (lf 7449976939) (lf 7449976939)) (lf 3391789)) (node (node (lf 101716168335497) (lf 8855148809891132719132) (lf 101716168335497) (lf 101716168335497)) (node (lf 131406606491791) (lf 1071945231530573838) (lf 131406606491791) (lf 131406606491791)) (lf 66528305913909) (lf 3178857))) (node (node (node (lf 112711552966797) (lf 1116976278525206552) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 8043699237328807100446) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 1157562558757945448) (lf 5973385241) (lf 5973385241)) (lf 114852675792889672658419772)) (node (node (lf 118209782210711) (lf 1116994970222878778) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 9371900852629469298742) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 127553416003606) (lf 17114587295) (lf 17114587295)) (lf 3375377)) (node (node (lf 52228882882575) (lf 7896044212248988041232) (lf 52228882882575) (lf 52228882882575)) (node (lf 114912455614661) (lf 17247862817) (lf 114912455614661) (lf 114912455614661)) (lf 13429788191944845393964) (lf 3440961)) (node (node (lf 7315267629) (lf 8043564128240474112028) (lf 7315267629) (lf 7315267629)) (node (lf 7583965201) (lf 88520753250326) (lf 7583965201) (lf 7583965201)) (lf 1135041812513849524) (lf 3539313))) (node (node (node (lf 9961593105864873598986) (lf 810734798842003486) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 33539064487963) (lf 9372026945722454507560) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626341195803) (lf 107761266884616) (lf 67626341195803) (lf 67626341195803)) (lf 115457138711704186634747998)) (node (node (lf 972878685320454280) (lf 1144027563506122819) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564833) (lf 9371927876426256826426) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 130852219371546) (lf 1810641) (lf 1810641)) (lf 3326231)) (node (node (lf 270365) (lf 8043483061248158040088) (lf 270365) (lf 270365)) (node (lf 8560262142083443769540) (lf 141296371859464) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507191861423) (lf 3457353)) (node (node (lf 8781505959783715618958) (lf 9371783744745506291740) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309248215) (lf 141298385125414) (lf 16309248215) (lf 16309248215)) (lf 1144050661371822294) (lf 3473785))))) (node (node (node (node (node (lf 1204363) (lf 3244411) (lf 1204363) (lf 1204363)) (node (lf 7583703085) (lf 8043708243428550230044) (lf 7583703085) (lf 7583703085)) (node (lf 119861130461330) (lf 127554154201138) (lf 119861130461330) (lf 119861130461330)) (lf 2039929)) (node (node (lf 783713206245908618) (lf 927828389891956766) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67624193450011) (lf 8855256905078282829868) (lf 67624193450011) (lf 67624193450011)) (node (lf 16846151899) (lf 134149546344456) (lf 16846151899) (lf 16846151899)) (lf 140204578889967)) (node (node (lf 50029725442059) (lf 1144030862041055299) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105533) (lf 9372080998813587701818) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 107763280150566) (lf 1777825) (lf 1777825)) (lf 3522841)) (node (node (lf 1319065) (lf 7600770210677578252312) (lf 1319065) (lf 1319065)) (node (lf 8560262142083443753096) (lf 1125988426656464904) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1144046262788374734) (lf 3457357))) (node (node (node (lf 109962438246537) (lf 684626312694005776) (lf 109962438246537) (lf 109962438246537)) (node (lf 168228903354419) (lf 7379481342685233922078) (lf 168228903354419) (lf 168228903354419)) (node (lf 1098999269854716100) (lf 13288128545) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 69827377979499)) (node (node (lf 114908697043081) (lf 1116987273641484332) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107765) (lf 9371783754641110941742) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 82472901722126) (lf 16980353243) (lf 16980353243)) (lf 2105585)) (node (node (lf 8043492070650799079562) (lf 7600743184681767469072) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747322053) (lf 9372081008709192351820) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361843598065704) (lf 127556503011396) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424553)) (node (node (lf 12215238823) (lf 6346391615862070296604) (lf 12215238823) (lf 12215238823)) (node (lf 52232104501263) (lf 725162012908371982) (lf 52232104501263) (lf 52232104501263)) (lf 9445818464106941382832) (lf 3440993))) (node (node (node (lf 42334217707533) (lf 774702703288090648) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 7822257243650597011486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650887) (lf 17248927854) (lf 16577650887) (lf 16577650887)) (lf 9372081034555501002938)) (node (node (lf 1237015) (lf 837769590745808950) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 7822347327737772490804) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 15570108436) (lf 6375989279) (lf 6375989279)) (lf 3514795)) (node (node (lf 990895282853224602) (lf 7379472327789397770256) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14362984647) (lf 9372026973210245202010) (lf 14362984647) (lf 14362984647)) (node (lf 1007723) (lf 15972810860) (lf 1007723) (lf 1007723)) (lf 3195187)) (node (node (lf 15637749897) (lf 8043537106642709839900) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092566125265038) (lf 1125988427059118094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1675407238955171892) (lf 3162479))) (node (node (node (lf 918828892453732493) (lf 819740898585133084) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639157) (lf 8043744273325080887326) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 1157559260625666158) (lf 14564384969) (lf 14564384969)) (lf 139105067245757)) (node (node (lf 963870386419851410) (lf 1135017065582231619) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325151) (lf 8043681238323460374586) (lf 17114325151) (lf 17114325151)) (node (lf 761937) (lf 137449020801046) (lf 761937) (lf 761937)) (lf 3522833)) (node (node (lf 86441664369572614550765582) (lf 7896125277042280857616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455614601) (lf 141296371138568) (lf 114912455614601) (lf 114912455614601)) (lf 62129856700463) (lf 3178821)) (node (node (lf 12684992653) (lf 8043600157037493141532) (lf 12684992653) (lf 12684992653)) (node (lf 14027432137) (lf 1157560354231730198) (lf 14027432137) (lf 14027432137)) (lf 66528440148023) (lf 3342709)))) (node (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702701) (lf 9150566931048665137180) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 135250735710258) (lf 1744981) (lf 1744981)) (lf 66528440295481)) (node (node (lf 927837191354310794) (lf 1080950779504255006) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8254873627) (lf 7600977387255553949740) (lf 8254873627) (lf 8254873627)) (node (lf 1810525) (lf 9395404812) (lf 1810525) (lf 1810525)) (lf 9445881521099734106334)) (node (node (lf 50031738740763) (lf 1135024762163740739) (lf 50031738740763) (lf 50031738740763)) (node (lf 1450145) (lf 9371864833728054919240) (lf 1450145) (lf 1450145)) (node (lf 876611) (lf 134151559610406) (lf 876611) (lf 876611)) (lf 3375389)) (node (node (lf 1474728) (lf 7600842268271616311320) (lf 1474728) (lf 1474728)) (node (lf 12249052440094493409292) (lf 882794047046451212) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1144045712696787118) (lf 3539279))) (node (node (node (lf 106507) (lf 819734301515366416) (lf 106507) (lf 106507)) (node (lf 64324987412501) (lf 6715425577628246376478) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 1044943976006484038) (lf 65426780905495) (lf 65426780905495)) (lf 69827243499579)) (node (node (lf 7674638256168252850312) (lf 837765192699297838) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107381) (lf 9150512897748741242926) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 107761669537806) (lf 16980353229) (lf 16980353229)) (lf 3219847)) (node (node (lf 1286173) (lf 6862891436130552741904) (lf 1286173) (lf 1286173)) (node (lf 14228717765) (lf 9298276019115222040654) (lf 14228717765) (lf 14228717765)) (node (lf 136904835670185) (lf 135253084520516) (lf 136904835670185) (lf 136904835670185)) (lf 3162411)) (node (node (lf 89464347826477860678582280) (lf 6862900449926877265948) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12322920481182758518798) (lf 88520215904270) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 2007283) (lf 3539297))) (node (node (node (lf 112709673787531) (lf 837753098071392280) (lf 112709673787531) (lf 112709673787531)) (node (lf 1107989974287310998) (lf 9150422816960100646942) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076798002144061472918) (lf 17248993398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072701)) (node (node (lf 47832447049751) (lf 1116992771199623222) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 9372026952319524274228) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 16509747220) (lf 17114587355) (lf 17114587355)) (lf 3211529)) (node (node (lf 17044242358287) (lf 6715398548333900709904) (lf 17044242358287) (lf 17044242358287)) (node (lf 57729796874311) (lf 9372063014101892137072) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930637) (lf 134156391448686) (lf 68727060930637) (lf 68727060930637)) (lf 3326259)) (node (node (lf 1342104577880981514) (lf 7600833263271384809500) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 5436465225) (lf 17247862804) (lf 5436465225) (lf 5436465225)) (lf 139104933028053) (lf 3342703))) (node (node (node (lf 43432789811215) (lf 963856087936163868) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622761) (lf 9371927861033094037534) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 1157562559697469558) (lf 16711885013) (lf 16711885013)) (lf 1153060609204125884)) (node (node (lf 48929945346057) (lf 1135019264605519939) (lf 48929945346057) (lf 48929945346057)) (node (lf 1056831) (lf 8043735281518988918842) (lf 1056831) (lf 1056831)) (node (lf 106390194915959185433296928) (lf 10335174682) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293461)) (node (node (lf 7010483411371519295630) (lf 9372080975723843518480) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128107132035269) (lf 1157532865501102088) (lf 128107132035269) (lf 128107132035269)) (lf 13503521126143666798638) (lf 3162439)) (node (node (lf 7449468967) (lf 7600896313666168111132) (lf 7449468967) (lf 7449468967)) (node (lf 14027399313) (lf 10335821850) (lf 14027399313) (lf 14027399313)) (lf 1684415537855774774) (lf 3277175)))) (node (node (node (node (lf 1188989885655154697) (lf 3539325) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879686313) (lf 9372080982320913285148) (lf 11879686313) (lf 11879686313)) (node (lf 64327135043605) (lf 13154656324) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955257345633878072)) (node (node (lf 44531361882121) (lf 900812289283219496) (lf 44531361882121) (lf 44531361882121)) (node (lf 137451571470490) (lf 9372026947921477763116) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241869853) (lf 9395650572) (lf 6241869853) (lf 6241869853)) (lf 2105473)) (node (node (lf 87421711769747) (lf 1135039055815114819) (lf 87421711769747) (lf 87421711769747)) (node (lf 565315) (lf 8855401037858544992332) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 13288128562) (lf 1908841) (lf 1908841)) (lf 3359007)) (node (node (lf 1324087980348211239) (lf 9371765728147973521432) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 121509793800333) (lf 17248124940) (lf 121509793800333) (lf 121509793800333)) (lf 62129722695729) (lf 3424599))) (node (node (node (lf 9597722763) (lf 954842291477438480) (lf 9597722763) (lf 9597722763)) (node (lf 134153036562613) (lf 6863008537417445982238) (lf 134153036562613) (lf 134153036562613)) (node (lf 12618104422856248573974) (lf 1071965573770756166) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 140204713140443)) (node (node (lf 1269907) (lf 1080959575597277230) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 9298239972726016966702) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 134149948997646) (lf 6376087639) (lf 6376087639)) (lf 3285391)) (node (node (lf 33537051025421) (lf 8043483056850111528976) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027664488512367419458) (lf 9372026969911710318676) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136355079848104) (lf 130855172161606) (lf 136355079848104) (lf 136355079848104)) (lf 3309867)) (node (node (lf 11342766217) (lf 7822131141761518780444) (lf 11342766217) (lf 11342766217)) (node (lf 131406606491847) (lf 1157552657113350158) (lf 131406606491847) (lf 131406606491847)) (lf 2007157) (lf 3260771))) (node (node (node (lf 95118293082253) (lf 963853888912908312) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655861) (lf 7600959365160463040542) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 1071984265468428392) (lf 8120901719) (lf 8120901719)) (lf 68727732019261)) (node (node (lf 1252047979033116695) (lf 963872580610580538) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325103) (lf 9371864823832450269238) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 10066739222) (lf 14967038111) (lf 14967038111)) (lf 3293453)) (node (node (lf 52228882915343) (lf 7600878292670588829712) (lf 52228882915343) (lf 52228882915343)) (node (lf 99135164195684672269221896) (lf 10805583892) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429788193594314408012) (lf 137455329034356) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3350935)) (node (node (lf 1342130966965370890) (lf 6862972507520915324956) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 7583965261) (lf 17248206870) (lf 7583965261) (lf 7583965261)) (lf 1135043461982863572) (lf 3457393))) (node (node (node (lf 43433863536651) (lf 1144000075715338268) (lf 43433863536651) (lf 43433863536651)) (node (lf 16711622825) (lf 8043618178033072422952) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 84671522357256) (lf 16711884953) (lf 16711884953)) (lf 69827243663423)) (node (node (lf 972865490711134344) (lf 1080977167783411779) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564861) (lf 8855419042361449857082) (lf 1564861) (lf 1564861)) (node (lf 2105567) (lf 9224263834251578359834) (lf 2105567) (lf 2105567)) (lf 3227927)) (node (node (lf 8191210140627843072142) (lf 6862891440528599253016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595131529) (lf 17248092168) (lf 128106595131529) (lf 128106595131529)) (lf 132507192090799) (lf 3342663)) (node (node (lf 855780697969049742) (lf 8855274910680699322396) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16309248213) (lf 1107974029354909722) (lf 16309248213) (lf 16309248213)) (lf 140204310421719) (lf 3408249)))) (node (node (node (node (lf 110512261177481) (lf 3441023) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686377) (lf 7527046288075924013086) (lf 16174686377) (lf 16174686377)) (node (lf 16443449557) (lf 141300398391364) (lf 16443449557) (lf 16443449557)) (lf 9445854497302812229816)) (node (node (lf 82209907429036952849072136) (lf 1134999473396146216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 9371765740242601426990) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 127552744914956) (lf 6241755165) (lf 6241755165)) (lf 1056881)) (node (node (lf 120407060603027) (lf 1144052852273938499) (lf 120407060603027) (lf 120407060603027)) (node (lf 11953868503918762827842) (lf 9150666036628746534988) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 66527500509225) (lf 15972810802) (lf 66527500509225) (lf 66527500509225)) (lf 3227943)) (node (node (lf 100617059377319) (lf 7896134288639582126104) (lf 100617059377319) (lf 100617059377319)) (node (lf 120960239378572) (lf 1107974028415385612) (lf 120960239378572) (lf 120960239378572)) (lf 111225898279994892218925104) (lf 3490139))) (node (node (node (lf 1155085) (lf 1143993478645571600) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 9371765731446508404766) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 17248878696) (lf 119311441649815) (lf 119311441649815)) (lf 140204578791643)) (node (node (lf 46732801187861) (lf 819754092724666420) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091037) (lf 7896026217641687826484) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 11140382740) (lf 6376054863) (lf 6376054863)) (lf 3350935)) (node (node (lf 85837127663781805736280076) (lf 7379409277394614468624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762757849154) (lf 9372026971011221946454) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 8255283307) (lf 15570141288) (lf 8255283307) (lf 8255283307)) (lf 3457325)) (node (node (lf 128105521160359) (lf 9150296715071022415900) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978771065200838) (lf 1157555955648282638) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 68727329169461) (lf 3211625))) (node (node (node (lf 774704907479523466) (lf 1134990677303123992) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639541) (lf 9371864810638310735902) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 141303619682412) (lf 8120901705) (lf 8120901705)) (lf 114852675792889672658288700)) (node (node (lf 819742003801809042) (lf 1135009369000796218) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819292319) (lf 9298239977124063477814) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 10067214358) (lf 778333) (lf 778333)) (lf 3408145)) (node (node (lf 52231030431767) (lf 8043618164838932889616) (lf 52231030431767) (lf 52231030431767)) (node (lf 119310502125765) (lf 137449759055994) (lf 119310502125765) (lf 119310502125765)) (lf 1957999) (lf 3473729)) (node (node (lf 4094009357) (lf 6862999529118679597084) (lf 4094009357) (lf 4094009357)) (node (lf 14027448525) (lf 141297311383574) (lf 14027448525) (lf 14027448525)) (lf 1135043461982617780) (lf 3178869))) (node (node (node (lf 96216999387275) (lf 819741998096760862) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094124059) (lf 9372080988917983051816) (lf 4094124059) (lf 4094124059)) (node (lf 1558312547588472923) (lf 108860778528776) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 115457138711704186634747966)) (node (node (lf 1269787) (lf 981901273039798339) (lf 1269787) (lf 1269787)) (node (lf 2105535) (lf 9150666026733141884986) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 134150754304026) (lf 2105565) (lf 2105565)) (lf 3408153)) (node (node (lf 270361) (lf 6420178589958019465240) (lf 270361) (lf 270361)) (node (lf 7969930299079227113608) (lf 1071945231127920648) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140203773485263) (lf 3490121)) (node (node (lf 3288719405) (lf 8043681221830785957916) (lf 3288719405) (lf 3288719405)) (node (lf 14698602643) (lf 1157559255793827878) (lf 14698602643) (lf 14698602643)) (lf 1144050661371822262) (lf 3506553))))) (node (node (node (node (node (lf 1196170) (lf 3277179) (lf 1196170) (lf 1196170)) (node (lf 3288670225) (lf 8043735265026314502172) (lf 3288670225) (lf 3288670225)) (node (lf 133055269994642) (lf 141302814277682) (lf 133055269994642) (lf 133055269994642)) (lf 66528440393833)) (node (node (lf 927828394321764490) (lf 954849988058832926) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3959840795) (lf 9371765739143089799212) (lf 3959840795) (lf 3959840795)) (node (lf 14967070875) (lf 135249057988616) (lf 14967070875) (lf 14967070875)) (lf 140204578889919)) (node (node (lf 50031738724379) (lf 981902372551442499) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515697) (lf 7600977402648716738632) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 108862791794726) (lf 2105553) (lf 2105553)) (lf 3195163)) (node (node (lf 1319057) (lf 7895918115857467949080) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 725157614727577612) (lf 1679437) (lf 1679437)) (lf 1144046262788374702) (lf 3359055))) (node (node (node (lf 109962438312073) (lf 702640711203520528) (lf 109962438312073) (lf 109962438312073)) (node (lf 168229171789875) (lf 7600842271570151194654) (lf 168229171789875) (lf 168229171789875)) (node (lf 1761367) (lf 13288874054) (lf 1761367) (lf 1761367)) (lf 69827377979483)) (node (node (lf 6493974569610265067656) (lf 1135001672419401772) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094009373) (lf 7600959373956556062766) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 84671925010446) (lf 14832804045) (lf 14832804045)) (lf 3162371)) (node (node (lf 8043618172539944263826) (lf 7895891089861657165840) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 116561924391109) (lf 9150539936938691559502) (lf 116561924391109) (lf 116561924391109)) (node (lf 136905372803273) (lf 13154222148) (lf 136905372803273) (lf 136905372803273)) (lf 3457321)) (node (node (lf 1384489) (lf 6420178592157042720796) (lf 1384489) (lf 1384489)) (node (lf 61028197523471) (lf 725164211931660302) (lf 61028197523471) (lf 61028197523471)) (lf 1153054011328954544) (lf 3473761))) (node (node (node (lf 42334217805837) (lf 783709902542848024) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968320663) (lf 7896044219945569435678) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430036119) (lf 16375881844) (lf 14430036119) (lf 14430036119)) (lf 9372081034554964132026)) (node (node (lf 30238650343447) (lf 927841584031490102) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341883) (lf 9150512901047276126260) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 884756) (lf 8523603999) (lf 8523603999)) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 7600833256674315042832) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1646665) (lf 9298276025712291807322) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 16375513196) (lf 16846282987) (lf 16846282987)) (lf 3227955)) (node (node (lf 8560118009301034123400) (lf 6862963500321660567580) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1071978770998018190) (lf 1157562552718147598) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104664576213) (lf 3211631))) (node (node (node (lf 1171471) (lf 837755297094647836) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 8855419026968287068190) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 1126030759531855982) (lf 16711885015) (lf 16711885015)) (lf 1153060609606975708)) (node (node (lf 1253401) (lf 1144024264971190339) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 8043699252721969889338) (lf 516157) (lf 516157)) (node (lf 729169) (lf 91269800181786) (lf 729169) (lf 729169)) (lf 3178773)) (node (node (lf 87421577519247) (lf 9371864802941729341456) (lf 87421577519247) (lf 87421577519247)) (node (lf 128107668906183) (lf 725162012505718792) (lf 128107668906183) (lf 128107668906183)) (lf 69826438094895) (lf 3195205)) (node (node (lf 103365905588364) (lf 9371765730346996776988) (lf 103365905588364) (lf 103365905588364)) (node (lf 16174948557) (lf 1125988427595989014) (lf 16174948557) (lf 16174948557)) (lf 69826975031351) (lf 3162487)))) (node (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702697) (lf 9298140883638609985564) (lf 11879702697) (lf 11879702697)) (node (lf 64327672045637) (lf 141304022384690) (lf 64327672045637) (lf 64327672045637)) (lf 66528306077753)) (node (node (lf 1187857) (lf 1116979577060089886) (lf 1187857) (lf 1187857)) (node (lf 104466222637210) (lf 9150503889449974857772) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869909) (lf 82472767504396) (lf 6241869909) (lf 6241869909)) (lf 9445881521099733975230)) (node (node (lf 50031738707979) (lf 1080983764853276739) (lf 50031738707979) (lf 50031738707979)) (node (lf 2105521) (lf 9298239987019668127816) (lf 2105521) (lf 2105521)) (node (lf 23757406274) (lf 135251071254566) (lf 23757406274) (lf 23757406274)) (lf 3391773)) (node (node (lf 1474732) (lf 6715425574329711493144) (lf 1474732) (lf 1474732)) (node (lf 12249124504285802504204) (lf 1157532865769537548) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1974385) (lf 3391829))) (node (node (node (lf 1812062219) (lf 900799095143686160) (lf 1812062219) (lf 1812062219)) (node (lf 11363716799950966136882) (lf 6862999530218191224862) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104422856315822150) (lf 1157552660871446598) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 13946297033705294348346)) (node (node (lf 7674638256168252833928) (lf 918829986596020270) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107357) (lf 9298086850338686091310) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 108861181181966) (lf 14832738461) (lf 14832738461)) (lf 3227907)) (node (node (lf 15944730714125) (lf 7379400270195359711248) (lf 15944730714125) (lf 15944730714125)) (node (lf 14228750533) (lf 9372062995410194464846) (lf 14228750533) (lf 14228750533)) (node (lf 136355549880520) (lf 137452107808836) (lf 136355549880520) (lf 136355549880520)) (lf 3195179)) (node (node (lf 10920940896786848227336) (lf 7379409283991684235292) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 100949364644900102929432590) (lf 10805690382) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846348531) (lf 3162467))) (node (node (node (lf 95118293049483) (lf 900803493190197272) (lf 95118293049483) (lf 95118293049483)) (node (lf 1107986675685179542) (lf 9297996769550045495326) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1777753) (lf 16778535034) (lf 1777753) (lf 1777753)) (lf 68727732084845)) (node (node (lf 1252030385236410391) (lf 1135007169977540662) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341871) (lf 9372080995515052818484) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 16778215444) (lf 14967070879) (lf 14967070879)) (lf 3260681)) (node (node (lf 34636696870935) (lf 7379481334988652527632) (lf 34636696870935) (lf 34636696870935)) (node (lf 57729259986953) (lf 9372081028500401651824) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 135255903092846) (lf 68727060930605) (lf 68727060930605)) (lf 3391797)) (node (node (lf 1342130966965370924) (lf 8043555121041219354652) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7583965263) (lf 141303619682324) (lf 7583965263) (lf 7583965263)) (lf 139104933028021) (lf 3375473))) (node (node (node (lf 43433863553039) (lf 981870486714081308) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622745) (lf 9372026940224896368670) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 78074452492296) (lf 14564368537) (lf 14564368537)) (lf 2089087)) (node (node (lf 84628054252200188107210772) (lf 1144026463994478659) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 499761) (lf 8855392020763685584954) (lf 499761) (lf 499761)) (node (lf 1827037) (lf 107762474844186) (lf 1827037) (lf 1827037)) (lf 3326229)) (node (node (lf 8191075032088930599054) (lf 5829873772398985314328) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455598217) (lf 891801246032773128) (lf 114912455598217) (lf 114912455598217)) (lf 13503584176538449985582) (lf 3211591)) (node (node (lf 7449468943) (lf 7822257242551085383708) (lf 7449468943) (lf 7449468943)) (node (lf 14698602709) (lf 17248239642) (lf 14698602709) (lf 14698602709)) (lf 140204444672215) (lf 3309943)))) (node (node (node (node (lf 1188989886728962057) (lf 3359103) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686289) (lf 6862945487022662680606) (lf 11879686289) (lf 11879686289)) (node (lf 12544200349672429617172) (lf 13154394180) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 136905775554793)) (node (node (lf 44533509398537) (lf 954855485616971816) (lf 44533509398537) (lf 44533509398537)) (node (lf 137451705688218) (lf 9372080991117006307372) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369941) (lf 1125976880844259340) (lf 8389369941) (lf 8389369941)) (lf 1056895)) (node (node (lf 102815008792731) (lf 1144046255204073539) (lf 102815008792731) (lf 102815008792731)) (node (lf 581699) (lf 8855419052257054507084) (lf 581699) (lf 581699)) (node (lf 66528037642313) (lf 1126008766681628722) (lf 66528037642313) (lf 66528037642313)) (lf 3473695)) (node (node (lf 161631296618535) (lf 8043618169236979400728) (lf 161631296618535) (lf 161631296618535)) (node (lf 120960239378628) (lf 1157552656979132428) (lf 120960239378628) (lf 120960239378628)) (lf 111225898279995991999184944) (lf 3539287))) (node (node (node (lf 10403029131) (lf 1080943082922860560) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 7600878300367170224158) (lf 1499191) (lf 1499191)) (node (lf 14564384967) (lf 1126008769299300422) (lf 14564384967) (lf 14564384967)) (lf 139105067163867)) (node (node (lf 29139004497941) (lf 1116988373153112110) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091061) (lf 9372026949020989390894) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 135249460641806) (lf 6376087631) (lf 6376087631)) (lf 3293443)) (node (node (lf 51129237069837) (lf 9371648630159615164432) (lf 51129237069837) (lf 51129237069837)) (node (lf 12027664488512367419458) (lf 9298276022413756923988) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1117024664621220008) (lf 134153707094086) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3326251)) (node (node (lf 15637749927) (lf 7895918118056491204636) (lf 15637749927) (lf 15637749927)) (node (lf 122609439662223) (lf 88520216379406) (lf 122609439662223) (lf 122609439662223)) (lf 68727597867093) (lf 3309923))) (node (node (node (lf 112710479126669) (lf 981868287690825752) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655833) (lf 8043681222930297585694) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 1157559260223012968) (lf 5973401625) (lf 5973401625)) (lf 68727329366109)) (node (node (lf 100615582834835) (lf 981886979388497978) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325087) (lf 7896134305132256542774) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 107762206408726) (lf 17114587343) (lf 17114587343)) (lf 3244303)) (node (node (lf 52231030431771) (lf 7896026197850478526480) (lf 52231030431771) (lf 52231030431771)) (node (lf 99135754527527676485877768) (lf 2105377) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429788193594314407980) (lf 137455463252086) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375425)) (node (node (lf 1417261) (lf 7527055294175667142684) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 1044923634303172630) (lf 7583965257) (lf 7583965257)) (lf 1135043461982863540) (lf 3482023))) (node (node (node (lf 43433863667727) (lf 774706001822973982) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622809) (lf 9371864816135868874792) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 91268592222216) (lf 1794139) (lf 1794139)) (lf 69826975227999)) (node (node (lf 972878685320454294) (lf 1117005965339246659) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564857) (lf 9150566947541339553850) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 127553684439066) (lf 1826977) (lf 1826977)) (lf 3277079)) (node (node (lf 1318945) (lf 7526974227183351070744) (lf 1318945) (lf 1318945)) (node (lf 128107132035209) (lf 1044923633363648520) (lf 128107132035209) (lf 128107132035209)) (lf 140203907735759) (lf 3408201)) (node (node (lf 1071961176731410598) (lf 9150422815860589019164) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698586259) (lf 11141390374) (lf 14698586259) (lf 14698586259)) (lf 140204310421687) (lf 3424633)))) (node (node (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686353) (lf 8043555122140730982430) (lf 16174686353) (lf 16174686353)) (node (lf 14832804037) (lf 1157559257807093828) (lf 14832804037) (lf 14832804037)) (lf 9445854497302006923448)) (node (node (lf 82209907429036952849055752) (lf 819749694678155308) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 7896044228741662457902) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 134149814779916) (lf 8389369885) (lf 8389369885)) (lf 2105599)) (node (node (lf 102814874558603) (lf 5756068777307456864272) (lf 102814874558603) (lf 102814874558603)) (node (lf 1459208065542299714) (lf 9372026965513663807564) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1621361844068098120) (lf 16509747250) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3260711)) (node (node (lf 100067236446375) (lf 9372026936926361485336) (lf 100067236446375) (lf 100067236446375)) (node (lf 120960037978252) (lf 1157560353560641548) (lf 120960037978252) (lf 120960037978252)) (lf 1153054011731804368) (lf 3318163))) (node (node (node (lf 42332338626571) (lf 702645109250031640) (lf 42332338626571) (lf 42332338626571)) (node (lf 65424633258023) (lf 7379535385880762466334) (lf 65424633258023) (lf 65424633258023)) (node (lf 14967038151) (lf 1319020) (lf 14967038151) (lf 14967038151)) (lf 140204578791611)) (node (node (lf 1243022086335823893) (lf 1080962874132160564) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1564735) (lf 9371765743541136310324) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 409620) (lf 8523604055) (lf 8523604055)) (lf 3416479)) (node (node (lf 85837127663781805736230924) (lf 7526983229984559317008) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393167559) (lf 9372081014206750490710) (lf 118211393167559) (lf 118211393167559)) (node (lf 893035) (lf 130857453863016) (lf 893035) (lf 893035)) (lf 3359023)) (node (node (lf 128104447402121) (lf 9297870667660967264284) (lf 128104447402121) (lf 128104447402121)) (node (lf 999913480378695822) (lf 1098966829294845966) (lf 999913480378695822) (lf 999913480378695822)) (lf 1675407239156768852) (lf 3260777))) (node (node (node (lf 918820095555379338) (lf 1143997876692082712) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825541145) (lf 7896134291938117009438) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 141303753916524) (lf 5973286937) (lf 5973286937)) (lf 114852675792889672121417788)) (node (node (lf 963857191877664914) (lf 1144016568389754938) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 17114325175) (lf 9372026953419035902006) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 130851950936086) (lf 778329) (lf 778329)) (lf 3440913)) (node (node (lf 86441664234464075638292494) (lf 7527172381168909221904) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 128106595147973) (lf 725156514947497992) (lf 128106595147973) (lf 128106595147973)) (lf 69826572574827) (lf 3506497)) (node (node (lf 7315234829) (lf 8043591149838238384156) (lf 7315234829) (lf 7315234829)) (node (lf 14027448521) (lf 1071945232067444758) (lf 14027448521) (lf 14027448521)) (lf 2023543) (lf 3228021))) (node (node (node (lf 96217938927759) (lf 837756396606275614) (lf 96217938927759) (lf 96217938927759)) (node (lf 67624059232283) (lf 7527055302971760164908) (lf 67624059232283) (lf 67624059232283)) (node (lf 12765696389844770185242) (lf 127552476479496) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 115457138711704186634616894)) (node (node (lf 32437673631771) (lf 1080980466318344259) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548473) (lf 9298239979323086733370) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 135250265948186) (lf 1810593) (lf 1810593)) (lf 3424537)) (node (node (lf 270353) (lf 6641539518842936737816) (lf 270353) (lf 270353)) (node (lf 8560226109437932765320) (lf 1098966828892192776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203773485231) (lf 3539273)) (node (node (lf 3288719377) (lf 7600977378459460927516) (lf 3288719377) (lf 3288719377)) (node (lf 16309215379) (lf 1125991177113255974) (lf 16309215379) (lf 16309215379)) (lf 1117028513516011702) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p25825 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7435f8781071d382e34f86a515be1a84571854d1732010c714415d8d3e1a9456f86a315c2165c28c8a73003a256400f89951c4e388c28384fd02ba0e841928e211c162a1c0208e299c0a279a705c69f0d4a2b7c3518ae10a3229cc3508e0b03121772710c6a10d3e2b8c3518ae115b616dc3528adf17322e6c2a785dd03122a1a0aec69f0d4a2b7c1ed86a315c211840be84fd06220c1401e809f0dba1b7c37086bf0d821b0c38786ff0eba1e9c078815d13ce01440a28c33816a001a0aec0c50d421a7c571869509ea0c4417e849f055613b409e82f302ba03f40b88a3c8b2f1a7c3528adf0d422b8c28384fd0b2e153456a8e25186638841cb4e258d3e1a8c570850306220c2c1318e271c2530ce34f86a315c22b6c3508ae30b6e1a9456f85970a9e2a1c6198b791702177470ec1890a6130ce34f86a315c22b6c22c86a115c616dc34a86150ff61b0c39387f70d821b7c3528adf0b2e153456a854f150e141c27e8e2318660e841ba8c57035e17740c48a72986700f402c895902fe38722cbc69f0d462b843528adf0d422b8c34a8b7b18a60dac1ba8e230b2e1f4c36087f71c4e30cc56d85b708b21852619c69f0d462b845bd8e2718a60dac1ba8c1d18660d1c468840d1c4a115419d83211b161db2713c26104c629cc00f89949c4b2dec629836b06ea1a7c3528adf1c46165c3e986c10fee1a8c57086950a0613f430a8ad98b6a10922cbc69f0d4a2b7c34a850709fa13d42ce859707aa0f3c1ed855d15aa2b644ac83a101420f12711c209041629cc00e89589c431a7c3528adf0d422b8c1928ad50a9a2dec1ba8c529c3f082c70ec3db013d386e10583db0b3938664f3805b0291385e407880c9c2b38444ac800b1c2703ec4ca4e118a0e0c441878059015d1da63cf87689c1f062455f4e0d8b32019c2ae81f89c171a8434f8ae30d462b8456d85b718913826363870497a32f443038bca9c0f2b642628a3c8ecb0c7c287876510021eba702c4fd06220c140a44e038d3e140c188830b060a02c411a80f7179e2afc05b89949c032f0434f850706220c3c5c080ad012225626ffc5b305212c6635286a3163215345a04dfd807204aa365c8010d951dbe38d819a8e471c8c3b7833a9bf7111c1a24df9816a37de01c800693a31a7c26b850a938f271c150829d13a1271e4e382a913f137d634d8455096a13b2094c3e50251374e6e9813e9be713d41df4df185fa13d40b9411b823e046c0034def830605126f6c4ed0cfe205c3d0497d80de01b44be4deb8b56144a6f4c20d03cd04a6192837c824f04a40028126971f132c6f28aa68b4f1a941f585a6971b2e345c783129bcf1a942d34de58942128c1974de38b5e17f26f0c98500d626326efc75905e535a62878d6903a137762c8856c954f0f7c6ee850a94ab101420385b30915289652a806f00da289252aca5500d62a9a6e6cdcd05e537761ae83be9bb715242894dd9806e01726ebc6c70f59375636087f69ba713b4387880f0f453746407878e8f531b143d484ec9b9f13c41df425584aa179c17986831b9b1d5c40bc819102d1c1e38386f390061bca6e5c23105e61d3c40787589b930be417a81e68ea314b43104711827e08c438887f90ea1371e2d7851282db06040b64dc5895a19b26e1c2d3051d37063e5873281f3061407c4dbf83020b5c0b646d78fd61b5a6dec6850c0536ee2a385128d071a5c3414db98d32127c179813f0eb236de407870e9b6b1a742cd82f30faa1f5c3ae4db3901e1f42402c7eb10091e4e40c87928f0f20643c347c390021f0a354c6a90f86156a6d8c71b032d1ec63d8850e95531c7c37bc7cb0ded1cc635087311551366e2d88d9a8ee71e7c3b94daf8056001a39bc03103d60752384c0a1010d1abe35787088d7b1af439b4dad8d6e1cd26d5c6bd0e4536a6391833d0edf1af43ba46ad8d5a0c5c3b7833c9b4f111c0724d8f862e1a94351852f0a620d1c0d38339032e1dcc3cf87208d6b1d2435a86b38d66000a358c2fd0d62151c350869f060a16cc6c74da58eca1aa4353c6a70005368e3b288010e853686185830504691b9e40086e69b3f0d7c2974d9d850e364238dc50f0e36200c3d84d8f851e190a358c6b10d421a7c2d98d8f0c8536462878d910451366e351869f06160bf42fd85fd089209226ccc12f0185365e11287450d5a1c6c0cc4d95847e08a23dac7b50a1d1b4e40086d29b27143c1138d918f6a2a063e587488d5f1fac35747318d4a1a843988a809b1f0c1417e828e9b1b1abc0014d8b90021d926c4c6a30d3e11142fd4d87850e08a26c2c035014202226bdc325072d1cc635286a10aa2154c55a46b183220bf418781f70a721444351869f17de311401981ed0d621cc42fd85fd088a08dc6ae8a8383361ece6bd871a8e630644351869f06160bf4626850f1aba22ec45b8d850bc2094422388b08d631ecc35887311afe0a1c6014a81950615345404d858d461a7c45588bb0bc622da6c1c5390d73143c3db86b78d721adc0014d81806a001a6bfc03303a935f63b78d7b8d5a1aae35580029af31ec46bbc8030edd35d63f587309ae71ecc2874d718d5a1c6c0cd4d6f83da31126b6c447081535ae2878d698e62359e3f587b29acb066c6b1c72f1ac3200c38d4d5f806607b42a181d49abb0c5c6154d5b87ae082428d859a9ab3141c281833f06f5) (q (ReplayFast.packedGroup 6 0x1a7c39c4959806e37c239cc44b0bf51c4617783510e211bf635286a10d3e1bf439c8b4e901b14442ea474f801e2de239ec6a10d3e1a8c5a886a5169e141c28183851626145c0068b788bcb1a8c350869f16a2179459f47398aa22a5a37ec6a50d3e1bf2388c34b185d14de35286a30a6e1a7c5a6899f14f62c4428e801116f11bf62a6855315291b761ba832a8d8f08f402946c18d8e1b9226ec00b16f10cd60a68bb485030cd408ccd790a1d045e351869f16461a9458f811714ee146461e86a30d4a14c408bc959007a1a7c3518b230d422c943528b1f0d2a045c58683d70a2e04645488189158616e4118852f18ad08c635186a102bf16b42eb4119840a153c15481e10b3a36cc39d411792b200f434f86a1164a1a9458f8119001200744b3817f04160f6c04f86dd0d7e1cec08b8ac303122a442a782a903c1045e34f8119003e266c00e89670d462c8c3508b250b72045a08cc69f0d462c8c3508b2506160c1408c85b50b7208d4561411992b200f4351869f16461a8459285070a060c44187830b0232259c056803502be280c031849f05560624561825d046202dc4f3423182f61c420afc507061e0c44056806712b200f434f86a1164a1a9458f86950a0613f4185830500aa2a44102854f05522d6c5bd81e10e721cf436486c30e2a204407d8bcd028a19844cd80e901fa13745ee815f02ce297208cc95909fa0c44182808f023206240328061045f00dc0a241198d3e140c188830b1586279c08bc6a30d3e2c8c12e86a1164a0a943528b1f041605fc4ac869509fa0c44185830505fa118411880b71406051401b86fd0d7e1d3c406822f022e0bcc3ad86c10fee18442ef811b000e2ba40588221049a014a08bc69f0d422c9434a8ad314ba045c08c8ae916360a04249865c95a71a7c162811b15d11bf6351869f164609743508b25054a1a9458f820b02fe1a543ac82f30236001c5748115058a2972118c6a30d3e2c8c230825d0d422c9415286a5163e0f6c105817f12b200f434a84f506220bf4118874f0d7e1b7437e8759013603bc1798067018a05640ba8a5c92b30c3c18281e70d3e1a8c59186a5163e256428b8b0d0a3229dc56c89670d422c9427e8311060a2a442a78b9900822b4a56cc50706220c3c00e80ae95a705245014abf8d461a94298495995a61a7c35186a509fa0c441828149140614c434f8abf15862b4c3508b250d4a2c7c2838311061e06240e28a91015e25644b34ad58d4a1a8c0db8530957f2b4c351869f16461a8459286a506160bf411585b9157e31742eb8c090b5214c462f81b715aa2fea55fc69f0d422c943528b1f061e0c1455f4ad5849608fc0294ad3860a0c3c34f86a5163e1a845928c53157f153c0f38a908f5f1ebc2874a8788aa1852539c70f101e1bf251ec6c30fa9279e07d899a932b0c3c18280070312009402581e692b304b40eb854f008201945cc478f8d4a1a8c298801f0a5d1e1635286a318ae0e460e2853685df2dc45b6834916f105763eb877a80a71a9435180530a5e1a7c3528adf0d462b840298ad300ff145c61e40538a0e0574004850300fe0e0c28a899506321a7c3528adf00a62b541ea86a115c6153424d86a315c21a544f3803d07221e043c286bf0d861f44408859d05de08141048661150e29cc2dc8e0e80ff265418c869f0d4a2b7c3508ae300a62b542a68b5b07aa126c0ae80090d462b8434a830f06160bf41af8c530a3229cc0e381a513ce00f41c8878f0f021afc36e87a30fa213b403f89590416383404d407f8d3e141c188830f015a020403f8e0693cf1a7c0298ad502ba00242838311061e02bc7058958932b057400485030a0e0df434f86a515be1a84571805315aa1534188830b179a03ec4ca80e917ba02cc22380e080a7057400486a50d46141c281805313ce0c94298838493cf1a7c3528adf00a629cc0ae80090d422b8c28183110616279c2a78e15150d279e350869f15c61a8c5708adb0b6e279c62e438f829201440a2805b8162001a029c05300b631741c789e78d461a842cbc5ad0ba90e3e28384fd1af5016e34f86a315c21a84571850309fa16d42db8adb064a1092029c15d00121a7c3528adf0d422b8c283850309fa153c7128a871c22256402983a1070a00f402d851513ce165c56d878f15b20e3a3c7c15d00121a7c3518ae10a060c4418584611c250e3e350869f15c60aac24f86a515be0f6c105817f0d462b8434a8311071d165e350869f15c60aac24f86a515be0f6c105817f0d462b8434a83110b6e11641c7c6150fea1fdc35f86c10e1e1b7c3d2813d013613b407e815500ce37c451e40538d3e1a9456f86a115c6153c5438e2502ba00243518ae10d2a140c27e831106160c1418c832515b616dc22c849700a6145430a87f50d7e1e3c20c80fb132a02e470c40538d421a7c571832515b6125c3518ae108b216dc3528adf02ba00242a78a871c2225641ed817f0d2a0c44187830b060a071c0c481a5157e17741528c570b2231940f981e717823804029805b000e279c70180bd17e637c46e981551479057634f86a315c21a9456f86a115c6141c28185970a2a1464539815d16f60e142a7854d150e2b540c48325157e17742dc8b8082bb1a7c3528adf0d462b842cb851914e61a845718e23003e00744ca895902fa0f6c0ae8ad509361534705803d013e) (ReplayFast.packedGroup 6 0x297254ac73d0a06141c177837c950f1a8c34f85fa94bb17942d485fa8bcb1a8434f830b05fa179239ec6a300fe1376352852e80ff0c1427e831100fe29440a4433589ba29f203fc69f0d421a8c5a8804b0622141c281830f06160bbc03f80fb070a2684589873d0a2e25b45e58b79126e02b40748035163e2f6203fc2ef0d3e1a8452e8acf142a05ec2da86a316a2012c34a830b05fa002403f826308c20cd428b8519162629f400e893712da00f410583db013e1b6c37186e110321eac3eb873f0ffa1c0430880f10bbe0314543800712b229c406480c7167e2b8c6ac8251033a2cc40c88abb00da0b342b281f0950f00140c4805c866b1a8434f86a316a201fc2308263001228540bd85b50d2a0c4427a82fd1796185405c87fd16721eac38180f1018a24dc19a8007016a0fdc0b88bf11692040453843358d421a7c4ac8037006a29c419a8bf094e70e241d08b2480ff002417786a10d3e28540bd85b50d462d4402586950622141c281830b134203dc03f837b0036007c49b896d14fa00f410583db0a32098404f86e3088e1eac59f87fd150d01fe34f86a100fd1bf637e8397164901fe589804b0d421a7c351807f16a129be130826314fa007c4d04a5d845608c22f2c24d0bc9294638881448bcb1794571474f8e9e2c4a509c44701bd1b2636481169423012c350869f0a9e010450a49c186c20caa2f2c6a10d3e17944e08b3e93f705f4131846101de2b7c30a47138f561c4a4e9c5a90a2527060658be48eb31d6450889fb021a27023acc75914a2040457d499f864a0e824b5c0b30b5a35b24a5c28d050e303a49bc30f060a202e0f3850709fa0e7408b86fd188108be08b86fd045d1d6e1b080248eb3041c07f8a6c8e4f0a340e9422f8d3e0c3c1828b9903ce08bc49b8047129508be021804513a5012e352869f09fa0c44182804b045e0524509470f86c2008a364c6fd173108be025850709fa08bc1ce81168d8f01b45dc422f80960c3c182822f0d8e2e62117c04b0d4a1a7c1878305008e08ba363c1e70df91afe28384fd061e0c140f3839d0dfa045a117c1e71529016e01c805a82c309740bd8461016e03ba025c6a10d3e1a945a786a3169a00f4117899f02fa1184131804b159a1afc53986bf0d3e1a943638a6f045e267c0be84fd06220c140a280fd006e046c38780071602202c08e82c50d922d1438a84bb02c11c3e350869f0d4a2d3c3518b4d00962b342dc82a50d2a00dc08d8007160204745a284930c56197235fc6a10d3e1a945a786a3169a012c56685b90d8e29bc117899f04c6118401e869506160bf406280c700a609342ef86110fea1afc38785cb142614de29b8711806e30ca2e5c17d093e02dc388453789fa0c44182814482bf2f445e7404b82be2b5402541e18fae1c9a025c04b05de3682025c1e10a6e1a7c352815f0d462d34117899f04c6118401e86a1169e141c281830f05fa0e141bd8009004202840d08da10316012c02a81f9000e284c24f82ab0e7602e459a85cb0a260fcc2c083448e7705f452e4537845e009c29b41e182be0c2c182823515aa06d40c481e105df1a8c35084230b2d02c605881fd806e001a0f0c6a10d3e1a945a78a9505521b1c537815f0d462d34117899f04c605f401e86950a0e140c1c28b1105de0d043ad819d156e0b340fe82f30eb21afc39d81e10dfa2b8408b475b8d421a7c3528b4f05521b1c537815f0d462d34117899f04c611840be869500a6069406382c916b625ac101800d05e603c43ad86ff8ff21bfa5adc50706220c3c04080ac8d8f2564363800694e7284c24f80b70e2229cc0774b3d8eb60bca4acc311006a2562363c0b509ea0c4417e80b302e1045627e8311060a04540a2415f82be1b1c58fc0b3000d1b1e352869f06220c3c17e8035006e2db40fa8df1156e29bc035896b009a012c08b86fd163e2fea0afc69f0d4a08bc4cf830b060a2f545ad8b6d000e057c11a86a50d461a8434f830b05fa16b412485d500a6032c1f98b3c82bf1a9435186a10d3e2b340af86a10d3e1a945a786a3169a16e43634b6d8d421a7c3528b4f09fa13d418282fd006a00dc5d586b10526122c5e38b010c562d125adcbd50d3e1a94117899f09ea0c4418582fd00ce05d453780c70492014a591c3b90b152c7e352869f061e0bf403381f503d62ada58dc6a50d3e141c6f9858a961b05f4079809f0d8b1bfc3fc86de845f2ba40598ae9018a00f4352869f06220c1417e8007006a00dc1178df1142629bc5868b1f00a6036459e84c116361a8434f86a5169e0aac24f817b0d2a0c1417e813d0e1a1c4c36486c50e2a204c0b0865d058a188c1498b00963f1a8434f86a5169e0aac24f817b0d2a13f427a82c9163e04f438687130d921b1438a881302c2197425d862309162d1258fc69f0d4a0c1417e8b1b81fe0a3c580475390321d4a586c69f0d4a1a845a786a3169a0c2c18285b50b7208d4566422f89fa0c44182822e95d30c44185850301ed2b8628384fd072d2b7e3fe8adb8f561c0a3a7c51b0e9d2b4e352869f03e6161a561c0d901f11c46155813e85df1c441778c11069e306a363cc0b17fa0c2c17e8be304921b1a26ec51909b92a4653b87a094f71bfc3fc87a48d871b0c3704a7790321c5252ec0f314e604fa501c5ed13cf1d143f4c8030fd1266e1458d9092cf06d40c647398d46))) (q (ReplayFast.packedGroup 6 0x1440208043152e2c940c4832514fa2afc3a7405186321a8434f86a316a2012c5b0815b00162c4c53e83250df90066350869f0622141c28184fd061e0c2c1828019015a25b402880fb0292268450a805501722ce409d812907062c9456a8043074a1b246f48b1a8277014434f86a10a0e0c3c1888019015a25b43518b5100962c4c28b8205176a2de40488b9680ab2e2c5b2809117450146350869f062213d417e8051027629c2028c6a10d3e014450a803d0a0e0c3c1888019015a25b43518b510096140c27a830b01f6268402a831902b62c4c130800b14fa05645d1806d101d098600c869f0d42141c1878311015a25b40288a1500aa140c02586a316a200f418580fb13420c640ad8b1307061a945b281590a61056e23083db041605fc28b800d013e0d6437287630efd015634f86a106220c2c28180fb134201fc28384fd06fa10945898b39001a02e45b240518d421a7c02a815b14e20144003415b862213d417e813b82ea02c40b94055862213f418280b50289014634f86a10a0e0c3c1888019015a25b402584f5009e01441df8a97164a2cc42a886c680331a8434f86a316a2012c18885070a0613f418280090032145428b8519162629f4104837b003e00744d0896d02fa098c23083db00aa027c58686e30dca1b843d587630fae1d7c3d6870101e204ec52881598d421a7c50a80b9016e2ce456783250312019209dc6a10d3e13d417e8311018a05d4538869509fa0c145c4814902b2056c50a82f3027613b202ac69f0d42012c3518b510032145c589851914fa00744b6801f1342141c281851506f60824004831109fa0c1401e81b5074a157402a8149142a010405b8a9703122b3a02ac03d00960f6c350869f0d462d444d0846104c605f403f869501e61c0c3d587d90b32381450a8a1100862a5c5928189064a2b3c59c85bb179d006e50a80b7159d0066350869f0d462d4400c8a6f003208241c7837507ae1a7c350801b12da05fc00480550f561b8c04e809f04c21f6c3b1872b035e071453e4261807a012c350869f0d2a141c27e859b0b3a0f145398c1080ab1a7c350801b12da00641c7837507ae082400486a316a2012c34a87290fb2166c2ae83a5032206fc53e82610359006e00c838f06ea082400486a10d3e1a8c5a883110a0e0c3c055801d003629f44d0826102fa118427284e716721c1454b8055142a02e407987030f561ca40d747058d3e1a84592807f0096154462e8c1d081e2f32273c07f0a0613f421244e58d421a7c3518b5108c200f403f850309fa016402b8a97142a0a9c3c780b909321cea1ebc00900fe1a8434f86a316a2012c18885070a0613f418784e709ca0f6c1ea896d164a02ac00e801b00b2015c01e8a7d13422a5c50a8261054e1cec05c878e871f0064104804b0d421a7c34a850709ea2ed461783c5071e166c1e7880e871f006410480090d421a7c3518b510faa1f6c3eb87630e560e3c4d0801f14fa0e4613081ae871f1c043fd8b59185e1a8434f86a316a21a5428184f504c6118430980f10bbe10b4062838e8413012c350869f0412082c53e801d12d90066004807f0d421a7c3518b5100961a5458983d708ba0e444d087f718ae2ed46178bcb081e0d643be87ab0fb20f142cd8d5b041629f400c896c878b1a8434f850709ea15741d383c51661103e03f86a10d3e140c27e8319082a1e3a1d2c50709ea0c3c17e878087231a8c35283910d421a7c3518b510d2a098c589845d00121dec062817d01e2012c1eb87050ec61dfc1ab87ad0a0e13d45da840f09da0e94407c3bf1661103e02586a10d3e2c4c1eb80090d462d4422e80c502fa098c07887050ec61dfc1ac83190d2a1c0c3d587fd0c2a01fc28184fd081e1e3a3bdc6a10d3e2c4c004807f062213d417e817514e22ba44d087f718ae2ed43bd8bd88fef1a9435183908ef7056c0bc86a10d3e1a8c5a8845d0096145c1eb807f0d2a140c27e84f504c6032459f844d0bbe184c3fb87fb0ffa1fe43eb87ab0f4a1dec38184ed06b203cc20983190f1f109459c4781878a07ec350869f1662012c55d85650d421a7c59886a51576162c0378bbc8e7b1eac37144dd84160f6c04d416182ea056c538407f80fe1a8c35281610e7a13743c0878f15b214c23c7c1c500411e0603f878f02c1137603f81610d421a7c26e878f1341137601e8161001201fc28a85b50d421a7c3518b5100961a540be826308c218543fb87f90dbe137470f896c89bb1a8c0b0807f0e7a1a9400e8530871f113459f42058d4613720b0c3110a0e140c18580fb0e7a08140b0837d126e08c60598447000e256406f41618d421a7c3518b5106220c2c28180fb1342118413185b500fe145434a86150ffa1eac381817d040a0314078873d0fea203c3c0850709fa0c3c182831904620c94592838f029202bc50a896d02c2002c0218acf14fa1bf60c486c8871f012c1ea86a10d3e0c4427e8305007a02c40a28a15093a0e32118c6a10d3e1a542da807f0a2a0c44185850301f626843518b51040a03144fd84fd060a2ce419780b9071e2852102c73d0d421a7c3518b510b6a0c44185850301f62684131807f0a2a1a5423086150fee1fe43e98a9506be2afc52e833f1662012c1e7823100fe1454350869f0d2a141c27e8189152e081437e859c94bb1a7c35083110616140c07d89a10d46) (q (ReplayFast.packedGroup 6 0x61407a40f7830a03da336c6a10cd9188635186208d271a7c349461f8d46187a30ec6a30c39186e351861a82df06040b74173830205ca348c69f0d211a3e34f868e8d1b1a7c346466b8d4219aa334c6a10cd1199e350866681b3061406c47258ff21c923bec2290e92074a3b0c2f309da375c3b047578eae0bca3b1c2f30ec61d823bdc22903aa1d266e0874882cf059c043476787720d1229bc0390a6d0f1e2878d670f910f061e384f30781171e2a085c68e9f0c5c0ad473f8b5a144a39dc8190e7d1bf637e8bb082bf1a8434f815e867335f419c44e78d461a7c2fe85fb046e109c27346d98f3e1b62395ca3900da255a391c6070bd51c5654c86a30d3e2ac42f18aac8e0b1f2c3f647038f96201a37ec6e318891b966b587368dc70e9c61546e1862e0ce236dc4fd09ea02d424546c98d4a1a840258b430c522bd2363c47d0cfe1e743d5882089cf0c5c27346bf8fd61f22357cd610ecd190e5978aad0ac62caa24ec6a50d461a8424e45e5847a36422e3c6710add166e216824115ad14de0b3808c8a07200c3e344e79b52066a272c7b90a1d12765a58a790a3a2c3a22cc62d0c560062208c56112a601b4515440f951218a454943f98ace159402543d792a2258c03b893e878b01b40378a28874b143c6bc8338871f2c2c545854f16110e06512896086ff05ec05c825f01e50d5e2e38512866b085c055432986fe14041c04311857a19aa130c3dd077d08c61f284a30a1508be34e859a84131a8413885cf0c3905260c18148840b0aac32f40d981b209a400d414789de13cc1ce414588ca13441ef850a823b13b45488164822b05fc021849d027d01fe00186af02210156131846109da29ec077401b88d203da00cc055003200d403386a10d3e012c18884fd060a006c00480a1000e25b40a3817f04160f6c04e8a150db6051408d8115023a206407e8b0514e22d2438a82c50976058a00dc07f06160c1434f86a10a06006c27e842516721a8c5a882610d3e1a84188830b0a0603ec4d0807f003613f42128b39060a2e045e780b901d228545f180b10289015627e850700360e6402a415f8b5e190a0a3c01b00fe1a8434f850309fa0c2c18284251672051c05e815e828f1a8434f807f0a06006c27e842516721a8c5a8830b060a09845e740558d421a7c1878305164a079c54b86c9008e381450a401b80320c4428384fd061e0c1400d8055006a00e40a38205015e141c27e830f060a079c1ce822e840b0dd41ce832a80ab0154003415b8e46066202ac205003601fc350869f0d462d44188850306160c1402a8bcf06ea03ec4d0815b0669081600d86a10d3e0c4428184fd06160c1402a837501f626840ad8b390172285429b814882b70fe41f980b3150e179202ac20500370064033807f0d421a7c3518b510096141c281830b060a006c0ad8b3908b2015428b8519162629f41c1801d003e0024104896d134205fc1ed809d04c61b843eb870101e602ec0af40558d3e1a840ad8b390d462d4403f805518ad056e1ab815b0036006403386a10d3e1a8c5a8804b0a0e140c28b8519162629f41c18325003a00241048b25000e25b41ea817f013a1b943b187ad07e60fdc59f8b49092237d20adc01b0032019c350869f0d462d4402583110a0e140c27e8305006a00e40a38a1502f608c428b8519162629f41c1801d0012082400f896d13420f6c1318461013a1b843eb870101e602e405b8b39159e0c940c4822e82b30e74194401b80961a8434f86a316a2006c58985170462001c05a804b0d421a7c3518b511626145c5f88c070d421a7c18282fd02b1006e00c830f060a0d8400d8d811015006e05a807f0d421a7c188850309fa0c2c18280fb02b6051411a801b134108c660380190d421a7c18282fd007208c20acc28f02b10d5e03f8c570d421a7c1858305179608d4603822d159d08c61478bf102b30a1c58241298d4a1a8c6cf40518b622a1a00cc01900fe1a8434f86a316a2012c1888507061e0c2c182805112da02b405581591626145c3c28129065601640b0c235031d056603f86a10d3e1a8c5a8804b06c20dac00e812914fa146462b4051803201fc350869f0d462d4402583110a0613f4182805102b2052450a816106c20dac21281291672315c5e78b9b017a14640208acf14fa062454b41618d421a7c02881590012012c1ed801906621a8c5a886951626145c22e83570efa1eac35f87d91c350566004804b07b6082c0bf801906621a8434f86a316a200f404f86e50dc21d8c3eb87ad0efe1c040ac8b130a2e11741ab41598012006403f86a10d3e1a8c5a8804b0d2a0c4428184fd09ea0bf41b0836b084a2ce422c815902522f0462b8c1f0a32104453e84ed003e2684118826302c203c2094c6a10d3e1a8c5a8807f0a0613f42128b3900ab0c2c182826080a3006403f86a10d3e1a8c5a8850309fa0c2c1828051007a01545898129179e056c1af8425066b2ce4130c5bb02bf08d4567415b80fe1a8434f86a316a205660af813b8b623622094c6a10d3e00f402a8b1306220c2c28180fb1342023c00c807f0d462d4402584fd0a6e285405c8b39084a0d7c0ac833480ab1a7c35083110616140c07d89a100fe1a8c5a8804b001a056c5c0840f16c9014634f86a106220c2c28180fb134201fc02584fd060a052402a8a15017202dc59c8acf084a) (ReplayFast.packedGroup 6 0x1ea43278117093a02d41fd811f000d0fee1c38c410392193c08b804b0c4e18a41a386a50d461a84364832b189a178457983fb07de1754577831b183d12763fe88210096188c2ef861105d21a0c2ae85b11bb5072635086a30d4a045c5a585150bba072428985ad08b32f5c62641c98a221a8435281170c460c1417e81c905222bfa0e4c6a10d4a045c28986230a92145462085dd122a14f427e84f508b21ebc5a187c3091615542ab849d03ae0e1c1a383410b020724398449d868e12743888df90d421a8c3528b4b0096141c18782fd163602ac0fa8969033a011456e85e3173d177635086a50c460d1c351869f027616c42fd8bd115fe11645a183ef065a1d9208bc5170c460d1c28a86a30d42141c27e830505fa301c3b28c19072e0d445ba8343022e2c8418d8b3707de2d1c22c82911605045e62086230d461a842a7864f0a9a2a3c62481170c4e2c6436d83ef132a1772603cc4117fa310429e8517068e1a8c35089190f6a1e9c196840d0b7e2f725fec64f17b91c5e361871697f706d40c54bf38d461a841f985d497e3065c5f2cdab0f812f8e0d38b2497bb0bbc6244bd9989a0bbc5ebc60718912f4618282fd05212f3e1a483a48bd3181c2f446439c2e1d7a1fcc3f90d4a1a8c34f8642956b158455a455f8abe143a5e6c30b05fa093255cc7b10f4a14923d9c7b303312ace0da81a087f30fe435286a30d3e2acc2b08ab88ecb30f46158349183119d661c8c230692316a330c02d03a1183e1a487648b3b082c1ed82ab093e05ec40987d90cbe19842cc859d0c1e19d41794bcb8b061a4a178c17f0f1e1e1436186ff013a0bc40794bc789f213c4237846914a92f06250848a82e70b840b94bbd803e09cc07d4bb986ba0cb25dac0b3080d2eae2d98489016a10225d1c6070a412e6e6b28d5e973302340438b97842202ba5c5c0e7004d2e2616d824c970313c41c14b7b89ae0ef25bccbd917ae0c4a5b8c46901f52db632e8e171bbd29be0e2836b15c2062c1a0821914dd2d9611f819896c3090c0cc4b59891202d45394b5186020c1c11a4b4f848208a25a6c17101192d26159820d06252d163038524967f08fc1124b398c0e170259ac3e71bcd2cc623780f6965f08642d14b2584560632589c199034e29c2588c1c503192c3e382871e94e329c40c64b0b87d20092584c65909261d82582c3e106812c060db81a095f737343404ae984da071a571c5a7043a08640c541c3838608cc0c6433587d20cd2024c1df00912b860e2836b0a652b7e35e87cc959f0dd41964abb888e37ec1a183df15752b361ee8326957f09046c34abb868629cc1b38a7a956f16cc2048407086e29ea558c3b114712ab615b866c952f09ac30e47e187620d8c1a047498e92089a129c403084e1f82127c25305ee093a54ac1a71b612a4e213833a952309046ce4a8b83520662543c35f065505760ae878e94fb11942264a7b890212142854a7988460cba539c5b308150c7e6d2831e94e308ac1124a6f87c2168a52ec5910a451b6636c873494a30d841964a3986b60d02323c35f0681191632385110c8928ae0f781d0942b07bc6b44a1187ba0caa4fdc2430335268637980d48e331c64179497d83d6066a3c5c78b0f1d25b61af834292c3046419d4959865a0cac23184a70a15255e299852f04ea119c30e495386920cea4a8c0a100491dfe15b877e926f0d3c19d4819834e068a407c6070b85202e07480d30dee1aca403c6b70e960892401c23303660632400c22d04491fe625882bd02911fd63fa8e170cb91fde11285c30fdb1e8c3a147eb872a0cba3f0c32d068e0cea3eec225081a08ac2ec47d786960cea3eac3a306891b5636a87348f970aec33647c987460d023e3c2870ef91ef60f481a08f770a1c11381d30456075c0c747b98c0e1ede3d887e90bd516562a38dea83b716540ed85588f5b1ea441047ab8d5635dc19d425585960952208c567082101560be80548f3f05ec6dc46fd8aba1bf23cec97d1bc10dfe22d837e840b1a6410247518d461d42191c3150645185634d86148c271a6c309413d82f604f209fc17b027d19fe34b867e8d031a5c340467b8d2e19ea33ec6970cf902660bf8098863b0c5418e4321862a0c8218fc315063d184634d86108cb71a6432d4337862e0cda19dc3170675027e0bf809e813705fc04d459d8d3a1672079c17d01e503be0be80ee81e305f4078465d8d321972330c6990cc1197e34c865e8b331a742cc47558f561e7238cc7ab0e31000e3aa80028e9b1d543a646fb8eaa1bea377c7550ddd1c2e3cf870a8df31e7c37c46ed8f3e1bb236ac79f0da91b463cf86d08f171f5c3c547958ff21e523bcc7f90ef11e6640c87988f4f1f2c3f047a590061ef2366c8030d991e8e40087dc8f4320043dd450f8f6e143a276c7ad09d91e3e3d384ec8f0b1e94276475f8f4613b23aec7a109d90bce3af82f28d771d7417940038d76000a3c0c6a50d3e1612363c6990972189c24986c682c705e40b1409d82fe027219ec317067905960bc816484c3132c13043118d420c4219ac1870669006e0c2801a89bb05fc26e477f8d423712057c187015d02a60c380a8814f061c05340ad830e02b2055c1870155050e0c181428283060c0a04175830205d20b8c18102e1169635285a48b471a942d145a18d4a16822cfc6a50b3d03ee0c280fa81eb)))) (q (q (ReplayFast.packedGroup 6 0x1a8c34f801902be35746158119187a14fc0f6852f188a0d1c08f858a83b70c54272415f80a600645fc8d6f0d4a1a7c591401997f2014c62086a50d4614fc18580191856046461e85310a5e069c1a381970e421c743b98d75067601445ea853717de1ac44a58d7e80a3109c21680511899012e6c08ad88033057c6228c410a7e0c2c00c805317f20f1c61e85910096076c6fc86b0878f2fe435286a3078d0c2e5fc815f188a1a94351850709ea0ef41858c3d078f14c409481a718320c546d8430b8746310435285911bba22d41e3415f80a62fe4352869f0b160ee41d18c2b0232363c61e405397f23104187830505fa2ec40fa853f03d6014c628829118060a2445686e480a7057c6018bf9176207ac18782fd03ea141c27a830b0a22151c62283c300a6092c124873918561b8c273415f98062ec40188bf903d6310429f830f05fa07d4352869f0a0e13d41858587188a0f0c029823704961dec13c815e80a71a8c34f80531bc63132029c6a5047e1c54029856115350fee225824a87f32be407f8a0e87eb0a243bd43d39bde01921d2cdd50f090d361e385c686471ed45408224863b1da4190401980321a943508ab5155d0c6e0a6802f02261c1c06a407b8db201ea177ca47146a032c4c042818cb21d8208fc3a3074904660408d5d188214fc615811f0746046462687b10f6a35dc3d287a7064631143c0854718a20a04624864f0c0e17045f185248553069c0c64281810230ac08c8c4d188214fc6ae87b11aee35843d2811f07460a041918c450d4a1a7c2c5831b0f02151c628850f0ed235cc6ba86a30d42175420682a90032153418e82ef18310aa60f48c4d18560aa41a68bb103e62fe40cd85e706750d36620853f0d461a8428384fd006207540e886290aa20bbc1cb8b208647310404085910637012c28f82a98bc20cea140cc410d4a1a7c28885850f6231143d285910a3e012c3038671189216ac62841199856020408c85b10d461a7c54985fa8233310429f8d5d0231047e040811e83fb178414041db988a310462885490ce2193c2898c4d0b52312208fcc410a7e30ac6ae83a481fb300c058c2891b210206352869f0a0e13d41a380fd1aba076c05885470b0e16140f483bf15a602046208c2b17f214fc1a78b75152a0092058c0fd061e0bf4058850709ea0ef462283f903f20d1c28a86a50d4613f46208765185616441968b2b03fa0ccc1ce8b3b022f0fcc6c040fd81fa045c628411b8a76311208bcc410a7e16cc6dd8c4101620d1c08b8c450d4a1a8c2c887c9122635cc3d886bf0f4a1fa41a18ddd0a42109c0f481a70bd606840c98bf8822f04ec62640d984821eda058c0fd068e1a8434f811708ee047c06c80b118c6046c32240b181b2047c28b811701fa0d1c29f8c5108ee1a8434f80b10c89046e18282fd051e141c27a8341023637e41e140b184f2012c352830f06160c1417e8bf90d62073c15480b10686079c5ca844b03be313412585e315090aa66018bf90bca2f520e7c315183204ec5ec411b8d4a1a7c18782fd0772151c0fa858681b3047c1a3834101fa141c27a82a901b20f0c2c0851318a216542d7845881b303f4628811f068e0d041dc80d905522d6c0f483a3022e11dc28b86a10d3e141c27e864504f231046228b750a7e15b41a887cd18321af41958d7f039e0e745f781d702363762154c11f034a0d1c1a1844702762f320e4c03503cd03661a3811f068607240da80d90345047e351869f023e076c2d785fd0d42045c23b8645060a0aa45d58dc28553047c34f86a303b616bc2fd83f30a0e13d40ed869f0d42045c23b811f0b5e19042a383bd0a2e145435284fd061e0bf462281fd073a36045d881f90dfa07bc55541db81fa314208fc0fd0a2a047c33a8c6d0c0e0bbc634411f9aba045c23b851700961a8434f864504f2076c2d5811f0a7e313430385e31b22302a0edc6a1022e11dc34f86411856151c6268539069a145c30681171aba117428a87af0f86076c0fec34706561d920edc04b09721a541c38c4116ae31142aa81db0ab219e424982a90ec107260da8026822f045c620411f8b5616bc62e860718bd045e28b86a50d4214fc08b89150f5e1f0c2aa8515068e0e1c19586a50d422d0c3b28c1906361274599411781fa0d1c28a850709ea045c1c3832b18a21d9460c8389172a0d0c1a085b30276144c62685470c0e0f0c6248bf31b01045e07e8c510a2e0d1c28384fd022e0e5c1968bdd0d461a7c2da86070b7231342d785fb0d4a0c2c18283ef046a2b2a08bc0fd18a2145c1a385150d4a1a8c3508b1706561d941a185b302760fbc2ea845881fb1a8c3508623022e012c620853d0392189c32780fd023e2f740fe8597189107f6352850709fa0e5c47487af1b162c5c02586a30d3e10341fa83ef0bf62c542f083231841047e35286a30a0e13f427a8b41163a1b6c24581fd073903f60e48117009618a431186a50d4603f45e88afc81fb072408b804b0c4e188c27e84f5060a0bf408f80fd09160a4c364411f8a2a0d1c08b83870656012c08f8673189a04ec3b2411f98820d1c1c381c906562fbc5ab845d07a6194c34a875f023e36dc1a381171882012c0e486270ca619541fd864f0a2a1a8c3508765189216b42ea849d87de0d0a1fdc3870d4a282c195813d0712306208fcc410392194c22e869507a6) (q (ReplayFast.packedGroup 6 0x81c0ff840f15ea29d422c8b2f1bce14a4295857b15ee2b945758461001a0f64036878f05e21b0c097809883fb060c4f984ff0606188c3358af9093e0aac0c08a49098e0b440c28997030e257434b81770a120c3422882f30ec6208c3ff86830bbe1c6457a8de70a2a07f457b852715ca0f6422f876083fb060c4f984ff0606188c3358af9093e18940c08a49098e06144cb818712ba235c34b81770bc2118457887a90c2a0f641e8864f15ca07f4575833f18611c660bb87630fb606144cb818712ba141418483db15561d8428a84610c3e2bda228c1811492131c1688185132e061c4ae86970a0a0c240bb825f04ae098c12d8a7515a22bdc56086bb15ea0f6c38c861f1666177c2f98aed0d062bc422887ac8e331454296822f15ca1f6422f87a88d77142418685291bcd18b627f83030c4619ac0c081830eb2139c5a489f315f20aac52484c705a2061c4ae86970a120c342ae85a315ea158c10583db08b206144cb818712ba06045248177061a0bec0fb81f900ce0594568819d14ea002c12f8629813a1b0c35d4165818e095c38c816489cf06040c1862d0c52139a5a4c1810306189c24ec49d149d287e5918a1e92c30c5c1a48960968f09bc5a1c46f01f52d063478b3b8b2a1a4a06dc0db166f13540b84b3384e21744310402f805e000a595c03300052c8e1a183df068901ee03d81d49643128c1ce4b1d86c20d0a58dc4db0d1d2656251832d07ca265258cc41b06592c5e29d87ae962b12b43334b0386be14ca57fc50909fe0e5c0c3818300bd0fee184818105f6061406e83fb01bd16163428584930b06040c289850196297a57ec1870302021a579c031175d2bbe015818105f62b9c0c183030e6302d409d8730942706040c280b314252b9e0198bea95bb16c43014ad9805a2e4a56ac6ff16792b4e155865c863b0c743a54acb8d6a08a2111c0b704452aee1a8834916dd2ade136826503452ad618a86b686d70dac1a04aaf97ee090c5e94aab84160f6c11746c584c6118407886c501392a9e03582cd02c92a96133820f033a071a551c2630c212a6e18a8d22952b11ac2318342952713bc27d83c283c7078c0f28296951f0b7c26985f90d25261e1d983b7130e0c4c1ae8342930f0cfc4c3832b094e0cb2542c3450b12162c2a386a08b4b25cc58285a48b4f169c5828de694f7119c30d4a5d836a2c040c68bfb14b7068c16d82650031287e1c28342943712943354a0188e211b4196464b8c8a192c2d5866c9393135c4cec2df0d1d16362c2858d0426379a4cac4c906261194231832c930f0514268832d08c60c4a3e6c4c90f99190e321865c92f3063c136818a92e70fac2d24969836a0aca4acc1f303490ace0c582b303190e7e0db81a287370e7c27d839a9297135c5e5401781d2005a4a2c40d0bb124be2398bbc924f1b6c06947cd88ca08c23e4c149024d1ede26a817487830b7426c83c1078605d41ef80db06851e0620a83208ecb06dc29a4751867e0efa39cc187030a06d401047318522048a38ac187030206144ce892700da261a040c31701011c1e38383e10b4a0ef41e0821f09b20212383c3e10af6084c2d246fd87d6167a372c4d502dd1b8e06a833d0db71bec3ba40b18a8a02c236cc6850bf51b5611e87b28d930ae46f746b188ce187a275c4e309d213ac31482c716d91a9605984490b62101a351c2750ea1097612e85b90c211a8626982df0bf21a3a330c53f0cc11a7e15d866a8d2b11d413b80fa8cf319e40218047128919e64e48045125d19d60d4852517ca0662329c46508e60382320c47501ed183628985758aea168a2fec5a30bc719ac2a385dd9bd619b22e4c44b068917060ef80490daa19822c0c4750c4115b62e482b70a26151c33545618946129c204401980322d222acc0191575155600c89588a17006455b4507803229ea118c0190461051600c814489fb00645c744f580322a9a189c0190a150a5e00c8312852b0a5417a829689cf0fe4535449d820227e222ccaa3154a189c55043c78ed21f8a187c1b503450c2e26382d11bd90c16168868085fb131c168876083b708b419141cf8f621e9452e4197936e031c4bc415f935603244b9415b9402296c07f8ae6827702d424481248253269450f81071435046e050802282330a340ea40fd85421d82040c42d0486056a028c23d0449006600c8051023204a2028c13b01fa31140288c3d0102310408d801918061ed43d78a810f4229740d381a3046e29c209dc0fd188a31040288c3d0b221a9435181cf122503f600c80fd02532b5461e40fd8d4a1a7c09485870a8e31440af8019034a08dc620853f01f904a662080190a7e07a40f98bb10062014461e813b1b763144094815f98821a8c3508315039e24645fe8c188277014409d8c4d0b6630f462086a30d420c1417e8c510b5a312460182910c0e193c1448b028253139435e81d50512300a029c5af1b75014656a80188097181c2c889128033006418782fd03ee012c00c805307720d1421387810a7207a45fc8d9b189a37ec5ea824303361c7c6b08dab0e0a1ec402885eb039e30f2028c04b0252076c60c404b803207a40298bf90d4a1a8c27e84f5061e0bf4615811903ee30f4298852f1b1e069c1a383a3032e1e0439085110a8e1dcc19d842700a22f54059840b0096122c08fc03902cd00665fc8c410d4a) (ReplayFast.packedGroup 6 0x13fc1798713022a056c0848d7b14c5042628484ff093204fc01e839c81330e940c3818102ee060c18184ff137224d41628099141e19b42da81090b9e17344ef8a070536096c05d845b16aa09144e286bb1416082c6e542458016081c56a80f2821313fc18181830132283c33681811372042416283a50a120c34506826308c209146f38a0b04fe0bbc14e829b04f6273c4ef8189138a146460242ef8306061c49a83db04161184131869b0b6a13dc0bb82fb0ec61d5c17987ff0fb629dc39d873d0c2a2a8c28b85190bbe27f4349855d0b320bbc0c18187126a06044dc85050a1213142608155140a282404e833f00120e0a177c53f030621bc272853f09ee0bec2ef86930aba060c0c38935041606044dc8dab0d7a0bbc4ed81d11296077c502806d09b90bbe553806b16c207c213fc183030e24d418685090132283c1d28a0d04c611841228de71416082c34d84ff060619b42da818113720b1404b81770eb2131c13e876310461ffc34086150b2230fa122c183141a1a6c27f83030cd619b42da818113720b140c3893502ee142418685150b2a18542d187ff1416082c3b1829d0536273c70e89de840713dc17d863313a62d0204cc181030626e41628187126a0e94284864d05420264506826308c20914322827f0a2a0bbc10181ff0416273c4ed8a0b0af22cba177c46104c61a640c1830902ee0c0c3b187ff0c2a16d42dc823513bd09fe326826308c2091432286990306061c49a84f702ee142418682fb1bce282c10583db0ec60bcc3ff873d15b609fc3098db50bbe1574349427f902a060c18685091bce282c04b818109fe145c4fe827f0cb6197c2db849b140e35ec0ad427f83060c342848de71416145c4fe8815030e24d41ed846104c61a6443781811372025c0bb854d0a96056c13f865d09da16dc2dc815502a2139426e80ef0dde366213fc1830a1213fc24b8d7b140d091634c8183030e24d40c089b9012e13dc0bb8509061a0bec63082450d1e1d64263827f0a2a379c505820b0b222bea13fc181030626e42638699030e24d40bb827f1416082c1ed87630ec21ffc32b861484ff06040c189b9098e1a640c3893502ee142418685a30aba1a0440e8821104637543b1861503fe195c4ed87a90af60f4450242458d32060c0c38935012e06040bb85090bbe091428a86130fe61ffc40b8763040607fc10589cf13b6282c59785790aba19f43ac42458bbe025c63086990306061c49a81770a120c346f38c591416082c28c854f0ec627144e787ff04ba06244ef409985421a643268181030626e41628187126a0e9404b8505061205dc284830d013219143ac8c61048a379c30f862118b2282c2ef85b50b22082c33e881b1046385c3b1865d04b6125c4ef85d1140d091604b8183030e24d40fe8b85001a002c4fe852d138907f60c3818503fa14b401041fd830e06140e2802881e300a40058b848133193428284f706120bec04c86930d1e18742a385ab0c91026615086990302060c4dc82c5030e24d41d2809702ee142418681850bbe17c42f789e501c6031c12b8be70d0a168c505820b050e1d5c3a98244812f13dc17d862301321a3c0fe85f10bde025c1468181030a038c27f83030c4619ac0c38177030614241868a4912ba2be44f9899715e22b4434c849f0556033422b84c104ae0b245ed864f17c2185c6f38af504160f6c3b040978c4613dc17d868f0bbe1a4427f83030cd606040bb818508f211ec13f82ed093a1a6404b810108a20bbc52384570f0a1e5421940978d3206040c280e3030e05dc0c189ad125a27844f880c704ae0b2422b843317b61e5c3c986551c121d5c3ae809701e109fe0c081830c4907f604c84ff0606188c3358181030607f413f8625821a041c31589be84ff188c27b82fb0d1e177c34881870306139c13f862508a2040449683db07a227d42bb89ec8c4b0bb4230826309fe0c0c311866b093a1a6423d8479030e05dc0c18509061a0bc43d485150ffa379c30886510ec21164080892d041627d222cc187030224ec1058a4a84ff13fc18186230cd6127417684f705f61a442ae868f0bbe116413f44e78302060c526810113ed12760c08183093911660c3818308a20404166892d13aa0f6c2bc89f488a3061c0c0893b07b60f44525857714850bb60c08183030a25d4080898084ff0bac17482ed08f611e40c0817703061424186846105e21ea428a87fd0fb2379c308864f0b32292c08089f483fb188c27b82fb01321a442ae868f0bbe13fc181866b030e06040bb8509061a06140fe8de709ce09fc524895d15f2265c57b8af50d320aac131846104160f6c22886c11c121d8c0a9814f050b137409780ee84ff061c0c0817704fe0a141d280ff14d229ac4a0845914cd139e0c38177030606144f98a0f141a24d44bd8a0b04fe0a1422cc69904c6118410583db0ec611463ff87db0c22193c2cc41fd8c4613dc17d80990d1e177c34884ff060619ac28a828d03f9103e07f849f14d50e960c08183030a262407f897a85e31a6c1318461074a184a0fec55d030e06040bb8183030a29244ae8af913e6265c57b8699093e098c23086130ff61ff451e8aab15ea15dc57584c507a21ea204cc4ff0606188c3358187030205dc0c18509061a06143ac869709ce2d24524895d15f227cc4cb84c7093e18b40fe82030416))) (q (ReplayFast.packedGroup 6 0x5462ae81870306040449689d500d60f6c105869d10ce042c25d82ed02ee11840a887a90eba1d043ec8a7703e208bc5538519018e1eca0a8c183060613fc24989f902a619aa09bc0550202060c04c84f705f604da04ec09900aa040427b818305f6027409bc6930d22177c09b84e702a2124c4fc81538c6603fa0a8c05505da118413181870306040449683db04161a7404c84bb02ee0c0c27f82f10ec21ea428c87fd138618442da866d093a271c152818913b904de27b82fb0d26061c0c18101125a0f6c105869d09760bb4184818102ee0c0c27f830d030a0a0c0ad89e101c627c4063825717b6115c5ef859116f2185c3368be11612127204ec1870306040449683db0d3a12ec17681770aba15fc2c189ed00da03fc04e84e70506056c4f089f1018e115c08e409d88c2027207fc183060613fc249848f13f227bc079c3570cd902760c38183125a0f6c105869d0a0a05dc28487a90eba13b43ec87870d8208bc1d7809d0a2a145c1988009070627a204cc18703060154080892d10ce042c176809703020bac1688153029e0b34164875913aa2784084828313ea139c1ed86c500161adc4e18721033a065418f8bff0d0a106202ac18103060264524805515ea03cc16882cd0eb2042455040f3830602644f9818114921424186805515ea168c07783f90556127c2ae8185132e03cc57b846104c603fc0c3895d012e05dc09b8759098e1a0441088230f521d8c1e881ff15d615ec55041378a120c342d1818712ba06045248177021215dc5508aeb03fe13141e88760826b131c18241318fea1852077c30309fe178a02ac1850132265c0798af708c2098c07f818313e6061c4ae8181149205dc18184ff04160f6c02a83f90cd619b409b80ef05460a9c098813515822a24586800b031229d209bc1811492060c16882030eb103be0a883db04161d841798133026e1cf456d84dd029a03ba0a8c20b02a10156105846104c60aac02a815182ae05540a882f30e7a2b6c14240558556127c1ed820b08c2098c3b084ed02a6053c36084dd025e0152079c0ff013206144cb818313e6061c4ae81811492025c282830902ee0c0c27f820901e6097c12b825b14ea2b4456086bb05062bd43ac83db098e0784336861d0d460fe42ef8ae5093e117c18541e1830a265c0c189f3030229240bb85b50ba2173c57683f90932116c32140ff81320604524809703060c0c27f86970d322d743ac83f90c661772079c099048a08240798185132e060c4f9818712ba060452480970a0a0c240bb82f31bbe2cf456d8e170e4a078453a800b06fe2bb407f86210a2a06ba0f0c099048a0824079818712ba025c35d81e107b62bd2122c1811492060c16882c90eb20a0c5684209830602644f9818114920c0c27f82a305562b0421983f883c306144cb818313e6061c4ae8181149214140bb82f31bbe2b6c70b810315ca1a8c07f8aed0932116c05c876102a203ba081cadb0e7a117c13f40ff8b6a17341fc849f0cb903ce0c3895d040e082c53a86bb15e9026604b8187030205dc0c183a5013203fc14f894101e6137c27484e308b6115c22f846114c6299452b8a690206056c3ac81e104121d8c103820b14320a7453342098a0a060412f825b143228cc2e886a283c3141418481811046205433f85df0c3a16d42e682ee82b7141427b830905f617bc09fcb410c39040e0c0818305820b1c51d82830eb103ce0c0809901fe061c4a0829f074a025c0bb818302062864005820704be04fc3ac820914ce1a741ed815b058228ec1418a690a3203cc04f86df0e4a0e42079c25f040e002c09780f30e0207841c8415b84be081c00582f3048a1cf40ad4209830e06044a081770a120c342d18577021229840458a2907a20f141618b530c5104fe1d2825f030e060407f8941040e002c14f81770a120c3434b82c7048a1d8c179812f10461cf404f84e107b61a04533855d0b45040e0c0809901fe061c4a083a5012e05dc0c1830309fe04fc08182e904ae098c12d8a3b14d228cc35d8a6707b60a0c3ac82090bbe17cc53284bf0cfe20843d4840f0867173c33642098302060c07f82830eb2061c4a083db053e141418481770412187c54b840f14d6191428a85b518d619744088813147a1ea433b8aaa8507141427b82fb0be22d0454b41038506040a20cc30905f6092a18fc30d05f607da084c509061a15e42d14103813203fc09f81870302250404b817703060c0c28484ff061a040c0ff820b1452299c2ba85a3053a15742bd857914ae29843ac864b07b2130c3358681081e1eb2081c09901fe04fc0c3818112820a7c1d280970a0a05dc3b18b3d05e6205437f873d04fe295c0848a33020629a435185b50b9e103c177c65d14d5040e04c80ff0302042451983a5030e25040bb813f053e2cf437f82f30e7a09fc52b829d14ce1c4c3b18791102a222c081830309fe0bbc33685b50ba6298c24c8114821305dc04c80ff027e0a7c59e86ff074a02dc08480f2822b02e408a831f08310bbe04c829f01fe025c0c08183081e29ac102865d0b72153c519818902510a76284830d0a56379a13fc00d07b209ee079815b825e027a09fc1810d3a1a6c53386bb14d104260c0809901fe0c0c28484ff061a042434e869914ce17f453541098132060407f83a5030e25040068a57016e0a7c0bb81830a12) (q (ReplayFast.packedGroup 6 0x24a40c2896f012e05dc27083d107b226cc4d780b70af603c43ac89a7137a0b1c0ff826315f5026602a8097030e06040bb81830606142427f830d05da02644d6893b026a0274273826301fe13841ed83d11496290c2d180b70af617f42ae87591446127416781ff05562bea07fc05505da0274273846104c604d40c08183013226b424a81871276025c0bb8509061a03fc3ac84b90f5213b441086c11c12040c2d1855d0d020bac13f8131147e002c14e8a1682070154176809d09ce11840bb8181030602644d68495026a03fc3ac84b90f521f644098821020a061c49d887f012e0c0c27f8a4b0d6e0424081855d026e1a0433d866b05ce181c32e849c8213157c55541038302061c04c893b00aa0bb40c189ad013a139c2308135092a05dc07f87590972292c3d4810510fe025c18184ff020619ac6c1864a820706040c18759093a19142ce859118cd03fe02a82ed013a139c2308263026a06040c18099135a041424a887f012e13dc0bb83030a1213fc18682fb02061ea43fe881301fe168c3498a4b0bbe18442da866d093a08142a586b881ff04d402a82ed013a139c2308181030602644d6849502ee040c2768e090d821ea43fe8263030e24ec284830d027e290c07f8de7021214540778a230c2a12740ff806f0b6e09fc04d8a45022a28fa07fc181013204fc521855d026a0154176809d09ce11840c189ad092a05dc08184ed1c121b043ae878704c6061c49d85050a12116407f827f026228fc004838306620ea209fc55d026a0154176809d09ce11840c08183013226b424a8177020613b43d487d904c604140c3893b10fe0c2418680b70b06292c22c80ff045e146450b81310012071c35b81a50e9608dc1148c0082633824360827a8207015404e84e70302026427b82fb096a12dc5238a43016e292c08181310afa04fc079868f0bea144a079c68501e504fe0c0833f147e145c61d40f38a0a13dc18184ff089a16cc059864901e61022098c4f705f6042e34984f70a1211141de41038132060402a84b7148602dc22c84b5148e0bb404e84e708c2098c0c3893b030626b427b850905f6145407f86930bbe184c3fe8103147e0cfc5bd40ff8a2a026422c818114960154176809d09ce11841318183135a12540c3893b012e15740778aab093a1f643e882ab0e7a385c09882050b6e16e42a6854f148a28bc52080ff025102de284830d0aee168a04ec1350302026402a8183021602dc04e84b50972291c0ad8758826b060404c809703060c0c27f86970d322d743ac8a4f040619b205bc1810132060c4d6805505da1414184845b08ae117c5228a47147e056c3ac80f108b2045409a861f0c422ccc2f985cd145e28d424e82a5016e096c165879e826b03c422c81811496042c0c3893b061a0bec28a852d142e002c12f809f0dbe1cf439287d9035a08bc0c8855d0ac607dc51141158302061c49d8183135a142427f803d0086267c52040f18a120c34078410b8302061c49d8509061a0f6c1ec8a4b147e03c62938de6813b01540c08183013226b424a818712760bb40bb8509061a1ea43af84ed10261ca46db8dd10d82382404e8a4b1bce1aec2938a17147e081c12f827e813b01540c08183013226b40828495030e24ec17680970a0a0c24181850909fe163c105809d0b6a19b4310849d0a2a08142a6854f148204a40788a4501fe28bc12d85cb04fe00f44cf8a3e81ff06040c3893b01fe00f404f800b0312285a07fc50909fe0e840c483250a6503c60c08187127616f45178189142e002c12f81ae813b06040c3893b030626b443f830309fe2b4c527866d0b9a173c5228a2f04b60a8c13f8114813301541768183060613fc08080990cda027427385cd0b9e27bc4ee80bb1791027627f83030132027433685b50306015408080f113ea06043ac869709760bb4284826308c204fc61d851713d203fc0c18055020203c44fa84bb030202743ac8697030e24b41ed84ff06060264335864b05da118429c88670216025c0bb87a91042139409a86bd0ac6075209fc605030e060c49689f507b605dc28484ff0a2a14bc30a87fd0f5203fe248848f13d635ec4f7409981fe061c0c18055020224b407889f507b6082c0c0809d0eb21a5c04c84bb05da025c0bb849d0c8a124c6308c670b22316409f84e704c611843b087a90cb21ff430a413f830e060c49681fd170a003400589e90a5a270a07fc18703060154080892d01e227d41ed820b030202743ac8697013212ec17680970a0a0c240bb830309fe1574340881f104228f41178515026e19ac24e84930f52118427380ff0c4104de18184ff0a8e192a07fc5b51036385c41081770306124c32e87a9054a116c4ee85d113dd03c60c08183013a1d6434b8099030e0154080892d09760bb404b8509061a06142d18de70aba14540778681093a191440e88211046124c6308dd501fe139c35d852701e2270a07fc187030624b40bb826308c218543d4865907a21d8c4f681ff0af6275204ec099030e060c02a8101125a12ec04b8505061206040bb8509061a02744fa85a3021215dc2b880ef13aa27b404580ff093a07fc03583d1176e2f1434c86850b2a2f0c30e8bbf09ce18243058280813b02640c1805502020bb404b850509ee0c240c082fb030a027409b815109ce0a0c0ad89e101c6031c5f38685027d) (ReplayFast.packedGroup 6 0x1d0a12ec7a304b9086610c8de68227044c385874a858708b416142a7882a0a9a028c22d00a10e962c881a917e2148a1d0c7a10a490a9e11682a6872300c435c437f834e2e2a1b3c53d13350d6667882871a25099e0d2826703410d5e4d08744866f0a1c0e9431f8a7e1ec218ec24114050c46145853d1b250c2e11680c0860b0d2c3c042fd88d203d2094c0a102510bce1a586e08253046c094802485e3028417784cf010d0bbe00280a11b0a021c176c2e102e10bae59584e485d3017403084af1bdd0b9e2658bc085ab09c431042098306061c02e417982f20822169c3e9072d0b46327862e859f279c39142cd85a60a5a165c36500450a9616982a4858f0a3c6e182a4855f0abc6f742c3850e089a153c31d044d0a9616a81a4837706ec0d142a38ed60c82150cabd145a03244c7429f853e28c4063899081ef09a407b429f819a032c4bf429d80be0ae40304285880e0a14205417585c205d214dc21101590a162508424850710dc1b3834285030b8c348427f894a199a13ec7ed0b8909ee0df802684eb09d43104263886e0d0a12fc367087a0d0a12ec6050b85096e1218199161e1c8a12ac44b068509163578320845f160c301420b80661eea104c69705f905960be8164840f1a5c12a407b806201ea102c2130c1900b601685c0839f14ec0e74049805a012208ac3dd0229080e18b800283ff151c2c241fd86e22c620f8c0b31ad907860ef8660835f16bc6de41ad8b5e1b6206dc2dd01b506562368b3283230b9458d4157862e2a6a0aac73914b9054e23886a282a309dc2c0413f84ee190209bc4ad0d3d04d6258831082630d44190412984e603da08ac3df0655043e211832c821710b419d410984de08d2082c201045d040e10782db033a07d207fc4cd0d2103ce2d88445081503c633885ec81df1e6438640b7892618ac23f409f838a062a04ec6170a610266281856a80ab06040c1812700aa2faa04bc1e9010901562828309030e06040bb8183060613fc0c2809700aa0264086810712de24a404e89bb0d3a082c1ed80b7013e15740778759026e0b1c3358681137e206c40f881709260a8470b8a3d0eba197411784610b6a145431089bc81df027c2ae80b70306015404c810d030e06040838929013a26ec1ed869d02ee0c0c27f80f301de2aac3ec87a90926123c4df89b50cd619b4319835681df015404c810d020e03cc04f80b70306061c0c08929013a26ec1ed869d021e025c282830902ee0c0c27f851501de177c342866b18c226fc24982a10a9e1d7c3c281291c2e375432e85b50c4226f428c825d134606244d440ef81e613dc17d868f0a8e060c0c3818112520f6c34e886102ee0c0c27f86b71bd619b44df84930542143c3af854b1c2e197a04fc0b70306015404c810d030e06040838929013a26ec1ed820b0d3a06144b780970606142427f80ef0cda26fc24982a1013e1d6432282c718c215344d880f108b6117c4da8d7b135d03c60c08185030625bc28281770eba1d8440b825704c619fc4d589bd0bbe2a5a04fc18300aa02640868181020e03c44d484ff060619b44df82a1092602dc0c38929013a26ec1ed820b0d3a06144b7809702ee1424079875f0f1e385c361865f0a9a153c4d88129073a00f40c4809f0016268a078c099030201540868107030613fc181866d137e0a8424980b7030e24a404e89bb07b6082c34e818512de13dc0bb82fb04b603c434985df01e61e143b08dd5058209744d58283137903ce0c18181030a25bc22b8461136e056c4de40f180aa02640868181030a060c083896f04b613fc181866d137e0a8424980b7030e24a404e89bb04161a7404b81770eb20b1c179875508f903be05b818300aa026408681870302041c494809d13760f6c105869d030a25bc04b81770b6a03bc4df84930542197440987a908b6115c23089b5136e26f42e8815b13521d6412d84ea81df02dc0c18055013204340c38181020e24a404e89bb07b6082c34e818512de05dc18184ff0cd616ac07785cf0ba626f44da851304c6118424786330f521d64163827d05e503be27f8303016e060c02a8099021a061c0c08107125202744dd820b0d3a06144b7809702ee142418682fb13520a6c12d80ef0eb20b1c17987630e7a208c3408563134e07e403384dd007a0e740f389b1008a04a2077c4ff060619ac2d586330a2502de02a8099021a060c0c0810709ee0bec25a84b9096e26dc3ac89b30216060c02a8099020e04340c0830309fe02dc150829b137e26a42b6866c816f026402a810d020e06040c184b90eb212dc4d98583134e0b0c2be855d030a25bc25a89b702b626f41318187125202744dd83db04162184087809702ee36d428b89af067e03cc61b8d7d066d027602a8099020e04340c081830a120c342d1809d097212dc3ac85771365027602a8099021a041c05b809d0302060c284830d0b46379c07789bf0542124c34c8515030e24a40c2896f012e141418481770f521e1440987290ef219742da80f1135e00341ac831901fe26f435d861d00522e14342864481ff16d40c081830a0a13fc2db8425136903c60c081830a120c346f38515030e24a40c2896f01e20a744de89a30016081c1c840b7830206140c1896f08be11844d780f11379027604c818100aa043408381830a120c342d180ef137e0a8434c855d030e))))) (q (q (q (ReplayFast.packedGroup 6 0x38c39786bd95de1a8a071c181030a35dc6b0833d0336109c07146af84a219840eb8af3175e2fdc0f58dad0d47197461f469f8302060c4ec806b1365094634882930b6636ec1288c42852713dc18184ff05f60a4a34bca99129a01b4510469186060c34340803703cd1a0e181830d03cd1a060c0818306060bec398441197522eb45d384e317490946181830d0822072412842938526122c02a425184a22eba208c251061a0bec2ae81f7030e06040428bae84a313dc284855d00ce0f0c24a85090aba284c59782fb09ee157434981ef0a12019c1e1830d03ee0c240c0818504a210444c68a271532031c5e9441186120bec1288187030210446258aaf153919fe0a6867d8302261451b467b8a8628aa33bc021037e0dea334cbc9002e2f4a330c317184d0e060c381810701197e02a830305f60a4232ec53f03a1196e55d8b77069630b21c0ca250702253c03b893c8703061c0c083808cb313dc0c381810a12021404381f3077919561478054878f04c41e3880e8ca30d841af81c68c9709cc00d461f88de03d20e0ca010c3d05060e08141013d19063d387be8c5f068c10781a481ef11bc07b462d843602ba315c1890bb518a623184a90625189601b848a8b2f0adc33444ab8b2e08d215cc4ab0d91015e1f48057095e0e7210bc1a10491050610b8020809f0ae4027814082930ad40a44615884217f2309c269158518460d4834f01010b3613282cc866f0a1c3a48336854314fc0ea429f853e0a82307c4a1099a0c4a306c23d0fed182e251848a82cb01b40b24609895637ba2fec5ad081117d611287451aee042a2f9c4710c350aa61548a6e8be316b421184068bcb128423184c9062512fe25f832c85bb038416e824a897f0cbc3e6840885930d8c582852e82cb0b240b24207897e081a19cc317067108161f58204805b14fc016457f932a0cba270c5450afd04662a28118894b07b42a1876e83971ae425281cb09c115ce0c7857303150d5e12083568bc708742d342bb842a0aec0f345dd95161abc09845d18a7213922e7c2410f8d17361f5846506f9172e0df81a28b872a046d585948b83069c3a7435786ae2d3a2cec5db0baa08ac302822513ce17aa110c3470c0a14d20e7c22b0442073a2cac23d1625078e0c6818f0366078a2c2c3e70b0708742d1454b8a7e152a2c0c5a90c2e1752168c53d05a113a65408703044e13a4317457f80661c9a151c203054515e629c85128aef086c056457589a61a322b9c22b034e365a2b6c2e50d2515ae6d188008ad303a4069455f836e062a2a5c5451a95149e0f781d48a470a24113411980660462275c54709d9038e11b80e289bf180c2be834487231ce41c844c78b52185c2ec4459868e005a20cc6170bf50fe60db80db034606340c582b305f614241848235165e0274126420b8e96082a1c8c969156606d45fd81a3031a083416d8ab7052d00be29f802e85530dac2b98ae081b72c040db818d14b6062a017c4c7016a33b4263802f01b5073e154819881b702d40028319062a103c1fc807f01b6339a00ccab70031036e0db8418805f14fc017407f8e360e42017c07f016a32ec26f80b5039e332406d831509ca00bc65141cf862a35cc35f87af0f4202cc2c88459039e06340d181a1156e2e220e7c315034e06d40e7835118e1137e059831509bd139e16c869289bf13946d58cb9197e0e4465e4433877207cc5428958883306340c582b30346068455b820d03ce0b6c57f81e2872308f41918be303310d9e2ed85d5054f09c4358407f80fe10cc03f84c70a7214f428985b31a4101fe05a807f054e14e429e83118a2616cc68042a7854e01fc2738315016a10641fc84df0482076c67e859505d702c468042a7888a01fc27380b508321d9c1c88ca680ff139c18a82eb00fe0a9c289853909d50a9e05983150b6616b46728ce1045a0c4203fc0b5062a0a9c29c8a91062a14e46a782870bca343c06d807f196d0a9e28985b307fe16b429f8343068e0c54153824106ce076c6aa42a79aae354c14582a685d716c428983150a720baa274c64d09d1139e2738433062a14ec17544ed8b66144a273c53b0b220c5458b87a11ae61afc22c8d8b09ce148c276852704820fe2293c3150a7613943a68b170f861e842c880b510020c8c115818f031a075c0d385570a42193430285d719f9148e2c88315162e14ec6b986bf0f42116426f84ed862a14ec275c4e50e9a1af410544e98456176a273c53b0b660ffc2d68343068a0d1c1d183210ad210546a986711aa911662d8844508b1138e143823d03da2e6a270c23d1505137e05a8cfe89bb1d0c3d1880e898f0c5417544c1855a08d225cc1e91ae112d605c80ce894b08f4565449d8686054c2ff42238a86351203fc14d00621acc37b86b70e961cd414381d500fe07a40d282370446033a1c8c53f0721126e29d8ddc818303a4060449986a2005a24bc0a105d112562228344891f0edc1d9831288ff13540434113822608a223dc3b506890d362a0834c88b30d0c22c834488f30a2411440db800a1d9c0f989590772036c04643a98f160ea216bc2d7166d11661a383a30a3e15a4302866f0bf50e4618a839088a309ac310443d85ae05c2219c0b519d910963bc8782883302d467d440f816a33da1fcc0b50166334219bc033066d0f4618b860e878b08b411343af8dce) (q (ReplayFast.packedGroup 6 0x334064899280f3003403c40498a1213fc1cb80488247081c04b8043008f011c4904097830e060c0c2820712e2011448f4049982a048c04b8049071230fa04bc03d15b101260ec809700922fac0c08183007204ea0e5c1dd0395081e0c18185040e25da024cbaf010a0c546c68d750d4e1b4c61f81df0cba012403581ca840f061c0c2898b0082248a0eec1870302060c0ee89b1008224fa0eec1870302060c023804512510766091808503062f2461f812f0712077c4e541cb830e06040c18a1d134a010c49c4177829a21fa0adc1870306258c546804113fd048e0c38183010a01945c9409786060bec148805509ee06040c184ff012e0a4c09180dd0c4a2e4c6008085189e056c5d7854505120e3c02a8aef08ee13dc0bb85090d6e1cd43a5880903a6075423c8b4f044e18c40ec81dd03d207bc10381cb0496312c22283be87f7109c4b043d7810a0c3417d854703f200d4104438f80762f4a1bdc387065d0cc60428dd88497061c0c08a9f148e01ac4ad41f3830e060434b41cd9266252402389648397061c0c08183071e0f5c0e58a7f0082275a0e5c06b00de29620e4c65f0e6d00ee600803b0b35037601c86808077142428281cd142600ec1bd80dd0cb6072206ec187030a008a01dc1cb016613dc184818109fe0bec0c2803b01be0374224824b000e1894341855e807700ec0598309030e060417d818501ba008406f81bf0d5d00ee0e68a130166141418481810a120c3417d818506fa0cc41fd86a501ba092c003803b160206740f985a30a6500ee0e5848900750fee0e580b3030206142be4331830e060c28484ff072e021403241cb86060bec02a828f030a06040598183024a037c1fd83f100aa0c0c17d8291030e284c0e6830901ba1124125860d004608dc2138039005609e428985470396284c198460d8a0a061c28481850cee0df22bec3ef01bd0cc61d3833089bf0c5c3d543fb86060bec02a8dff081107360e6834703930c5c0598181030a2bbc001877503920cea0e5cbc3062e1adc00187ef0eea17ac19d86050eca072a0e6c0b3163e06040c280dd046e0c5c0e64331884e08a43568744839b00ac19684231792311c35a880083972d8c1a78bb28393109c06f415b862a3052071c1c900a613fc18185b10cd61424042818703060a4c6ec839d0a2600e40c5818f0056001427b8181061a0bec0c2829100aa072c0fa81cd0cc20efc0ad80df01c5056e184830307de12ac0ad86bb0b15038e18482fb0492069c11584070c0617fc20685710c0a065430b809f0a5a0cac071833107f6137c5d48ba50daa2eb226fc18703020e3c04883d687f72da45b58b670c1a2dfa1c7c18703020e3c1fd84df008e24e403b894289bf061c0c08183125601dc49443fb8302060c022806d008626921c7c38100861a7a1c0c1870306251c023893086630c24181830d05f62d7c5c8834b1719038e1c080e2839b0c2417d83fb088a092426f41cb97f606dc0e58445068a101c2be81950bf5072e1868509036e379c27f839d0a0a13dc0c38183077e0e0c195865b01c6072c33c8b928397061c0c0895f14a601b458340e3830e060c5c38bb70cf20e3a04bc005012d021604281cb0b62038c0e4c053012d021604287390396073427b8509077a072418682fb03f22c042d88af30cc2075c2898539175e285461a8b7d066231520e4c18703020c0c18681c9010d073660081cd04f20a241438055189e12245f541cd980202140e585b103ae07340f481a5046e144c29c8445068a1964573877c839b072c34881cd088a1f5232cc4f70a1237e434080e3078507360e581d715ce0a4c0e684450e5e1cd461f8503156a30544b680531876126c62141cb839619641498039012d19660e58303061a072432c46a3930603344cc46598b6602140e5830903020c0c17d81850d0219641478a130d460154289824d07fa0fdc31b81a30c5606245e9829f18022f241168c468d470c0c1868d8103cd19fe5b980e9179119a627b8509077e06041d3871515ae031c52f41cb83962c7c0e58097010a0c2418682fb049a069427581f8833f06dc0cf41cb810a0c2417d81cb0cd209340d24669810a072c5808739175e2dcc61d83310b37284c61341cb8b36072c6138a1317a5166e0e58bd3000a06040c280dd01be08dc625842703d22bcc04281d70b361cbc351459b9aee1fa42f586050e720cec5b98347069e1d9461d43318a0a13dc2848331069e0efc1c1838083970c2417d80c5049a30046258af3010a1ce40c282410396109c5b98bc901d2212c40541cb8482021439c8af30396031439c8185184e2dcc1a181a3068e069c5e4866901d21b3442586aa8397031428284f7030e06042848331077e11340e5859b18960904216872a8b37141406284f7066211340c381850cfa19fc2cd8b8317ea00dc5ce8091124a031c4aa41cb862e2d8c5e18241085a202c5d04085810a072c5fb4085810a0014184818105f6061406e80df0d5f112412541cb83962f4a128c23d04863032071c0e30a25072e04282510cc200ac0e58c008ceb181c33a465b8cb630521d3cc27074e310a32fcd6312f9038e27b830309fe0c342a381e70c4a197a04bc6810525021635781870302025c3578251184e2fdc0428bd301c61cbc6b0819b047a3002071c1d70d7902160eb81870302021457e81e90746) (ReplayFast.packedGroup 6 0x8be0d2822f0689190620e84390805098e1ae826282b313e4234811b02b114ee372816f09b20d1204cc53b013118ee1ca83268c6f2c741ae80f48413053410442c3846e201a0fac2c3050e07d215cc2b900bd18c62b48cc08c5308b403e41f58e8e35d40fa4625800a0d1423f80888b0b14d42c2852e81ff185c20c85ff05be03fa307c3dd0c1e116230ec4a3028e122a307c4d10ea116a626582fb094629522a1c2890c9e09f229fc617013a14d41f5837c822b045451c431d80ce0c72018c0310a7d12fe13284be858b12f4162404589e6011220cc5a9083107d62a181f482b702cc0ad460d87720d02299c2b10a6511d6251847485f711ac17d456d89b615b215bc6170b52175415b84c68aef0fb400e85768c17121431b84fe802335dc008833a8bfb03a466040119ac21bcc06980110331179668280db1a4905760ae83528b97132c05a860a8b3b07b465445218f4214822cdc12314e5139e26984e68b3309042ce415f89461324042405580aa057c06680cb12dd09f613e82268aff121c042457d88b20d0a2afc5b10815156636e8acf06ea027c58881c500b200a4137c26f16610bb621680e9069e249c08541ff86be07fa044c08705da02222aac00503e514fe0f7867b15be126a170c2e10f6d14ce31d8a1a8a4f11941f284410b0212b404244fd9b32171437787e4889717cc58c861a83e3172422585b10d4a07c411184fc8a0f108c2fe42a5855a0a9431785068a4b102c204850b887e142620f80848a0f2adc0244505865e09a419644ff8b5a108c197832d0baa11c407b405d800a0174169806283ff0d0c1a081ff08b113f654a8a1f03ef02cc0fb44a189420212128c3b504a113de36586f089eb1bec3f844ed848217d226ec243042d12fe12682f5046912c62808dce808f06fc023448f8816115e2038163868a2c8c26584a1152a021204dc09b0e2e058a0c3c2ad030d05f625e845702fa0f3419984838eba1e4c218447589960f74042446f88e2187222cc4d102890ebe1af84450685084611684dd167d083e112807d0e8a10343668459065901f611283af0181011e0d08375159e1b74023802507d2001c03e804d042107d60188526838f083c0fa82f7038d086e3038ab8814f086c0534411847e2a2a1ebc6071672190429243bf87ca0e0a016c091005902ae10d80aa874f08fc33a438f8712338c2238d38871311142248cd886070d1459180d685cb0b94181429388ca0cfc149438185ea0c040fc420d9bd2083417a81f886630d841a0431d80ee01b4455882d04230844055431385c61a3a0b2c4b702c902fe1168227075e02fa186c41f065d087610e852b12e50c261b8832c858b0ccc1d54163858a058a08ec4c502390c0e26d817085f7129c173c3e5010909de23a82770c390b361ea8598857b2a140d240198342068c0c6818b05b60062141c7e10506021421f847a852f106c042429387be0e0a148c243085a034a13dc31d169d09a61f2839c84a30ec4042424b850e33ba118c231192e0a1c6494231851a0a2464842238996128420d8183010a0374508403b81be0394237803a83ef37ec0f8844702b6097c26581f71646120c04242178336082655480d48133164404c87b0840f12c415e8dee83ff0f741b6832a83ef101c173840a83e716b421181dc83c70cac1c9814483bb004c20341d9800a02220e6c3df07d607fa009c013097d006600980188397004c31441af8026183a0cbc0130bc9061e00982cc830b004c0f140db8026036a0c1c013091d0606009898682d3004c3e64161802615fa0adc0130ab1051600985548277004c28541238026141a07bc0130461038e009814481bb004c27e40d78026274204bc01309e9021600983128093004c14b40478b9609ec06b80f6808b00e40b48b988087037c01dc26901f5004e0098183030e0cc427f803b0a120e7201dc0dd175e2e4c02280dd0076141427b8509010a0efc0e58043074e01b402380e30899011e1c781cb008e03240c38183039901165c981850092061c3878b73009202140228185030e1c3c1c780910cfe011e0c38185040e011c04b4045830a01240c3870f01ba2e1c5b1838f030e06140428ba101d2048a021c18302b60e0402280431399037606e801280ab065c4f140518b66100a009c30305f6195427b84ff002613b424540138612012427b83030a1213fc245808500262c840b04013810a151c17d803b00260c24126838f09ee1424104803507ae0f0c0d28bf700a209440f581f280a714fc111405180760762009c03b06120bec009824900920c0c2d8828f05260154028832d068e04ec222860300a618f46f5413b95ce198400187750276109c19d8c2682770a4c01d830905f6092427b81870302142418681af03ee0ef4045813b03b310445dd405186060bec1478055052616c401d83090026092402484f7030e0604284830d08460fbc0d781f700a60ef4045805080a7012428283090bfe25b431040518076012457786610d6e1d2c18482fb04920e3c21183ef02762ea45d08bad00a22efa009c2fb15de16c4289803b071e13dc18481810a120614042829300a61ce40ec820907ae00d40d282170786069c24a86610d561b345d78b730cfe1e7400941d980920c0c17d828f00aa142459080850612058653c816082770e9c27b850907860e3c0c2867d0cd2))) (q (ReplayFast.packedGroup 6 0x1b94677814d0a5d07fe08a8315005a330402e8d2b0a1a344411683370e2233ba08ac5b30096120418a802d1982004c2238cd71a4e1114696805d1a56109c64c81df022a33bc5d5840d0952344418a80010a1a0904116877d059e01f413c8d2518f60aa43244115862a349c64c81df000214342e78d10805b16cc025848109f6004c222843f088e10dc02e86230002143420f8525175600140ff832d065e1fac5288a7b0b3e0cfc1c384ad095e19fc17e80a90dca045401681bb03ea20d4036888683eb05ec03681d3907216dc41d41bb996632dc6538ca5191632ac0ef85ce82f7223c2db8890805b351c6a68c9f190a32d40f7802c822b148444288f311ee23c443588f510a223e441984bb08c216dc15583db02f5012e009843f086e021408a804a806333746528cdf191e336c0ef8030829f0534442882900de21e2025c013086e10fc0428445088e0c5466b83151a5a004c02e84270cee012c1b2836318f5012e009805d06820f844ab8a7b0095043648088c10b7a2462068c8cf119216f445e404b862a34946948d2b1a5a012c693401381a216cc24084f909de004c18a83171a46330c20f8bab081233cc05987eb065e33642268c9b095a12bc2ef812f0c8a21d44378873087a1b1c0a7886081a3004c02e8001062e14340688d37198604340eb87cb0c8a09e40e9873315020f1468a410d92f2063c55684c10c89034618b83151a460fbc0b0404986de0212009c04909a6004c05983f3089a1194196815680270c5c024805d1a660c5469184d30cde109c0098bab09121034231841f010a06ec27584e70d2615b417a87c880270c5c2d983151a46012402e8d3309a619bc2138013081a118c1f7841f010a06ec08680d11b7615b20ddc3171a7234dc18a8d2307260cac1f5836d1a62186c30385e911d6244c3f3854d0f4616fa086c31719e6330c64d8143025e21bc08688670c7e144a009c3170b660c540098d2281a30c5c69c8d37062a348c231841f010a04ac1c9832b06da0344698412b862e33cc6618c9b0286049e097886081a3186c33d40498d0a17bc2fc86870b5e177c269805d062a0c5c2138d231a6e0e3c2248439040e0fbc1f9841f010a144c18b83151a46330c69a8d330c7e345411681f519e603441b7832b009216141f38d071a6208f42c888ca809306ec0d2862f1bf20e0402440d1862e0c546918cc3083e103463e861f01d2030442486e90de603440a58127025600dc0a441f5845a0c5c28681f5066e32bc0ef8d811935081e18b805d1a6e17bc6e38633062e2eac679863f1a2a0a1c08bc8d311ba16dc46d405d862a0c5c02e81171a46108c6f586330a8e20342f78317022e081c69883151a46108c5d58cf31a6601742698d350d26139c2c882f90b42345414388d8840f045c18b83151a4601742d585130846134c319863d101a160428384670166113208bc05d09a619bc18a8427088e111410384eb16822a3c17181a5022e0d7c087420780ba11142698b3b0b56017422284470cde0c5421382f705be1a2417186b1034a144c319880d0846045e6968cd71a0a34a40f682e880bb09c4388805d062a0a3c6778157088a34b42238cd7084e045c656814d06ae344208bc315051e09c42d58d11062a055c2228d2d088e335c21381170b3101761038663062a0a3c6778157088a34b42238cd704e2109c688831504820ab40eb805d1b0232b40a68356855b000428687c6851f09c42d58317084e108c2aa87110fd629e40ee832d070e0e4c0598465010a110421f86431a6633cc68a8cd90b3209043268665157e0c5c6798cc30a1a1d143a186f30f8615a406a855b18fa05340eb8497195d09c62d583170a1a174c2118bab0c72176c2ea822b04e213fc322810f055a370c14782a505f237240c586511a66326c6798d1503be0cda27fc5d30c72132427f468194720d6c56646398cc609a653c8269021d174e18a8c991bd61a0431c87f91982174c5d58cef1a2204bc14388668ba7174c0c782bb03191a0618a8c991a4e077c0ab84451a5a111c66b80010a1a1a04322827903a61ccc5408b4f1a211a0618a8157088a34b42238cd70b56109c1f785991a2119fe04480af172e0be45a6467d825e21c233dc607111d19e6338885e874319c428a86070c36246a1b1c3151a560d1c696836307da34942f986070e46196441c87e700160e8233bc31504823442334c83d0ce234a2330c60701d2216a32fccc5025e33da1abc28706ad19765a38b4304e60632167c2cf1001196e42e862710bd196606984f50bd519561ac82950ce2237a321c43f1a7117de2d980850246110c20545e38bee26722c6c52b0bc515c62b8858c86b30d642ddc28d051233a22b8c3130d1e162417c8b348a5f21dc448855311050ba612182e913f5127e1218b6105d32c3c2f64219966a086418082e884bb14e42fd825d0f5d05ee0bd849f0c85148634e86990d362d2a24dc49b158a2b1c2db8ac88937148424d8b268a4316ec2de8b2c893716e459444838936164429087c4867b0c0c2fd40ff8b62101c20589d3083203fc30b841d0ae206bc1bb852e866b1a844e483448393151411f828903910cce1c9832680b3016419a4203897a0ccc229848280eb00e40464073862e01cc10b80d50dc61bdc03a86b280e70c5c1018775067a01dc0398a82840736ac10180710335) (q (ReplayFast.packedGroup 6 0xb46978d2701da15d46948583024e19c448b80910b2231ec1b58d2481db00340538017084e00b40068157087e111418a844719ae02f43378d2d195a01e42c686770b1605d4081887d063a231a05ec157062a34b40d3849f1a0a0d042c68677057a0c4c0ce88d0814f003418a8157088a34b42238cd700f232641cd8cad005a34bc6938c13182e0f2405e8c7b014e0244412883101da0e2c093855d076220cc1648673098a20f40c8882885930c5c1d44127862a34b40168d2f0aea19a205ec15706ca005c1f182ca802f0d040ab400d817a10dc22380170a16192c006870f07c60cc2006c0bd086e005c285835b088e192c0168423083e199c0938079014e0e341c083d307ae00341e280e9059229ec1aa885b0c0e355c3278d4885930d6c164400d90ba003447243d786b6078c164c9570a520b220f1c02d191232043278c8714f6078c63f43d3907620941e280e91912193c64043c599ba193c672438d996a321464f83570122209200bc0bd087e111c21b812700f2069c016842714a2029c196834706be0d6c04283630be60cbc256864b002e321464f8ccb06ae0e34412401783a60e0400b83c518fd005e1c68c8f1942005c64a43c5990e31cc63c8241059d0e360488cb7194a32ac00bc241002d074e0e988348703331c6678c8d18e2328c32782e886c716b41b384ad14f10d5e6708c8501d2332a1aacd431a7a193c6a0430190ba246441d88e5122a003428b8c7e817b049c03c81a7062e34e418080bd159e34c409a82a71a6e081c53d8607068e007c480885b07ae02ec66142a78b5a29e40ee832d028e02cc53e4135862e34cc0168d3b0c9a193c69b85ad06cd02f6180831700f2326c6578d33005a34ec0938c7d014e024405e883b0c9e34dc2d685db0baa0a9c296832c817b20d40168317026a209c66180bd017220ac412826d16e10c0618b8079193632bc699802d1a76049c211841f1a6e199c32782e118fa029c174c09110750b8618b8d33005a34ec2118d370c9e107c33382e1029f0c5c69b8d3906ea17cc0a742e1884607141034127805a0c5c2228441089210e41c48d3b1a6632bc0938423083e0b9c69b80850cce193c1b7832b0c1e0fa447c883b00da01bc1708890824f0c5c03c84451a6600b469d81271a6e193c149c317193616c4197832d03ba330c1f2839d016a12b42578cf303eb04bc4394127862e111464d8caf071211242d88a79065a07741f2839d198602d42578cf30dca05340934079805a0c5418b8079088a11042248439071234ec6918d33195e0a0c69b864f01d60b9c10484fb0cce240c199836d052615dc0a988f9107607d403782e185c222e2173c31718fa34cc69d8d370c9e0c54691841f0c3e199c1478cc281d70c5c2228d33005a34ec2208439062a348c1418d370c9e0e24224803d00120b9c1f7841f010a199c661864b07920e4c1b7891110ba23b447280eb09220d54212838c85cf0c5c18a8d2305c706f4024832c8507108c53c81bd05ce0cb2056c0ad041306f4042414f83c634c2056c39306de1b7410340a5886e111c21f836106020214052864b0e1d01e603c80ad034e0c5421381b5029e055c6968cad1a0a111c66b871104862d841048cee829f01e405681c5036a0c5c21381bd050611941b0836f003a038c6578d391a0e021438884d5088633cc66c814d029e07a426e4283865a0cac231842307de0fcc1f883930a4a081a056c315062e31f463d8437087e0b8c1ab4079815a0a0c21b843f05d201e41abc301010a0e4c1954301883e18ea17cc301042a0f4a03cc0ad062a32b4141844719ae34b417484370e221b94677814d110200240008427068219dc1d1887d01aa184c37a88410dae01e2174c0ad0506111c0d38315084e0d1c1718d2d0372335a171c43f086e0d6c042850b0fd50a0e004802d062a0c5c69d8d231a6634e4698814508ca0e0c27d839314f229ec69b86670505051618b83151a46051405981f3040f0c5c6988d391a660c54691802d1a7629ec1038d368507193c0f1c6071231051618b8cd9062a348c0168d3b1986192c07481e3089a14040a241e3805a13bc26484d3021e215c42f86670c4e2172056c1a7005a0c5418b80ad1a76348c6998d39037a0a0c0f1832d0886330c325842319b203a43338d37055b193c42e4283862a0c5c69181fd084e0d1c1b6808508860a0c66c42a98c9e0a3e074885c85070c5c68a82718482005c66141bd883e1faa056c1a7062a109c223843f04e234b466b80ad068e06e633b815d9982005e2b484f7002d02b618a843f04e200b4697844719ae34b421b81a7084e0a3c1548673015a34141218b610e421be431840ad862a335c6098c170a2a002418b81b9037a0a0c33b87e1015a03e42468cc101d2213c412865907b211740ae42a9862a335c33b85ed19821fbc37c8568851f0c540168d2f088e335c696843f086e00240d384270aea34a433888e7093e34141a081bd078603e41f1885f001a20f2138c35f03c5081e32786071232199c254832c83ff16443388916822b2ac4042405d8096244c471851b1135012e02588950a2e2262025c51d0a322382016c4eb00261114223805d062a109c0168d291a5634b466b8cc100962eac6778d1109c6090416785e48097045418a802d0026111c66b8d2700960fcc25484a703fe075c6c08711195a) (ReplayFast.packedGroup 6 0x3ee02e80fa808b041c08b8101008a045c27d83930a09011608380c7003e010408683751b02011208bc00d005a0c9421182e71616007a080c0c7020236040a34101805a043400f83330a021874080410d82d21194080c4090b621132063c02d062e0ff41f980b3065a02d41f2846500820d7c1ba8d1519e631f469d8cc319b203d414580e910ae2134063883f02020b5c4204107862a0c5c6918d11020e10fc223839b006a001c6fc83f3021a022425682d2821b0c5418b8d23088e335c0168d2f1a4e10dc21f8427092a34b41ff80b50b3233041778d2b18f603d41544107862a040e18b83451a45003e18b802d1a7600346998d370cce193c00740fb86aa0c02007c83b11ca003c44e40f98ace159448b40f1908201b442840ef87d20a6a076c0ed050e0a3468b40ed99d60a2467a40eb81d202da069c4230b5a100a068cb35043e0862063c4af055d02f642c885f0ac6211a05dc47301bd02e6303842e816f196c42b40ad847a01f2055c837105e145c41c40a79236242c2f388cc814b246c45b8563122502560a68890812704fc2ea40838556124c08380b701de04f203cc6271121010600f846500820e0c1928169005a0c5c69d8d3300f211042d8808505c6158466184af095a326c14980b50c9e33cc69b812f0baa21bc2f7862710e901e618b832502d234540168d3b026a34e402685ad0a0e0d8c1b380b3016a19ac66c8cf305ea0bfc158824105160934462404d962a053a020c01f064a1194006802d14a210fc2228447010a12b41b1844b05fa01040268c7f06aa336c1478cc4809b003402681e303520064687824f19a6340c30382411199013664281a900323432020c897113a226c42180238b6e0d5a00fc45906820cb42538463010a135422c8197001a00b418b801f1a7634cc08783f30886028c3338d3719b225443278caf11f22244036814d107633cc02b804d0249007e19684a7073900762318508802f1534451400d834e00b418a8001084e003401181571a4e34bc223843f088a335c696801d07de0fcc00b833f0b1a19dc00f8433017a341433781990b161c740f48d75042e0a8408c814b04f237f4677401f8046055c18a84451a5a111c66b80170cee163419f802d1a5e069c21385751a5219c424f88fb11a2245c6828565033a22ea00bc01d00460c540ab84451a5a003421f8437005a34bc693860d002e15d469483b3030619c40e58583094e245c48e854d11dd0076011831502ae1114696844719ae00b46978d27003e00340d38317084e010424684fb003a18342ba8d290b0619c424f885f11ce241448b8d0508be164469281bf0b260d4c63d877701d2374420b401d834e0034011831502ae1114696844719ae00b46978d27084e0d1c19f807918f600746fc8cef0c4a360464c81df09c21cbc6b080a680f30c546968cd70cee069c0ae4041862a055c2228d2d088e335c21f8437084e060c0428017068e0d940dc8c7a80470c5c0118041086e31f421c846308ca0c240a240418156107c1968023015613ec0de862d001a02b4222841f09de123403c801f00ce00b41af833f0b1a0d8c53d80b902d212bc2568df90a42189433f81dd0a220a542b88575014a078c0e9811702fe08c404a8093017609b45a88189097e12ac32881a50532020c06880eb018e227c0208864818f05fc16080d308b6031c12b8179023a23ea075c845008220fa069c85311fa059447840d182f6221a05dc317031e126c086821503ce0bd414c82ff02e2093406882c104b21d8c3c683ab096e13142618a6c81730c3405540ad8156107c27d84ef00f2008c2268209062e34cc0168d3b065a0cbc14983830c9e149c69b40ab80f2008c00681a7062e109c05580ad18fa336405c832d065e0d1c1c98d15041211041388642817302ac28240ad887e060c51c8084815701e4011800d005a108c051850b030628e2052c3571aa600b46aa85750cf23532051c31705ce336203cc00d005a0c5c22380b31a7634cc03c8423083e34dc3338cc30c9e360464d805b19e6050c0fa4079801a02cc03c84fb1b020c5c2238d33005a34ec00f80a31a6e199c327885d1206330c05c80bb10e6052446140a38892111c1534079888600341048317088e326c699802d1a76112428682a71bf234dc679864f03be138439687c306f6156a011c01f001a0c5c03c8023014a028c0628447088611241c78d33193602141708acf06c604d40ef8d3104ea34dc1038607029e0aec45240a588ca118c0ac40a3801a007c01180a3083e142c04284410149028e18b8a5119b202ac052402386de028c01140ab8b620c5c699802d1a7601e40da8d07052619343278d151a6e08f43158572814b01e422682e1028e0cba03cc00d003e046c01a80eb014a028423280ab089a134423f401f88d209cc03c801f01f603ac052864b0157110c14180ac803f09cc23480fb0c96112403c80ab05c2007c1538acf040d02ae223864a80f309cc23480e7001a00b418a842702ae34bc223844519ae03e4696801f0c1a34a433b80f109ea034a006c1a7062a109c0068157086e111c2228cd71a5a01e4073827301f219dc06986f70e3e029e5b081b51a0901e603c80a7015600340ab8315088e335c03c8c99195a03b419f8103004631ea081c315012217f441240ed814e003418a8157088a34b403c8c99195a)))) (q (q (ReplayFast.packedGroup 6 0x34c2f980ed06ae03bc6718cdb19a231cc65c8cd519ca03ac1d3822d0516334c46088db097e0a92077c0ef010e038e30380e2810f021c48540ef98fe03a466240ed90b62104075814d19fe103c3038cfc81d7338c66d860719c1038e64380e9199901de0118851108203c403b882501de211a06fc023194631bc6588cb7194a198465a40cd8196032443e405b9a7e320c68e8d4d074e342a022c447068a02cc2238343064a16a42024039862a00e402283dd019a335c059805a819b01141ee8397062a0c5c69180c5008a0f7401c8023195a13e4253811701a202d46978cef0a7616ec14a817680f32d64125405b822e0e5a022c315020600e618a83171a4600e41ee83e5068100e618a83171a46111c66b84451a5a00b4697839b084e008c6568397095a3444120871119de14ec145814d04f601e418d4023862a0c5c02283dd0046348c1dc8039005a003419f8445086e111c1cd83971a5e25442ba815f19ae12b463d80f50bfa02da01cc045062a0c5c0118d23076e016c17d83b907ba033405a8039062a34a42d885b31a5a1a3432a8d2e819b008c02283dd022e36041cc405b862a0c5c011804d8686348a01cc40309460e5a011c04507ba0c5c01180eb009a103425383250836108c05f8459198634dc26c8d15045a016c0238d07019a336405985f701be001c0738038819b08f440087450e963584376819906fe0c2a02dc3171986103463e805b19b203d4074807d10aa0334420405b816600ea026c0eb008a0c5c02d83bb009a00b419681691a6634ec07184ad1a2a031c08686150231013602d802303fa013202dc023159e0c5c0758c7d008a0f741de8d3516f613c426884cb01a20cb42018d3b00b6330c2d88cd901ea34e4074867881d7008c02283dd06be007c4b64023808a0f7418b8041004634c41db80bf065a0d740c1847501a20e5425684af01a637e464e83550cbe21ca011c04507ba01040118767077602fc02684f901d603b402284011b76172a075c31701a610142018b191a6e330c05985b108e20dcc2398cd91a72198463e404d862e1d9c02283dd077602fc68a847501a2034c2028d3b1a6e02cc196804d023902fe2538296804701141ee8041062e02fc01184a7064a106c211818308ea035c69a8d15020e02cc08f80ea820f0c5c69b855f0b3634e41d08d3a81d70c5c64d8cc3000a02d43838cf3028619f2011c04507ba010418b832d00460ef427884cb0706034c0268d36804701141ee8041065a0edc1ae836101ee060c0698405080612b405985b10b3e03d42258915122623fc0118858817f01141ee8041020e0c9405f83b706ba0d8407b818301a2034c2028403095a02cc2d880f50d1a03ac2c8811b1a8d03ae66f8c831aa203ac664411b8b2235241d08d4a817f0c5c05f4107808a0c5c19684a70836060c05fcd350b2234ca044c90b10b6021e064888e808b0c5c0838045017e046c68a8087081a129c192841b0846330c69b822d01120e4c699811f0b3604962a18d3a823f0c5c69b8cc3045a103466c850d016a04a46798c7d01821bac3768d750415022618b8d15084634dc661822d081a33646148c2500ce326c08f8089016a0fdc6798143025e13f4435886d10d221bc25e8453079a0b14249878a811308b409283170816022411b823d1a0e25643018513034a133431e8280811308b418b8088823f0c5c66c811f1a29049618b85b1023f34e41208089844a1d2c6fc86ed1b3233ca043c107065a0c5c08d804507ca041c044837101a234ec1ba8347017e345408e80f716420c5c2438cf3006a34cc0688d3b18fa336466180f501d2021c69b827f0559047618b8d3318fa33640698d37198603d4116864f01d2047442440d182460142043c3170a1a16b406984770246133c69d80870516023c27486cf0029022608383e5017e0c5c08d8cd9185230940228d31023e34dc2aa80d30be2330c05a8cf31a662c8406882f1070631f4278844f08e603a4044885510a2216402b84bd079e164441f81330591047e1f280bf062e046c66c8d15008a041c08f8373009a03dc59084cf006a1c22026c3171a6616d420180510b6234ec327804c823f16d41f28317070631f42388473198608b4074885310b621242db811d8efe217208dc045068904066a08c851a8e34341d28d4c817f01141a2810109e602fa080c107008a016c18b80b30be234dc68a8c29184a045c062810107920e4c1f48d331936047c6798a55081a330c0a1812f045a21ac436886909fa195c10141178946129c20241018166021420d80ed9bee295205fc107008a0c5c05985f11a6e3454000850d09de13c40b585f701be039469d80e7046e00e404681e907e900e618b8d15007200d46798c9b01da330c09780be80b70c5c68a80b30be20c9420284070d4a128c2d98d3900b634ec6798a55051605ac266829501be235446f82770bc2236a022c107062e00b40638101008a10ec22184471a6634ec08b815f010a141c256811980b634dc679864f05160a5446e4117808a111c2218107018e0034016831709f60f941f4802518fa003c283855502ce122a022c02d020e0c5c022838f071233646728cdd0c8e10fc0208cdb07ce2ac434681ff19bd04060168107062e345468d8d21092a191c21f8d1f008234641f38ab11a3a1a340ff4045820e01143238a390081) (q (ReplayFast.packedGroup 6 0x8e18a83171a4618341dc8767092a37ec213802d087e34b466b8d2f0cee008c2c583eb00b6052c06a86f30e8a017623c8d1080b702340458035043e02bc1b585a680470c5419a81910d1e01d416c83591189007e0598da6803b08b42a1400b803e003c18b8d3500161b7453c8d311a6e010c20d841f065600740d3818d032a13ac69d85971a662b8c32789150a32246200ec00f06560dbc042831714f234dc2758d3b1a660074333864f0882053a00ec3171a660dbc042800f14f234dc36e8d3b0cce193c0a7889d0b621a2c13a85fa8017003c195800f065e007c18b8d3509d6007c18b8d3300160db4011841f010a12cc00781e9003a29e469b8d3b0cce028c32780c5121a016c0d0889d1a0e064c467818d0566099411a405b801e23b428a831702a614ac48c891508aa0f5408284310f2a1f4a00ec02d0086108c00e84430145002e00f8023001e0e0c27d83ed00b60cbc18b802d1a7634cc0068c7d0846197469b86670c9e20ec44e800b10b9016e0f4801f062e34d4011838307be0fac02e800f14f2016c021405d8a22162202dc3171a6e34d41f581e907be162c1f683c91a62003c02d8d390be6181c4758913107223dc100806f075a32bc3c3808b03b21f3c0c8840b059a18d42a6891880b70c5c69b83ed07be13cc27d81e9039a34ec69986670146193c059883b11f2102c0378bc10a6e32ba021c00f065d008e007841b065d007e011836106b60d1c007803903d2007c0208a7900ae0cbc206841f010a01140288043068a06941da82371a9a320c6648cdf0c52347202bca79007217cc31085b104d60cbc301841f060501462d8833c808711ec0214045816600ec26c8dfa8087016c6a74041801e10fc00e832e8073106c1ae8326804b010c0724023801e0caa00fca87001f00e40078025003e0f941af804100ad007e02280250072008c028800d088a007c1c983e707d22c0c3ad806d196a327c53d805c80db108c340405d9a82321404880aa808b0144006804480af02d408b83e5064a0d742bf8404808b16d40128039005a111400f804507ca0f9c5818a7b00ba0d52028c0250072003c02883250685014605a8117080a121c3408bb9010901162da802500720114340801f807201041af801e808b00942238437088a00e425383250a16199c1f383e916061d6c53d861f0601009618b8d15062e01140168d3b1a66003401c800f016a00942838d37164a193c1c3850d0512089c0c5874303ae1aa2022c3171a660c5c01c800f016a00942838d371a2a330c1168405081a2d640924025862e345418b800f016a00e40128d370be2108c0b04025807201b4022800f062e02d402884070b6234e41208cd900ae0092028c5b5008a0c5c00784891a76121c0118261185200e42068325017e330c1c9822d1a6609fc64d80510c9e1f8c472890d11f21bb418580c3019604e40be4045801e02d401c831700ee17c40228d370b62101c6618801045a1d0c3d1805080ef00e4036c16907de0cb2022c3171a72011402bc00f024230ca022c3170072003c05a85f11a6e121c0118261195e011402b80f703fa11c41b984731a6201dc303808680af0c5c01c800f016a17c469b8cc3100208b43a187a3065a014618b800f0912014469d4045862e00e400780b50be234dc2448d3b090e33646618801045a1d0c3d18045065a0146206806d0b89011605d80f6804b08dc072400f862e0114007803900ae0c9468a8cf3004632bc0008cc3004a34ec14580511a6e16b406985f108ee128c24580b3099e33640a6811310fe2224065853301262102028c317008a003c01c8057064a345467980251a760a2c0118caf000208b404482270e8a1d2c3a386f30e1620140288477080a100c05985b119b234e40a68241096a0442028c31705a234ca012c03900ae0c94012800f00460c5c0228caf0b6603440288485080e12c41b98473016631f466c816f01d201da02bc025001e0c5c0228cf3004632bc01c810f1a6e330c02b8d15065a103404484a7017e34ec53980b319b2053404a84db02da36fc17a866d0c89025618b8cd91a6e330c68a822d19e6222443d8b5104de21040668287030e21fa044c22d062e0a2c13e806d8c9e34ca02bc039001e043c01280450112133c24283171a76008c1308d3719e632bc6148c25198634cc13f864f11ca243447c8891079a01b40a68203107604cc02b8872811302fc1964025808a0c5c01c839319360fa41ee84f309f633cc0118caf1986050c097886b104e01b4037812b02e6218a007c317008a00e40068089003e13ec1c983e904d2003c0128c7c81130c5c022802d1a7634cc6798023195e00e41f2846502d201041ba80c718fa141c69b864f01120e542568c9b01520ba2044c317005a34ec6998d370c9e021433384d5088622440a68cd8808b00e4044804507ca0d7c0204045804600e402280890dca1114006802d003e13ec1f38b03021e29ec333805d196233dc66d83550129022601c8023068a022406e84a30996025c1a140dd8b620f7420183250af9022601c896d0072011404486370685022601c83450046011406e8ca501120d0c58e835d01ee034c30d80de8113008c65b8cb1007213c426c84cb01a6186c65a86070111037601c8b1d01b9029e67180eb014d03761a28023007201141a18347064a037402884050a76) (ReplayFast.packedGroup 6 0x341433b85eb0c0a012c3b28d24801f0c5418b80051a46193400b800f0456004c697864f1a5616b42eb85db08da1084042843f0685003e326850d0002002c0e8873315020c5418b80051a46004c697864f004a34ac2d685db081a003a012c22b000a0c542918d10802f0c5418b80051a46004c697864f1a5616b41a0851307621522009c315062e0014691802d0685003e1a18315000a1cd4376872f1ac20c5c691800b088a111c6968cd7198227ec0608d05072231ea002c3170a1a0014021840d084634dc0128d33006217143278d3b00262d64679800f066e3452007c005062e34cc02184231a6e103401280310b8a193c69d84eb0c9a002c00781d70aa6005c45782130b460fac1954031800a0c5c69980250086330c206800b001e000428687e30fbe1bb46ba80c303a2078409681d71936018c0328035065615dc0c54025800a0c5c02184231a6e330c1168d14804717ec2288602800b001422283af001e00e4197832b00ae008a002c00f00720094002850b065d00160028a38804b0d14002c06b001e00e400289c1004a03d453c8031005a10fc19f8667010a0f8c1f08b030c3603ea018c00f14f200e40c18005004a00c401b808501ae136401e81a103460b6c126830703f100f6007803912da186c00289c1004a03d4018800b049e029c0c682b316a208d417b81fb1162211c0648878806f0d6c1a14025801e270401c8447004a37ec26c806b16460212018c00f007201ac1288345001e00e4035843f0229009622380b30049008e20f8050800b003c0068039065e107c033800f007200344b68a7904ea0cac197835b083e01440028b1d010a0114497800b038e22c445b884701d6032c12788aa800b003c195892f001a29e458e832f06b600e420f8085008a00dc4b6806f068a06041c6827500a213641d1847b000a001c05a80010a1a00c40dd80ef01d90016007832b125e003453c8b1d065e0d6c01c841f010a011401b896d00de0d140c0838d04ea058c02884d907460c0c23d81b10b4a00142cd86670062008c07780b71a9500de0078039001a2c744b68a7906560d6c197841f00de02141a3827500c2017c00280370b360be423d866700aa06cc01e8189046a0ad4032403d801e003458e896d14f200e413a832b068e0cbc1ad841f00de018402f803705f2021423d80050b36199c02a8045096624bc0c781e5009e00f202acae900ed00f601e8275001a123c0b18185058e0c0c29d85b1057e01e455280a700aa021c041890d019a2172041c08311be235446d85e10d8d021e44589070192215a03cc00b1172218c4598083115901de00581c7020222dc45485b91171017e007832f00720cac20f806f053a017c388860880c3003c01a8df905720182037c00d0aee019e0c18344808300342bb83428047002c0078017041a008a00bc00f002e01042a7855311d1010600788ed0aa22452011c8af1172153445a400b80820c5c6998023001e0cac0208077001615740f4831700ce004c5ac807907920f7c1f6836d1a62164448488f5106e03e425e806f195e0eac045878905ca15b43ca80c50bbe10d203cc04100ce004c31183170046003c53c8d3719860cac197846b083e01dc00580850246166c2598d15045a01e4698859111d2242448788bf092211f40ca879b12261e5422a80b880f3010418b800f0046330c53c8d37045a02cc66c832f081a002c2ae86dd07f231f40568d0680cf010418b8023001e29e469b832f083e0cac03b800b0aba34ec333864f122a15942b188f9123a0f7c5bd4017801e229c00b88a08083008c007832b0046019c03b8b0303d20684005804103da3422020c00f00460cbc03c85b1001e008c03b8067160607a44e0835b0082015c53c80390342107c042804501ea093c181808880f3003c011807700ce2c0c0f489c106b6010402b8a7900720684005832f083e021402280f500f2102c0288005049e022426b84db011a021a044c077001607a405e80a5014e038c1ab4079801e008c01c80770016088c0d780f911f6158c47a4067801a0d14033802306860d740c1806b801e0c32033c07903d206940068343068a2c8c011835d00ce003c58e80770016157454983c318de035c197892f008a328c05e80e91949019e005855d00ce0f042bb8a9301ae02242b1883d00d6224a044c077106e01ac446408783de167203cc023001e003458e832b06ba0d6c1978077001607a420f892f010a011403c8c77197a334c0748303017901e60f6800a80ef008c007832b0046002c2ae807706be1bf203bc00b00ee0c5c0f68d0680ef1ef4011800f0016157410e832a8047002c0f483150046003403b4023862a002c0f4802300ef068403b4023862a002c011807783da3412011c315062e348c005855d03d20d0c591821d0046144c24780b3016a33044978cd71566036c63d838501d213e4278846b017a100c036c63d0915008e005855d043a0c5418b8d2303d2069413385b10b6616b469683351a5611bc0528607036e3492005c1e9062a000418b850d0016348c6948023195a07ac68281a1034a003411b834506860ed42bb8d1100b61d143d284eb1a5e0a243be80750bc601b203ac1d7062a0c5c691800f091e0014693806103be3262036c1a7062a14442d885ad0b0e34b4695858f0a562e8c692405b862a11e411480791a5d))) (q (q (ReplayFast.packedGroup 6 0x2d9201dc01b016616b4203841d003200ec29a837d07d614c2021cdaf100d00ee30c869505ba00ea014c1c50dba0dd42ac8147017e0fa4014401d803233cc63a834f003a19d201ec0ff13a618f420c4031804e2f1c142401d847e33b200dc01b003a0e4463a401d808633dc00c8cf300621124668801d084e24dc01cc0390ee100c601e8cfd008600c467b404381b6006a01eccff003a006c00c8cf30b5a00f467784231006036c19681dd19da07041a380b30bb2334411585f4807b006c1c883190b5a00646798cff003a006c2138c750fae1db43b88d8b15021c1467685eb0c0a00f467b87dd026100f60db85310b9a1d92018c001084e007467f87230fd20c7c67c401d803608dc18780010036109c00c8cf318ea007467e802f19ee24dc1a7876d1aee1e843d88539006233fc2d88512806308dc40c8b44805f08dc1cf401d803208dc00d85ad003a10e44e98539005e33dc0188cef084629e41df832c806300641fd8cf2805f06dc0cf86170a6a081404e401d846e33b400d8cff04823344059839f003a07cc677401d884e00646798cf712c214e439f401b884e339c00d8cf7003a33b40178cfd008a00c467f402f805e33bc6738ced003233cc2d6842302c2077412980b30ee21dd42e18cd0805f33b400e801b19ee00646798ce7084e0d244a9874f005b1dc40d38a8114e100760178ce68037339c6768001003633f40178cf9003a33ec2758d010a7a00b2017c02f19d900c622485b1009900be11f823d19fe1124668401d8002129200dc01d19fe006c6778423065e149c196401b884e33b400e8cff0892334411e8617088210e400c8031038a006c29a8421005d006e00e8cff0032109c21c8ced0892334411e8031038a027c67982b7098e08cc00d8073194e00840a080a103cd00c618c8cf318ea14fc1a585c0805f0ddc042401d800216b42898539003233cc2138ced047e13943da87b11b561c146bb81990bd60cec0d38220803300040178cf7003a33bc021803106862c74024834719da31d467e8019034e00f410d8cff0b6207c424e8cbb19a208dc116820e807b14e428985b3007900c600e8cef005e33dc2138447088a00c46688cff19fa33b41208044808700bc00e8cef19ce010c67b8b1d18ea012467e8ced009633fc2d881f1009b144c6688539006d012e11f84110e3e2a044008cba8093034c53c826308ea0d12021c001088a33fc2238cd10486109c67b803119fa096c3dc81a90a7231d428983f114a100c6222843f086e108c1b186810109007601783190062010c1a18391143e13e4278846b003a2952021c031005e33dc2138447088a334467f8ced0482012400082410b5a1cfc1c8853918ea0364287832306a218143b4822b128a0c82018c02f19ce010c67b8ced006233f40258cd1047a00dc29c8311000202c2025c0b3009633fc352816301e5012e6768cbb082a0842018c00119da1cfc29c80310b5a02cc22b896a8087339c676844719a2111467f8243084e00bc67b8043009333f4022c2cf1975010e000873f008314e403f403d8a8a340201cc6f7004900be676802f01b6339a01accfd004708b4011402f800200bc668823d006a16cc1754037800208f401640358a26000429c802f006301fc668402f8002111c0fb825f02b60d142d885ad1a020e8c67f802f19ce06dc1cf8b01152e07a4298834d0af633ea017c44703ee16b467e85b119fe056c680802f19f61d9c0e48ca6805f000411f8541005b076c65d40258ad232ea011c41500f900760178cf880130c6411e8a8b19ee03a40048cf30332066c1a581a7003a1d2c4008cfd003e33fc08586db0521007e2d689d3083214fc27c84f100da190200ec00103d20d2c07487730da21be435b82f3002a033c03883a3011e052c0458ca680273344673871f1b562a040098ced100233f400085ad0ba2144a00bc5ff05be070c1244013847a33b2007c3730091003634281ad08da008a005c415078d001635c8001862a00146888315000a0c5c691800b00021434009877b03aa08dc39787330a062a0400e8d05034600341a28b2306860e8c0078d290ade19bc00b8add1a59005e18a8005002e19c466b8d2f0166194c2cd400f862a0c5c0028d23003a3414005850d0002004c3bd8237034600341a283a303aa1ccc540800f12b2010465680750b6201ec696814b002e007c66b401d801614340008315000a004c3bd83171a4608fc11e8d2d19ae0e3c018825480270c540028287051233bc697802d16b1003e18a80051a4e1434000800b03a21ccc3818a810e5e140c6b08315000a003c009802519ae0c5400280311a5a02cc18b8d2316460d1400e813b080e10146978d110b5a11dc14482d11a5500761d18315062e0014691800b081a11ac2cd8d2f0b8e34a41288421198234ac00e8d10806302cc18a8317000a348c0f886a50b9203cc591836909961282012c315000a002c00b8d2d004a066c11e8d10804b16c418a8317000a348c0058d05068a0e8c688805b046e068c11785ff0bca069c69486050905005e18a80050cee016c68840138a1a000400581d10e662a0418a8317000a348c0168445088e34bc6968cd70cee0172007c50d0002002c0e8872d0f861cbc00785570b1e004c18a8317000a0132009c7e91ac20c5418b80051a46002c213800d088a111c6968cd713f6) (ReplayFast.packedGroup 5 0x7c67e822d03b608dc2ff86031402054416a82e5053d007e069810f14f2379430583e51702122a00ac01b000600240058cd118ea16c4676801919e633bc1a5801f065232ec0748023006a006c00185b10012002c6688c75003233cc677834b003e0ca465d80e9004633dc67689d30a720004074834b179e0f444b087b10d7236441e5842b0d9a1bcc24c8015019e06ac034803f0135008e11b85ff0c0604fc17286a2803f31d4677801b000600240058cd119da00640db801f19fa00bc0118cba801716c405986a5048e157c301800b0a250026673800919a200046768027800616c4009c0410a25002663a80090023000467680031976006c05985f119fa08b4352840d0abe16c4289825d0017133400840099976339c0058cd119de33b400d801900260022012c0030b62144c29c803719d9002e0058cee802318f45e0400b8002000c352840d003233cc1a585b106421da42bc850e800733b400d801919e633fc00180110016011c0da896919ee0634115802519a2090421684ed008a0d1c0878cfc804b02cc2f8823502120994070400b8022000c6768cff003233cc00d8ce7047e002c668842d0ae6007467b804519fa16b4211810f14f216641b9836f01a204da00ecb11159e09bc0144011800633b467f801919e633bc0088cd1003a339c0aa8cf7069213b41158966803b33fc00c8cf3002233442168ced048233bc001801d19ee0d244a9802d010100761208b11038a08ac2768225068e1d1401386f301ce0a42008c0030722002e00080b3000e00ac6768cff19ce08fc35586b7100e35843a581cf1b29000e6768cff003233cc63a800b0022339c0018cd1048210b465d82ed0ad233dc37981b70e8a29c2001c001003233cc63a8ced00362fa45f680b301b617c467b800719fa0d3c0158607197608b419c80030d66137c40384bd0f821f945408429047208ec5a2851f101e2ce411381ab079e104c07e401198ea33b467f801919e608fc00e8cd1085a00443a285950e421be4012401d800233b467f823f0016006c05985f119fa32ec1168042801731d46768cff003233cc00e80db19ee002c668824105da32ea005ccff19de007406d8cf718ea33b465d803919fa08b40054039800231d4677801d01b602cc67b801b0b5a101c20681310ed636bc001401d99de31d467f8ced003600646798ce7047e00e467b801d0bba184467e840d19a216b45da403999da33fc673823f18ea00646798cef069600ec668842d0072042a01dcced19fe339c11f8cef18ea0064679803b19fa32ec2b58304807702cc6768cff19ce31d400c8cf319de0d2c00d85ad080e103401d81a7048a)) (q (ReplayFast.packedGroup 3 0xb0c00080030d4a02cc00d855f001633dc00785b101ca0384267815117821804006866f19f633e40f680988017002c00480110039003e6768003001600242d8801b0be2155421180d3021e29e40598de506e60dbc007847519a20344267823d0ae604dc2ea85db0c5604fc1158021044a01643a284b90119002e004800b002b0e44673400b800233b4005802719a1002e00c8cf319de002c67b8349000602cc352840d000e00ac151400b8012000c2d8801b02aa0714673800b19a2009467e8617002e1062005c5b10166157c01e803106f20a12004c001000616c4676801b003200240058cd1002a144c65d853901b6) (ReplayFast.packedGroup 1 0x3005630cc0004003800a152c2758052800300cc0048015000233b400185b1000e004c6684007800233b465d800f19fa08b405980070056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25825 : (runProg 6 (evenMask 217) (s25825,get4 s25825 0) p25825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 44] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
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
  intro h2 h3 h9 h21 h37 h50 h51 h57 h66 h67 h74 h82 h85 h89 h101 h105 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s25825 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1210 32),Z5160,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u105 Z2128 105),(R (R (R Z6502 u37 37) u89 89) u101 101),(R u105 Z2128 105),(R u105 Z2128 105)⟩,(R Z3050 u115 115)⟩,⟨⟨Z336,Z4215,Z336,Z336⟩,⟨Z1479,Z5427,Z1479,Z1479⟩,⟨(R u105 Z2327 105),(R (R (R Z6858 u37 37) u101 101) u118 118),(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3235⟩,⟨⟨Z622,Z4663,Z622,Z622⟩,⟨(R u96 Z1649 96),Z5749,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),(R (R Z7467 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4926,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1868,Z6020,Z1868,Z1868⟩,Z2829,Z3672⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3885,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1255,Z5223,Z1255,Z1255⟩,⟨(R u105 Z2168 105),Z6564,(R u105 Z2168 105),(R u105 Z2168 105)⟩,Z3104⟩,⟨⟨Z380,Z4335,Z380,Z380⟩,⟨(R u32 Z1523 32),Z5537,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),(R (R Z7014 u37 37) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z659,Z4736,Z659,Z659⟩,⟨(R (R Z1736 u2 2) u50 50),Z5814,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7711 u37 37) u89 89) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3505⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5056,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1976 u118 118),(R Z6102 u74 74),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2888 u118 118),Z3758⟩⟩,⟨⟨⟨Z261,Z4055,Z261,Z261⟩,⟨Z1376,Z5259,Z1376,Z1376⟩,⟨(R u105 Z2227 105),(R (R (R Z6612 u37 37) u101 101) u118 118),(R u105 Z2227 105),(R u105 Z2227 105)⟩,Z3152⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4459,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1573 32),Z5603,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),(R (R (R Z7249 u37 37) u74 74) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3333⟩,⟨⟨(R Z718 u74 74),Z4779,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5863,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2692 49),(R (R Z7805 u37 37) u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3542⟩,⟨⟨(R u82 Z1028 82),Z5072,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z2026 u101 101),Z6160,(R Z2026 u101 101),(R Z2026 u101 101)⟩,(R (R Z2968 u50 50) u57 57),Z3800⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4123,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1431 32),Z5287,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),(R Z6686 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3184⟩,⟨⟨(R Z562 u67 67),Z4575,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1606 96),Z5706,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R (R Z7374 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3395⟩,⟨⟨Z747,Z4860,Z747,Z747⟩,⟨Z1848,Z5956,Z1848,Z1848⟩,Z2795,Z3619⟩,⟨⟨(R Z1121 u18 18),Z5127,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u112 Z2064 112),Z6282,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3005,Z3847⟩⟩⟩,⟨⟨⟨⟨Z141,Z3871,Z141,Z141⟩,⟨(R u32 Z1219 32),Z5178,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u105 (R Z2134 u97 97) 105),(R (R Z6516 u89 89) u118 118),(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,Z3055⟩,⟨⟨(R Z349 u67 67),Z4231,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u21 Z1484 21),Z5459,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u105 Z2340 105),(R (R Z6862 u37 37) u101 101),(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3252⟩,⟨⟨Z632,Z4679,Z632,Z632⟩,⟨(R u96 Z1653 96),Z5757,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),(R (R Z7606 u37 37) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3445⟩,⟨⟨(R u82 Z920 82),Z4932,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1943,Z6032,Z1943,Z1943⟩,(R Z2836 u115 115),Z3683⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3983,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5230,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2197,(R (R Z6571 u37 37) u101 101),Z2197,Z2197⟩,Z3109⟩,⟨⟨Z401,Z4371,Z401,Z401⟩,⟨(R u32 Z1534 32),Z5557,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2386 112),(R (R Z7099 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3318⟩,⟨⟨Z668,Z4751,Z668,Z668⟩,⟨(R (R Z1760 u66 66) u97 97),Z5821,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2672,(R (R Z7744 u37 37) u101 101),Z2672,Z2672⟩,Z3514⟩,⟨⟨Z999,Z5060,Z999,Z999⟩,⟨(R Z1998 u37 37),Z6118,(R Z1998 u37 37),(R Z1998 u37 37)⟩,(R u113 Z2921 113),Z3762⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4071,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1407 u89 89),Z5263,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u105 Z2231 105),(R (R Z6620 u37 37) u101 101),(R u105 Z2231 105),(R u105 Z2231 105)⟩,Z3156⟩,⟨⟨Z519,Z4487,Z519,Z519⟩,⟨(R u32 Z1578 32),Z5630,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7268 u37 37) u74 74) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3341⟩,⟨⟨(R Z723 u74 74),Z4807,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1821,Z5868,Z1821,Z1821⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z7810 u37 37) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩,Z3559⟩,⟨⟨(R u21 Z1044 21),Z5092,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2030,(R (R (R Z6202 u37 37) u74 74) u101 101),Z2030,Z2030⟩,Z2979,Z3821⟩⟩,⟨⟨⟨Z304,Z4151,Z304,Z304⟩,⟨(R u96 Z1445 96),Z5304,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),Z6708,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3207⟩,⟨⟨Z567,Z4607,Z567,Z567⟩,⟨(R u32 Z1628 32),Z5724,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2466 48),(R Z7434 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3413⟩,⟨⟨Z765,Z4899,Z765,Z765⟩,⟨Z1853,Z5978,Z1853,Z1853⟩,(R Z2808 u51 51),Z3639⟩,⟨⟨Z1148,Z5138,Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R (R Z6317 u37 37) u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3020 u51 51) u57 57),Z3852⟩⟩⟩,⟨⟨⟨⟨Z161,Z3877,Z161,Z161⟩,⟨(R u96 Z1235 96),Z5186,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2154,Z6536,Z2154,Z2154⟩,Z3075⟩,⟨⟨Z354,Z4247,Z354,Z354⟩,⟨(R (R Z1514 u85 85) u89 89),Z5480,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R Z6935 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3261⟩,⟨⟨(R Z639 u9 9),Z4703,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1657 96),Z5785,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2515 113),(R (R (R Z7689 u37 37) u89 89) u101 101),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3454⟩,⟨⟨Z936,Z4985,Z936,Z936⟩,⟨Z1950,Z6066,Z1950,Z1950⟩,Z2841,Z3715⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4015,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R Z1333 u18 18),Z5241,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R Z2211 u41 41),(R Z6582 u118 118),(R Z2211 u41 41),(R Z2211 u41 41)⟩,(R Z3131 u57 57)⟩,⟨⟨(R u65 Z443 65),Z4399,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1549 96),Z5565,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R (R Z7146 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3322⟩,⟨⟨Z677,Z4760,Z677,Z677⟩,⟨Z1765,Z5837,Z1765,Z1765⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7770 u37 37) u101 101),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3521⟩,⟨⟨(R u82 Z1016 82),Z5064,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2009,(R (R Z6140 u37 37) u101 101),Z2009,Z2009⟩,(R u113 (R u105 Z2933 105) 113),Z3767⟩⟩,⟨⟨⟨Z282,Z4091,Z282,Z282⟩,⟨Z1411,Z5267,Z1411,Z1411⟩,⟨(R u48 Z2243 48),(R (R Z6628 u37 37) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3165⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4511,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),Z5658,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R (R Z7299 u37 37) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3357⟩,⟨⟨Z737,Z4817,Z737,Z737⟩,⟨Z1834,Z5872,Z1834,Z1834⟩,⟨Z2750,(R (R Z7814 u37 37) u101 101),Z2750,Z2750⟩,Z3566⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5100,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u48 Z2039 48),(R Z6228 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2988,Z3827⟩⟩,⟨⟨⟨Z314,Z4175,Z314,Z314⟩,⟨(R u96 Z1452 96),Z5312,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3222⟩,⟨⟨Z590,Z4623,Z590,Z590⟩,⟨(R u32 Z1636 32),Z5738,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2473 112),Z7452,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3422⟩,⟨⟨Z773,Z4906,Z773,Z773⟩,⟨Z1858,Z5996,Z1858,Z1858⟩,Z2815,Z3647⟩,⟨⟨Z1173,Z5142,Z1173,Z1173⟩,⟨(R u105 Z2112 105),Z6328,(R u105 Z2112 105),(R u105 Z2112 105)⟩,Z3032,Z3857⟩⟩⟩,⟨⟨⟨⟨Z184,Z3881,Z184,Z184⟩,⟨(R u96 Z1242 96),Z5203,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2162,(R (R Z6540 u37 37) u101 101),Z2162,Z2162⟩,Z3093⟩,⟨⟨Z375,Z4299,Z375,Z375⟩,⟨Z1519,Z5524,Z1519,Z1519⟩,⟨(R u48 Z2361 48),(R (R Z6993 u37 37) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z648,Z4723,Z648,Z648⟩,⟨Z1712,Z5808,Z1712,Z1712⟩,⟨Z2646,(R (R (R Z7706 u37 37) u89 89) u101 101),Z2646,Z2646⟩,Z3465⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5015,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1972 u101 101),(R Z6084 u118 118),(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z2864,Z3733⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4039,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1364,Z5252,Z1364,Z1364⟩,⟨(R u105 Z2218 105),Z6600,(R u105 Z2218 105),(R u105 Z2218 105)⟩,Z3140⟩,⟨⟨Z472,Z4415,Z472,Z472⟩,⟨(R u96 Z1559 96),Z5585,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7180 u37 37) u74 74) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3326⟩,⟨⟨Z689,Z4769,Z689,Z689⟩,⟨(R (R Z1788 u3 3) u51 51),Z5852,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2681,(R (R Z7774 u37 37) u101 101),Z2681,Z2681⟩,Z3527⟩,⟨⟨Z1022,Z5068,Z1022,Z1022⟩,⟨Z2022,(R Z6152 u118 118),Z2022,Z2022⟩,Z2959,Z3774⟩⟩,⟨⟨⟨Z289,Z4107,Z289,Z289⟩,⟨(R u32 Z1420 32),Z5277,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),Z6670,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3176⟩,⟨⟨Z548,Z4539,Z548,Z548⟩,⟨(R u96 Z1602 96),Z5686,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2436 112),(R (R Z7362 u37 37) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3388⟩,⟨⟨Z741,Z4848,Z741,Z741⟩,⟨Z1844,Z5930,Z1844,Z1844⟩,(R Z2757 u50 50),Z3615⟩,⟨⟨(R u21 Z1098 21),Z5107,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u48 Z2048 48),Z6272,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z2996 u114 114),Z3831⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4199,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1466,Z5413,Z1466,Z1466⟩,⟨Z2305,(R (R (R Z6831 u37 37) u89 89) u101 101),Z2305,Z2305⟩,Z3229⟩,⟨⟨Z616,Z4643,Z616,Z616⟩,⟨(R u96 Z1645 96),Z5745,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7463 u37 37) u101 101) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3428⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4915,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1864,Z6008,Z1864,Z1864⟩,Z2822,Z3654⟩,⟨⟨(R Z1198 u85 85),Z5146,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u105 Z2119 105),(R (R Z6420 u37 37) u101 101),(R u105 Z2119 105),(R u105 Z2119 105)⟩,Z3044,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3868,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1215 32),Z5164,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u105 (R Z2130 u97 97) 105),(R (R (R Z6504 u37 37) u89 89) u101 101),(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,(R Z3051 u115 115)⟩,⟨⟨Z340,Z4219,Z340,Z340⟩,⟨(R u21 Z1480 21),Z5429,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u105 Z2328 105),(R (R Z6859 u37 37) u101 101),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3236⟩,⟨⟨Z626,Z4667,Z626,Z626⟩,⟨(R u96 Z1650 96),Z5750,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7580 u37 37) u89 89) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3437⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4927,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1869,Z6022,Z1869,Z1869⟩,Z2833,Z3674⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3886,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5224,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u105 Z2170 105),Z6568,(R u105 Z2170 105),(R u105 Z2170 105)⟩,Z3105⟩,⟨⟨Z386,Z4355,Z386,Z386⟩,⟨(R u32 Z1531 32),Z5540,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z665,Z4742,Z665,Z665⟩,⟨(R (R Z1737 u2 2) u50 50),Z5815,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7733 u37 37) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3506⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5057,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1977,(R Z6104 u74 74),Z1977,Z1977⟩,(R Z2890 u118 118),Z3759⟩⟩,⟨⟨⟨Z262,Z4059,Z262,Z262⟩,⟨Z1380,Z5260,Z1380,Z1380⟩,⟨(R u105 Z2228 105),(R (R Z6614 u37 37) u101 101),(R u105 Z2228 105),(R u105 Z2228 105)⟩,Z3153⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4463,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),Z5624,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3335⟩,⟨⟨(R Z719 u74 74),Z4799,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5864,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z7807 u37 37) u101 101),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3553⟩,⟨⟨(R u82 Z1030 82),Z5077,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z2027 u101 101),Z6162,(R Z2027 u101 101),(R Z2027 u101 101)⟩,(R (R Z2970 u50 50) u57 57),Z3810⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4135,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1432 32),Z5293,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),(R Z6688 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3190⟩,⟨⟨(R Z563 u67 67),Z4579,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1607 96),Z5707,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2461 48),(R (R Z7375 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3397⟩,⟨⟨Z748,Z4868,Z748,Z748⟩,⟨Z1850,Z5958,Z1850,Z1850⟩,Z2796,Z3620⟩,⟨⟨(R u82 Z1133 82),Z5132,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u112 Z2065 112),Z6284,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3006,Z3848⟩⟩⟩,⟨⟨⟨⟨Z158,Z3873,Z158,Z158⟩,⟨(R u32 Z1221 32),Z5183,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u105 (R Z2135 u97 97) 105),(R Z6524 u89 89),(R u105 (R Z2135 u97 97) 105),(R u105 (R Z2135 u97 97) 105)⟩,Z3056⟩,⟨⟨(R Z351 u67 67),Z4235,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1485,Z5464,Z1485,Z1485⟩,⟨(R Z2345 u101 101),(R (R Z6893 u37 37) u101 101),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3254⟩,⟨⟨Z633,Z4683,Z633,Z633⟩,⟨(R u96 Z1654 96),Z5759,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2487 112),(R (R Z7608 u37 37) u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3447⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4957,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1944,(R Z6036 u74 74),Z1944,Z1944⟩,(R Z2838 u115 115),Z3684⟩⟩,⟨⟨⟨Z194,Z3999,Z194,Z194⟩,⟨Z1307,Z5231,Z1307,Z1307⟩,⟨Z2207,(R (R Z6572 u37 37) u101 101),Z2207,Z2207⟩,Z3115⟩,⟨⟨Z403,Z4375,Z403,Z403⟩,⟨(R u32 Z1535 32),Z5562,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3319⟩,⟨⟨Z670,Z4754,Z670,Z670⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5832,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2673,(R (R Z7745 u37 37) u101 101),Z2673,Z2673⟩,Z3515⟩,⟨⟨Z1008,Z5061,Z1008,Z1008⟩,⟨(R Z1999 u37 37),Z6120,(R Z1999 u37 37),(R Z1999 u37 37)⟩,(R u113 Z2924 113),Z3763⟩⟩,⟨⟨⟨Z276,Z4075,Z276,Z276⟩,⟨(R Z1408 u89 89),Z5264,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2235,(R (R Z6622 u37 37) u101 101),Z2235,Z2235⟩,Z3157⟩,⟨⟨Z522,Z4499,Z522,Z522⟩,⟨(R u32 Z1579 32),Z5643,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z7269 u37 37) u74 74) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3351⟩,⟨⟨Z724,Z4812,Z724,Z724⟩,⟨Z1822,Z5869,Z1822,Z1822⟩,⟨Z2736,(R (R (R Z7811 u37 37) u101 101) u118 118),Z2736,Z2736⟩,Z3560⟩,⟨⟨(R u21 Z1057 21),Z5093,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u48 Z2032 48),(R Z6212 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2982,Z3823⟩⟩,⟨⟨⟨Z308,Z4159,Z308,Z308⟩,⟨(R u96 Z1446 96),Z5305,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),Z6710,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3208 u118 118)⟩,⟨⟨Z569,Z4611,Z569,Z569⟩,⟨(R u32 Z1629 32),Z5727,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2467 48),(R Z7435 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3415⟩,⟨⟨Z768,Z4900,Z768,Z768⟩,⟨Z1854,(R Z5986 u89 89),Z1854,Z1854⟩,(R Z2809 u51 51),Z3641⟩,⟨⟨(R u21 Z1160 21),Z5139,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2073 112),(R (R Z6318 u37 37) u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3023 u51 51) u57 57),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3878,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z5189,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2155,(R (R Z6537 u37 37) u101 101),Z2155,Z2155⟩,Z3077⟩,⟨⟨Z365,Z4251,Z365,Z365⟩,⟨(R Z1516 u85 85),Z5501,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2351 48),Z6945,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3262⟩,⟨⟨(R Z644 u9 9),Z4711,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1658 96),Z5788,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z7696 u89 89),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3456⟩,⟨⟨Z941,Z4994,Z941,Z941⟩,⟨Z1963,(R (R Z6070 u37 37) u101 101),Z1963,Z1963⟩,Z2843,Z3716⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4019,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u82 Z1348 82),Z5242,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2212 u41 41),(R Z6584 u118 118),(R Z2212 u41 41),(R Z2212 u41 41)⟩,Z3133⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4403,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u96 Z1556 96),Z5581,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,(R (R (R Z7147 u37 37) u101 101) u118 118),Z2401,Z2401⟩,Z3323⟩,⟨⟨Z678,Z4762,Z678,Z678⟩,⟨Z1770,Z5848,Z1770,Z1770⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R (R Z7771 u37 37) u101 101) u118 118),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3522⟩,⟨⟨(R u82 Z1017 82),Z5065,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2010,Z6146,Z2010,Z2010⟩,(R u113 (R u105 Z2936 105) 113),Z3769⟩⟩,⟨⟨⟨Z283,Z4095,Z283,Z283⟩,⟨(R Z1412 u89 89),Z5268,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2247 48),(R Z6656 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3166⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4527,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),Z5671,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),(R (R Z7324 u37 37) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3372⟩,⟨⟨Z738,Z4822,Z738,Z738⟩,⟨Z1839,Z5883,Z1839,Z1839⟩,⟨Z2754,(R (R Z7815 u37 37) u101 101),Z2754,Z2754⟩,Z3572⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5101,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u48 Z2041 48),(R (R Z6262 u37 37) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2991,Z3828⟩⟩,⟨⟨⟨Z315,Z4183,Z315,Z315⟩,⟨(R u96 Z1456 96),Z5362,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),(R (R Z6771 u37 37) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3223⟩,⟨⟨Z591,Z4631,Z591,Z591⟩,⟨(R u32 Z1642 32),Z5739,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),(R (R Z7453 u37 37) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3424⟩,⟨⟨Z774,Z4909,Z774,Z774⟩,⟨Z1859,(R (R Z5998 u37 37) u101 101),Z1859,Z1859⟩,Z2816,Z3649⟩,⟨⟨Z1193,Z5143,Z1193,Z1193⟩,⟨(R u105 Z2113 105),Z6340,(R u105 Z2113 105),(R u105 Z2113 105)⟩,Z3035,Z3858⟩⟩⟩,⟨⟨⟨⟨Z185,Z3882,Z185,Z185⟩,⟨(R u96 Z1244 96),Z5211,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u105 Z2164 105),Z6548,(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3099⟩,⟨⟨Z377,Z4303,Z377,Z377⟩,⟨(R u32 Z1520 32),Z5528,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),(R (R Z7001 u37 37) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z650,Z4727,Z650,Z650⟩,⟨Z1723,Z5810,Z1723,Z1723⟩,⟨Z2647,(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),Z2647,Z2647⟩,Z3500⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5028,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1973 u101 101) u118 118),Z6092,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,Z2865,Z3737⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4043,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1373,Z5253,Z1373,Z1373⟩,⟨(R u105 Z2219 105),(R (R Z6606 u37 37) u101 101),(R u105 Z2219 105),(R u105 Z2219 105)⟩,Z3141⟩,⟨⟨Z475,Z4419,Z475,Z475⟩,⟨(R u96 Z1560 96),Z5586,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7194 u37 37) u74 74) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3327⟩,⟨⟨Z690,Z4773,Z690,Z690⟩,⟨(R (R Z1789 u3 3) u51 51),Z5857,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u49 Z2682 49),(R (R Z7775 u37 37) u101 101),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3528⟩,⟨⟨Z1023,Z5069,Z1023,Z1023⟩,⟨Z2023,Z6154,Z2023,Z2023⟩,Z2962,Z3793⟩⟩,⟨⟨⟨Z293,Z4111,Z293,Z293⟩,⟨(R u32 Z1425 32),Z5280,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z6672,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3180⟩,⟨⟨Z557,Z4543,Z557,Z557⟩,⟨(R u96 Z1603 96),Z5692,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2437 112),(R (R Z7371 u37 37) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3392⟩,⟨⟨Z742,Z4853,Z742,Z742⟩,⟨Z1845,(R Z5934 u118 118),Z1845,Z1845⟩,(R Z2759 u50 50),Z3616⟩,⟨⟨(R u21 Z1099 21),Z5110,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u48 Z2050 48),(R Z6274 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2997 u114 114),Z3832⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4203,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1472,Z5414,Z1472,Z1472⟩,⟨Z2311,(R (R Z6840 u37 37) u101 101),Z2311,Z2311⟩,Z3232⟩,⟨⟨(R Z617 u74 74),Z4647,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1646 96),Z5746,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),(R (R Z7464 u37 37) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3430⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4916,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1865,(R Z6012 u118 118),Z1865,Z1865⟩,Z2823,Z3656⟩,⟨⟨Z1199,Z5147,Z1199,Z1199⟩,⟨(R u105 Z2121 105),(R Z6432 u118 118),(R u105 Z2121 105),(R u105 Z2121 105)⟩,(R Z3046 u115 115),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3869,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1216 32),Z5167,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u105 (R Z2131 u97 97) 105),(R Z6510 u89 89),(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,Z3052⟩,⟨⟨(R Z347 u67 67),Z4223,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1482,Z5450,Z1482,Z1482⟩,⟨(R u105 Z2333 105),(R (R Z6860 u37 37) u101 101),(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3248⟩,⟨⟨Z627,Z4671,Z627,Z627⟩,⟨(R u96 Z1651 96),Z5752,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),(R (R Z7589 u37 37) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3439⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4929,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1870,Z6026,Z1870,Z1870⟩,(R Z2834 u115 115),Z3675⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3975,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5225,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2188 u74 74),(R (R Z6569 u37 37) u101 101),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3107⟩,⟨⟨Z392,Z4359,Z392,Z392⟩,⟨(R u32 Z1532 32),Z5541,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),(R (R Z7060 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z666,Z4743,Z666,Z666⟩,⟨Z1749,Z5816,Z1749,Z1749⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7742 u37 37) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3510⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5058,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1995,Z6106,Z1995,Z1995⟩,Z2891,Z3760⟩⟩,⟨⟨⟨Z263,Z4063,Z263,Z263⟩,⟨Z1383,Z5261,Z1383,Z1383⟩,⟨(R u105 Z2229 105),(R (R Z6616 u37 37) u101 101),(R u105 Z2229 105),(R u105 Z2229 105)⟩,Z3154⟩,⟨⟨Z512,Z4471,Z512,Z512⟩,⟨(R u32 Z1575 32),Z5625,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3337⟩,⟨⟨(R Z720 u74 74),Z4803,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5865,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R (R Z7808 u37 37) u101 101) u118 118),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3555⟩,⟨⟨(R u82 Z1031 82),Z5083,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2028,Z6166,Z2028,Z2028⟩,(R (R Z2971 u50 50) u57 57),Z3818⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4143,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1440 96),Z5298,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z6692,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3191⟩,⟨⟨(R Z564 u67 67),Z4583,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1608 96),Z5712,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2462 48),(R (R Z7376 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3399⟩,⟨⟨Z749,Z4870,Z749,Z749⟩,⟨Z1851,(R Z5964 u74 74),Z1851,Z1851⟩,Z2797,Z3632⟩,⟨⟨(R u82 Z1138 82),Z5133,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u112 Z2067 112),Z6288,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3009,Z3849⟩⟩⟩,⟨⟨⟨⟨Z159,Z3874,Z159,Z159⟩,⟨(R u96 Z1229 96),Z5184,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R Z6526 u89 89),Z2136,Z2136⟩,Z3061⟩,⟨⟨(R Z352 u67 67),Z4239,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u21 Z1486 21),Z5473,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2348,(R (R (R Z6909 u37 37) u74 74) u101 101),Z2348,Z2348⟩,Z3258⟩,⟨⟨Z634,Z4687,Z634,Z634⟩,⟨(R u96 Z1655 96),Z5760,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2500 49),(R (R Z7609 u37 37) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3451⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4971,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1946 u37 37),Z6062,(R Z1946 u37 37),(R Z1946 u37 37)⟩,(R Z2839 u115 115),Z3688⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4003,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1317,Z5235,Z1317,Z1317⟩,⟨Z2209,Z6578,Z2209,Z2209⟩,Z3121⟩,⟨⟨Z404,Z4379,Z404,Z404⟩,⟨(R u96 Z1546 96),Z5563,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2388 112),(R (R Z7129 u37 37) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3320⟩,⟨⟨Z671,Z4757,Z671,Z671⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5835,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2674,(R (R Z7746 u37 37) u101 101),Z2674,Z2674⟩,Z3517⟩,⟨⟨Z1014,Z5062,Z1014,Z1014⟩,⟨(R Z2000 u37 37),(R Z6126 u89 89),(R Z2000 u37 37),(R Z2000 u37 37)⟩,(R u113 (R u105 Z2927 105) 113),Z3764⟩⟩,⟨⟨⟨Z277,Z4079,Z277,Z277⟩,⟨(R Z1409 u89 89),Z5265,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2240,(R (R Z6624 u37 37) u101 101),Z2240,Z2240⟩,Z3158⟩,⟨⟨Z531,Z4503,Z531,Z531⟩,⟨(R u32 Z1580 32),Z5649,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7270 u37 37) u74 74) u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3352⟩,⟨⟨Z735,Z4814,Z735,Z735⟩,⟨Z1824,Z5870,Z1824,Z1824⟩,⟨Z2748,(R (R Z7812 u37 37) u101 101),Z2748,Z2748⟩,Z3561⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5094,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2035 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2984,Z3825⟩⟩,⟨⟨⟨Z309,Z4167,Z309,Z309⟩,⟨(R u96 Z1450 96),Z5306,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),Z6712,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3210 u118 118)⟩,⟨⟨Z574,Z4615,Z574,Z574⟩,⟨(R u32 Z1631 32),Z5733,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7436 u37 37) u89 89) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3418⟩,⟨⟨Z771,Z4903,Z771,Z771⟩,⟨Z1856,Z5992,Z1856,Z1856⟩,(R Z2810 u51 51),Z3642⟩,⟨⟨(R u21 Z1161 21),Z5140,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2074 112),(R (R Z6319 u37 37) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3025 u51 51) u57 57),Z3855⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3879,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),Z5192,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2156,(R (R Z6538 u37 37) u101 101),Z2156,Z2156⟩,Z3078⟩,⟨⟨Z366,Z4275,Z366,Z366⟩,⟨(R (R Z1517 u85 85) u89 89),Z5505,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),(R (R (R Z6984 u37 37) u89 89) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3264⟩,⟨⟨Z645,Z4715,Z645,Z645⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5803,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R (R (R Z7697 u37 37) u89 89) u101 101),Z2628,Z2628⟩,Z3460⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5001,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1968,(R (R Z6072 u37 37) u101 101),Z1968,Z1968⟩,Z2853,Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4023,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5247,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2215 u41 41),Z6586,(R Z2215 u41 41),(R Z2215 u41 41)⟩,Z3134⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4407,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u96 Z1557 96),Z5582,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),(R (R Z7149 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3324⟩,⟨⟨Z679,Z4763,Z679,Z679⟩,⟨(R Z1786 u51 51),Z5849,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7772 u37 37) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3524⟩,⟨⟨(R u82 Z1018 82),Z5066,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2020,Z6148,Z2020,Z2020⟩,Z2946,Z3771⟩⟩,⟨⟨⟨Z287,Z4099,Z287,Z287⟩,⟨(R u32 Z1414 32),Z5269,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2248 48),Z6658,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3167⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4531,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),Z5679,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7345 u37 37) u89 89) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3378⟩,⟨⟨Z739,Z4841,Z739,Z739⟩,⟨Z1840,(R Z5887 u74 74),Z1840,Z1840⟩,⟨(R Z2755 u50 50),(R (R Z7816 u37 37) u101 101),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3613⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5104,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u48 Z2044 48),(R (R Z6264 u37 37) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z2993 u114 114),Z3829⟩⟩,⟨⟨⟨Z316,Z4187,Z316,Z316⟩,⟨(R u96 Z1457 96),Z5368,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),(R (R Z6785 u37 37) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3226⟩,⟨⟨(R Z613 u74 74),Z4635,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1643 96),Z5743,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2475 112),Z7460,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3425⟩,⟨⟨Z775,Z4910,Z775,Z775⟩,⟨Z1860,(R (R Z6000 u37 37) u101 101),Z1860,Z1860⟩,Z2817,Z3651⟩,⟨⟨(R Z1195 u85 85),Z5144,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u105 Z2115 105),Z6342,(R u105 Z2115 105),(R u105 Z2115 105)⟩,Z3037,Z3859⟩⟩⟩,⟨⟨⟨⟨Z186,Z3883,Z186,Z186⟩,⟨(R u96 Z1245 96),Z5213,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u105 Z2165 105),(R Z6552 u118 118),(R u105 Z2165 105),(R u105 Z2165 105)⟩,Z3101⟩,⟨⟨Z378,Z4307,Z378,Z378⟩,⟨(R u32 Z1521 32),Z5531,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),(R (R Z7010 u37 37) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z651,Z4731,Z651,Z651⟩,⟨(R Z1734 u2 2),Z5811,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2648,(R (R (R Z7708 u37 37) u89 89) u101 101),Z2648,Z2648⟩,Z3501⟩,⟨⟨Z967,Z5030,Z967,Z967⟩,⟨(R (R Z1974 u101 101) u118 118),Z6094,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z2866,Z3739⟩⟩,⟨⟨⟨Z247,Z4047,Z247,Z247⟩,⟨Z1374,Z5257,Z1374,Z1374⟩,⟨Z2224,(R (R Z6608 u37 37) u101 101),Z2224,Z2224⟩,Z3145⟩,⟨⟨Z478,Z4423,Z478,Z478⟩,⟨(R u96 Z1561 96),Z5592,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7219 u37 37) u74 74) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3328⟩,⟨⟨Z695,Z4774,Z695,Z695⟩,⟨(R (R Z1791 u3 3) u51 51),Z5859,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2686 49),(R (R (R Z7803 u37 37) u101 101) u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3531⟩,⟨⟨Z1024,Z5070,Z1024,Z1024⟩,⟨(R Z2024 u101 101),Z6156,(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z2965,Z3794⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4115,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1426 32),Z5284,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R Z6680 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3181⟩,⟨⟨(R Z559 u67 67),Z4547,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1604 96),Z5703,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z7372 u37 37) u101 101) u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3393⟩,⟨⟨Z743,Z4854,Z743,Z743⟩,⟨Z1846,Z5951,Z1846,Z1846⟩,Z2787,Z3617⟩,⟨⟨(R u21 Z1103 21),Z5116,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u112 Z2058 112),(R Z6276 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2998 u114 114),Z3842⟩⟩,⟨⟨⟨Z329,Z4207,Z329,Z329⟩,⟨(R u21 Z1474 21),Z5417,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R (R Z2316 u37 37) u41 41),(R (R Z6848 u37 37) u101 101),(R (R Z2316 u37 37) u41 41),(R (R Z2316 u37 37) u41 41)⟩,Z3233⟩,⟨⟨Z618,Z4655,Z618,Z618⟩,⟨(R u96 Z1647 96),Z5747,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),(R (R Z7465 u37 37) u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3433⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4923,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1866,Z6014,Z1866,Z1866⟩,Z2827,Z3658⟩,⟨⟨(R u32 Z1203 32),Z5152,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u105 Z2122 105),Z6440,(R u105 Z2122 105),(R u105 Z2122 105)⟩,(R Z3047 u115 115),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3870,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u32 Z1218 32),Z5173,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u105 (R Z2133 u97 97) 105),(R Z6512 u89 89),(R u105 (R Z2133 u97 97) 105),(R u105 (R Z2133 u97 97) 105)⟩,Z3054⟩,⟨⟨(R Z348 u67 67),Z4227,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u21 Z1483 21),Z5453,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u105 Z2334 105),(R (R Z6861 u37 37) u101 101),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3250⟩,⟨⟨Z628,Z4675,Z628,Z628⟩,⟨(R u96 Z1652 96),Z5753,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),(R (R Z7597 u37 37) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3443⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4931,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,(R Z2835 u115 115),Z3680⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3979,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5227,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2189,(R (R Z6570 u37 37) u101 101),Z2189,Z2189⟩,Z3108⟩,⟨⟨Z400,Z4363,Z400,Z400⟩,⟨(R u32 Z1533 32),Z5543,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2385 112),(R (R Z7074 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3317⟩,⟨⟨Z667,Z4745,Z667,Z667⟩,⟨(R (R Z1759 u97 97) u114 114),Z5820,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2671,(R (R (R Z7743 u37 37) u101 101) u118 118),Z2671,Z2671⟩,Z3512⟩,⟨⟨Z989,Z5059,Z989,Z989⟩,⟨Z1996,Z6110,Z1996,Z1996⟩,(R Z2892 u118 118),Z3761⟩⟩,⟨⟨⟨Z267,Z4067,Z267,Z267⟩,⟨Z1406,Z5262,Z1406,Z1406⟩,⟨(R u105 Z2230 105),(R (R Z6618 u37 37) u101 101),(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z3155⟩,⟨⟨Z518,Z4483,Z518,Z518⟩,⟨(R u32 Z1576 32),Z5629,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3339⟩,⟨⟨Z721,Z4805,Z721,Z721⟩,⟨Z1818,Z5866,Z1818,Z1818⟩,⟨(R u113 Z2718 113),(R (R (R Z7809 u37 37) u101 101) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3557⟩,⟨⟨Z1040,Z5091,Z1040,Z1040⟩,⟨(R Z2029 u101 101),Z6168,(R Z2029 u101 101),(R Z2029 u101 101)⟩,Z2978,Z3820⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,⟨(R u96 Z1444 96),Z5303,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z6698,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3205 u118 118)⟩,⟨⟨Z565,Z4587,Z565,Z565⟩,⟨(R u32 Z1627 32),Z5720,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2465 48),(R (R Z7415 u37 37) u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3412⟩,⟨⟨Z761,Z4875,Z761,Z761⟩,⟨Z1852,Z5966,Z1852,Z1852⟩,Z2807,Z3633⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5137,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2070 112),Z6290,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3018,Z3850⟩⟩⟩,⟨⟨⟨⟨Z160,Z3875,Z160,Z160⟩,⟨(R u96 Z1232 96),Z5185,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2153,(R Z6532 u89 89),Z2153,Z2153⟩,Z3067⟩,⟨⟨Z353,Z4243,Z353,Z353⟩,⟨(R (R Z1513 u85 85) u89 89),Z5478,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2349 48),(R (R Z6924 u37 37) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3260⟩,⟨⟨Z638,Z4695,Z638,Z638⟩,⟨(R u96 Z1656 96),Z5784,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z7610 u37 37) u101 101),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3452⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4979,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1948 u37 37),Z6064,(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z2840,Z3708⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4011,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1329 u18 18),Z5236,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2210 u41 41),Z6580,(R Z2210 u41 41),(R Z2210 u41 41)⟩,(R Z3130 u57 57)⟩,⟨⟨Z405,Z4387,Z405,Z405⟩,⟨(R u96 Z1548 96),Z5564,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),(R (R Z7137 u37 37) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3321⟩,⟨⟨Z676,Z4758,Z676,Z676⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5836,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7747 u37 37) u101 101),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3519⟩,⟨⟨(R Z1015 u18 18),Z5063,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z2002,(R (R Z6138 u37 37) u101 101),Z2002,Z2002⟩,(R u113 Z2930 113),Z3765⟩⟩,⟨⟨⟨Z281,Z4083,Z281,Z281⟩,⟨(R Z1410 u89 89),Z5266,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2242,(R (R Z6626 u37 37) u101 101),Z2242,Z2242⟩,Z3163⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4507,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),Z5652,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7271 u37 37) u74 74) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3355⟩,⟨⟨Z736,Z4816,Z736,Z736⟩,⟨Z1828,Z5871,Z1828,Z1828⟩,⟨Z2749,(R (R Z7813 u37 37) u101 101),Z2749,Z2749⟩,Z3564⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5097,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u48 Z2038 48),(R Z6224 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2985,Z3826⟩⟩,⟨⟨⟨Z310,Z4171,Z310,Z310⟩,⟨(R u96 Z1451 96),Z5309,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),(R (R Z6740 u37 37) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3211⟩,⟨⟨Z588,Z4619,Z588,Z588⟩,⟨(R u32 Z1633 32),Z5734,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2472 112),(R (R Z7445 u37 37) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3420⟩,⟨⟨Z772,Z4904,Z772,Z772⟩,⟨Z1857,Z5994,Z1857,Z1857⟩,(R Z2813 u51 51),Z3644⟩,⟨⟨(R u21 Z1164 21),Z5141,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u105 Z2110 105),(R (R Z6320 u37 37) u101 101),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3031,Z3856⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3880,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z5197,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2158 u41 41),(R (R Z6539 u37 37) u101 101),(R Z2158 u41 41),(R Z2158 u41 41)⟩,Z3080⟩,⟨⟨Z372,Z4287,Z372,Z372⟩,⟨(R (R Z1518 u85 85) u89 89),Z5508,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),(R Z6991 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z647,Z4719,Z647,Z647⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5807,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R Z7704 u89 89),Z2645,Z2645⟩,Z3464⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5007,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6080,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z2862,Z3724⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4035,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1360,Z5250,Z1360,Z1360⟩,⟨(R u105 Z2217 105),Z6598,(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3139⟩,⟨⟨Z471,Z4411,Z471,Z471⟩,⟨(R u96 Z1558 96),Z5583,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),(R (R Z7150 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3325⟩,⟨⟨Z680,Z4767,Z680,Z680⟩,⟨(R Z1787 u3 3),Z5850,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2679 u115 115),(R (R Z7773 u37 37) u101 101),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3525⟩,⟨⟨(R u82 Z1019 82),Z5067,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2021,(R Z6150 u118 118),Z2021,Z2021⟩,Z2958,Z3773⟩⟩,⟨⟨⟨Z288,Z4103,Z288,Z288⟩,⟨(R u32 Z1419 32),Z5272,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z6664,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3175⟩,⟨⟨Z541,Z4535,Z541,Z541⟩,⟨(R u96 Z1601 96),Z5681,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),(R (R Z7354 u37 37) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3385⟩,⟨⟨Z740,Z4843,Z740,Z740⟩,⟨Z1843,(R (R Z5922 u37 37) u101 101),Z1843,Z1843⟩,⟨(R Z2756 u50 50),(R (R Z7817 u37 37) u101 101),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3614⟩,⟨⟨Z1095,Z5106,Z1095,Z1095⟩,⟨(R u48 Z2047 48),Z6270,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2994 u114 114),Z3830⟩⟩,⟨⟨⟨Z320,Z4195,Z320,Z320⟩,⟨(R u96 Z1458 96),Z5389,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,(R (R Z6810 u37 37) u101 101),Z2295,Z2295⟩,Z3228⟩,⟨⟨(R Z614 u74 74),Z4639,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1644 96),Z5744,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),(R (R Z7462 u37 37) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3427⟩,⟨⟨Z777,Z4912,Z777,Z777⟩,⟨Z1863,Z6006,Z1863,Z1863⟩,Z2821,Z3653⟩,⟨⟨(R Z1196 u85 85),Z5145,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u105 Z2116 105),(R (R Z6418 u37 37) u101 101),(R u105 Z2116 105),(R u105 Z2116 105)⟩,Z3038,Z3860⟩⟩⟩,⟨⟨⟨⟨Z187,Z3884,Z187,Z187⟩,⟨(R u96 Z1247 96),Z5217,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u105 Z2167 105),Z6560,(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3103⟩,⟨⟨Z379,Z4323,Z379,Z379⟩,⟨(R u32 Z1522 32),Z5536,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),(R (R Z7013 u37 37) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z652,Z4733,Z652,Z652⟩,⟨(R (R Z1735 u2 2) u50 50),Z5813,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7710 u37 37) u89 89) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3503⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5053,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1975 u101 101) u118 118),Z6096,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,(R Z2887 u118 118),Z3756⟩⟩,⟨⟨⟨Z251,Z4051,Z251,Z251⟩,⟨Z1375,Z5258,Z1375,Z1375⟩,⟨(R u105 Z2226 105),(R (R (R Z6610 u37 37) u101 101) u118 118),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3146⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4455,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1572,Z5597,Z1572,Z1572⟩,⟨(R u48 Z2407 48),(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3331⟩,⟨⟨Z697,Z4775,Z697,Z697⟩,⟨Z1796,Z5862,Z1796,Z1796⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R Z7804 u37 37) u101 101),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3536⟩,⟨⟨Z1025,Z5071,Z1025,Z1025⟩,⟨(R Z2025 u101 101),Z6158,(R Z2025 u101 101),(R Z2025 u101 101)⟩,(R (R Z2967 u50 50) u57 57),Z3797⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4119,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1430 32),Z5286,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),(R Z6684 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3182⟩,⟨⟨(R Z560 u67 67),Z4551,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1605 96),Z5704,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),(R (R Z7373 u37 37) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3394⟩,⟨⟨Z746,Z4859,Z746,Z746⟩,⟨Z1847,Z5954,Z1847,Z1847⟩,Z2789,Z3618⟩,⟨⟨(R u21 Z1105 21),Z5122,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2061 112),Z6278,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2999,Z3845⟩⟩,⟨⟨⟨Z334,Z4211,Z334,Z334⟩,⟨Z1476,Z5422,Z1476,Z1476⟩,⟨(R Z2319 u37 37),(R (R Z6857 u37 37) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3234⟩,⟨⟨Z621,Z4659,Z621,Z621⟩,⟨(R u96 Z1648 96),Z5748,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),(R (R Z7466 u37 37) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3434⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4924,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1867,Z6018,Z1867,Z1867⟩,Z2828,Z3660⟩,⟨⟨(R u32 Z1209 32),Z5157,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u105 Z2125 105),Z6446,(R u105 Z2125 105),(R u105 Z2125 105)⟩,(R Z3049 u115 115),Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25825 ok25825)
