import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32910 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 137449960325156) (lf 1106053)) (node (lf 12819226767) (lf 8043735281518988918842) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 1157560357721391178) (lf 5436465169) (lf 5436465169)) (node (lf 139104664461525) (lf 7305649321597894688782) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 96217938911367) (lf 9372080975723843518480) (lf 115455969345586) (lf 96217938911367)) (node (lf 1107989974287311014) (lf 10805084168) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101266) (lf 108856348950536) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13946306040904549089338) (lf 135249460641806) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 981886983952629915) (lf 9371846795140289593372) (lf 8560235117180634153034) (lf 981886983952629915)) (node (lf 12819325103) (lf 90170758299670) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 127550597431304) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 115455969345558) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 9372026945722454507560) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 891803996489564198) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1044912086343630860) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 945840591391571994) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1188989886728896521) (lf 1135014319756378152) (lf 891803992932794406) (lf 1188989886728896521)) (node (lf 16174686383) (lf 9298239987019668127816) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 1319020) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537855774774) (lf 9002758783581515202574) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 114908697059469) (lf 7895963151853741735960) (lf 945864778902454340) (lf 114908697059469)) (node (lf 12416622761) (lf 141303753916424) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 1107970178647539720) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 1125984577425457174) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832345229) (lf 7896026205547059920926) (lf 127557442535506) (lf 14832345229)) (node (lf 1564833) (lf 10805411862) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 8559928838321111941132) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 1126035154961088534) (lf 3178789) (lf 3178789))) (node (node (lf 1035923583082487942) (lf 7600959373956556062766) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107537483) (lf 108856349179937) (lf 6107537483) (lf 6107537483)) (node (lf 9150634525732254580904) (lf 7748542315054057996300) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490145) (lf 137449289236506) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42334217707533) (lf 6715317483540607893520) (lf 9003056034351061729318) (lf 42334217707533)) (node (lf 64324987412517) (lf 9371909873022863589454) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995625029) (lf 76967290437640) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 1044913185855406094) (lf 2039929) (lf 2039929))) (node (node (lf 116560313417860) (lf 6641539521041959993372) (lf 884804) (lf 116560313417860)) (node (lf 1126004373065261210) (lf 141296640294924) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139091) (lf 11140382728) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 1125991174495322134) (lf 2105473) (lf 2105473))) (node (node (lf 122606218076303) (lf 9298140884738121613342) (lf 137455329034356) (lf 122606218076303)) (node (lf 46734412161093) (lf 891801247240732698) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 1098955282677153804) (lf 1827025) (lf 1827025)) (node (lf 3195187) (lf 747682207786909722) (lf 3195187) (lf 3195187))) (node (node (lf 128105521160359) (lf 7600977391653600460852) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625468997) (lf 141304022384690) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408012) (lf 134149814779916) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3195245) (lf 90167201644580) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1171471) (lf 7527091316375616405520) (lf 909835981346619442) (lf 1171471)) (node (lf 65424767508519) (lf 9298276037806919712880) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232641470487) (lf 78068681129992) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302006923448) (lf 111060204470286) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1269787) (lf 6862972507520915324956) (lf 115462009143366) (lf 1269787)) (node (lf 16980091061) (lf 909815644944941070) (lf 16980091061) (lf 16980091061)) (node (lf 8191345281055680184474) (lf 557064) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3449251) (lf 909835981346619414) (lf 3449251) (lf 3449251))) (node (node (lf 160531650773029) (lf 8043618178033072422952) (lf 160531650773029) (lf 160531650773029)) (node (lf 127008023060679) (lf 891802896977936420) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 7453223273088327909388) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 84669643653146) (lf 3506497) (lf 3506497))) (node (node (lf 59926403915789) (lf 9371873831031705026614) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300615) (lf 1157540566243360838) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 1098956382188781582) (lf 2007157) (lf 2007157)) (node (lf 3252619) (lf 8560199067492894195748) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1155205) (lf 3383707) (lf 891803990382641190) (lf 1155205)) (node (lf 3288719401) (lf 8855419042361449857082) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 17248698450) (lf 7583965257) (lf 7583965257)) (node (lf 9298276040563618513076) (lf 738668411462385678) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 783713206245908614) (lf 7895909108658213191704) (lf 127550597431346) (lf 783713206245908614)) (node (lf 3825655833) (lf 111055640731656) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 180232) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663513306) (lf 9224480000436622770190) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 33537051025421) (lf 9150566931048665137180) (lf 9003056054142271029322) (lf 33537051025421)) (node (lf 12819292319) (lf 17247387670) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 134148204101640) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 15570108438) (lf 3408153) (lf 3408153))) (node (node (lf 161631296618535) (lf 9371765739143089799212) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107668906183) (lf 1157540564095877158) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 909804095509397516) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277139) (lf 9224317877447106904090) (lf 3277139) (lf 3277139)))) (node (node (node (lf 614413) (lf 963877534855512118) (lf 9224263840848648126502) (lf 614413)) (node (lf 11879653521) (lf 9371900864724097204300) (lf 11879653521) (lf 11879653521)) (node (lf 185823237144659) (lf 141303753916524) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672183) (lf 891790796242960398) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10537345157) (lf 7896026202248525037592) (lf 1107994367903711300) (lf 10537345157)) (node (lf 16711622825) (lf 725164211797442572) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 891802890870751240) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606779068) (lf 945846087204503574) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 17044242358287) (lf 8043618172535514284062) (lf 134154512400466) (lf 17044242358287)) (node (lf 1548449) (lf 141303619682326) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 9076437672385918910476) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 7305649328194964455450) (lf 3309861) (lf 3309861))) (node (node (lf 26940786663461) (lf 7896134300734210031662) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181393995) (lf 115459526115378) (lf 7181393995) (lf 7181393995)) (node (lf 7315742795) (lf 9002920912068589207564) (lf 7315742795) (lf 7315742795)) (node (lf 3195235) (lf 747687702660694052) (lf 3195235) (lf 3195235)))) (node (node (node (lf 112710479126669) (lf 6198817656675055681552) (lf 134151559610406) (lf 112710479126669)) (node (lf 11363716799950966136868) (lf 9372081009808703979598) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564368595) (lf 76969169485832) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955258445145505848) (lf 1125977980356034574) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47832447049751) (lf 7895918118056491204636) (lf 16375513156) (lf 47832447049751)) (node (lf 4094074925) (lf 1157559254048997388) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139035) (lf 108856349179912) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056881) (lf 409622) (lf 1056881) (lf 1056881))) (node (node (lf 999903581619609742) (lf 7379481348182792060968) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 178126521434181) (lf 1044923634571608090) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810641) (lf 693631311784656908) (lf 1810641) (lf 1810641)) (node (lf 3375413) (lf 84666959151130) (lf 3375413) (lf 3375413))) (node (node (lf 8560118009301034123428) (lf 9371864822732938641460) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849485) (lf 141301337702468) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 9224479999337111142412) (lf 1974385) (lf 1974385)) (node (lf 3408241) (lf 909817289648930852) (lf 3408241) (lf 3408241)))) (node (node (node (lf 25840603766799) (lf 8855256889685120040976) (lf 13288128562) (lf 25840603766799)) (node (lf 30239992635415) (lf 141302814277665) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 945833992576417800) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827377979483) (lf 8560235084195285319694) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 3959660571) (lf 8043600157037493141532) (lf 1044943972449714246) (lf 3959660571)) (node (lf 1564735) (lf 1157552657113350158) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 1044943972181000200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 13288128534) (lf 3178761) (lf 3178761))) (node (node (lf 95119098552453) (lf 9371846801737359360040) (lf 95119098552453) (lf 95119098552453)) (node (lf 118211393151111) (lf 1157552658589745188) (lf 118211393151111) (lf 118211393151111)) (node (lf 133056343867586) (lf 9076536751577721241612) (lf 133056343867586) (lf 133056343867586)) (node (lf 3195205) (lf 1125984577425801242) (lf 3195205) (lf 3195205))) (node (node (lf 12684992677) (lf 9150548930943806783542) (lf 12684992677) (lf 12684992677)) (node (lf 113813078204559) (lf 141300532609094) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 6125012664882062114830) (lf 68727329169461) (lf 68727329169461)) (node (lf 3375481) (lf 9076707901557701165092) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 13355835527) (lf 878288799225069596) (lf 91266713419814) (lf 13355835527)) (node (lf 3288702993) (lf 8855355999663247949896) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 141302814310504) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040562678857908) (lf 9224110705267177717774) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 927837191354310790) (lf 6862900447727854010392) (lf 884786) (lf 927837191354310790)) (node (lf 8120639541) (lf 141301337702408) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 747682203089190920) (lf 5973385289) (lf 5973385289)) (node (lf 1144052310303523002) (lf 84666958954518) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 85837127663781805736280076) (lf 6715371534432717832222) (lf 1098989367538319434) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 141300532297750) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 639588114377064460) (lf 8523604059) (lf 8523604059)) (node (lf 3375389) (lf 884758) (lf 3375389) (lf 3375389))) (node (node (lf 96218610196615) (lf 9371864818334892130348) (lf 96218610196615) (lf 96218610196615)) (node (lf 127557845983430) (lf 11141390374) (lf 127557845983430) (lf 127557845983430)) (node (lf 128108608430249) (lf 1107962482066489356) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424597) (lf 9076843004048964386842) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1197998184555724812) (lf 1135017070347386952) (lf 9002920926362240368678) (lf 1197998184555724812)) (node (lf 168228903354419) (lf 9298239989218691383372) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605361377491) (lf 17248977012) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310323415) (lf 78072573739022) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12147990661) (lf 9371846792941266337816) (lf 1098989367538040900) (lf 12147990661)) (node (lf 67623924949019) (lf 747686058225090572) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 11006148616) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577470014) (lf 1098968476816801814) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 52228882915343) (lf 7600959365160463040542) (lf 1099005860212736104) (lf 52228882915343)) (node (lf 2105529) (lf 141304022384662) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 76969169567756) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 738675008532152346) (lf 3260711) (lf 3260711))) (node (node (lf 57727112241161) (lf 9371909855430677545006) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860459299010) (lf 10805411890) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129722712141) (lf 945832894810177548) (lf 62129722712141) (lf 62129722712141)) (node (lf 3342691) (lf 747687705345048612) (lf 3342691) (lf 3342691)))) (node (node (node (lf 112711552835717) (lf 7600770206279531741200) (lf 9224480013630762303526) (lf 112711552835717)) (node (lf 12685058213) (lf 9150566962934502342742) (lf 12685058213) (lf 12685058213)) (node (lf 16443449557) (lf 9395339272) (lf 16443449557) (lf 16443449557)) (node (lf 136905775554745) (lf 891790798793261070) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1252047979033116695) (lf 9297870667660967264284) (lf 8560199086184591867974) (lf 1252047979033116695)) (node (lf 8389107757) (lf 725164211931660302) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 7248166920) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 108856349327382) (lf 2105585) (lf 2105585))) (node (node (lf 270361) (lf 7379517376979811090472) (lf 270361) (lf 270361)) (node (lf 1468220762757857351) (lf 17248239642) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 8559982881516640485388) (lf 2105561) (lf 2105561)) (node (lf 3359035) (lf 84669643505690) (lf 3359035) (lf 3359035))) (node (node (lf 1044936280432255140) (lf 8855337975369133785142) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 120960038027404) (lf 1318980) (lf 120960038027404) (lf 120960038027404)) (node (lf 1153054011328954544) (lf 78068681195534) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3506545) (lf 7748524313849688014884) (lf 3506545) (lf 3506545)))) (node (node (node (lf 5301854223) (lf 8043618164838932889616) (lf 945866977925742642) (lf 5301854223)) (node (lf 65424633159703) (lf 141296639508488) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 1098956382188716040) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727731871803) (lf 127552879132686) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6107160603) (lf 8043618171436002656284) (lf 13288439878) (lf 6107160603)) (node (lf 8523341883) (lf 9530515470) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 13556596744) (lf 8389369941) (lf 8389369941)) (node (lf 3358987) (lf 945866977925742614) (lf 3358987) (lf 3358987))) (node (node (lf 125905424130181) (lf 9371864816135868874792) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486430125394151096454) (lf 17248321572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134155989721252) (lf 8560036924712169029644) (lf 134155989721252) (lf 134155989721252)) (node (lf 3342661) (lf 891797395863027738) (lf 3342661) (lf 3342661))) (node (node (lf 846773498580074636) (lf 9372026953419035902006) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8191291231262545068174) (lf 1157560357452955718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675407238955171892) (lf 7748326143371455447054) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3506553) (lf 9224317882944665042980) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 40133852274697) (lf 918841537642201128) (lf 1125991174495567910) (lf 40133852274697)) (node (lf 7583703057) (lf 9150512912042392404040) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 1157559260223012968) (lf 16174948557) (lf 16174948557)) (node (lf 66528440148023) (lf 7748380186566983991310) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849072140) (lf 8043492068447412797464) (lf 16778215474) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 1318920) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 1044919782924828680) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366109) (lf 84669643309078) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832345243) (lf 7379481342685233922078) (lf 9076897073632771997770) (lf 14832345243)) (node (lf 96718788214909369626001440) (lf 115457378631702) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 639588116256112652) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 16509747222) (lf 3490077) (lf 3490077))) (node (node (lf 100617059360903) (lf 7600878309163263246382) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081294923) (lf 1157560355305472038) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 891789699281633292) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375457) (lf 1107970178648211482) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5167521805) (lf 5829855753602429288464) (lf 115459861659686) (lf 5167521805)) (node (lf 31339638579237) (lf 9372081008709192351820) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089990970819895490) (lf 17249026170) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9372063017957968232630) (lf 1125977980355887118) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 98966516727940) (lf 9371909843336049639448) (lf 127550597431364) (lf 98966516727940)) (node (lf 16845873339) (lf 891801246301208588) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694811) (lf 909818389160312840) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578889919) (lf 945847186716147734) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 52231030431767) (lf 9150512888952648220702) (lf 16509747308) (lf 52231030431767)) (node (lf 9445588753034933305504) (lf 747686059164614682) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729121) (lf 945832893064855564) (lf 729121) (lf 729121)) (node (lf 3440941) (lf 9224110711864247484442) (lf 3440941) (lf 3440941))) (node (node (lf 97318121824421) (lf 9372080992216517935150) (lf 97318121824421) (lf 97318121824421)) (node (lf 51132458688581) (lf 141303619682354) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930637) (lf 9076842996352382992396) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309929) (lf 90164517290020) (lf 3309929) (lf 3309929)))) (node (node (node (lf 918828891648401540) (lf 7895963147455695224848) (lf 127550328700978) (lf 918828891648401540)) (node (lf 1499191) (lf 9372026971011221946454) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 78066802081800) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641238745) (lf 9224263827654508593166) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84628054252200188107210760) (lf 7527028272577902870556) (lf 9076707920249398837318) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 141296774037518) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 108856349327368) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 7248314390) (lf 3285391) (lf 3285391))) (node (node (lf 1319065) (lf 8043600163634562908200) (lf 1319065) (lf 1319065)) (node (lf 179226167328839) (lf 1125984577896005658) (lf 179226167328839) (lf 179226167328839)) (node (lf 9445732885817342951584) (lf 9076491715581447454732) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375425) (lf 1125984577425653786) (lf 3375425) (lf 3375425))) (node (node (lf 1523884) (lf 9371864823832450269238) (lf 1523884) (lf 1523884)) (node (lf 44535523106831) (lf 135250735710276) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846348531) (lf 945833992576483342) (lf 16846348531) (lf 16846348531)) (node (lf 3277173) (lf 9002902910864219226148) (lf 3277173) (lf 3277173)))) (node (node (node (lf 96216999387271) (lf 7896134284241535614992) (lf 1098989367538040882) (lf 96216999387271)) (node (lf 104465954168998) (lf 17247158280) (lf 104465954168998) (lf 104465954168998)) (node (lf 135804116164807) (lf 90162369576968) (lf 135804116164807) (lf 135804116164807)) (node (lf 67627146502203) (lf 1098956382189486094) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 120409073885339) (lf 9371783744745506291740) (lf 135253218738246) (lf 120409073885339)) (node (lf 4228243487) (lf 1107974028549603342) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 115455969345544) (lf 14832853205) (lf 14832853205)) (node (lf 3440913) (lf 1098989367538040854) (lf 3440913) (lf 3440913))) (node (node (lf 1026919682631073957) (lf 9298113868637915480104) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 44535120453701) (lf 91270270042150) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 9224119711366920847372) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 9224263834251578359834) (lf 3293511) (lf 3293511))) (node (node (lf 11879702695) (lf 8043681238323460374586) (lf 11879702695) (lf 11879702695)) (node (lf 999912930287337614) (lf 141300801044554) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028021) (lf 9002704740385986658318) (lf 139104933028021) (lf 139104933028021)) (node (lf 3244411) (lf 11006738468) (lf 3244411) (lf 3244411)))))) (node (node (node (node (node (lf 1597573) (lf 3506557) (lf 91264028917798) (lf 1597573)) (node (lf 105015105872015) (lf 8043744288718243676218) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 1157552661676752978) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461493) (lf 7453223274187839537166) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 113810124955783) (lf 5829873772398985314328) (lf 14093533234) (lf 113810124955783)) (node (lf 135252682399910) (lf 17247535112) (lf 135252682399910) (lf 135252682399910)) (node (lf 1108004270019068102) (lf 111055640641544) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139105067032763) (lf 137448483930126) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119859250954395) (lf 9371864809538799108124) (lf 115462277578826) (lf 119859250954395)) (node (lf 12819325087) (lf 91270269943830) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 15570108424) (lf 16980353237) (lf 16980353237)) (node (lf 3293463) (lf 14093533206) (lf 3293463) (lf 3293463))) (node (node (lf 30239724216359) (lf 9298275998224501112872) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 1157533967026012198) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 76973062111244) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162451) (lf 115459056353306) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188989886728962057) (lf 1144021519011135528) (lf 108862791794726) (lf 1188989886728962057)) (node (lf 11879686313) (lf 9372026963314640552008) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 2105452) (lf 1728595) (lf 1728595)) (node (lf 140204444672243) (lf 9076545759876487626766) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7674638256168252850316) (lf 9371702677753190219800) (lf 108858899480644) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 137449758998536) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 1125984577425457160) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 90164517175318) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14832607389) (lf 9150404802561591132190) (lf 9003056058540317540434) (lf 14832607389)) (node (lf 2105535) (lf 17247862806) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 639588120148426764) (lf 17114587355) (lf 17114587355)) (node (lf 3195173) (lf 6125057707475405668378) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981128999046) (lf 8855337970971087274030) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7181279307) (lf 108862456250418) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579047833768) (lf 8560199054298754662412) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3514795) (lf 9076897047244492931098) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9887797121271134814221) (lf 6862891436130552741904) (lf 9224416963235979001894) (lf 9887797121271134814221)) (node (lf 64325255864357) (lf 9150666037728258162766) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158341) (lf 693631310173929480) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 9530015758) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30238650343447) (lf 6715326497336932417564) (lf 134148204101700) (lf 30238650343447)) (node (lf 4094124085) (lf 10805673996) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 1098969576328445960) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056895) (lf 111055640870934) (lf 1056895) (lf 1056895))) (node (node (lf 122608365592731) (lf 9371927861033094037534) (lf 137455463252086) (lf 122608365592731)) (node (lf 1459212463857270853) (lf 909815645750247450) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105567) (lf 1107962482066112524) (lf 2105567) (lf 2105567)) (node (lf 3277107) (lf 91269800181786) (lf 3277107) (lf 3277107))) (node (node (lf 128104984289445) (lf 8855355988668131672116) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551661581) (lf 108862456250436) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314407980) (lf 135249326424076) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244397) (lf 11006263332) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2080514063) (lf 7600878292670588829712) (lf 945864778902454322) (lf 2080514063)) (node (lf 34638307680295) (lf 9372063014101892137072) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003847) (lf 78069889089544) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854496202495295672) (lf 9002920913168100835342) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2080612379) (lf 8043591149838238384156) (lf 9002956972751445442630) (lf 2080612379)) (node (lf 12684992669) (lf 1157536164438687758) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 134148203773960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 945864778902454294) (lf 3482023) (lf 3482023))) (node (node (lf 160532187643941) (lf 7600959370658021179432) (lf 160532187643941) (lf 160532187643941)) (node (lf 118210990497927) (lf 909817295487451172) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 7748371178268217606156) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 10335322138) (lf 3522881) (lf 3522881))) (node (node (lf 11068532865974057410572) (lf 9150539923744552026166) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912858300559) (lf 1044943976006484038) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867093) (lf 1107963581577740302) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277175) (lf 909817291930681380) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 11074117765) (lf 3408255) (lf 909818389160558630) (lf 11074117765)) (node (lf 3288719377) (lf 9150566947541339553850) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 1157559258746617938) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618382004) (lf 90169483231246) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 927828394321764486) (lf 8043483061248158040088) (lf 15570108466) (lf 927828394321764486)) (node (lf 8120639543) (lf 111061479538696) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 134148203397128) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663513274) (lf 738675003700232214) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 51129237069837) (lf 9298140883638609985564) (lf 9076843030437243453514) (lf 51129237069837)) (node (lf 17114325175) (lf 10805084182) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 16375513096) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 1099005860212703254) (lf 3424537) (lf 3424537))) (node (node (lf 161631833489447) (lf 8043618180232095678508) (lf 161631833489447) (lf 161631833489447)) (node (lf 1044953874766045382) (lf 1044926383820439590) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621357445551554600) (lf 1044912086343778316) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293523) (lf 1044919783193903130) (lf 3293523) (lf 3293523)))) (node (node (node (lf 221199) (lf 1144021519950659638) (lf 8560199068592405823526) (lf 221199)) (node (lf 16174686377) (lf 9371909871923351961676) (lf 16174686377) (lf 16174686377)) (node (lf 185823505580115) (lf 137449758998636) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775308983) (lf 909805195020877838) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12147990681) (lf 9371765728147973521432) (lf 1126008766681628740) (lf 12147990681)) (node (lf 16711622809) (lf 1157509776025010188) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 909817289648668680) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609204125884) (lf 1044925280483049494) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 34636696870935) (lf 9150422816960100646942) (lf 135254024044626) (lf 34636696870935)) (node (lf 2105533) (lf 135250735710230) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 693631310174011404) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 7453223280784909303834) (lf 3326245) (lf 3326245))) (node (node (lf 31338833174565) (lf 9150512897748741242926) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519692063703115) (lf 141301337702450) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 8255266891) (lf 9076707888363561631756) (lf 8255266891) (lf 8255266891)) (node (lf 3228003) (lf 7305658340891777351716) (lf 3228003) (lf 3228003)))) (node (node (node (lf 112711552868493) (lf 6715326490739862650896) (lf 135251071254566) (lf 112711552868493)) (node (lf 12416622757) (lf 9298239993616737894484) (lf 12416622757) (lf 12416622757)) (node (lf 134705007206611) (lf 891789696731021320) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955257345633878072) (lf 7453376396575170412558) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1252030385236410391) (lf 8043492070646436053020) (lf 16509747268) (lf 1252030385236410391)) (node (lf 4094074909) (lf 1107974028415385612) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 111055640870920) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 134148203626518) (lf 2105599) (lf 2105599))) (node (node (lf 1318945) (lf 8855220874082240544808) (lf 1318945) (lf 1318945)) (node (lf 178126521466949) (lf 1157552657918656538) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105565) (lf 693631312992616460) (lf 2105565) (lf 2105565)) (node (lf 3391797) (lf 891797393312727066) (lf 3391797) (lf 3391797))) (node (node (lf 1044931881915957412) (lf 9372026952319524274228) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 120960239378634) (lf 127554154201156) (lf 120960239378634) (lf 120960239378634)) (node (lf 13577380161131920359472) (lf 693632409685639182) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3441009) (lf 1044925280483311652) (lf 3441009) (lf 3441009)))) (node (node (node (lf 43432789811215) (lf 9150404794865009737744) (lf 1098987168514752562) (lf 43432789811215)) (node (lf 65424633258023) (lf 17247862817) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 1044913185854963720) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979451) (lf 945833994321805326) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6107144219) (lf 9371765730346996776988) (lf 127556637229126) (lf 6107144219)) (node (lf 4228341815) (lf 141296774512654) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 13288128520) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 1098987168514752534) (lf 3211529) (lf 3211529))) (node (node (lf 125905692598437) (lf 7896125290236420390952) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486173319) (lf 90170758889508) (lf 127007486173319) (lf 127007486173319)) (node (lf 16443580645) (lf 7305658327697637818380) (lf 16443580645) (lf 16443580645)) (node (lf 3227973) (lf 7453376403172240179226) (lf 3227973) (lf 3227973))) (node (node (lf 11611185293) (lf 9298122883533751631926) (lf 11611185293) (lf 11611185293)) (node (lf 122609439694991) (lf 17248600134) (lf 122609439694991) (lf 122609439694991)) (node (lf 1675407239156768852) (lf 693632411296284686) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3408249) (lf 9224281854147646013476) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 13356032135) (lf 878304192388087836) (lf 11140628518) (lf 13356032135)) (node (lf 7583703085) (lf 9298077857433082495048) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 15570575464) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 747675606824828942) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 7379409281792660979736) (lf 134148204101682) (lf 1187857)) (node (lf 3825541145) (lf 127554154201096) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 84665750994952) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 891797393312530454) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958028) (lf 7379454321087469649950) (lf 134153975529546) (lf 10478164998020239958028)) (node (lf 516157) (lf 111061479538710) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 5682236762817187397644) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 134148204101654) (lf 3391773) (lf 3391773))) (node (node (lf 127005338443943) (lf 9298140892434703007788) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044953874766045382) (lf 17248337958) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 128108474212521) (lf 7453376395475658784780) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539287) (lf 9224416956638909235226) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1155085) (lf 1144026468625399884) (lf 9076707902657212792870) (lf 1155085)) (node (lf 168229171789875) (lf 9372026965513663807564) (lf 168229171789875) (lf 168229171789875)) (node (lf 8929206034056162730178) (lf 16509837430) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204310323383) (lf 9529868302) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14295474309) (lf 9371864807339775852568) (lf 1107996566926999620) (lf 14295474309)) (node (lf 94905178124558541550665754) (lf 88520081686540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626341195859) (lf 91262820859912) (lf 67626341195859) (lf 67626341195859)) (node (lf 115457138711704186634616894) (lf 1107975676205760534) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030431771) (lf 7896107270340352737310) (lf 135255500439656) (lf 52231030431771)) (node (lf 1450145) (lf 738675003700289562) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 76970377527308) (lf 761945) (lf 761945)) (node (lf 3309863) (lf 90170288537626) (lf 3309863) (lf 3309863))) (node (node (lf 57727112224777) (lf 9150666020136072118318) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860593516738) (lf 17247862834) (lf 119860593516738) (lf 119860593516738)) (node (lf 68726792478797) (lf 115458116829196) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178857) (lf 91270471270436) (lf 3178857) (lf 3178857)))) (node (node (node (lf 112711552966797) (lf 7895918111459421437968) (lf 108856349327410) (lf 112711552966797)) (node (lf 16443220149) (lf 9298140915524447191126) (lf 16443220149) (lf 16443220149)) (node (lf 16443482325) (lf 1098955282677071880) (lf 16443482325) (lf 16443482325)) (node (lf 136905775456473) (lf 108861181181966) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1253401) (lf 9371657643955939688476) (lf 909835983628353606) (lf 1253401)) (node (lf 8389107741) (lf 738678859104550926) (lf 8389107741) (lf 8389107741)) (node (lf 122610245001371) (lf 409608) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 111055641018390) (lf 3187075) (lf 3187075))) (node (node (lf 270353) (lf 7527091329569755938856) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 1157559254988521498) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 693631315676971020) (lf 1777825) (lf 1777825)) (node (lf 3391803) (lf 10335174682) (lf 3391803) (lf 3391803))) (node (node (lf 12550791341) (lf 9150485880549023481910) (lf 12550791341) (lf 12550791341)) (node (lf 120960239378572) (lf 2105412) (lf 120960239378572) (lf 120960239378572)) (node (lf 16577896691) (lf 78069889155086) (lf 16577896691) (lf 16577896691)) (node (lf 3539313) (lf 8560181053094384680996) (lf 3539313) (lf 3539313)))) (node (node (node (lf 5301985295) (lf 7527172381168909221904) (lf 1044946171204288562) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 88520215609352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 1107963581577674760) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243630683) (lf 9003056021156922195982) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 50031738740763) (lf 8855274910680699322396) (lf 1098987168515063878) (lf 50031738740763)) (node (lf 4228309039) (lf 17248141326) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 1098989367538040840) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1044946171204288534) (lf 3293453) (lf 3293453))) (node (node (lf 125906229502117) (lf 7896134297435675148328) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 1157559255659610148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 91268860657676) (lf 16577798375) (lf 16577798375)) (node (lf 3162439) (lf 108861986488346) (lf 3162439) (lf 3162439))) (node (node (lf 1433647) (lf 9298276005921082507318) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 1126008769299300422) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104664576213) (lf 8559982882616152113166) (lf 139104664576213) (lf 139104664576213)) (node (lf 3539321) (lf 1044925280752042020) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 40134926016521) (lf 963877533915988008) (lf 7453376409769309945894) (lf 40134926016521)) (node (lf 11879702701) (lf 8855401035659521736776) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 1157560359734657128) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 8560036925811680657422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849072136) (lf 6715371531134182948888) (lf 1108019656671526962) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 2105352) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 84669643309064) (lf 8120901657) (lf 8120901657)) (node (lf 68727329235005) (lf 10334978070) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186381) (lf 7895990176750040891422) (lf 9224471026222716846154) (lf 103914386186381)) (node (lf 1564861) (lf 141301337702422) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 639588117464072204) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 16778215446) (lf 3359007) (lf 3359007))) (node (node (lf 127005875364007) (lf 7896026214343152943150) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174317131) (lf 1157562554328760358) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150666052579048063176) (lf 108861046964236) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408225) (lf 1125984577426128922) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5167620109) (lf 7895891089861657165840) (lf 9076743931454231822374) (lf 5167620109)) (node (lf 64325255864371) (lf 8043744299713359953998) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970954113218) (lf 1157560360539963508) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 891790796243107854) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 116558702772356) (lf 9372026936926361485336) (lf 1099005860212703300) (lf 116558702772356)) (node (lf 12819325083) (lf 909815644810723340) (lf 12819325083) (lf 12819325083)) (node (lf 67626072629275) (lf 945847186716147720) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099733975230) (lf 91266713174038) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86441664369572614550798358) (lf 9371873817837565493278) (lf 16778215532) (lf 86441664369572614550798358)) (node (lf 1630403) (lf 88521021210650) (lf 1630403) (lf 1630403)) (node (lf 106390194915959185433296928) (lf 1044912086343401484) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359023) (lf 747682205102555162) (lf 3359023) (lf 3359023))) (node (node (lf 101716168335525) (lf 9371765743541136310324) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710789) (lf 135250735710258) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 9396125708) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342697) (lf 891802890870865956) (lf 3342697) (lf 3342697)))) (node (node (node (lf 918828892453732493) (lf 7527046280379342618640) (lf 7248314418) (lf 918828892453732493)) (node (lf 31339772796967) (lf 9298276023513268551766) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 693632409685573640) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641238713) (lf 7748542316153569624078) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330573028833030774792) (lf 8043537106642709839900) (lf 9224281872839343685702) (lf 10330573028833030774792)) (node (lf 16980091067) (lf 88520216051726) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 111055641018376) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 557078) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 8855256902879259574312) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 747687708901818404) (lf 118211393167559) (lf 118211393167559)) (node (lf 2900074) (lf 6125057699778824273932) (lf 2900074) (lf 2900074)) (node (lf 3408193) (lf 891797393312874522) (lf 3408193) (lf 3408193))) (node (node (lf 1523886) (lf 7896134305132256542774) (lf 1523886) (lf 1523886)) (node (lf 52232104534087) (lf 141303753916484) (lf 52232104534087) (lf 52232104534087)) (node (lf 16577880275) (lf 1044913185855029262) (lf 16577880275) (lf 16577880275)) (node (lf 3309941) (lf 9076689887159191650340) (lf 3309941) (lf 3309941)))) (node (node (node (lf 113809185431687) (lf 9150512881256066826256) (lf 1107996566926999602) (lf 113809185431687)) (node (lf 1107989974287311014) (lf 88521021014024) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068487) (lf 91262015422472) (lf 135804653068487) (lf 135804653068487)) (node (lf 13946306041455445885018) (lf 1107963581578444814) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 120409073901723) (lf 7527172387765978988572) (lf 137452242026566) (lf 120409073901723)) (node (lf 8523341871) (lf 1157560353694859278) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 14093533192) (lf 14832853197) (lf 14832853197)) (node (lf 3457297) (lf 1107996566926999574) (lf 3457297) (lf 3457297))) (node (node (lf 1026915284316102788) (lf 8855401018067335692328) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 48933166964805) (lf 141298384650278) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 891789696731332620) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 111061009776666) (lf 3342663) (lf 3342663))) (node (node (lf 11879702671) (lf 9371864826031473524794) (lf 11879702671) (lf 11879702671)) (node (lf 5436465229) (lf 17248632906) (lf 5436465229) (lf 5436465229)) (node (lf 136905641205973) (lf 9076491716680959082510) (lf 136905641205973) (lf 136905641205973)) (node (lf 3277179) (lf 1098968476817391652) (lf 3277179) (lf 3277179)))))) (node (node (node (node (node (lf 1597575) (lf 3539325) (lf 891803990382493734) (lf 1597575)) (node (lf 855780697969049742) (lf 9298122885732774887482) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965261) (lf 141301337915474) (lf 7583965261) (lf 7583965261)) (node (lf 134705544077493) (lf 7748371179367729233934) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 113811198697607) (lf 6715317487938654404632) (lf 1108000964973576242) (lf 113811198697607)) (node (lf 1515577) (lf 108862456250376) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101254) (lf 115454224023560) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204578660539) (lf 9076897040647423164430) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119859250970779) (lf 8043735265026314502172) (lf 1044946171472969802) (lf 119859250970779)) (node (lf 17114325179) (lf 141298384551958) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 1126027458379579400) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 1126015363751493654) (lf 3326231) (lf 3326231))) (node (node (lf 1324087980348211239) (lf 9372062974519473537064) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 99135754527527676485877768) (lf 909818394999078950) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 9395650572) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195219) (lf 9002956948562189631514) (lf 3195219) (lf 3195219)))) (node (node (node (lf 122893) (lf 963877534721294388) (lf 9002902911963730853926) (lf 122893)) (node (lf 11879686289) (lf 9372062992111659581512) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 141303619682412) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538391) (lf 9224119712466432475150) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 936845490254913678) (lf 7379517368183718068248) (lf 13288128580) (lf 936845490254913678)) (node (lf 16711622837) (lf 725157614727577612) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 747687700647411720) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245757) (lf 891802890870751254) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615939724) (lf 9371765731446508404766) (lf 14093746258) (lf 8117414157133615939724)) (node (lf 1548473) (lf 1318934) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 78074720927756) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 738675004639838234) (lf 3227941) (lf 3227941))) (node (node (lf 1035927981531652230) (lf 9150485876150976970798) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107553867) (lf 108860308766770) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052578913616040) (lf 909804097791148044) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3539297) (lf 9224470999834437779482) (lf 3539297) (lf 3539297)))) (node (node (node (lf 95117487743109) (lf 7379400270195359711248) (lf 11140956198) (lf 95117487743109)) (node (lf 93091568025198314593337380) (lf 9372026966613175435342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262711230546) (lf 738667307118723080) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528440295513) (lf 1098956382189158414) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 47830836387863) (lf 6862900449926877265948) (lf 135247849947204) (lf 47830836387863)) (node (lf 4094124077) (lf 17248124940) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 1107976775717404680) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056893) (lf 127550328553494) (lf 1056893) (lf 1056893))) (node (node (lf 999903581619609754) (lf 9372026940224896368670) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1459212463857270853) (lf 945844442769276954) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 6051225687487578062860) (lf 1826977) (lf 1826977)) (node (lf 3309875) (lf 9076545766473557393434) (lf 3309875) (lf 3309875))) (node (node (lf 128105521160357) (lf 9150503893848021368884) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947084) (lf 141300532297796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749316948012) (lf 137448349712396) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3285391) (lf 1098968476816916516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 3154255887) (lf 7822239221555506102288) (lf 1044943972181000242) (lf 3154255887)) (node (lf 34638307680279) (lf 9372081028500401651824) (lf 34638307680279) (lf 34638307680279)) (node (lf 47834326425623) (lf 891790796242665480) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 9076707889463073259534) (lf 2056315) (lf 2056315))) (node (node (lf 32437673631771) (lf 6863008536317934354460) (lf 9076743949046417866822) (lf 32437673631771)) (node (lf 16980091053) (lf 1157540562485264398) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029609626) (lf 135247849619464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 1044943972181000214) (lf 3514795) (lf 3514795))) (node (node (lf 160532187676709) (lf 7896107275837910876200) (lf 160532187676709) (lf 160532187676709)) (node (lf 127007083520135) (lf 945846092506480676) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892547) (lf 738667311950757900) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 1098962979258925082) (lf 3547567) (lf 3547567))) (node (node (lf 11879686309) (lf 9371900852629469298742) (lf 11879686309) (lf 11879686309)) (node (lf 114912858267791) (lf 1157552660871446598) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 1125977980355657742) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309943) (lf 111061680865316) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1351813) (lf 3506559) (lf 945847186716393510) (lf 1351813)) (node (lf 7583703087) (lf 9298140900131284402234) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 1108000967859552338) (lf 7583965201) (lf 7583965201)) (node (lf 9150688575524852891828) (lf 9002749776382260445198) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 927837190414786694) (lf 6198817661073102192664) (lf 1099005860212703282) (lf 927837190414786694)) (node (lf 3825639465) (lf 111059332055048) (lf 3825639465) (lf 3825639465)) (node (lf 8120901719) (lf 135247849242632) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663316666) (lf 747682203089190934) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10478020867438799962124) (lf 9371927859933582409756) (lf 9224416983027188301898) (lf 10478020867438799962124)) (node (lf 12819226783) (lf 17247535126) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 16509747208) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 1108013059601661974) (lf 3490073) (lf 3490073))) (node (node (lf 161631833538599) (lf 7527172396562072010796) (lf 161631833538599) (lf 161631833538599)) (node (lf 118761216090310) (lf 1157552658723962918) (lf 118761216090310) (lf 118761216090310)) (node (lf 1621361843598065704) (lf 9395798028) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3342675) (lf 127553684439066) (lf 3342675) (lf 3342675)))) (node (node (node (lf 614415) (lf 963877535123947578) (lf 909818391442309158) (lf 614415)) (node (lf 16174686353) (lf 9371927886321861476428) (lf 16174686353) (lf 16174686353)) (node (lf 185823505596499) (lf 141304022384748) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310421719) (lf 945833992576712718) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14295474329) (lf 8043618169236979400728) (lf 1044946171204288580) (lf 14295474329)) (node (lf 1531963) (lf 738678858970333196) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 945846087204503560) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 90167201529878) (lf 2089087) (lf 2089087))) (node (node (lf 52228882915351) (lf 9297996769550045495326) (lf 137453047332946) (lf 52228882915351)) (node (lf 1515697) (lf 141303753916438) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 738667307118805004) (lf 17114587343) (lf 17114587343)) (node (lf 3162407) (lf 7748371185964799000602) (lf 3162407) (lf 3162407))) (node (node (lf 22542605918217) (lf 9371873826633658515502) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 127554154201138) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630370142566047818) (lf 9224281840953506480140) (lf 1630370142566047818) (lf 1630370142566047818)) (node (lf 3260771) (lf 7453232293481722200100) (lf 3260771) (lf 3260771)))) (node (node (node (lf 95118293049477) (lf 7379409277394614468624) (lf 137450094542886) (lf 95118293049477)) (node (lf 134702591025317) (lf 9372026969911710318676) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832804051) (lf 909804095508938760) (lf 14832804051) (lf 14832804051)) (node (lf 136905775554793) (lf 7748524301755060109326) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1252047977422454807) (lf 8855148809891132719132) (lf 16778215492) (lf 1252047977422454807)) (node (lf 8389107765) (lf 88520215674894) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 115454224252936) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105597) (lf 135247849472022) (lf 2105597) (lf 2105597))) (node (node (lf 270367) (lf 9150368779262130241576) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 88521021685786) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 7305604284502109274124) (lf 1810593) (lf 1810593)) (node (lf 3424565) (lf 945840589646479386) (lf 3424565) (lf 3424565))) (node (node (lf 1044936279962468516) (lf 8043618185729653817398) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114362968260748) (lf 141302814277700) (lf 114362968260748) (lf 114362968260748)) (node (lf 111225898279994892218925104) (lf 738668406630432782) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3457393) (lf 11006410788) (lf 3457393) (lf 3457393)))) (node (node (node (lf 43433863553039) (lf 9371765723749927010320) (lf 1107994367903711282) (lf 43433863553039)) (node (lf 65424633258007) (lf 141303619682337) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 78072573444104) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732002907) (lf 115458251046926) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 50031738724379) (lf 7822257242551085383708) (lf 9003056051943247773766) (lf 50031738724379)) (node (lf 4228341807) (lf 9529729038) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 1098987168514752520) (lf 8389369947) (lf 8389369947)) (node (lf 3293449) (lf 1107994367903711254) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 9150503887250951602216) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466157489772093634) (lf 141298250907684) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638241445) (lf 7453232280287582666764) (lf 15638241445) (lf 15638241445)) (node (lf 3260741) (lf 7748524308352129875994) (lf 3260741) (lf 3260741))) (node (node (lf 12684992653) (lf 9371909859828724056118) (lf 12684992653) (lf 12684992653)) (node (lf 122609439662223) (lf 1098987171535028294) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675407239156768820) (lf 693632412504244238) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3424633) (lf 115459727441956) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 108862792384647) (lf 981891931620196380) (lf 1098969576328691750) (lf 108862792384647)) (node (lf 3288670225) (lf 9371864833728054919240) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 15570313320) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511255) (lf 747675608032788494) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9346855575561) (lf 7600770210677578252312) (lf 16375513138) (lf 9346855575561)) (node (lf 8120639529) (lf 141302814277640) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 891797393312530440) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084845) (lf 945840589646282774) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361549) (lf 7527028273677414498334) (lf 135253487173706) (lf 10537361549)) (node (lf 516145) (lf 141300800765974) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 6051171644292049518604) (lf 6376054863) (lf 6376054863)) (node (lf 3440925) (lf 135247849947158) (lf 3440925) (lf 3440925))) (node (node (lf 100616656707719) (lf 9372026947921477763116) (lf 100616656707719) (lf 100616656707719)) (node (lf 127557846040777) (lf 1157559255793827878) (lf 127557846040777) (lf 127557846040777)) (node (lf 136905372803273) (lf 7748524300655548481548) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391835) (lf 10335649818) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1946296333) (lf 1144046259834699888) (lf 8560235097389424853030) (lf 1946296333)) (node (lf 168229171806259) (lf 9298276018015710412876) (lf 168229171806259) (lf 168229171806259)) (node (lf 981902380739748034) (lf 17248993398) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9372063017957968363734) (lf 1098956382189010958) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14295670941) (lf 7896134288639582126104) (lf 14093533252) (lf 14295670941)) (node (lf 11585104751533025091610) (lf 141296639819788) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072694859) (lf 91264028819464) (lf 67626072694859) (lf 67626072694859)) (node (lf 14093889002893577273406) (lf 91264028819478) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 34636696838159) (lf 9371864810638310735902) (lf 137454523727976) (lf 34636696838159)) (node (lf 2105521) (lf 738678859909857306) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 891789696731103244) (lf 761937) (lf 761937)) (node (lf 3326247) (lf 9002749782979330211866) (lf 3326247) (lf 3326247))) (node (node (lf 89464347826477860678582280) (lf 9372026949020989390894) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1679437) (lf 1318962) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 1044912086612508684) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211625) (lf 9076545771971115532324) (lf 3211625) (lf 3211625)))) (node (node (node (lf 774704907479523460) (lf 8855148803294062952464) (lf 111055641018418) (lf 774704907479523460)) (node (lf 16443154597) (lf 9371927891819419615318) (lf 16443154597) (lf 16443154597)) (node (lf 1098999269854716114) (lf 1107962482066030600) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775456441) (lf 9002902898769591320590) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 48929945346057) (lf 6862945485923151052828) (lf 111063962566726) (lf 48929945346057)) (node (lf 12685107381) (lf 747686058359308302) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356763) (lf 134148203626504) (lf 138003676356763) (lf 138003676356763)) (node (lf 3219847) (lf 115454224400406) (lf 3219847) (lf 3219847))) (node (node (lf 1319071) (lf 7600878305864728363048) (lf 1319071) (lf 1319071)) (node (lf 179225630408775) (lf 1107974029354909722) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105553) (lf 84671790792716) (lf 2105553) (lf 2105553)) (node (lf 3506491) (lf 1098962979258777626) (lf 3506491) (lf 3506491))) (node (node (lf 12483674284) (lf 9371846809433940754486) (lf 12483674284) (lf 12483674284)) (node (lf 1695823) (lf 134151224066116) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 891790796242731022) (lf 16846332147) (lf 16846332147)) (node (lf 3178869) (lf 891802893421166628) (lf 3178869) (lf 3178869)))) (node (node (node (lf 43433863667727) (lf 7896107262643771342864) (lf 111057922768946) (lf 43433863667727)) (node (lf 135802102669479) (lf 141296773742600) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631495) (lf 1125977980355592200) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243630651) (lf 9076842997451894620174) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 6107389979) (lf 9150422815860589019164) (lf 1107994367904022598) (lf 6107389979)) (node (lf 4228309023) (lf 1098966829294845966) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1126010965704917000) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 111057922768918) (lf 3375377) (lf 3375377))) (node (node (lf 125905692565637) (lf 8855364989270316662824) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 1107975679092113444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 9002758782482003574796) (lf 15638257863) (lf 15638257863)) (node (lf 3211591) (lf 9002902905366661087258) (lf 3211591) (lf 3211591))) (node (node (lf 34637770711055) (lf 9372062982216054931510) (lf 34637770711055) (lf 34637770711055)) (node (lf 999913480378728590) (lf 1044946171204288545) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 134706483601589) (lf 693632415188598798) (lf 134706483601589) (lf 134706483601589)) (node (lf 3187075) (lf 127554355527716) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 40134926082057) (lf 981891932425502760) (lf 7748524314949199642662) (lf 40134926082057)) (node (lf 11879702697) (lf 9150548940839411433544) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 1126027460996972648) (lf 16174948553) (lf 16174948553)) (node (lf 1684415537923154006) (lf 747675610717143054) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 82209907429036952849055752) (lf 7379454317788934766616) (lf 1126034055449444402) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 141303619682312) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 10334978056) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419772) (lf 1098962979258581014) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730843) (lf 7379517371482252951582) (lf 9224480033421971603530) (lf 121508719730843)) (node (lf 1564857) (lf 127554154201110) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 7453124193896525578252) (lf 8523603999) (lf 8523603999)) (node (lf 3490079) (lf 1108019656671526934) (lf 3490079) (lf 3490079))) (node (node (lf 819750800968704134) (lf 9150404811357684154414) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5302231115) (lf 10805084210) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063144) (lf 9002902897670079692812) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440993) (lf 134150754304026) (lf 3440993) (lf 3440993)))) (node (node (node (lf 24740957921293) (lf 9371630615761105649680) (lf 1044926380263669798) (lf 24740957921293)) (node (lf 33538661834789) (lf 9150548944137946316878) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 1157562559697469558) (lf 1744981) (lf 1744981)) (node (lf 9372063017957162926262) (lf 909805195021025294) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 116560313417880) (lf 9372062965723380514840) (lf 1108013059601662020) (lf 116560313417880)) (node (lf 16845889723) (lf 909804099200434188) (lf 16845889723) (lf 16845889723)) (node (lf 104576584825608357357895706) (lf 1044926379994693640) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061709118423230) (lf 11140382742) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 86441664369572614550798350) (lf 8855401012569777553438) (lf 1126035154961088620) (lf 86441664369572614550798350)) (node (lf 1663171) (lf 141297579343898) (lf 1663171) (lf 1663171)) (node (lf 1827037) (lf 76973061881868) (lf 1827037) (lf 1827037)) (node (lf 3457327) (lf 7305658335394219212826) (lf 3457327) (lf 3457327))) (node (node (lf 128104447402149) (lf 8043618184630142189620) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 141303753916466) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 1098955282677858316) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506539) (lf 945846087204618276) (lf 3506539) (lf 3506539)))) (node (node (node (lf 918828892453707908) (lf 7895990169053459496976) (lf 557106) (lf 918828892453707908)) (node (lf 31339772796951) (lf 9372081014206750490710) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254343) (lf 738668406630367240) (lf 65426915254343) (lf 65426915254343)) (node (lf 136904835801273) (lf 8560199055398266290190) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139161) (lf 9371702679952213475356) (lf 8560235114981610897478) (lf 14564139161)) (node (lf 12685058221) (lf 141296774184974) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 115454224400392) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 134148203773974) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 9150404808059149271080) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 90170758414372) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 738667309266403340) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 945840589646626842) (lf 3440961) (lf 3440961))) (node (node (lf 1417261) (lf 8855364996966898057270) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 909835987185123398) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 78072573509646) (lf 16846315731) (lf 16846315731)) (node (lf 3342709) (lf 9224263839749136498724) (lf 3342709) (lf 3342709)))) (node (node (node (lf 96217938927759) (lf 9371873810140984098832) (lf 1126010965704917042) (lf 96217938927759)) (node (lf 135252682408119) (lf 91270269943816) (lf 135252682408119) (lf 135252682408119)) (node (lf 9076798002144061571270) (lf 3355623432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946306041455445884986) (lf 1125977980356362254) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 102265185861787) (lf 7896107269240841109532) (lf 9076897071433748742214) (lf 102265185861787)) (node (lf 8523341855) (lf 88521021014038) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 1098993765584617480) (lf 16980353243) (lf 16980353243)) (node (lf 3490065) (lf 1126010965704917014) (lf 3490065) (lf 3490065))) (node (node (lf 1026919682362613892) (lf 9150548923247225389096) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729259987013) (lf 91270270189606) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 909804095509250060) (lf 15503777959) (lf 15503777959)) (node (lf 3539273) (lf 9002920919765170602010) (lf 3539273) (lf 3539273))) (node (node (lf 12819226791) (lf 7896134307331279798330) (lf 12819226791) (lf 12819226791)) (node (lf 5436465225) (lf 1098989370558283850) (lf 5436465225) (lf 5436465225)) (node (lf 136905641205941) (lf 6125057700878335901710) (lf 136905641205941) (lf 136905641205941)) (node (lf 3342715) (lf 134151425392676) (lf 3342715) (lf 3342715)))))) (node (node (node (node (node (lf 13020217476) (lf 3359103) (lf 11140481062) (lf 13020217476)) (node (lf 3288719405) (lf 9371909862027747311674) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 14094180434) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040563618513108) (lf 8560027918612425900046) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 113811198828687) (lf 6862891440528599253016) (lf 1126015363751493682) (lf 113811198828687)) (node (lf 3825655861) (lf 141300532297736) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951430) (lf 127550328324104) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 138005018534075) (lf 9224470993237368012814) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1286173) (lf 8855419025868775440412) (lf 127556905664586) (lf 1286173)) (node (lf 12819292335) (lf 10804936726) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 884744) (lf 16980353229) (lf 16980353229)) (node (lf 3375385) (lf 127550597431318) (lf 3375385) (lf 3375385))) (node (node (lf 1324087980348211239) (lf 9372080988917983051816) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035271) (lf 945847192018108454) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 1107962482066341900) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227987) (lf 9076743924857162055706) (lf 3227987) (lf 3227987)))) (node (node (node (lf 221197) (lf 918841538581725238) (lf 9076689888258703278118) (lf 221197)) (node (lf 16174686381) (lf 9372081006510169096264) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846528083) (lf 135250735710316) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672215) (lf 78069889384462) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 936845490254913676) (lf 7527091320773662916632) (lf 1098987168514752580) (lf 936845490254913676)) (node (lf 12416524441) (lf 88520081457164) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 90164517175304) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606975676) (lf 909817289648668694) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1302559) (lf 7896044219945569435678) (lf 1098993765584830546) (lf 1302559)) (node (lf 1548465) (lf 2105366) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 9002650696090946486284) (lf 14967038159) (lf 14967038159)) (node (lf 3260709) (lf 738675005847797786) (lf 3260709) (lf 3260709))) (node (node (lf 1384489) (lf 9371864819434403758126) (lf 1384489) (lf 1384489)) (node (lf 7181295691) (lf 111061479538738) (lf 7181295691) (lf 7181295691)) (node (lf 8255283307) (lf 111060070252556) (lf 8255283307) (lf 8255283307)) (node (lf 3162467) (lf 9224480007033692536858) (lf 3162467) (lf 3162467)))) (node (node (node (lf 95118293082253) (lf 8043483056850111528976) (lf 1098969576329019430) (lf 95118293082253)) (node (lf 11363716799950966136882) (lf 9372062995410194464846) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134704738771155) (lf 747674506507681800) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950812216) (lf 1107963581578117134) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47832447000599) (lf 7822131141761518780444) (lf 137447141638212) (lf 47832447000599)) (node (lf 8389107771) (lf 1098966829160628236) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 4563812360) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 7248166934) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104910) (lf 9372080983420424912926) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178125984563269) (lf 1157540563290570778) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810649) (lf 6125012663782550487052) (lf 1810649) (lf 1810649)) (node (lf 3326259) (lf 9224119719063502241818) (lf 3326259) (lf 3326259))) (node (node (lf 828759099802173604) (lf 9298077846437966217268) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912724082829) (lf 115459526115396) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788191944845393964) (lf 9076897039547911536652) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3375473) (lf 891802890871013412) (lf 3375473) (lf 3375473)))) (node (node (node (lf 5301739535) (lf 7896026197850478526480) (lf 108858899480626) (lf 5301739535)) (node (lf 65425170161715) (lf 9372081032898448162936) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426781003799) (lf 909805195020582920) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979499) (lf 9224281842053018107918) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 50029859676187) (lf 7896026204447548293148) (lf 9224317901636362715206) (lf 50029859676187)) (node (lf 16980091037) (lf 1044923633766301710) (lf 16980091037) (lf 16980091037)) (node (lf 9224362949183415074970) (lf 945864778902454280) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 108858899480598) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 9298059825442386935848) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023109831) (lf 1044925284308811812) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 90169349013516) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 1107970178647883802) (lf 3178821) (lf 3178821))) (node (node (lf 11879686285) (lf 8855401025763917086774) (lf 11879686285) (lf 11879686285)) (node (lf 122609439695047) (lf 108862456561734) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528305913909) (lf 6051225688587089690638) (lf 66528305913909) (lf 66528305913909)) (node (lf 3342711) (lf 9002920925262728740900) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 11208351879) (lf 3539327) (lf 1044926379994939430) (lf 11208351879)) (node (lf 3288703017) (lf 9371927876426256826426) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 1157560358258262098) (lf 14027448525) (lf 14027448525)) (node (lf 9298262528114529304756) (lf 9076536752677232869390) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 927837191354318991) (lf 6715326495137909162008) (lf 1126027458379579442) (lf 927837191354318991)) (node (lf 3825639449) (lf 115459526115336) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 738675003700232200) (lf 5973401625) (lf 5973401625)) (node (lf 1135045111048782010) (lf 84665750994966) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10478164998020239958042) (lf 9372026939125384740892) (lf 13556875338) (lf 10478164998020239958042)) (node (lf 17114325167) (lf 108862456250390) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 16778215432) (lf 6376087631) (lf 6376087631)) (node (lf 3522841) (lf 1126027458379579414) (lf 3522841) (lf 3522841))) (node (node (lf 100617059377319) (lf 9150503889449974857772) (lf 100617059377319) (lf 100617059377319)) (node (lf 127557309112518) (lf 141298385125414) (lf 127557309112518) (lf 127557309112518)) (node (lf 136904835915945) (lf 1098955282677530636) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391829) (lf 9003056027753991962650) (lf 3391829) (lf 3391829)))) (node (node (node (lf 614427) (lf 981891933633462330) (lf 111061815083046) (lf 614427)) (node (lf 32439284441139) (lf 9150666036628746534988) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 16375619700) (lf 120410953392339) (lf 120410953392339)) (node (lf 135805995245751) (lf 1044913185855258638) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14295670937) (lf 7896107267041817853976) (lf 13556596804) (lf 14295670937)) (node (lf 33539064487963) (lf 1157515273583230988) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711884953) (lf 1044925280483049480) (lf 16711884953) (lf 16711884953)) (node (lf 69827243728959) (lf 11006148630) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 34636696870927) (lf 9371783745845017919518) (lf 15570141288) (lf 34636696870927)) (node (lf 1515681) (lf 137449758998550) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 747674506507763724) (lf 14966972575) (lf 14966972575)) (node (lf 3211559) (lf 8560027925209495666714) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241189) (lf 9150548926545760272430) (lf 57727112241189) (lf 57727112241189)) (node (lf 113263389532354) (lf 141302814277682) (lf 113263389532354) (lf 113263389532354)) (node (lf 68727060930667) (lf 8560235083095773691916) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309923) (lf 8560036937906308562980) (lf 3309923) (lf 3309923)))) (node (node (node (lf 112710479093893) (lf 7526983229984559317008) (lf 9224471006431507546150) (lf 112710479093893)) (node (lf 16443187381) (lf 9298276022413756923988) (lf 16443187381) (lf 16443187381)) (node (lf 16443416787) (lf 945832893064773640) (lf 16443416787) (lf 16443416787)) (node (lf 136905775554777) (lf 8560181040999756775438) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1252047979033067543) (lf 9150296715071022415900) (lf 7748542346939895201862) (lf 1252047979033067543)) (node (lf 4094009373) (lf 141296773808142) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 127550328553480) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105593) (lf 137447141163030) (lf 2105593) (lf 2105593))) (node (node (lf 270365) (lf 7527082322370501181480) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 10805788698) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 7748326142271943819276) (lf 1777873) (lf 1777873)) (node (lf 3522871) (lf 1044919782925025306) (lf 3522871) (lf 3522871))) (node (node (lf 1044936280432255142) (lf 7896107283534492270646) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 990906280989769868) (lf 17247862852) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140753663295664) (lf 747675606019391502) (lf 140753663295664) (lf 140753663295664)) (node (lf 3482023) (lf 7453376408669798318116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 3154370575) (lf 7896044212248988041232) (lf 1126008766681628722) (lf 3154370575)) (node (lf 34638307581975) (lf 88520081375240) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 9529573384) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732002875) (lf 1044913186124136462) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 3959676955) (lf 7896044218846057807900) (lf 9076843028238220197958) (lf 3959676955)) (node (lf 4228341791) (lf 10805690382) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 1044946171204288520) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 1126008766681628694) (lf 3326217) (lf 3326217))) (node (node (lf 125906229469349) (lf 9298077839840896450600) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 11007172644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547813) (lf 7748380185467472363532) (lf 16443547813) (lf 16443547813)) (node (lf 3293509) (lf 8560181047596826542106) (lf 3293509) (lf 3293509))) (node (node (lf 103915460010125) (lf 9150666024534118629430) (lf 103915460010125) (lf 103915460010125)) (node (lf 999913480378728646) (lf 1107994370789785670) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1675405039931916340) (lf 7305604285601620901902) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3449251) (lf 9076743930354720194596) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 22541666230281) (lf 878301994170105896) (lf 1107976775717650470) (lf 22541666230281)) (node (lf 7583703081) (lf 8855365006862502707272) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 17248878696) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511223) (lf 7453232281387094294542) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 44531361882121) (lf 7895918115857467949080) (lf 16509747250) (lf 44531361882121)) (node (lf 8120639513) (lf 17247862792) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 945840589646282760) (lf 8120901705) (lf 8120901705)) (node (lf 68727732019261) (lf 1044919782924828694) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12684861595) (lf 7895963155152276619294) (lf 137452510462026) (lf 12684861595)) (node (lf 499761) (lf 115459526115350) (lf 499761) (lf 499761)) (node (lf 8523604055) (lf 6124958620587021942796) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 16375513110) (lf 3473693) (lf 3473693))) (node (node (lf 127004935774343) (lf 9372080991117006307372) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663051) (lf 1107976778603741222) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 8560181039900245147660) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 1098962979259252762) (lf 3318163) (lf 3318163)))) (node (node (node (lf 3020038157) (lf 1144052856904466556) (lf 945847188461338662) (lf 3020038157)) (node (lf 1482805) (lf 9372062994310682837068) (lf 1482805) (lf 1482805)) (node (lf 1089988771796639938) (lf 16778535034) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9372063017957968363702) (lf 1107963581577969678) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14295670917) (lf 8855401009271242670104) (lf 1108000964973576260) (lf 14295670917)) (node (lf 12685107355) (lf 88520081833996) (lf 12685107355) (lf 12685107355)) (node (lf 50033349713947) (lf 891803990382395400) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093889002893308837950) (lf 891803990382395414) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 52228882882575) (lf 7896134291938117009438) (lf 16375513196) (lf 52228882882575)) (node (lf 2105505) (lf 738675009941438490) (lf 2105505) (lf 2105505)) (node (lf 1056857) (lf 909804095509020684) (lf 1056857) (lf 1056857)) (node (lf 3424553) (lf 9076536759274302636058) (lf 3424553) (lf 3424553))) (node (node (lf 89464347826477860678565896) (lf 9372062977818008420398) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535388921925) (lf 2105394) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564993069) (lf 127552744914956) (lf 59930564993069) (lf 59930564993069)) (node (lf 3260777) (lf 9224119724561060380708) (lf 3260777) (lf 3260777)))) (node (node (node (lf 918820095555379332) (lf 7527028265980833103888) (lf 115454224400434) (lf 918820095555379332)) (node (lf 1098981675520925860) (lf 9150666042126304673878) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761367) (lf 1125976880843948040) (lf 1761367) (lf 1761367)) (node (lf 136905775325369) (lf 9076689875064563744782) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330573028833030774806) (lf 7379454319987958022172) (lf 9002920943954426413126) (lf 10330573028833030774806)) (node (lf 12685107373) (lf 88520215904270) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 137447141163016) (lf 138003407855819) (lf 138003407855819)) (node (lf 3252619) (lf 127550328700950) (lf 3252619) (lf 3252619))) (node (node (lf 1319069) (lf 7896026211044618059816) (lf 1319069) (lf 1319069)) (node (lf 179226167279687) (lf 1125984577425514522) (lf 179226167279687) (lf 179226167279687)) (node (lf 1712289) (lf 9002704739286475030540) (lf 1712289) (lf 1712289)) (node (lf 3350935) (lf 1107970178647736346) (lf 3350935) (lf 3350935))) (node (node (lf 1425580) (lf 7896125297933001785398) (lf 1425580) (lf 1425580)) (node (lf 44535523139655) (lf 141303619682372) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 909805195020648462) (lf 16443662547) (lf 16443662547)) (node (lf 3228021) (lf 108862657576996) (lf 3228021) (lf 3228021)))) (node (node (node (lf 87420906365063) (lf 9371864802941729341456) (lf 13556596786) (lf 87420906365063)) (node (lf 135802505322663) (lf 10804707336) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068499) (lf 84664140349448) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243499579) (lf 9530343438) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008792731) (lf 9297996768450533867548) (lf 134153707094086) (lf 102815008792731)) (node (lf 8523341879) (lf 1157559254183215118) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 1044950569250865160) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 13556596758) (lf 3408145) (lf 3408145))) (node (node (lf 810742502202318980) (lf 9150512894450206359592) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1646665) (lf 1125990077601628196) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9076545758776975998988) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 9076689881661633511450) (lf 3260743) (lf 3260743))) (node (node (lf 1360121175547961358) (lf 9372080996614564446262) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 999913480378695822) (lf 1044946172882255946) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104933028053) (lf 84671925010446) (lf 139104933028053) (lf 139104933028053)) (node (lf 3219847) (lf 9003056033251550101540) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1188972293469110281) (lf 1116999921246863400) (lf 8560181054193896308774) (lf 1188972293469110281)) (node (lf 11879702673) (lf 9371909869724328706120) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 1157562558757945448) (lf 14027399313) (lf 14027399313)) (node (lf 1684412239320891446) (lf 91268994875406) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 97316511015053) (lf 7527028270378879615000) (lf 909835981346619460) (lf 97316511015053)) (node (lf 16711622839) (lf 135250735710216) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 1098962979258581000) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 1107970178647539734) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684861581) (lf 7600878300367170224158) (lf 1044950569519480914) (lf 12684861581)) (node (lf 1564849) (lf 141302814277654) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 7748272099076415275020) (lf 14967070935) (lf 14967070935)) (node (lf 3522847) (lf 1126034055449444374) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981531660455) (lf 8043618181331607306286) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 58829979623499) (lf 17247535154) (lf 58829979623499) (lf 58829979623499)) (node (lf 8855486620552901755048) (lf 9076689873965052117004) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473761) (lf 135250265948186) (lf 3473761) (lf 3473761)))) (node (node (node (lf 42333143965709) (lf 5829873768000938803216) (lf 127554489745446) (lf 42333143965709)) (node (lf 64325524299827) (lf 9298122896727891165262) (lf 64325524299827) (lf 64325524299827)) (node (lf 48933972369477) (lf 639588113840177160) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372058511608756486326) (lf 945833992576860174) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 116560313385092) (lf 9372080980121890029592) (lf 1126027458379579460) (lf 116560313385092)) (node (lf 16845856923) (lf 1044923633632083980) (lf 16845856923) (lf 16845856923)) (node (lf 121510733439179) (lf 91266713174024) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061708849987774) (lf 1107976775717404694) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 86441664369572614550765582) (lf 9371909846634584522782) (lf 135256305746036) (lf 86441664369572614550765582)) (node (lf 1728707) (lf 88521021358106) (lf 1728707) (lf 1728707)) (node (lf 1827033) (lf 9395421196) (lf 1827033) (lf 1827033)) (node (lf 3162419) (lf 8560036932408750424090) (lf 3162419) (lf 3162419))) (node (node (lf 128104984289447) (lf 9298059832039456702516) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710733) (lf 137449758998578) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 1107962482066817036) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178861) (lf 1044925280483164196) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7527046286980976582788) (lf 7379517363785671557136) (lf 135247849619506) (lf 7527046286980976582788)) (node (lf 31339772698647) (lf 9372026973210245202010) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641470535) (lf 747675606019325960) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812229816) (lf 909805197302775822) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118759605141657) (lf 8043555121041219354652) (lf 945864780647383110) (lf 118759605141657)) (node (lf 12685058205) (lf 891801246435426318) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 127550328700936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 135247849619478) (lf 3416479) (lf 3416479))) (node (node (lf 29140078370853) (lf 9371765736944066543656) (lf 29140078370853) (lf 29140078370853)) (node (lf 113812943986823) (lf 90170758561828) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990885) (lf 7305649320498383061004) (lf 1990885) (lf 1990885)) (node (lf 3473729) (lf 1044919782925172762) (lf 3473729) (lf 3473729))) (node (node (lf 59927477723173) (lf 9150512902146787754038) (lf 59927477723173) (lf 59927477723173)) (node (lf 52232104501263) (lf 945864784204152902) (lf 52232104501263) (lf 52232104501263)) (node (lf 1126035163149394130) (lf 9529638926) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3211639) (lf 7748542328248197529636) (lf 3211639) (lf 3211639)))) (node (node (node (lf 113811198713999) (lf 9372026932528314974224) (lf 1044950569250865202) (lf 113811198713999)) (node (lf 135252279746726) (lf 10804936712) (lf 135252279746726) (lf 135252279746726)) (node (lf 999917878962176198) (lf 4563582984) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 13946297033705294348346) (lf 134149948997646) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 119857371906203) (lf 8043681221830785957916) (lf 9224471024023693590598) (lf 119857371906203)) (node (lf 12819325111) (lf 141297579147286) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 1108000964973576200) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 1044950569250865174) (lf 3211543) (lf 3211543))) (node (node (lf 1026919682631049348) (lf 9298239969427482083368) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 40136939708425) (lf 141298384797734) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108013067185733798) (lf 945832893065084940) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3293515) (lf 8560235090792355086362) (lf 3293515) (lf 3293515))) (node (node (lf 11745419407) (lf 8043708259921224646714) (lf 11745419407) (lf 11745419407)) (node (lf 7583965263) (lf 1107996569813041226) (lf 7583965263) (lf 7583965263)) (node (lf 136905641074869) (lf 738668407570071566) (lf 136905641074869) (lf 136905641074869)) (node (lf 3391869) (lf 135250937036836) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p32910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30941da85550a9630442c986d5030a0f4a36ac3770d9e1b343088237176608c439f86d30ece0d1c5e74185a4ba069c1da83770aa210f49138bcf068a1d9c3b486d30daa1cb437581850d9620ac4f0c009000d061692f83770d960044009835f00422bac5c789e100da0612932c6cb0d9e27d436689f7105615542a8854b066e0cd419885e30bca27944dd9227016a0f4c00480070022004c052922b00a9497636586cf13ea1b444f886cd13ee20ac2aa85510a960cc42dd925d1312492c43683d3072a0e34019805100a616044759265124a17944dd91e52455499636586cf13ea20ac24689ed06c6001a492c6cd0d9627dc16984f70da227c4206821902a61b3c4fa86c1066e2492931c6cd0d9627dc16984f70da227c4206821902a61b3c4fa86c1066e178c24989258c961fac3f686df0dc21c4c37c879d0222026429d80e1026201849118924a4c316041ca51ab813a1be4370870b01b504e636686cb13ee1b042a18337064613dc169853b02220c6409c80e12355497e36586d113e21b344fb85550a962a5c2dd85b9131227641e980330096014c43688eb02a6086427b82d324aa1bdc36f87130225497636586cf13ea1544198925b852e476445552558066012c436815324a949668a98772a4af16e454b5255881a0272929c219081a1732928c2d309ee192c351924f8fd6493640087fea497155419b8335249545de8bb859ca497012c05352498bc6124c278864b0f1f11143c787eaa48f1ca4922c7970edd490e373870ea4830954304523f89ee044a91ec3472477156c3b392398fea1e9a91bd17503e148d6195832313c60b028ddc5dd237548ce2aa855107291ba63fa86e8a4631cbc0c6522f816603fa8ddc6cd0d961a2426d89e28e6b1cd48dd8356a45b09a48db522b8446059c0e342f3891a1b1c14582f30c320c64324920d0eb948a619d8374a44f105c1c6520ba416044a912c54307ed488e1918543028d1ace29d86b3100e1e62910c33f08fd487e3a58248a43b15b40be521b83a6015290cc1d301f926862a185450671174636885d092631d6c18c4919926201b40358918926324c403489a0a407480c18c52178322081290ac16703a1484e19d835f000d484610e81d4a3af475c31a46398c72158c31e520f8dce1e92906c6e10fd9482e29d871310021e6a38cc7190219482629683f6a40f055c284805302491e3e400878e8f431b943d0853aa40b0d7c00a47818f461e02901c759100f202440346ff8fee1bfa7f8cff1096e3faa900c1cf00260e4a8eec01323b947fe009838ca3fb059c0f851fb8b32198a556caaf155a0ce28fcc2ff03b547de0ac91d90aa20ce28fac11304921c548f9c7ef0e9947c62ec8568a3df17542b451ed82ce47ae16e8256a3d315dc2b447198e320c643728760a3cf141c35551e58026001a8f1c24b037605f28f0c0b923b645e28efc5a91ff147762be81a4a3b712a48ec44ad82b212b406f51d982b2037a8ebc5650af615e48eac015000d474e15380dea3a30cf41d951cf876a015a3a8c8090ea147362ba8ff486db0cec1b646b78d861ada8e5c3190f9a1f3c3af47878f0e47263f087f8a38f07ac02a51c58ade15a23dfc7f50f7d470e12a817e936b1cbc0c447a98f52156a380c7c50e01269e36886cd0d9626e44da85b9134d028e2aa8337066a012c05151818bb646028e0c7970ef11b7639a842d0dba1e328dfd1690e5946ce36886cf236546f636e8734a3771b743bd51b98eea0d628dbd17d031946d62328b2c9623119c588517ba2f61dd24f7c6d10d9e161c2c489eea367161c2c48a56a3630d648d7c42d22ff1dd43fb878493c71b34365917f0d1a1a2415685d50bb217744f151ad83d605fa584c271161146ae0a2892493c70604191833104f62edc61a826b046a1d1436d878b13c546a62338b2693c7302461886cf0d9615442a5845517a6110c21489e30c2a27928d3c6d922d91cae36e872aa347454c3c1517f976e458425886cd0d9645fc2ae85630d160ab48d186cf0d9a302461886070c1210f411b91a0a34712c41568c09234610ac3c586db0e8a08d48d2c269164d468e2218bd2a34308cc8c7842aa33f1e5c3c5519d80822b028ccd1990ab5466e2ad842b23331eb48cbc7c50f114636006817ea2ff45848c685d50bb21a1c8bf8c08a32b08140ed517f986246240c08323066209ec258917f0db21cc40ed919383e606328bfc6cf0d9a1d0c3c4823122fe10aa397c55b0e5e1fdc3d4518da2c212c436686cb0d160ab48c65191885a08d48c7c78b0f2e1d128c6c1810d9e1b2c198832304f218dc8c482350e8a1b6c3c58c09085a2c9c8c5c467186946261359170a30f06bc0c551858b52308a8c1c26b22bb156c8ae8234a3031b3c3658331064609e431b516189ae45828bfc5e70bd227ca8bec72f22f71b543a08234a2f3003406051778aba1b4436785550aa215d41c685a4a2eb00340035173a28a1d028b8c269165945be1358234a2db1eb42ad516b8e7e45a63fa8720a2cf458c8b2d15d0ab5458e1208232a2c345645fd515f846645763d6915b8f8a1d0a8acc02f16a1455e2b98c34936f186c4db4a478c32291a3bfc7970efd45560088006a2a71fd43b351518d9e1b2c23c8634a29f1ea48a6c7f70ee9452e5a88bfb096e302236bc6d722931eac2ad514788fe18d28a2c7f70e5d) (ReplayFast.packedGroup 6 0x11c4c885bb184a15bc8e142498d961b3451c86d1146609240b389910b76095461242498da21b2c519840d0432054c02f803302ba1b3c51b86cd14721b044e482cd05221b6445982490e961d3436f86e10dee1d6c38a809906321d0c91f89028e87018436786cd0d960cdc08a80ad2446182c49a812f16a51b6636786cb146e126c14886cd14720b343688a33081a08640a9805f006605743608543066e0c8c124874b0dbe1bdc384875b0132035c18c8061026a052449a405f80be1b3c3658a370da228cc2c18a150b0248ca34bc5550aa20cd41989200848b15bc12a918c82db155419b8335014d017e36786cb146e1b3451c86d1146609144e4816d0d2e059c02f8991120616ec61280b50bc628a234bc69705e61b2c2b686cf146e1b3451c86d1146616942ce83770ac615cc36c8331064609ec09c87890e862e3c1358c288e87178c2d786950ab61e9c369876706862dfc36686cb04d61d0c61e47898d9a1b2c5d98b7b0d2a2f043a1c68b057e278a36cc6970da215b4367859d02da26ec5dc416d8d96091412a89c880bf1b2c12289c90d9a28e43688a330aaa0cdc19a816702da2644053805f10ed0bce2b686d10d9e15dc0de859c848b1a5c2b686cf0d9628dc3668a390da20cc419182370bca091461286091766158c2e9859d185206f44af8b8e848b1b3c36586cd147208dc34b856d0da228cc2aa8337066a0cc419185af048a18242b185d30bae16742cd81bd014e09ec43b813902a608642ad8377046e1b34367860b087a1b2c3688a33147216ec4c882cd146e1e9c3d686d30db21d9c3c483430e8608bc4fd81d3134e0bcc2148bc88e8710f45de89891755091636586d114661b3451c85af0d9e28dc14882cd0bca08dc34b856d02ba1b044ea82450e961b7c3f5864b092e2854006855b02fa16443a149d58d2e1b3c3658a370d9a28e42f286d1146616bc4dd87430ab526ee19883230aee15cc5ca8c3b12bf09ec13581388e871e9c36987670d9e1b2c51b86cd1472179434b856d0da2166c1bb834717ad1a5e36786cb146e1b3451c86d1146630442dd89910d2e15bc0b98c190bca272234bc6cb0da228cc3668a39182216bc3678a370d2e30642f286950bc6307c4af85dd0bb2300c5d78c1b234e1d0c3c4823113131864214495f8d9a1b2c34582ad0ab6457c5d746978d9a1b3c34b9240924b1e9c2ad46978bc21b2c3668a39182205743678a370baa175c60f82550d2e2724305843d0522300c3608bcd069609243b3874b0da61b7c3c187eb08521234325486da48e0582415c71310021c223e4c00f01491a8e24d925080bf041c0ee85bb007a017c56045a58b4a15742d14611950e2a0c1be8a948c1718442af860a86830cd40c2c331039d04e636886cf0d9a1b2c36089f713e227d40c289d50812125c2c189251156054414b882b1312084c2dd85cd0f961b8438580db027200cc3658925115606144ea8555066e0cd400c80a710d904e636586d113e206144ea84090d9e27d42c186cd13ee20ac4c485bb0d82084c2e687cd0dc61e7c3af87cb0dc21c2c3e486df0e261a8c61285e513762494455829702a20d0424b80b501ae04e4475482b8d96249445583410da227c436789f5030a27542c186cd13ee20ac2aa8337066a0cc419592150bca26ec4f289d90b72304492581f1016e02d490f800700ae0074052895f001e48aa925c6d10d9e05cc0b385a4a43f1b2c36889f10d9a495c4fb49e58d961b3c4fa892511560a5c0a8818513aa125c36889f10812279490f803300a6012c475886d0432495437b86f90df61b7c37086e30e261c2c3af879f0272036290fc5550a960f4a90ac6cb124a22ac35186d113e21b344fb85550a9630942dc89d913ca496c1e949e58d962494455818513aa0064925886c924b0d0436586d113e21b3c4fa818513aa160c24b86cd13ee1b0419a832b242a279405780ad137623ac16682910c9624943f581f10dbe057490f49e586821b2c36789f50d9a27944fb52158d460d0436586d113e21b3c4fa86cd13ee26242dd8c2513cb17944f246a386821b2c36889f10d9e27d40c289d50b06102436689f70d82178490a856b0b36158c304925d1312084c2dd82d10b9a1f2436f87ff0d4613dc05a88eaa4bb48542b586cf0d9a1b440c2859b0ac618242bb85a5066248aa92dc0330d961b444f886cf13ea06144ea8583092e102436082970c961fb4370892502a21be4475804710da086404e492580661b2c36889f10d9e27d40c289d50b06125c36689f70d82494449285b910da012c4ec52158bc20d0436586d113e21b3c4fa818513aa160c24b86cd13ee15542a58c110b7616e44c489d907a600cc025805310da23ac4928297052222ac4f2c0af13750d0636686cb13ee1b3c4fa89e50bc61b444f8818513aa160c2aa85510a960cc41a089d907a600cc90a86d5184a16ec4c4804b00a621b4475925b24c548562a585550d961b344fb86d113e206144ea834113b20f4c01986cf13ea160c19a8331182216ec4c4804b00a621b44759263052a0a444af921513751b5636886cf0d9a15ac30385630b350d062dc8341179d061636586d113e21b344fb818513b216e46114185a4be1b2c41585550aa2152c19b833506620cac191818512be489c1e98009000e004405291f710da005c45541858aaa1544930925d24ca)) (q (ReplayFast.packedGroup 6 0x2892055c03d0d9615542a88335066210943d386a3072a02ac0568013039e1b542dc8c11179e2a5c5c781b1070625a2056c42501561a8c3d3803d066a0cc405686d904aa0742056c0050d46109405580ad0f4e00f436786cd0aaa15442a18337066a0cc4191860b089e1b640e881cf032e06542b7800f0ad2489409c847f0292174c1d787c918522f6c1dd8c008db315542a883950d961b5436c85b90e9a30443e6c58512d102b62aa8551072a1f3441940ab8d9e1b3405680ab0c1520ce2aa8551072a1b4436786cb117622f43a688b08f9b1b3c36585550aa20cdc19a83310022004c05281cf23b220f436a88a3117a22c42c2801b15291a8e21287a7007a1b3c36585550aa2150c19b8331064615ac2d786a3071a0d8c2e9801100260a040a491d9027203dc3e488bd0c3222e23e4c6d10d961f3449f8a5901861f223e6c6d10d9e1b2c30c80c714c61f262dc8b228f4f1b3436585550aa2150c19b833506620c8c3d38011002602940a491d91102251c45f87ad0b5e48141b18a4914ba01ac0628ace8f5b1b3436586cf14ce1b4453285550aa20e54513858300322a523d3c6cd0d961b3c53386d114ca15542a8838d0b5e1d34513475b8d9e1b343658a670c322972351c6cf0d9a182405a8606892f16f44cb4425892e0004198842504aa4782212c001007a109402b8604884b1b3436586cf14ce1b4453285550aa20cdc19a8425014a261c0088585071a169460b46058d9a1b2c3688a650aaa0cdc19a832b014e07c44408997008216f4560449780020cd4198832b0646125c8fb80ba892f000424b85f50171017e36886cb00bd17d619a833106560c8c8fb4497889e00042f0803d0d9e1b2c2a88543066a0cc419182550c0a02bc2fa84970026003c23f91d704fa04e435184b303a11a8e2a88555071a1b4436786cb0d82169436a85b90db20a2c3a6896912021a8c458474d8b0618445e686f786fe2f9236cc6d10d9e15442aa838d0b4a1b2c51288bd130a007430844978da21b3c2aa8551066a0cc40e3849722ee0e5224bc331066a071c36886cf0d96169436a85b9092e289445e89850b0e085a24bc331066a071c36a86d10d9e169436586c1092e25a448088b1052a1a8e2c286a2892f0cc419a81c70d961b0424b858316d22e3454a81ad11ba228c14b92508dab1b4436785a50d96298c45d89811446162410bc01d152903de5de91711731017e2dc85bf132900f636886cf0d9620cc02f8217007a092407b856b000e45dc2aa8551066a0cc421280570b5e47fc0e345af8ad61b4436786cd0daa166c05a86d889671b4436785550aa20cd419881c7071a15dc2cd448d86620c8c13e44258aaa0cdc19a83310f92071a07bc6d10d9628cc3668a3901ee16ec10b858100be1b3c51b86c106620cac12b89c90bca0a445b985af034e1094211924917ae21b41a544258d9e1b2c51b86cd1472017c198832b04ae27242f28a6d05220b341248033042e160436085510a96150c60584b31456123432587eb0dbe1c4c3ff8455145213c421281130d3e28b44818665022a138a259c4570d9e1b2c51b86cd1472017c198832b04ae27242f28c0b0b5e069c5368b7305220b343688a3301ee16ec10b85810d8215442a58bd708aa28a40b0849309e21c84394864b0da61b6c3f587ed0f061dbc36f86e1085a0d1c3ff879d08121a7c259853a8b5f1b2c02f83310656095c4e486cf146e1b3451c85e50da2085c2d28377146603dc5eb83470ece1b4c3d385af0ab51a6e1a58137a48e058a07bc0f7007a1b2c37b40f781ee003c09b40f7952e017c5b686cb066a0cc407b4137842e160436886cb1466155419a8337014a21dc10c86c1081a17343e686e30f3e1d7c3e586e10fda2bac53586cf146e1b3451c854306620cac1918b2323ee0524459893509360a5c09b81350c9614ec34d8318849300f402f86d10d9628cc3668a3906560cd40f889910b7605b443b8833000e2b045b68331152e0254575800f01ef071c5c781ad12e102c60ff81a0807b017c36586cd14721b445198335065600f400481f1132216ec54b403d80120cc419a805f0d9602c44b881c700021b3451c86d1146615542a58337065607c4053899110ee16ec560803d012a240c575812503fe075407b80888163017c36586cd14721b445198555066e0cd4195800903e2029c4c888770b762db4560815f007a27240588902842f017c12486cb10660cac19a81f10012001c3678a370da228cc3a689710b0a29a410b829500661b3451c86c10aaa0cdc3ad80e1022a240c02b82d30e321f245d7833106462e34131878984f204e23adc6cf0d9628dc3688a330e9a25c42c28baf16961d6c5c689e3246a307c15889fa8eb71b3c3658a370da228cc3a689710b0a2d2c2a183370646003c58f814515d204a449a474d80be1d2e19a833103a11bde41980068493017c36586cf146e1b3451c86d114660cd419889910b7630442c281d112e1017e36586cf146e1b3451c86d11466017c005824912e2161437b899102f616ec2b68c1086a30d443a1d14f0ab51bde0f5805e8db3158c304424980be002c36586cf146e1b3451c82490bca178c4e48a2902ce02d402e424980be002c019815d0d9e1b2c51b86cd1472092443b86d91206017427b82d302ce2724148814f23e91b6602f800b0d961b3451c86d11466) (ReplayFast.packedGroup 6 0x493c32347898dbe184c3f586468e1b0f4c05645af8d961b441918543066e051407189448a6b476445d41138d961b442aa8335066e011c053811310fd13d636586d10aaa0cd419b8047014e21fc27a86df02271c4c3668a6505a613dc2a58113007e0f4c1244113829e044a27ac6cb0da2053c3678a630e1217d445d849b052e035a203c00903d605ea1f8c7ef0e150b463ae8318808f002402386cb0da222ca166c3350646485a055c0010da21b2c3678543066e0cd419883230022004c0a481cf038e25142ba856d11ba166c52c9213018a29140358ace8093000436886cb0a860cdc19192130022291453a814900d62512023c6cb0d9e1b4453185f511760a5c24d80330d9a2994198832b00920c5c16982cd05a2243c4e58995022a481c023803d10fe101c37b8019002e288c4c086972456059c2c980130965012636586cf0da2298c2fa88bb052e126c01986cd14ca1b0419b80ab0a6a13dc27884f5121e293401e8115016a014c02489cb132a21fc2f2821107e2488c4a285af0c96160437b8019002e288c34b89808def05448d546e58e161fbc37c45af82a21fb43f886e10dca1be43ae870d01320c6409a80d687e31b3436586d114ca1b3c53180b51396179445d85510022003c91383f1144616bc00c8a9c81571b2c36786d114c617d445d829709361b040558011001e0fc42c086f70c92192c30985e1026222f237bc6cb0d9e1b4453185f511760a5c24d815100661b345328543066e0cc419187eb0fe21b7c37287130e1a1bdc06b890f022a05144a280c30f11101652680b513950fc62aa8551066a0cc40e783930da904c636886cb0aa2150c1988323090a0a0452c80c7027102ae36586cf0da2298c2fa88bb0936054401986c10aaa15442a58543066e0c8c0a48945026202ac3c780c514b223741f8847f148a1ffc458842f14be0f2c01e8399080a2fe4571920b00be01ac487804710fd22c600085f50d9a1b2c3688a650d9e298c52680bb0bc604545a9812915ed1ffe2aa854b079602b23c7c6cb0d9e1b4453185f511760a5c24d815100661b3453286c10a96150c58a80d7117a1c242f086df0e261ffc37b869f121e199408a84e515fe12ec52f40ab8d961b442a18323066e05244a286cf14c617d445d8297093605443668a650d8202ac3c78a59018a2b3c06b87090e161b7c37088b10eba243c08a805300922bfc4ca887f025e084418c478f8d961b442a18323066e05244a286cf14c617d445d829709361b042a888dd08fe121421186131172178422786470f1e293245cc5430d961b442fa88bb06460cdc0a4894511ba155445c922523a1237636886cb0aaa0cdc19a836906c629140528a2310fe00640358a7481571b2c368854306460cdc0a489450bea22ec41a80ab117a031452c83af0d961b4441a836911720ec245ec6cb0d9e1b4453185f511760a5c24d815100661b345328b2901ae178c2f28709149a272c36f80b50e261bdc48748b98d961b442a18323066e05244a286cd14ca1b3c531855108fe10bc26c8a4d0bc62d4c57b8129165104c636586d10a860c8c19b8149128a1b3453286cf14c615542a885130a36146452f8a4514b20da423f83f1085e13641d68a4d0156178c5a9813115ed22ce41a80068e9f1b3436586d114ca1b3c53185e30bca293405789ca84e71fcc13986e70e9d22c62aa854b0e261bdc01983d29147119452c48778fe220f63d1870c8f9b003c00346f785a6044a202c6d10d9610141fd8a448c231bdc3088bc507022f323cfc6e502a21c3406d46a38da21b2c3cf85830d451e7e36886cb0f9a288a371c53b01321b8c3cf479985de14ec09e87df0f311e7638587ef0f391b8e37186fa8fbf202438d47a78c421d363a086db8fee1f7a0cac2b122b902b601e81950e9a1e9c37b85510aaa0e3436d874d0d9e1b3419a8331015a074412a856f0c16182422785d310791bde30883830ded20f62a1855108fa1b2c36d8a1f17d230142318c288f4f06543a685510aaa0e3401e8a83178a2f341c086db179d1d362a88555071a1b4436786cd0ad616942cd84b30ac6490236dc6d10d9a1b2c51385b91445065636886cf0d9a0cec0ca856b0aea16742cd83770e9a1b6c3d386090ba62f6c246813904da2c323d3c03d015606542b585750da21b3c2ce859b06ee0cec3a686db179e095441e449780ae024c010405f8da21b34365805f092e299236dc56b01561b3c36686db0c12181c05b80068db7069c055803d0db608dc12a87a7107b2784419c335065607c402f86048f4f0cd41958b6d02c61c84369873f04660ab400381d90edf00240f846db8bae17540d380ab0d9e1b34305843d0db6301461683490ece1b4c3c1842b096212d41d88bf88db700f436886cd0d960f0c41983490ede1b6c39487a702c120ce4f09175155d1d363a68b9e8f93002c003474d81561d3401e47a78b7a16fc532474d97660f0c4f08ab48db3029c43f4195815600f419a833106560c8c8fb8194815b15542a883950da21b3c36580ad1822298c51186a38b122602212c56f02f9085e8ba81d0832b15542a8839506761b3c3668543066a0cc40ca81d1039e09542b7857d0c1618241b9844f0ba612020cac5550aa20e5436786cd0d961b5405685b914ce289c45f89870b06085a056c5550aa20e5436786cb18222f3c54b83830f9a))) (q (q (ReplayFast.packedGroup 6 0x15441c946718cee19c401e46d3931619ac4c945af829e0a4c06d438581b60e142d7870e8be717cc3008568872326744db89ae871f108411680a4862f0e3c2a7839082230b9c3544099827a1c6c40486f50e22026418b81108d43105c27d85588c231b242e5460585a61a821e7c53d0a820f3a1bac49f0a4e10442ac40ad865a0c740564313801a4872083c5d7067e113c21c40df852e126c29d879d01ad00f636586cd0aaa0cd419b8107014e22040a986cf14ce154419880df117e0a5c24d803d0fde1c2c1898a270032036a189c6cb0d9a0cdc198855101be22fc01e87ef0e16155419a8107014e22043678a6709360a5c0a98313130e005c06d43138d961b342aa8335066e041c05388810662154406f88bf0f5a0e342ba831300221b3c53386c109360a5c2c0803d0fde1fb43248613106e45d4008833506620c8c0e381ff04fa069201ec6cb0d9a155419a8337020e029c44087ad0b0200fc206821902a60c4c03086c10aa2152c37c87cb0136494c00c8017144e261c1e9838d147200f4008883302d20dd2083c6cd0d9620dc004800706261b3436586d10d9e0cdc2aa85510a860cd41988011001e0e3406f8a27117e18442d281c70ada166c2b98485020d01062ec868a807b1b2c3668a39132e010401e45f58e6a062a2f1c1ff03b514d62bc85348b9b002405f45358bb64542189c3130a6a00342aa86cd0d96152c1e98605147116be3b2877c8a6b14d436686cb106e2782189c6cd0d960c4c29ac6cd0d9614d451383370aaa15442a1833506620c8c05288810b5e004c06f8149117e251c00c8a7500d208144dc45af8b5e1b2c3668555066a0cdc05288810a6a1b443678543064616941fb92170b9916be36586cd0a6a184451345358a6a16ba2e6c6cd0d9629244dc806d15e516be36686cb149213d444083370a860c8c0a4894700d62bca2c8c7a30df914d62aa854306be0fda27ac3370aaa0cd405244058432103404c41078d9a1b2c198832304fa041a1bac6cd0d960c4e41b8006820f041c4fb42958ba615ac2b98568821b16442b440b782a601ac28d80990dea1bec40487cf0e361c5c09e8313021900f605b803c820f1b34365875b020e2972124c151052e126c06b88770c95085e2e9856882630cec2aa855106ea0dbc089c5750729041e0638b2c808f011c48688f901e6234a023c047125e039c50740ad8afa0812055c33b07d20eca02fc6e70e3d01262c2829523961732023c0ed01ca250a01fc0470a9600fc2aa83d2807f1b2c3688555066a0cdc02380a710fe00fc2a88331015a2a740248981002e14d201fc6cb0da200fc48786cd14ca1b3c53185e30bca1012024c6cb0da2155419a8337008e029c43f80490d9a29943678a630156272c2f28047015a2b2401e8c2507862f5a024c03d008e1b44365899500be467201fc0470d9a1b2c3688a650d9e298c2aa8337066a0cc41958323014e47dc43f88bb009200f401f8a71002e26040568ac90bca272c05580b780be2b02055c335065647f2024c555008e01242a583ce812f053c06d882b021d012636886cb012e02ac526833506460cac19884f523ee041c52f84d9106a1b3c024855f0ac602dc36a85af0b36085a05bc6d10d96025c07080ab149a01243678a63066a0c8c195833123ee22ec14b849b020e297c26c84dd0d9a299416984f7029e1b0408787130dbe1fac91985810c9619242f086130bbd02ae36586cf0da2298c19a832306560cc48fb88bb052e126c2aa8337008e029c43f86cd14ca053c36085510bc6044c36f87090fd6036c32580190b020e5451140498d961b4419a832306560cc427a91f71176155419b8047014e21fc04b810714be136441a85510a8602dc00385af0092005c4c086970156164423f813114b203144a240498d961b442aa8335066e011c053887f0aa229c4024803f244e09222d7c6cb0da20cd4191832b066247dc45d8555066e011c053887f0aa2150c51186d5003202ac548847f11462a1a05bc43d0d961b4419a832306560cc48fb88bb0aaa0cdc02380a710fe025c0838a5f09b202dc511801914e22a4401f842b0f061b4c5418767069502de36786cd0aaa15442a5839508aa02dc2b58608820f12c408341318a860c8c19b81490da21b3c36585510bea004400788bb08fe18d40984107812e041c02386d10d9620d42a18337066a0cac19191d101fe05240438083246e075a222c331064609e42bd827c812f011c36886cb0a860cdc1918145128a111452f80e70a262aac2d788bb0d961b3c3688a63052e126c3668a6505a613dc0a780470d82155419b8335021e1c4c36f87090f36036c29d80970db116be36586d10646150c19b8145128a039c02385550a961b82222c6cb0da2011c2aa854b0b5e111445d86e18e9e1c345a944458b5e1b2c36883230a8613d419b8145128a1b3453286cf14c615442a580c50186296409c84450dc2293421784e3090218bc34546e1852e126c16984f7029e1b0419883230bc6043c389878904f9111627a86cb0da20c8c2a18337028a251406180c50d9e298c24d85af09621b3453282d309ee053c156878f149a178c0878715167a1b848c8879108891e3e36586d10646150c27a8337028a25143668a650d9e298c36085510a96126c14b80c514b210bc24084e30c2619943c785e108a91e3e16984f70d3e) (ReplayFast.packedGroup 6 0x2e5432185e914b50e2e36686cb057e1d6c346434388fe18f20cdc03f0da21b3c2aa8551066a0cc40e3838d0b45065e1be877322a60d0a024c46b06b100fe02483310afa00fc19a86a28093012401f8193032e15dc2b283350662075c41a8006830b1e3c5cd40498716012403085650aaa150c19a832307ee08140ed81850e2a2e4c3ff9234830b012403083230a8615541fb8337030a2fac8ab814900920c8c198857304f6018419a8205007e069c36786cb066e155433a813106b21de43cb8733014a186c0cd861703162e4a389c92100d6219a351c575039d061619a8185007d186e49d806910f9066e49c806910f5060e242843a82631b3c3658131148e04e2098c6150c36277a01fc1310af630d40988577182e04c4435857d0a8615ec2a8803f0306066c385861b090a1a8a0c1c337009201842b2838b026215f42a1855507ee060c38a87ff24460ebc36881d70e26028c036807510aa21342c3884890d715f42bb86d48263012403083350646081409846fb924601ac43544458c86187a0c1c6d10df6060c2c48585142d060e36886cf1486161c50c41318262060c2bc8c348307060c09891570daa21fa0c1cb930262076c0eb9157088a2edc5f5857f246a0ab436786cb030618e41bb845706ae1e748bd487f8e26305a3ffc4d9076519d64cc86cf0d9626b430b89aa8263076c0988b930c260c8c198827b0d9e1b442d283770aea0ab491a8beb176e09ac33a84570ffe0d5a33ac1390716150c2aa804900c20fdc36786750e2a276c30a89de86cb15542a5836183d60f4a098c87f1726184c191833104f60d8460b8bb704d61c2c1b2813090ff184c2bf48798d9a1b2c42ec4d70d111ffe3ba87f70e8245ba3fdc3590c3e1ddc3f1c7c50fc51c6e3e287fa87170e2c38d8579186a46a4604475b89ba278a38dc38b0afa0cd42ba8331039e0e2c2bc85510a8612041c5857d064615e42ba8331186a2e4c60b827b176e09ac37e438b8aa2150c3ad857b08fa012403085630d9a1b2c19b854b0e361a2c34482bf09c2488c37c85650a861554024806107ee0ebc2bb85510ffe064c60b838b0d4520de61a8837176d1ffe024806103ae217405187ff126e01a443c471b8eb615ec37c875b0e36076c0c985510a8615ec23e857710fd1d3e3a78a408e371d6c2bd86f90aa2150c3ad857b08fa15dc38d819310ff1b543518c168e370cac19182c1055a15442a1875b0af611f42aa804900c20fdc2b281d70e361c541d783b3014603ec42e87ff80da01d4429471b8d9e1b343658a41147a28fc61a8bb7181230e430b871a8efb185461a475b8eb61df2389c6cf0e25060e2a18555009201841fb85730aca305c38581830df61c540368075075e0ecc05180fb10911bee36886cf0df51df63ff85430aa211f43be8bea8dfb1b4436786fc90ef1374344483390662e6242ec061066e155419a89a9123601ac052885c8e2b21dc5f547138e261c544a68583129120ce5c1846317111a8e36786a310651fb6433806912411c5e2a1855500c20fdc61c8beb17f61bd41ee87ec8deb1c5c5f546a38d9e1a8c8d986f490ef0f745fd483784da2c9a024c323009215ec198827d00922bcc0ff81d70aca003c0038577066a0cc40ce883582d20742419c6a3143a16144b2479182ca1c862ad92390e410d76191833104f61e42098c35d02610d862bc8323066209ec2ba83610f2303dc3c84049809215d491980490af20cc419182810aea2e4c61a8c17164e0d04138870a90570fa4579404980921ffe36585630d9a1a2c15f89e31725011602281f08fdb1b343658a3f148219a451d46e78d9a1b2c3738671140e19a450247eb9812119459347ada28a1da2373c6cd0d961b9c50146d78dae1fe2024c7ad00911f2e6048c23085a169c8cc47b187aa47423adc6cf0d9615442a1875a8f5b15cc1a086d5088a1e743c847138da21b3c389479d972646945db47918e16305a3c7cbc104d22cc2024caf30aa2150c5f580490f1311f43bec323066209ec3668c39172630d45db8c0904d6118c09c89eb0cd61c6e334919080932fac2a88543009207cc24285b986460cc413d80f702721b3461c8b93176e0ffc4f5866b236d05b60f98c39172630d45db8b5104d60ac48db404986460cc413d85650ac615542a88543066a0cac0eb81db0582121407b867508760fbc07d80f9011e05b40f5804b038e01245f583ff986a11ac593404982721b4436786cd0d8227ac4ed899b13d2279c49088e713ae255c1ff82fb041a053416985b900911be637c871b17e11be638b86f88ecf07cc8db475b888a11fc31c474f93b6185c51e471f8da21b3c52b861713cd1c6e5888be08e2f118c2358b1a8d471b44351470d8c2e464207bc70d160a03dc1368b7a8db31b4436786cd0db11be68da8c0e8d4725ec8d98a1a807f1b3c365803f0d461be42c38a248e2b16142c389a48e2726cc4a58589134519d62b2856309b210ea337c66f0cea00f2387d19908591c2e36886cf0e1627bc4e8858513a51c3607b826b16111c2e36886cf12b625742c189508e131cbc0c546fd93ce255c2c289e88df725d44bb858312c51be636786cb0d4626121c8c6cf0d960e4437c86170c2a266a37cc6cb0d9e0e4409c861913611bd62c1897c8dcf294c3358a548dc31ec42ad46df8c361a0236cca6112fe162451046d58aaa)) (q (ReplayFast.packedGroup 6 0x2760a9809c81b7054406d40d782a2035a06cc15101b11a7e362869e8e3b1e8c38e47378eae1d1a382c7570e091bbe3ab86ee8e071e5c38146f38f2e1bca376c7970dd91c7e3e7873c8e2b20043ca470d90021d4a018c80900611be63e287d88de31f843e146eb8fee1ed236fc7f70dd51b063fa87d48d7f1fd43d945ad8f7a16b22adc7af0ab514ee3d2853a8d7b1e6c29d43198ec20c6235dc75f063100c637880308277053409d413d829a04f204dc153013504fe0a6813e82231b34088440582a61012357c4a5244d1aae150922a8d53002c8e346a78d9a479a33ac2a123d919c600691e2814f056c05340a582b60292092c15702490ebe19e83ae829305540a4414582aa05122e7c6d10b9d10de19f8436886b0cfc21a4433867e10ca1b9c33b06e50dbe19d836e86e30cec1b84439867e10e221dc33f08750ec619e83b08cdf1b3435546638d9e198a330c6cb0d7d197e36786608b971b3c32f414782aa051a2dcc6cb0d79168e36586ba89671b3435443f98d9a1a9a1c7c15b071d0fce1719206836b06d418c875d07671fbc39b4343863214ec90787628683045408143378eb20c62179c3190eca1d8a0cdc0112451060e2ad915d0f5e1eac3cb87e10f161fe436f842c82db118c1a0404187f215041f9403d8aaa150c1a181830d9605b42ed86cd0d12135c1f7803f23020c8c01e833700820afc0a2866d067e15a42a583cb06560a54198856d04ae2edc5fd8af316e2308c5e98c3104821c5425941838d9e05b401f86cb0686176c31b803d067e15542a5854306560c8c0cd85690ada060c17983f70ffe0ebc16083d303b607640cc886a85e70cfc19a832b03fe003c0eb89e103e1066e0b68183007a0bcc1a1833f052a152c2aa83cb06560cc412b86cd18722edc5fd8b7118462f4c618824107761a544e34183868605b401f85db007a0cfc0cd416d868605b48dd86cb0d9a177434484d7172600fc2a1855106620c8c242827d10aa060a0b6c3b30686150c2aa816d07ee30e45db88370cdd0ece198832304fa0eca259c3bb13810ece2a1816d0aa212140c1c5430aaa0fdc259416d8e1a2fac1d9834306560c8c0c184d9058205b21ffc1f303b5060e5c980f706860cfc01e803f0da21b3c0c1859b0b3a0ddc0d383ff0be90ece1d98af30e2a30e43c785a308ae1d0c1ac45a38aaa150c1f7832306620ecc13d84b395e61c540988c3487af175c2b443b38aaa150c1f7803d0b0215442428bfb186a30e4191833104f62e4c33a81390d5e018436081310b720ffc1eb871f041a172c0fb87c710121cea0cdc5690ada066a1a1c03f0d9e1b2c2a885430686168c5f58671067a0d0c25985550a862edc60486f90eea0fdc57983b309ba1de60158b508eeb00fc42a85e304b20ab48c8823509621d048e887f707aa46e2373d14d0e4519c625986e7068512ce5f583430cca00f401f86d10d9e1b343658b93106a0afc345855f0b3616741bb81a70df203dc2fa434397d619c41a1803d05e600fc36886cf0d9615442a1847f0c6a157c259859c8e2f07c40eb46f584b208d21a1c3430ce319c437a871718711d3e00483d28e2f0cf42a1855507ee0ecc258863d18121be438746f58a96150c26f855108fa30d438b8af28ce31c342a885430f1100f601e8bea832f0ab4051c1dd03b100f601e80a30d96176c366819700821a2415f91608cdb07fc0078090832f028c01f803d2302176c19f85690d9e1b2c31a84570c6e09642aa8543182e30e45db81970bc60fdc579866d0cdf0cfc3ff8b5105621de2336c02d17f5065e61c8bb706560c8c15682c122ba1e3c26c8196807b028c01f86cf0d9615442a1803d0b4717648a3403d8a86028c2a8847f00790d0625a91b0807b302461c86cf0d9618e412c803d0fd619c4337870e807b30e45db8c090fd646448ae86730cda00f2051c6cd0d961bd41a080a30bba2172051c0a318710d0637a833d06820ecc2588c1718121be421687850fee1dd41ab838115350d062a1855507ee0f543868341171a168c5bd46f58682028c5c986cd0d9630e45fd86e70bba1a2426d91588dcf30d436686cb0dea30243868af30e2a46c42588617229504c609886cf0d961d3a051c5510a8612141a08b930dce1f2c332832b064621f416081db03fe076419f85430aaa0fdc1d780a3066e051c5798bb716a20ac41ff892713fa01ac437487d867e15542a187ff0e1a0fda3e5cbfb0e1a00b4579470d807e0cc4191827d10a91b9e2a8854308fa0d045c98c09176e30d437c870d10fa1b9c25887ca90fb0cc4191827d055a0cf45db803f0aaa150c42a83f7076612c441b91908e1b302433286cf0d96152c2a184df17f61b9c25a82ad14a21c3452a487b83e221ae028800690ab07fc00781a4909b0cf42b4438b8716278a424c2bf03b520d64f18c38906708140eb41978ac2157c8e883b108720f541da843d06b2065c5e9478f8b562fea1a0c181007e0d048c083428ef318f48ae46d5857e010636686cb00811a8e19f8568868306041a086d506b905b60b681da8ceb46245db463d8b4e308a30dd14d0e810d0e01f86cf0d9615442a18331064609e41a141838aa2150c2af81828c2f0afc34645a397322e0c36686cb0aa2150c23e8b8910660d643ba87f70e821e1421684290962168c11982ad0ce21a345cd45a3887a1b3c36682370c16) (q (ReplayFast.packedGroup 6 0x156a027c94d147a1d6c61c8c230b4e1b44367804f0ad616945e98c3106ee281a027c04f16e2216c3ad8c391846169c0ee8c17124a45a41b2404f929a1d6c61c8c23147a013c2a8854b0ade15b422a8876929b00f442d816b129a25e619a83311395253642d816b06560cd43e581f08eb700f442d855f007e1b34365833106461a24345875b129a074c5c9827d134921de36886cf0d9a2f4c6188c1708861a545258a4f0b0a25e242dc04f0a96150c611803d03b22f4c43b885b076a0f0c1d783b1158a0fa427184f501f2016a42dc9f1007a308c2aa854b066a00240068ac507a62dc454d80a703c20ebc42d83e9012a2bca4f8c03d03ae27c42b0800690ef075c2af86cd0d961a243ad887717262d440ff874e929b157c36686cb129a1a2251ec04f181128ee1da8a3983b20ec415684b10cfd28de0f981d69457002408a80c08123049c0f98090936f08dc21e860a929b1b3c01f86cb0abe18dc31a84570962013c36685510a861a2c43b82ad08fe150c191814504b20cd4198832b04f226dc515919115ca00ac4a64a2b967a00ac56c49b787d219b243bc55f0d9a1b2c43b482b88ce1c3a3bcd16902c90d964db8160809f0d94027887b0ef10d961b2882b007921ee26c83b0809f0d942af803f0d9e1b2c2a88543076a0eb443d843b0872115c21e804f07d22c9c2428bd30c6e0964515812706961f943b44a2b8aaa152c4d6c3d3022a03fa027c5550a96157c1b283ad07a610ec2b085430646052407f804f000e0da401e487b807a0d941f48b510e9f00ac5794365884615842a1833506620cac19187ff028a21ec01e8535075e1d3c0e9836503e2012c0288b2716a228ac047800715e6004c0948281038e26b45c9827112211d3e01e85610aaa152c0eb89f10e9e001a43dc03d03b2076c1d7836513e2158419a832b03b221ec1d74a33889e10da516c3d3076128ae61a85351811284e22b835294231b443668a110b76284a1a8c61506a11236246870a9453004c1b94a2784b22152512c03f144717742b44a1b807e286a510c26d0ec1287e2ec8480891b12342b44a1d8676479250dc33b0ad1017e02f853a9433115c2164a1788ae1d8250ac7e322d922e645c85c6941f00248f24983835e062236cc3770d9e1b3436c85870b06260a36ac72102c1138601e85350a96150c26f86d509c1281e22189ee940b46f43dd4945834e25124fec7c306b127ee3f791d090f3177443c49f7a48e0592218d229086247424fac27d034527c619a83230022004c10246818e361a024f7d23b069127a692686bc93cb12d421649e397f630e4604862f896a1c3a246c62f091927668ec80be93ab0eb426f49d184d245724e5c013038d27261ea83aa938f1c8c8a2818a93831ea4375858c93771bbc3bd479f8f3e0c624dcc689187126de0d98a9a93670df41a389b1a4b20d524d7ca9b182e06c45c949ad96e22a6c0d68b929357049416f80be935313e427249a383b60ebc04389a2934f08842e749a5802606924d1c30d028d2676252849d06d9266e56d8add0ab126662ee84db0871265e006817a932b087c05349938c82187a4c8c46306b1262630d8230930f2c7c58e8338930b1a7c92689309303119c214497f84b2068a4bec26b031525ee138818a92ef115c4bac43d086d25c626d88b092d309640c6496384da08d24afc33f000d25760a2809092b70b7410d833891f31a4434584fd11f125365a38b450671252e321858c9293110c2f8494784d608c2113c2270b9d251611b817c910309ac0c581a7110205f249ac5771269250e713837f18c124fe1bf8c98901b119c406493b88c60d5a49cc41306e124d60de81a08d6b480c35a492f87061e6a126c1c5049a1092493c43d096210aa491c42906ee115c1b9491b8aea0dc2487c01300223862486c3bb0695240e2ee8439086e11bc26649018d221a2416d866e91f30b84337486d853e172a141c86d068d09fe141831d04fd11761bd845d06ad2376156916e91a706c40c548bf889a10e2266c4c1099a156245ec68f0cde0c6c33048bb84e2461a45cc7bf124922ce8b488089163177421d409f813e0152451c0130f49220611b823090ff104c2e7487da2b608d2437c5cb0b4921ae2ea885d8ad615a241ac26d0fd5203613880d0901306b40b048018022374a3fcc27103191f9637f80d08eb31f8c0a747558eb21f9238ec71d0ea91fde3a183568feb48ec3cd47ef896210b23f5c24104611f860d689b48fb3187c2c4818a8c3b0df41ab42f78c3e187436182f70ebe1ad23eac38106ad1f3e1c18c948f9715844f047c78eb2156a3e2c3570f8745fc21447bd853609f23dac24d037610923d9c41b01491ebe25780be8f5709440bf47a5867627823d1c23702ed1e6e1dd83468f2f0dfc1ab479588c6119c752478f836605823c5c377068d1e26214918f04611dd6120876b84621d968b581648ec71dac37885c68ec31ea436d861e8ebf1e84406471f8d2617242e046bb8e3e1aea3aec11500b91d668cf84288eaf10a43a9d1a306951d1e2ea91c48e7b0f741ac414f8c4210b435684b10d2102660a78098870b12641c24719829e1c6205bc401016d037e0a880de8b5f12542d742498d8e0922302c6c50c091cee36791fa8c971b1c32546498d8e1922087c14f021d1ad636186b48d631b0c35846478d8e191a34ec6c50d39) (ReplayFast.packedGroup 6 0x11fc53f837f08ca246443a46fd82b605540ab873b0112023c37e801107aa2c1c3548ba31566009c0148b3b174e03fc25884d90f4a2ea239dc15b02aa055c0e980fd0e762cec354802715651e9623291b08dfb07740ad8155011e0f5437e473b83ba2d740ad81550e760f54336808f16f207cc53f879d835a06243b7c8b30e591cee0ee8b5d0dfa07cc0ff8b790ede1c8c8a2873b03111dbe0ee8b790e9f058439dc1ad14fd1bf65ae832f02b6055419980890022003c5838ba314fe071c5bc81ad0da21c8c40446d182aa05648a6914506b2062c06380c9111901ae0ad815502b222d441d806b112d1b3e8e087b88d9b15f41b846cb81a20d64382877a8d431274293c52701ed1a1e181852501f60512022c225008918668a2914d06ae18640c54539814e087c0eb45378942197a299c5330a6e14e433582f1130918f6154873a8bcb0a442f286468c2f0b9425945c383621634502818a8b2712bc2518638821b164c0864559823e154600480b88a9712bc33145438aca15842ce44f589ae0ec2266c1d706020762218c4fb0a0210e21c5c05d00ae089405243758a8e04842268339818202ec15191d88663070413a81a2807b00f44ad432b807a240a191c03d0999051e01e86a0826300f41ba40f7807a1562027c03d067100fe2318352807b04c407b803f009e0cf42b4838b0d0e00f48e883e906460cac2a1814701ee00fc0278131067a15a42ec887906622d44579855104fa2c9c41b81290dfa24821c5c32b01ee04c41c58b9316a2178c3a7432b81ee04c436686cb09ba185a166c4b10f6109ee1da813987aa0eba07bc32b084613d416685df06621dbc191827b176e30e431e86cf0d9a30d407b8b930272460c370855b0cd61cdc8cf89f30c2a1e92166cbb70ede13d42e98c310f3a1dbc5c98c390c7a45743d486e1055a451439b81db046207cc16681a7030d0d7615681da866b170c2e081dd14750cae01e803f02620cac1f484f5002210c4604432b8ede00f409884f5067a013c01f86d10d9e0cd4198832b064608140eb81db058230242ed87ff10f6152c909859b039e0d723b7c131007a0cf40098007122e0cac01e8013007e075c0d0833502d21dba48bc03d002604c419e800703fe0024562802515e5244619e9174913705bc4a0455581ce23da2a5c5550a96222602883d290fb49143ed48778be210ac8cf87da90b704dc1a447ed834e05f23d2c6cf0d9a10a44db82308d67147417e86b28dfb462c6044551809e00fc2a885430dfa287c2b4477da4760d2a3a5c8c901862222385c8c3018a221237ec04f14491bee26d80fe8a6b0afc0ec44f5807a013c50d439183620622166c237009e09045b88171801a05f2098c13102e21e9401e417182e22fea0c2d19f085505c60148ac4826300f40988013172504c6027803f0da21b3c0c081850b3a166c01e801106be0d8c27a82cd02e230d41988323030205c41408543029204c41c88b2715e609c429a87ec891b11ac13885f4830b00f40c08bfb0aaa15442a1833506620c8c00891d9029202940e7818506ee0d7c1b181710502123437d8acf14ea2bec0d882711222255c062889a8df70cc4191818102e20a0437d86fd0e1606c4550827114f11c2e48b897300d6216237dc33106460604140855123b21bec3858b2314f22cb42d481b10c322702385c2710192031c55081b111191bee36886cf0a6a27744aa858513bd14d609c86cf0efa1bea246c331064606040b882810a860524367833506562ba44c38c1b026209c409c87130c2a1bea0c2c01117f606140168ae8830b06043858171066a0cc40e78005009e00fc246818102e2115c29a8bfb007e1b3c36582590c6e17640c285ab13c51c2e19a83310302073c5fd832305021d2c07b870a8e97060419a833106560c8c6088987183616a413887a9228a26bc0c546d584d208c234bd24506911386156887c82e31b3c3658331064609e431c416f941a0394485404f8ac2138402785930d2e05bc0b8800682df138402785930e95013e0278bfb02de15b402784e1007e15542a1803d12f20dc41fa86d503ae07cc0ff84e1230a069c4da8b928dab05bc2b684e1007a25e401f837107aa1b542b59185034e157c36686cb03ba30c45b88bd302c20eec39487250efe1bc41d585c709621a544dc46d582de15b48c284e1034e2db442d81dd0da9216e270816f0ada15540279185034e00fc2a1803d12f20dc41fa81d703e607fc4da8b8e8b0745a40b1416f89c20cd4198816f0ade07420b7cc1709c221dc0b78555009e152c1e5816b1862308c5e983bb129a25b42c1885a92db1b3c3668a350b76263a4a6c6d10d9e1b345188a2f0bca270a43bc74b09c11d6e22183488db3004c0d145e9a2da16268ad823089c3013c2af86cd0d9615542a58bfb18461d6c60b85e9186a16242b783cb17a630c41dd86d90d2a138461c46d98da21b3c3668a3112de161451a44e189c21a222f4c75b182e308c0278bfb0b521b4436786cd0aaa152c5e983cb077616242b78c310c8628d44b68a2f124a16ec2c39153131e0d140b985e9138916260278bfb18462f4c1dd85550a960f2c3ad8c170b521b4436786cd16e215c4492916922a624341a3843d0db2182c11b879102c616ec2c48a2e90b728444c6475b97a61b4436785a506ee013c5fd8c2306cb0eec1a392450b52))))) (q (q (q (ReplayFast.packedGroup 6 0x945668465085a1e3439b8b2711f7056c0aa815702b223ea035cb11154a2a9c21185530a8a056c0aa815908ca11fc216806b0f1a1cdc59485430186019c49b4b2982aa055c593c85104692c4655c802515bd01960ad815502ae019455c8b811746009456f808f03e603f45878913855a48b2032c4230aa615140ad815502ae05640328ab116f203f423f8b03055a119447d919080cb05540ab891300ca214615680fc80cb2a3c5888065159a01ce2328269232101960ad815500de01cc032885096232a3c8db8269154e00945664a8f9566009456b4a3986ee069c2d049138846154c2a2815b02aa055c0ac808f011607cc00080fd08fe2c445928465085a1e148a2818d11f71d2c01a8542827704ec5938711151e301a439c695147121160ad8157108a21cc01a88fa91af009c5588ab9157e154c197815502ae155c1998a6f039e0e4c0d8838111ae038c4894b27804e2b0a591c15b02aa00441f4808a9627219c01a88e68e271c4c4ed413b980e04ec589802b15dd2c4e3888a8f89b22d3a09dc71102b6055c35481550276016c0f981ff03ba2a3c26b889f076a0eb40458011161a2c4c5c08a850f3a2d82589c1dd15322e441bf885716d62ddc2d3923c961b2a045af879d16f92b868df8160951f056c0ab8033151e2c1402b4a8f82b6055c5e386a916ca04ec0ff8b8700b607740aa83b5075a022c0088a8f17be2aee1bf8857835a0a0a02dc15b02aa055c02a805b00020eb404547118e22056c0aa815710ae2b84012802b15762d0c3548b6301fa0ab45d3800902b6055c0ac805503ba1d9411b80b8913f056c0ab872c8ecb1d9411948578e2200b4577472d8012015a388cb1f0a8a056c0aa81570aae1c441f7808f011619b40f9800100ae215c5c28abb0e5a2c4a42bc15502ae00a40178aa9162203f2388cb1f02b605540ab8011011221e40f98711005200bc42b8ab115522a9c07e82ad1619215e197815b02aa055c19981590d52016c0ee81d301fa29ec0e38b3f16722cd45a681ad0776215c44f801905052c7e2ab854d07952c5653b81ad16012a2e134818c8e2307cc0aa8157170a2c4c3888abb0e5b009c5a180fd055a2c52388c15b02ae1aa45b18b8503e62a2c0d681890e5a45a438881d30e751c460ad81570d5207640ee8710963b19343044b11855a056c0ab81f303a601545884b1b8bb615a258ad22d174d2c465538ab1161b48b45594b0984d2169c8ae48b98d2a22e2388cb85151620245b1413b82b605540ab8089011e00041d68056821f043c09d87df0e212c160048ac295ff035c57dc3f105a12bde28e82fd02792bce2b5864d0b412bae0ee816495d3005c5374951887a02f244ec15502b2244c061889c90bf056c0ac8951114a005c42f484582b6055c01c803b10892b961c1837d15092b8e14e81a295570a8414c81a290a70e0c321834915561632246c37f09191eae0f487aa8dcb12e4216454390a6030c41d4487843a08842a140d984321034308409b852e126c06c86e50135120e243853f090501a603482f9027d2b7614d821d031e073a56cc2970c8d14c62988148959f12e42154ac9867a2782562c4a5093a0dca560c63f0c6e11cc3314ab588522abe8d18348955749143dc4aa187d20eba54ec57b23e12a6e2328428883f107c0524a978a420fda54ac11501f92a460d18307053200f2543c1eb03b12a0e338804e94f30e541b94a759c6629c683b83dd20d129b621e80be94d713f42594a698016092c0bb4a6783b2076c0f481e514cb07f40274a638aee06f42b682a5053e27ce4f9817c945f07ac5174a618ada297e2b991f094bb29442dc42178ade085a517c1d703b213345174a478a0e291a52dc52f01fd29661be834694af19542d24a5588861d3a529c53d07a52946187830503b5293e18391f8949b0c3c2964a4b8d1a292634885d50cdd291e30b89e3096529161d78a43a3a20dc4914898d8a3e2632517c00b03d6101c50d8a2f02fd27a64f4869e948312d42154a31800207640eb817b02fe289416a8a30947f12bc8ec4a2f85aa28ba51ec2bf020528ee15f868e946b07640eb8a31860228be10e804e944b05fc150817a943f0e0c1a34a1b83d6002c20382a102fd28464588439093a1212366c0130d99281e36f8020812b025401049dd93ba0082502d06506fe41624f9c001034527c6009922893c70b6c0ec43d183d2075a1e6c3d10a920f324efc6370c7e128433149dd8dde1dc24e5c37f068d14b62968660938b128c8ec49c38c861b3c2c649b986fa0d224dbc57710d526be26b88b0934b076c16b81d6931f14b42dc4421856e045c07e422d884208b42e7498d893e051a4c2c2bf020925e615c81d892db15f4009896c92e7075c17f829b120525b60d0829b03b60bfc48bc91703b5256e295814892ab14bc0a4494d8a4a05224a0c303029124660f981d4922f075c481c22305ae013a45ac1bd0aee1682459d1f9033922360f281d6906f003c41b487982b6055441b474f8e9e0d2a41bc1ff01111ec62a6855707a51cee00480548dfb07740aa81570dfa2b5c012802b15662cec0f592190e751d3e8d1842a8e772ec40158b3b10922efc2d38b5d02b6055c0168ba7004a2acc19e802b1676055407f84d90012001c02b83ad0e762de449291690e9d1cee5d48b9d0aa615140ad81550aae004c5d1838d160e) (ReplayFast.packedGroup 6 0x9640d181d1052a02645658963154d02de035815702aa03f41568a8f0aa60cbc1948557046e095c1198745233e10b422b8373072a0a5404c8acb08ce2a9a039c15b02aa20da032c05b075a227a01dc05b075a056c0ab80731542019402d83ad15420ccc190820502760cbc0ad815502ae0564258889f03b62a3c15682790a362a945668269232202dc38580c5007600d442740b782ae0564453803b110901ce02d83ad113e2e0402d83ad02760cbc0ad815502ae0c840ac84b11572009c5a08ba301fa0ab413c8b0f04d24644385803b006a2182035c06b004a00ac554406b954a009c568406595aa00943968ab080b702dc0ad81550116003c04781f316460ebc1da813b02ae0ff439d80650d52016c0ee8b0d15ca0d1c3b4914d06ae11945818b1500d5019639d83fd0aa604ec21180b7164615140ad8155011611fc1998065065e003c0e785570726235c3d8807314fa11f458147b194f62bf423ec38108ca11f2039c0b700ca056c0aa808b001e2c8c39d83fd0aa604ec211854508fe0ccc19781cf0aae0e4c0ab84b101fa0ab4592846500e611f41c08a7e8e770ff405b815b02aa022c007808f03e62c8c1d783b500ca055c5c08b0f0e76235c5a080fd12262e8a39dcb23150a056c0ab86a900b62f0c5b081dd15ca215a23ec15b02ae056443a88af11fa259401a8ae887fb02dc0ad815501160cbc032832906420ccc4c3800f17162a4c5918be3075e0ed409d815709620ff45a488d70d52016c5e58b6703ba2aea1fec15502ae03f45d682ad00e502de1d783b500ca02dc5738025157e2f2c23e83fd06951c4e0c682350dfb07cc1ae451b804a2b0a23ec76d232e04ec258842b07fb10f40ab8159041b002405d40b7875e0ed409d815502ae056425880b7041a00940158ab715522a3c23e83fd068d11f61c18a6e841b0ebc1da85530a8a155c2a68aa51336009c5688a8f08fa08341a3447d82aa055c0ac83fd8ee21db439b9197085610f405e80fd05e308dc0c1c2ad046502de1d783b50aa615140ad81570aae153435480b713362b4c0c182f1050606cc53942f18a9a155c2a28553133608361c18a728307056c0ab81dd0e7502de610802b075e0ed405b892522a62f441a38383153102de2d38b4f09ba30da04cc02511f501c64228b0480cb04ec21185530a8a12c40328713006611f4240883900e215dc2ba8b2508ce10b43c2914d0dfe451404c804913b609c45c040998aae0ccc2e784670132056c0ab8b910ff209c4406820d10ce239c07180b6813305540ac89e7127a030c45b4071867a01943d888390aa6151409d8423090212c40ab871308fa05542a6832110d6168c271818300e22c845978b071606169c428918280e30384019815b02aa055c233842d0f1a467c39b8071013248a4000805501fa0ab44b186fc81332fcc4318be680e3119c216878d0e6e1e148a6919f06521534259815b02aa055c8d8835707fa2254136896300e2219c49088e713da27ac178851b09ee026244acbbf1762218e2d3855a830715342a2813b0846138c2a984810962056c0ab847d02aa056443180fd055a20dc4f8818308ce09b42a18ad71746019c8d8418396422cbc58385a70305218e2a685450276108c271815702aa12c403880fd02b60554156883715ae2b3441dc467232120e6197832104f911f6211847d15f2154c2a2832f02b605541908159090209f4595807110c620ec0338543018e20e2431c15b02aa056403180c90a8520ee0aa8159112a031c49b407182b60554038886300c6247a038c15b02aa019c038884a88fb2f6421185530a8a0cbc0ad81550aae0c840ac8b23011611f41c68bef153e003c563837f05022cac4e78933018622ba389c13b02b60554258883b0276108c2a98545065e056c0aa8321155a00945658ab3090209f4553846704da1c4a556c13b154a23ee56b8af90846154c2a2832f02b6055c1908481159a09f4233826d16251ec655687b1075d20ee41b8b23011e07cc5948ac706420cbc14084230aa6151423e8b27085a1e148a6914510762e5c5658b2b11f6063241dc15b02b20d5c5968a770036007441d4b2d82b61fe45588a7d11f6006c4334b2986420cbc14084230aa6151423e815b02ae2ae45f78b0f1702119c1388b12964f108c2a9854508fa2c9c5f78b0f1702119c36ec6dd03112c9e190832f0502056c563842d0f0a453437f914503122ac45818a7d11f60d5c4338019019d2b1e231846516552ab60ad81570d522ab2032c33d052a15cc03285690ada2ab2432c5530a9a1154197815706522192556c54d065204ec211855308aa0cbc0ab886582b22192032c4b1027615342a284230bb2138c03284230aa615340ad815708aa0ca419781590d52219612b80bc80d72c2c1418b0080cb0ebc1da80650ae605540ab8b23151e01ac5638aa710ca03f41569191046a115c3a2836d248a0ddc1a38ab690cb0cbc1948333064209641348ab100261b340d18377156e069c0de844310ca2ab2035c5530a8a155c2a6802515ea2b34035825904d22b5400986cd03460ddc4cd81a7037a110c56988658482216a035c025159a2bd421185530a8a0cbc0ad815502ae155c2a6832102b201ac22b9229002609e44cd84550e16110c01a886480d705540ab88512321019621185530a8a05540ab80650cda2a3c588847f00d6)) (q (ReplayFast.packedGroup 6 0x2b744b0410b825a103410c83430632042c2c8883d080a04a406b412d843204b206fc21909360a5c16980df025b04cc0968afe836f20f406b40df85a613dc206821909360a5c1a1812b01bd00ce07480e502b222b40ab88f102b621c40aa892901b2154c197814b06521534177803305260a241478961139a26f42cb82c51412011c206851d036e19bc2e5863d02de184c4fc84f709321aca0dbc159115a055c47881551252052c2f085ff0bf228040b784f3092a27a2074c0e50aae0ccc364809d8b9e2822019c0e50b460bbc10a8159115a055c478815b10e2055449480d90aa60cbc0a583290a9a0ccc18c893105a2164441e80e9249a0ecc4fc858512c2005c2d78a010a7619bc331816f0b02165427b8605036e28240ae840d0b7602744c5803303e1161607285a305de08540ad887101b2165c2c2840d1411168e0aa892902ae0bf417a8047058a2732177c15701ca23c40aa89290652153416582d3137a0bbc0b7458582b222b40ab88f102b621c40aa89290aa6052c18c8931107a493407489f90c7a14ec50084f3092a188c1a140e9907a1264074453b8bc217dc0b784f70d3d08560ad8871042a08644b08597141110062a283210c4e1982177c5f90cdd0b162a283210c5219820c7c18f0393151419082c4831f063c2a2832f065215341998321096619bc27881c90cc218cc3a342c58cc218442dc40e98032036a072c0e901c9064e0ab815912a103960ab83290a9a0564200890b0cde03942fc85f7017903962a6832902ae100448584b30cde17540aa88cb05de205407285570666242429d85d1120e168c2f282c505860abc46f88e30c0615a40c988db0b0a2eb20c9c32f0666059c0e4819303b517960ab815b108e086424d82970d8e17842a2814b06420bcc3f985e48b47055c200890b0a9a0ca42aaca49096514ee0ab854d065212cc33785d5102a1a44278c54506420a54330440182aa055c46582ef02b6211c0728557058e10044848297093613c429d85810aaa1a4c346849b052e1b142a2814b06420bcc3f985a28a771a4c14b849b09e21a34362815702b6211c2a2814b0aae0ccc19085d1120e086417983190fe620f429d85a38b46192229dc8050d261a3406c853b0d3a190c61386118bb21a3a29dc1570666155c2e889070fe6056c423840d09360a5c36281551196052c308853b0c4704b406b46118936151419086990bcb2b642d1c6130cc113c6362815702b6211c0aa88cb01b215140a5855706660c8461584f10b46011c28e85e50b02174448382190d6917960aa815711961474362815b108e052c2cc89070432103417983430fe61a6432545998aae0ccc2e744f18d8a055c0ad88470296155c30984f10b0219243f982f30aab084410c88df044e241a278c61301b230ac362815702b6211c0a585570666174460e8907043216142dd82f311b6237c3f986470bca178433a88e288030b1c362869302aa055c46582ef02b6211c07280d90aa60cbc0a585570666100434680470aaa174432f8663120e184c2f082190d62202c407924d05e61a7c14784f111c617fc482455581b2055c0ad88471546006400b88ff0b32236a200c6930aa6151419783210802168c2e585d50d1d1006349815502ae232c07280d90c4618a447480c30d1e2cba06cc545064219942dc80d886b705540ab892b01ce23d21a8c15502ae056444380e7112103960aa815702b22264072888a81b3153419486650966056c0aa81570aae011c334855510e2036410882190da6089c50440d982ae23c42a683290cca12cc50684f705a60554494851d05fa0564456815b10e21b0c0a585570666184418c82f3101e1fcc35b861301b228242e8858106a2282c2ca89f9081612641a1435182ae23c42a683290cca12cc50684f70cce0554494851d02b222b40ad88710d86052c30a849b14061e84325840b08021a544fc835113fe0d6c5f340d982960bcc3e98159115a056c4388553065e103406c83430b02126c32f8a0a8c230554494851d05fa0564456815b10e21b0c2a9832f02960a4c1448297051e25844e68a0b137a165c504840d0c22197c39d86130c56280435b8a0309121d7a308c5810b3218444fc87d109321e822cbc5570666165c2e8466982aa055c33b866b113515560aa81570cd215544964851958a03da166c7690eda45348cb8355059a10aa427c30f040a15ec3304845843607c241cc41114f11ffe28f847e8f630df43fb478789fe049239dc2a50bfe198a112c225014d1cb6254845488230dcc20892288b6b16d42f8471d8762103c8e8470b8dd61c8a350c33d0ffd146e10081fb009d044e29f85412452044c1b7447d82ca0ff60cb8232827b0ab40ec413b881e177421885dd11621a8421c40b7868e0e6c1aa409988561e1c33f407386360af45288a4a80e30bbc15a871d027901ae0de859e807700ec38840658f0a1e348a2805b8e6e1c4a01dc4b10276016c1d6803b00e201941ea806a80e30f540ad8157236211940388057154d01c61a685530aae2c2c1c68a7706fe01c2035d1b108ca0d342a98557071a29dc1bf884480cb016c01d83d5027612c43d28b0a80770cf401d806500e62c440099175027600ec032807300d62a3c588857d00260cf42118553065e05540ab854d0666056425880fd055a02dc05e843d08aa10ac3c68737046a) (ReplayFast.packedGroup 6 0x16fe1da83b1096210ac43b87830b7e1de23a9c1a712fe08c2286c50d1ca1123e6e6846508521e0c8a9848e8da71acc22a4351870a0d2a121c24306a21b4a36ac73b1cc11b4e21e8e61145600bc6fb46699c1a110c7024351832610f433a83510ac2157c00484370182001c23a846f02420da433480f686a30d44234843d0326157c72984370ab610e42e68457238212fc26584a306b203dc1ea866889eb1b8439584f48d3f39ac2218e788ceb39fc2218e6c89eb06b440486271369090e1218e610b5e39da247c90d1c11090e34f8e0b0486122e73b85a71d06135c36a42438486157c57786748487090c1a884699d060f062d38e7686a3157c24784d723a21c74904424395e22bb473f8e5322da156c3be86f9238249141a883b50692122c1a784f508060df47418ddf1cee012423485f707821a543d082430bd61fc432446758efa0ed41d883af097e132c1f080f708de19d234fc6d30d3e398430c873b8b5239da37ec4630f8d1bde30c87c708ca392a369cddf1c3e382c7368e7f076639dc36985a71d061b562788e7f0abe0ec41da86a706961a3c3b882ad0e6e458c71946d3896210ac3c687370c0638ca364c4550d6b12a405c46b389f214041d843ab87760eaa358ce170b5e387234fce5b0b5e39aa34ecdd70b5e377234cce4b0b5e394233ac449086d19ae1208e28884f1d4c2134669878e0eba333c77306ad18f68e0919f0c670d64318c3d513f518b64d883488c5710a41d187528c5306b440481890c4f077451b413b89ae13d409d91d086a3470492283508c4713e407b46198efa0e848cd46179cc616bc73c46118dfe033a302c3a10855180e12086d48c030afc34845ff82c6179c2c645f9835e09040b145d1805e37aa2a5c2410a9516ce2fb85b30b6b0d2c3b8876d0e561be42da81648b6716dc2d981650ba217c22fbd16d0dc21df437c872b0be216fc0b245f3805e379a2f2c5b70b6605944a485d18df21c9a2ddce031c1216be2d485a387761df22ccc37d13dd165e2cb85ab0b4e397a2cbce670b5239f22cac4b50b56466a2c8ce590b4e394219ace591ca21a5419a4585a37a45742aac6fd0319152e0b281dd03b214ee15691668307060c0ec453988ae0964320863a866b17c43ed87d70fba491437891c90e560d2c19a85bd02c914ce1f9853183b214b626682c08a2338e42d38e308a1b11946ee44f386fe0b36166834889e307b44bc44ed856212e48c844e9879203da273c24109370ac425c91a08933087c02a4495931a4742247c4d709ea0f24480440d933a1152202c0b923b603021d9d19b0efa0e1625883b507610dd6232835b88521e143c1914d22a60d461a5827b06b10d0e2bc8ac086630044508431582a20e12188c00906e90bf60fe88b285f3089429c42ef92da47720e6c1f9111902762b9809c813715cc04d40b1801e02c20e5c1cd065a072a169c0090eb90b3e2b98330858f15b445a42c582b2474a149c57d13e10a261888530843315f451442158556152a0e4c5070c2d04462858110831f18642c6416f888624ec23187c282970e0c1a4413f834606940dd81b914c904ce2a783d2825f0b94096c503096504ae19d857d0ad1042e18f832d04f10426274853d09cd03b6235835681d70544147893081d345cc0c540e78af615a2072c68f0d1a176429640df83e6023a06cc5db08f210ea04ec56b0c9a166a04dc56b0c9a1672034c5a71171011e3a882b4806705540ab8101169e05540ab803300d203cc0768159110615141908047013a198431886331192230c0638b24808f0364194854d008e19bc04d854d065219bc0e4404781be055c019806901e6056c0aa80ed107e1664466840d04321b240ac888301b2052c2f080e511a213b4163869f10061e8424a848f0936231c46488cf0bfe10044608047051e14ca072c157006601a4079815501da2044194854d0966175407286030ad10396019806901e603b40ab8155102205642f980bc81bf00cc03480f302ae0554076881102b21514194854d0642143428888c9008e19842dc862d0c6215a4347866f0c02180c05e409d81b20ca42a68555013501a6019815502ae01a407588c480d301a42a683290aaa01a406c809b8d1a30da034c1570066039c2ab833300d2173c47940698066039c0ab809b11c2056c421851306a21514194854d064219842dc80df0c2617641ad849b01ca13b447b866f0bc2027456c86310c661fa447788e50fbe0324034409b813600cc28980e706a215140ab83290a9a0ccc19086610b72184c2ec80df06b6126c07284ed11ee19bc2f0809d15b218c442786330fd223bc03088e50fbe032409f40e580660d4424d829702b6055c0738843081a1b24289814b065215343d087f10c8e1784337868e81bf055c0738351058a23940618b24813b055c40983290a9a13b427588f711da17cc337409b82b6055c01980e71086204c1a88155062a0bf4097812b05f20bd402388e111ca166416288f306b6103404d8017031e2352019c0e50aae0ccc04e815901ca22b40198a0b09360a5c074882f02ae23c40ad887102aa24a4197814b065215341998219081a037c0b784b30cde1754096810b05960b3c08489bd13161bdc301801712c2059c35591e903a104b64178159115a056c43881551252055c17e812f02560be417a80470136267c4e684f1002e))) (q (q (ReplayFast.packedGroup 6 0x260a460cbcb0ad62f523d1c737034e1e8c11948b989a20fda31ec63d0e65229e0d788a6916f069414d81a0916b11948e0919f0c6219d23f2c7e50e8101d633a80d100ea06323f7c37d066a1ddc8cb877322a611941a383b50fde0ec2459c1eb0a6922c61ea8352915b1a544a448a784d2062a245c48b068d226e13a81a491331dec3c68632912b09ac2fa489188ca46bc19a488d90f215740ff8855016225cc2f1488b8e561cdc23e4887888616f2441c9b1139521fe1be8cae90ef06840d2829b03a121d67fc85a7200117fe0d985fe8b8b07fc0eb4283870606cc14145878ab6452449292450de245a41a385c50b0e0582438c7852322213e37f883381de03423ebc5b10b151f4639b87fc86c71e3c1b183468e4f0dfc37bc44309311ac61bf83548d57169c89246a78d4e1a3a34fc5a721e119d623283588cd349141a84617861a05122ded1d1075e12c41da874e89330d24245d25906690e7e1be916922a61afc0b08a5906c716f42c5433588ca0d5a16ec1e703b1083602789a10aa611fa02cc3350dee0162098c521135102d61bb84570431016619a8059026102960d781ad18d501661cf80b50abe10f4106843708ae11e424c846f08ea15c411b856100120c444f0848b05ba03dc1b18257065a0a8415285a5014a106402c81dd02ca45a436a89248b77045405d44999bfa38247018e0f1b9a16a41dd8271124a45b437091530e0246f41a3818b019e007462e420d8abe10dc2378475087212fc402838f02ae08321c7c4e901ee0f841d740b5846e1f442dd86b10c2e16cc63681ad02c61c8c8a2818b016a09c46ee40b5873e157c11b87d10b7619a433a8479086e15c400480b5071e079c24c81d6871f08dc3d981dd0d560594394838f248a19041a580a5239d19d67328c731cf60eec0d6869a8cd31f442dd82371c42387470b890d0ee21db439586f902ca17c40ee86951c4a14d40178de8873f08dc33a839f0cd21a7c42787270b5224948b48163035a1f5a1cfc675046e185c2dd86b10b6639ac72f8c6d035a0e7a33ac6750fa11f5e634844318e11f467058571046e1f4418e832d05420a943eb87710e5605940ee88328fa3002416e82568e4f398c2218e5a871f1ca439392450df217bc3e840a5871e02941c385a490c31524280838a8faf0d2c1a483b506ee1f5c1d7448b8a9a122a42dd1d1075e147c27d84e2909f38842218e18908f0f9c27447b380aa1ecc02e4335866a04c216fc25705be02ea402c2a313890d6e0178dee866b0d6c19a843d00120b744028257054602ec08a8df7102300bc730480580120b742af84370872147c2ae84d909ae095c18e82a3054a0a642dc82c1017618dc0ec848500a6153c1fb83ae8fe7055c0ad80548f870df43e14335866a0d6c11b87f31009122e2ab815710250b7616f82dd1022213a19ac35b046e211c2458e5515be0cd2245c35b09162bd473c8c7102760dfc74383490b4e48ea245c35b108e08dc2d98c6d06fe0d24922848b0ab5213e19382df05ba029402a484786b608dc7068ad31c1204ec708875d8d2a169c2f886998d822492247c6ed0e510d6e33a835a81470ab4051816486eb0ebc29084e286b70d6c34c835b046e0dd424741bf837e013a1bace6d06ea398c73c8de10eba2432247ce05091e380a421c54907ed20fe16e82d503b11c9654d837f155d18ae20d83ca8bef1a5433f45e582ca171c37887248b2305940ee81d9099a0b5416043358276164419a45bf8dce0d522dac2310ed61d040ee850da28a464c0eb439f8d36058c3949169233e24941cf842a86eb0dd4315435b9c160d6c73643758bee17942da435b846e0ecc1ad8e550b7e39421adc3b306ea0d6c2868de10b7f16fc2da47e9928e19ae8c784288c57397c30c850d0c5517ce1bf885a848727dc1a54131848604c4335419382420172098c193087a15842af8a2b0cea10dc21c85cd141e1fa4251851f01a6115c2b8855f0aba04c4272848523b2195413a86370d0a07640ee85f3107e39fc12081650e461c9c37f915b1bee458c01780ef019a375a41fcdeb005e38aa2f9c5f31c0504c625180f702621212417c009023e07b402a4815863e0cb40df89f490270f2c1c5481180ba106c02a44e9878e13a2407c3e708ea044a405c1dd0ed519ae1218561141e19aa401c31b064e0c9413e81d103451a762af855d0d391de63218a208d3b11bc56284368cd71a74401866b0ef220167008e091c0631743fac5a906fe1fd2335c55f086e112421d80090fba1fa426580f7078e0ebc20a805903ba382c245855b0dc24914395834902ca19ac4a1837f048231c2335c66b1ca9200e00487dd0fd22014224842f1006149e8e8871d0a4d20162b880090fba1fa42af85cd0872128c28f848501ee04c4401ce0b0ef31de430b82410fe504c625183c7075e0b14098841314ae47623f9ce771cfe16bc2fb848b1cc1052618681488fd30024226812101811f760ac87dc8fbf090473f47dd82ae02e23edc21f01491f5e43f85a48fa711bc1c482188fa339e44868e628b13058c2c487268f970c3c2dc47c386fe31aa34ec2430dee1a723a9c72b0e6e1d4a37bc0130f951a7673687c30d321f0c34e84650dee18ac73047c39ca60dd46ef47799c5616bc7184385870a10aa3a9c75302c51d7e2af855d0c7618dc251852908fd1d763b691971535) (ReplayFast.packedGroup 6 0x394c33bc7370ced2e265c490d50676009c6d3802b13c200447304b898ae62dfc2218b83109a27c42e98b87805639fa5c1c573169a43da5bfc2b1159e1e3439b823504d2408c3e8c02b13e2387a33fc7d10cfd2dee19e87cc96e70cf4221857301c2213459f85d316e6004c015844313c22dde0138d2696e700ac72a419b87d2066a5b8c9e11b592db600889e096d7222c01582411d0d27c600889f096d3004c8ba49f389da126c12c823713e52d960138d14963b174c58e484f927609ac4274b63a38204e23e2c44306fa1f12440d1bd1101080e231820296bb03d42164b5390f207fc2f180b103ae0af40e08902919b0df446291c1248a23325a8c46304d6016e02d889890e30e9c1d487a4909f016c3bd47e588ca09b442780f501e21f944b1484f88ca21c4216474d909e1e1230fc60f0c0e08dc32082310e9a187a565c43d0c1d1fb6813857721dd1b167ec8bed145e3672335c51311dd080e10184290f0a1e348a287370cd6251a2fac37d035e17d2335c237045e1fb2101c4630cd645ba0a6c27704060692065c14d02a2032a33ec6c30d8a19f23d3c705237a2b2a115c5a10456173a339c467085a19e433987a704691a5e1be869711890e163b8878d07092d3e2d39090969b174c42649358aee24d25a5c5d30c9a181a5a4ca2f1b3d17de2d385f6968f110c87b40e78ba6039a59fc1ff134a2cfa5a2c8550162293c3de47959fb61e5413684ec907709b441d4b3f8bc6215417f82c0918746f44614b3d8972436a59dcf77005e436259ac0251a552cc6013802b1a5118063008848965f45148b488c2965b062c2898732965316ac7d04b27805a00946be4b218b56426258ac2b703b12c4e0ee87678ece07622aac55522dd144e2338703233e144a588c467088619ac41a4b0d84da119c276478984da119c3c44a838f562a0a566c467085209a45664b0ba21e16ac89d4aff9efa00b46fc49238886248a273c44309cd2bc6221919a95df0ef469e4aeda48a052a574cf1b0b563bda4e3c9c702c12b9e0ee81f311f9230e0d788c295c3189c0b04adf8a5216e2524c26b225527361368a488deb09042f446778dea2152289c9cd101901c6233826b23061b842ad916d0bd21c148de919f0fc608f440687f9085a1884289806f0cee01c256ec3890cb2166a56cd1d901790c2e1858634919f08dc4674ad78c82183255fcbff157d2b465cb8a2f1aed2b363c2878d228a1cdc0c58945128d2b2e406806f0ff12b0656a8a2f1a2d1d56221875494fb29f45178c46957f28bc6d54ab988ce19ac4b14ab38ba62ab2557c02700563492556c64d0c192a9e0f58244954b169c88b4aa38c9a18d254fc64d02fe2a46306812f825e1822547c3870b9d2a16027851b14ff0aec0ea4935926a06f40be8a9102f51fb63f6818a94f32e145178d6c94af09a40ca472f8e5e295a330c3050cc129de28383d294df28bc0f587f294cb21e40ff82ee94af09a42f48945031529363078607054a14da219c6b30865292e15889d094933a7c1348f449327264c3064a43876a2a824e2c9c50ade15b48764587878607842c34a2983d61d9c5434a119cde15ac73c432381ee0c8c2258432941f16a48174a0d88f248a2505d0e90ad643ca1f2c3ed07ca03da23dc47b07da48a2504c0591a4d1816922919f0c0a0d2a501c1450111280626e83b093ff016468e49fb8482222a300ca4d09ba180223ec9e908f927e60138d1c93ef0b9434549f5908e1344262838e8ecf075c15687668eab119c13687550889211e8e8884707611256591849493e30fa45918a4493db1e343b8892392460d224f5c4670f8d27a6922919f070b0e141a543ada3a20eb41d749b19c162dbc4d849e7a37a229a4e6c0f1085927167e9856b1fb11e7e06581510f3d26f6875856b21ed263632086ad0c69065e0cb8234861718ec185898e875b0eb4366898d052526e61c4847306e526c655083e91485125655083e90d9a125414949a1853e198a4cfc4650ab647048cf8675074b0e94216499ba22615ac883498b857a076a4c3c55f120125fe8be88a681e70344079823492e73be42b78ea692cb25942b6856f1e152596755856b1d6125864b2856d12c125964b28f2e92db110c3e34929925215b42b7910892cb15ac79a49618ade3e3a4a8c37d0669250e756856f1e2524f64a1893c929340f42b59046928715b42b79130927b3fec2b58ff291ff23fc88f49379e0e15ac7894931a20a15ac888492da3820cd477b492b88ca09a402d87130f1a1c0c21680f101a124a67f3856b1fc1247e134805ba37a016a489c56d2241242e0158d4e921342242b59092920f14bc0a249059f1615ac7cb48ff8ad6449a47ec1af15c2260a47dc2e50d1d23de2218a9a91eb0cd48bf8a9a91e70df437b46a78ade157c26e8535057e0ec40f486a68daf12e415885a70dae17da478cedb116b22d4477c2690e271ccc3a2871291db0f0c52c48e9888626e2473c60322e6229a472d17304611b2e235826d0d95238e0e7817691c3034c06545858b0a1b8246fc2ad22b911f6120847c8b6b09042da48db89ba474246bd23b14b1235613481ad11a3271c0b1488386fe220a467c6930bc904e61da813906a911f6394874508f923361aa827b14b1232e2238432832b169c0ca48c9a18615ac85c48c78b4e4332462c1af0e521ccc461c1610c4e)) (q (ReplayFast.packedGroup 6 0x268c4d8448b8972224223ec33d04ca15dc0778465052a122c2b681bd14c202c423e84430e4e00ac4f98c7489170cf4132829501de19dc54e86e5111a27b4393848a93db00ac706488d90b600ac0138a088dcb003c446467784ca15dc077846501c22cfc23e872710b6122e0158c5c88fb00ac6388e87055f0dfc1a986e484cb11f4077892b0fca09947da856d004e2b42132c47d01de00bc49587e52066119444c87050e6e009c445849b1aee08bc662837f00120d4c24c842d04bb10f4245420f8c9a174c2b585730e0a1cac39b81630936069c12c809b0b4218ec20e849f071906d6382872b0e6e058c0b2849b0466083c12e8265055e06d223ec0ef125611f42e9856b005e15cc232884d170a00ac0138e171ada32e41bf8aa71f5a2ad421e8b4b155a0b8411b824f0a3619dc419c77b066919de395873702ca08cc0ee82ad03a911f6077847d005e119441988f70e4e1e143c68677197120ce013802f08ca36a4679883306fe10f41ab88910ef624d600480f5091703c44de447d81de24d424584430e4e009c23e8ca50ada29f2245c0ef126a1194661837f06a610b425883b1076a122a4dec7050e6e08cc0668783846e034c05f43538f0a1e0c8a6915306a626de13d8346926b119413488990e0a1cdc24d483388ca2a6c3c287830f1a1bfc8a987370692126c1bf8269198519de37f873704d2126e4198234833715b449a40ef8336119c13684ed0056126c33b833b0aee24a4077856b23de3a0a077c49b0cee24a40cd857708ce09b401580130676001c01389b708862ae44f680ef0e0a03424dbc0091a4d066e0cd849b0cee24a4009833b000e00ac01380091a5124a60098a648d8b0cf44db46778936038433b846704da00ac27689290d8a00bc86d8e4b1373003c4d1c57716a51b162bb833d10d61b12494c02b0aee24a401790d71c962c4405881bd1f9d24a6233826d00560cf4013892108862ae43a68428924339546ce8795801e2782362cb3f1cb1126e24d819b0d8a15d419d856b23de1e54233826d09da19ac82647958aea24840158e2313e21e52490c921125125e619d8027005e00ac6d58fe91cca002c8aa49298676009c017802b1b562db4732492184d215ac19d857523de27c44bc89291241266e013802b15f2383c5178d289253189c11a82b11251189e0d687410e7e45148b481870c4e20224bcc02b18e524a60158e888d8b19dc33590228cef066c87c44e78886180c39b83848937126c273844303361b142338b11157210a43ab802b0f0a1bfc33b89291f6615b4013802f14f124a62ba89f11bfa15b456083c31c391b163628921005e3fa42b68027157d24862ba802b13e2383c57c856d145e2cc2362c575088611f43628795805e40ca362c4430c0600bc39b802b13da0044732449b89ce110c0cd80e109362cec2338ab908521e1437f90230cef03bc406449b8936066c27386770846120c221827f01c21b14233826d15721d5c15683b5076213444d180ef12411b160cd8bef1fb615b40138b488cef110c0178b1108fa4362273c19b09ce19dc2c086c5005e009c7f38da917fa24a451746c58aea27c40158e0d15ea15b45178b768cef15d433b86c504da00bc3ca9031035a2cb23cac02f19e51b1601791188cef27c433b802b0cd6388233bc02b1d09139e0cd858121fa409427389c5004e1b12273c26d0a261ccc0c581ad19d9126e24d819b09ce1e542ba802f08860cec21185df0cee25e42b6856892f33fa44de8fea8cef15d442689f1005615b433b8e108fdb15b442644e783361e54221802f09ce2c4423e911c8f2b45040cd84b9056220ec89f449b833616044bc84430936216c3ca856d133626e43f69029137b0ac455c49b9a1f20034566499b833625e424d885b0f2a15b421185df1099126e017849a8f2b1e547ee4979a1fa2c3487f485b888611f224dc49b21b50eb68ec85470249066e017819b075a216c4cd89790ada3f923a9c013088609043a989ec933715cc4bc856b02ba266c22189fb13da0044013802b13fd266e4cd8011136300ac731499b867627840138da892f30cec52f4539888609042f784290a7208c247dc0b103fe053448b485b833643541d6c99b10b615b42b989f1075a25e400989b911f525e62ec8573137a0eb42b9856d13e223ee0158ad313ea2d921d6c5730ad615b42ec84231362004c16789b910ca0eb417783e707c207e40fe80f7009e13144bc82b911f526c62ec8573136226f62a784730712194c31d810b149e09e42e7829b0b4926c62b989f10ad626c42218b86936300ac23e8af513ea2dda4cdc33d0ae621ac42d856d168e43dc23e8fd690b70cf452f449b8562435c5c18443159e126c3c682370e6e08d41898269037a406a33bc2b1159e00ac3c68737046a09a46fe84e71c41066e2b980e1084619dc88b90fb16e60fa442d819a8cef19dc2b685811362266c2738fe4936315ac2b685730b022c244de8013092a00ac5c789b0937b2e3422189bc96130ac42b98b7f08864124584913697073f3c27390d68cef15cc33b911721f627c45b9c02b1d0519de2b98b8916e6435419d86770886039c889467785622b3c015878d0cee39825b9cb8316e6004c1588573159e00ac3c68737046a09640d181bd109a27c44d885d3171f139c73f4b838ae62e342218b82971b0ac4567802b0f1a) (q (ReplayFast.packedGroup 6 0x1ef62b58b1c829b15ec0a647ab8ad62d2a3c1c00d0f551dbe19f8a228d6b0cf48aa407180e23f5c06680f3002209a48e68f331fea2dbc70580251ace0e3c3b78ffd088627a43a28231046e045435a8a2a8edf0e242a7856b0cb208ac56e438f871e134c423474d89ba236c15f8083020901c6038867784d2126e0d68627046a0ab40ed81d903e607743b7818680e333046588ceb1a06139c03884671a160cf414a8d0c80e3139c13480cd041e10f42ba8269067a342c24d829510d61e3468680711a1d19ae151825680e319cc038461f896204121c7c847098e0e3a24dc2690e0a1cdc201c0cf0f0608c21a9c43d14550a3e11b880a841f0e1455a87570e0a1cdc20180cf04620a3c18a40f581a629b2079c33d000d03c6007800701df159423d40cd84ba083c077837d12a21ddc3f2870122b6009c1a98465112203cc12c84b711ea10f401580f101ea033411980d3046e126c2e68d1c8937003c42a847d0aca27846d54353841e1194077837d112225443bb870122b603cc134877b004e12dc47a843d04ba24d46b640ef86a6097410780ef005e126c0158e5c893700bc3f2847d22150d4e107892b04ba03bc017902a84bb083c3f7849b04ba003c000802b041e11940778c6b06fe2ad41a9843d085a03c407a84b1137a47443bd88b089370cf412e8007041e1f94077849b00560cf4013874c893711f401380091b71097610787ef041e24ac077825d197a083c49580ef0e4e009c8208aa71ae1097610787ef0c3e0004107846501de24ac7d788990e0a1cdc445849b045e32f41bf88f504ba224230fc20f0fde0cf410780ef1256009c3e845078676455223dc8550162178c23e82ff0f7909961348766841f083c283802f005609944948e6084cb00bc01582651c2e004433b426588f60cec077866b2216399400880070c3e0ab40ed81d903e6077447e802704ca002c6d5461f84d225fc4bc447b805615e419d80ef0c3e17642b4847b055a20cc41d8e1703b607640f981dd11fa009c7018a871a3920ee19d8011000e076c0ec817503e60774817833b11fa009c4f08d6090670cec8158e5d04d2004400381d902ea07747f08755938e06b4677447b8c3e1d5423d8e1704d208d43a0914511a6319a23dc33b0bb215e42b480e1002211ec00388330e8e20ec0f9922d205a3eb45078587001235b241dc1db134a075c15e8045140520ce19d801101de45d42b84755867603bc72e8027002227846d1461f8c3e0ac488b461f8676187c733802700222dc230fc61f1c2e295c72f461f8022187c33bc33b13c2009c6b6461f84d227440ca8b0a8a0f00bc10790d4832f09a40cb420f841e20cc0158e53041e226c3aa85630aba2dec0ff85e303ae0ab433b846704da2ae441d843d0962187c1d8871d0a0e222233bc20f001e19dc19e89e113351d5633b820f01de23ec4908b7b001e0cf407785e3055a22344d18755001a3f624d1cfdb0016266e0138d9e911b43bc4468ab89243083c19e885b004e248247dce571c9e1d5472a489b8cee083c5a28e528cef083c4198676911b110c8ba8ff690f308dc117888c9067125419e801313c22aba3a6c9e11a4119de107847d093300ac729447d8af6003c0ff8879113623ea107c20f08fa126433b833d00220fa48e884b1004e20cc233826d10761d34216483393c235da3e8c9e11ae11266811847d841e03bc335847d0cd609a43e8855d13e212644198766911b238405f47d18cd612643e8899a906700ac0138e0f0fdb07ac69447d184d20cf40088aa1000e1d9c01380511b851266335826901de12643b3802b03ba122c73a449984d2009c19e80111542001c3b3805103ba36e4245c1af138d11f61348767004e367c23e81eb1fb5083e107848b0af21f42107c48b041e09a42bc89f10ece00ac0138e0b03d63492245d02304d2083c3b380271fae07ac6cd420f841e1264245855d0fa119de0158e1e891709a42ae80ef13e200ac7388197914e06bc39889c722b6065a107c20f0bb2122c24cd02301de11f6134847d046a0ab40ec81db03ba07cc4e388fd035a33a223ec2690e82189c8a288a719d1083e10785d308fa122e2bc884c88fb408c13490fb05621a7c8ae420f88fa15e442d89f1041e122c0158e870b4e39e2245ca4b16d61b8223ec0ef10b6409487f90ed04d20ac44bf42af801629ba132cfe90cd63eb2107c02b1c4106d620e822681df06d4077802f0fca09942bb80e1041e00ac73289b9167d083e0da80ef0fca09942bb846501c2083c3628b3f00563a241578c72841f06d407787e504ca083c01589b918e61c9c742420f836a09942bb84230bbe1fb433b41b588fa03bc13281b50ad6174c245837f093210f4556825504ca06d42b580ef08fa122c1bf8499087a2d2c2e98aad05c206fc017820f0056380a107c1b50ad60994077847d09160dfc24c843d0ba62ab411b8465069a083c41944ed805639820dfc5770162003c43c814d038206fa245c56b005e15dc232848b19ea47c400289a31119122e01584ed144e319a0dac47d01de00bc13281b50dca27b4372802f136106d623e80ef005e09942bb81b5037a02c424589ed8e4e22360158c66891715dc0de80b1136106d623e80ef005e16044958465091623dc393878d15122a3465582410369122e23e80ef005e09942bb8cf306fe122c88d91f1000a) (ReplayFast.packedGroup 6 0x470419885fd06ae1f74197815b02aa055c19981590a861d2c00c801b112e22840e386a9007600d4071836b155117f63ee846b0bfa2e5a3eecb2b160609ac5834331a382056c0aa8837065e0c84140833102b6056443388a900320d5a198d1c102b6055441b832f06420a042a281570fba1bec41e883b06aa0f54045803b06611f7656387dd162d20f657e846b16a920ee0aa815702b220ec44280e3111d20ee0ad815502ae006442080e31095189e54c815b02aa20dc2a2832f06422e045878279174609a401d8033055a0afc5a0862717de258c8db874503e60224198851317bd189e5878b8104d200bc5ee833d0c4e1ebc1c94627961e09a4530883b0c4e2d8241dcb0f14c20a545b0860317d90fbe2a2815b02aa155c1f7808a900f16a4585473587aa284a323c735031917ce2f98807171517ce0d681b116cd0e4e2a9832f0aae0ccc1c981cf10bd0a5e22185f2836f0a5c32381b70fe120ce0d68188818b154c2ab838c818705540ac80c3114a224c06488ae8187030c4e780c51239030e06380c312651f76232846b18191ebe3ee87af1785205613482711775170e32185c28fbb1ebc5e5838115011f6650a84448bfb09a45dd436b82aa055c07f435f8a8a05540ab854d01fe03f415f84de80a32c7c01d815502ae03fc2ab854d06c207741da881500a220cc1af8a73005629ea1afc3b502aa055c07f883323a200cc194855706660c8441d85cf05820ccc197833d000e004c0e3836906d60d7c1da8321135e09e441e87d90bb218ec42385710bfa1f72423c33d052a219241ec32f064209e42a98847107a21ac437483d907a0e0c609484795aa00ac59c483b8a8a155c1fb4833a3a20f540ad8155164620dc54c8833107520f642b885f160209c45ba483b91062e02419c83316022aec58748339066220c5b0483390ae06b41bf89c704d22e8a40ac5570a9a0d84194833303e1201e0d981b116b51f6619483210fb21f9416047d98a8a155c1b583f68f5f2b94549837f17c509ce13986488f3f0aa438ac223039d1b3e25387ae8cbf0e042c686cf06ad14de32f8537094e10da35ec3f914d6112c25944bb8a061a22143c229014d05ae0b3816b0c1d091e143822f048d12de25b8f6b167a433a25bc4b721ce12ec7b644b7896e12d47bc44bd8d7a1c5425e450b8a1619ba3b5c27908fa09f238cc5b90c691c360f581d48e0f0aec0ed444b88960c520c9c7f301ee13a40c946f38db645148a6846304d61f6449d40f58dda491401180f506911ade2b5844f062a175c21b8ab30a3e08e42424679817202fc28281248ce7118c44a46018aea15a2293c4f90a4603da273c4e71e723cb425a8f2a89cf3fc425d84b91fbd127e025822488c321441fb42b58d660ad2205c413134d0426205810888b70d841d744258906120424f83708817138c27d83ae88130224483808c833b003c0ce43f18a16049218cc50902490c562eb843881db08c43a0914d01d901ee02b841500f60e2a174c563076210e421d8501056b1274293425d89f2127428f80f684731ebc306422189f2113c271421f896a16ac33d420f88862ad209bc137068d01be1c389390b3500c601887ef00dd07d6221838481d7180446d406f80c601bc00686b501d5061e12a842481d709a4018876703d61c4c92289e9088610f42c2805b0b4e03ac0128c511b8237141c185c30ade09542ea8ad681d7349463780a98786287a031c03104d2018c3b381dd09163f5a031c03104d21d9c38981dd0dda1c0c4f4843d091602a435a80eb055a076c0f9818d0e62456c1188cb11c1606c41c1887900c60082054c001015104d61f488da81d709a411a8741228a03aa054c26900621c4c922876703ba04d4398915b046a0ab40ed81f311fa32c41c180a914860d1a09ac26901d7234c4538cb0806322d401840db8e3a01c628483d2808704543d94031808600c4037c2690ece07ac037825d067a3dcc2c2869f21f61d348ba406f9b360094729405b9cee00946dd404384d21c4c01889e90886010c00686b4808709a42c2876703d60cf4134804300b61e9c012878d1b6e370433985750e8e371202dce711cfe39dc2ba87470b4e3a0a021c043004a016c2ba8db680b7370410b8dc2806309a4018846500b500c60188fd700e2000403780a99c160cf404bc02513c2359a037d1cd13e100c613480710936139c134825d0ece07743b589c7047a08e40d4803108c2116c23382690ece0cf4675806f13e215d42bc913280df205413481810086009403782ad03b607cc10d818d040a1ccc174830f060e1c0c38c80cb06320cdc41e880701b61adc47580a9115501be1348235236e1d0403781f50dfe1e7a021ce7f1d020a547384031806233ac4f885751a0500c6134820f087e11043b381dd138e06a43b5823d0b0a139c12e8181072e0cf448f878d0ee21f9c21684b107620ed41a3804300620ab433c81db03e6086c0c682050e660ba438182b5019e1c3407540438d86188440a403184d208d43a087450e7e1bfc8a286f322d2033c06880cb00622b840c3403184d206040d581a9062a102420580310ed607740eb81d90602081410f8221021621a2018c0db07e21c1c11e815f012e0b440218135006120566198c15052a30ba038c181116a01c2191c5dd0645202e2bb88148663177419847e5867a47c23e8c57515b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9548bc436b87020daa4c4c9dd1395261e19281ed10b1185e08a80548117022c30b808c81670cfc05982bf1092001c082808112b70c344ad45458a7e151c4ea4461836611821c9c33b0725100619d854512fe10041c1837f1fa525fe6538fcb03623ea217dc6c305f60b422a2c9790a8a33024bcc1ad035e340a1e7c08909a20f3a4a0c5410a9e11fa3cfc255048a061c3cf860c8077157c01d43058c7618dc1828ade8aa304542a8493f8aba158c306421988e6086249cc55f06fa217c30e493587c60eba499c52f010e0522490c43d086914ae2958940923f1f741d7415182a2054c3ea89bb003d2476280805080ff105403f49178a0a1152483c4430b291fee23187fb06b227f42f38988829b003c0a64903842a1d7a47ec2ff061203f247dc33b16d123ae1be836a81db09b407648dd86fa24ea460c001116315e423c88af887610dc91484110a4213e4562805091571484207805091534764004854f014d22960f28a51009d228625585ca913f15d42d08a8f0b39051e10e832d063e051a201c70122b6100a300c33b0c01038e17f817f02fa0a6c071489d8ae62a8a1a9c3531e85186e024861b12c511c62ed8439086e12fc2388050913714bc35048978786272a03fc07f0fb5225632189c0912700343c1817d02fe088c027406d80da062236cc57d0db1061e0068186912315840ec81d702fe289410e86228be719c43c185f28b7f0e042df878e891f123c010488f8a6a2b9c4244117822e1012446c2410b651f3e3e7837d127d1f3e3e78f6e9113102c2d248858f2e49644e542df85be02fa43fc1af04d6234243cc3c303c21792437c3bb15dd21a607f89410205219e00481150682141c4a080fe90cb0e1c1b645c384d6170a42fc45712ea0d22059c99909b60afc059810290b307640eb82bb056e20ea42bc5a90776235a355c6ab225904de1c181b3026d21460d781629097470492289b706a9211e26e8a3c907b0df441e48419fa20904871483d8706339a3eec0010fb91fce2af84d90fe610ea222c977088920ee0fc804e902b130c45f46998d3217ba01dc03b087520362278998817726ac05d4805900a02ea3f9c55f09b2005c21c4667894602ea1cfc38303660e7c333406d80da00823eec11500f51ebe26b84388e970efc03441c7854e071a388c54f094208641fb45198a420fd21fcc51907f11b2619f80030d920302368c2a9009d1a76422884885af0b5c340c2bd009d19ee2eb8a3285230a44325451985ca278a257c2ab147d127e20d849e821f12bc15585ca81931464064810e8c4f3e7c74d82711e85188e16a8301009d03de0f280f702ed17f646d84dd057e03922f9c1cd009e0aec0ab45eb8e8624ea2abc415050d154e340916c8a9b412412090068a8b40fc0d98fb28a8732cc66182411949149e77c8ea704823b0a28dc241191513a67668eb304823c72230c1af196a0df465b4401995221fc65343ef8586091a1c9c393198e33241f2c37d199d0e4e50283810706414a1c7ceb71d7e118c75c436b8e860d521afc7a9229a0e741aa43338a42044a198c57d052610442908050865f079c0fc81d4826310dc098843a86570c941508678856b0df41a24017802e0ad2174c01705d10ca600b852684bb005c12e4323802e1182190c017071d0bbe00b8a828337005c0cd4281802e2a12106c0170645064e00b83e482b7005c4fa413b802e04ea0acc01709d104fe00b813e82af005c5334155802e146a0a3c017122d03de00b8a3481c7005c48140df802e28c2062c0171489030e00b82ee807b005c01e4091802e0caa044c017028d014600b80f6809f005c027403b802e15749148521082210dc34e8622806b15742d3869522da1be438d85eb131a19ea019c80d01221fe200dc47912e100663a18674802f1c4400b8bd100a2154c2a285570a9a0f4c0048192802f006c00c801715b6227c0128ab68037006c01d83b0803700cc01a801b003205540ab86fb06bd00d6019803b00520dac5a14033804e00cc561401b95522c1400d4019803205540ab803b01fd0066190832905820062019c0090037056c0ab805700a21fca00bc15b02aa20dc00b8011011207cc5928b91176a09a48db82ad003300ec0194017964a006c00b86271532056c0aa8837065e0ccc01a837f018a2df453081c716be06b400c401b867a00141f7401986fe056c0aa883716fa0cbc19483330642030c3a0801b041a2f1c2328018803715cc1bf8381067e1dbc53088c10036180c5af40c58f5e00d2061c15b02aa4514368818907aa037a00cc15b02b2216400c88a0806b031454c815b02aa20dc1978321006a038c13c80c281c703142a98545065e05540ab832108fe1bec13c832f0666073c0ad8157072622742f986a901c609a40d88bac81c72ce40138ab0806b031401a80c3065e005c2a2855308fe0cfc53082950666056c0aa8837038e15cc3b780c50aae15342e785a5080200ec4c3403582b6055441b832f064209e200dc37f1739005e54c862702b6055441b85530a8a121400d87330e8a00d400b881516f209b45cb4017806a056c0aa8837002e0ab40ed81f3031a2e4200bc32f06420a0400b82351775005e0ad815908d6258c43388a916f2005c0c5403582b6055441b8b2b160600d40c681f303b62374583403582b6055441b87dc8037056c0aa88371532) (ReplayFast.packedGroup 6 0x1df23d6c26b0c232c4c4e340ed86fe05ba00ec24104da11ac41a80ed0b121d0400e861086930dfc1a4470b92961c2c0b146a3a29a45141ab8a3903150f5e3a18796872315ac2eb86a286e30cfc1eb414b82961eb41c8419383260dc2541c4790cf5066e009800d033528462ed8a1092c315ac300403585d600446f38035005a3caa01acf3112c2157c23c8437087a036425889af006a3ce2540c5a922d929de1d8871d14ed2476207891c94fb09ac1348efa832711bc0c94a7b8c46402a4d3c5db0872005c4d3469988861a62472c26b11ca06324d0c635134218fa53cd169237a18a21f8c2e514d60ec2173c2e707e101fe03f83ae94e71acc56c4471864e081216dc5db08e2132c21c412d85b604b21f5c3e307d50e562a083948c0f41f434a907485c3158c49f82e10c0d29be27d8a6e8fb700441b744b388361f6a170c2e1096529be280843490bb175c42e4a6d801603ca480cef91dea1a5477e48bda21a441434a91088a53240429488bc94cf04ec8704a658012141a4cac84503b5257604580a7132a0c7c4ae4a5787a60eba525c57510d529161d783b107c22522521c5dd098222fa275c4790a5112f627584bc947f2a8427d80aa90772124210883a866315f421b8331087528462bd80d908f20cc421b42e989b20ba2505c4c723a125fe66b85a719a124f608f852c8e3f1c7c4bf893d0366403a4f6ceb518fe06c476b49d5887a100a1cac53f0a3e0e541b64949899627b249bc937196524f60d6897e926f31ec65d80cd192122560d68162837306e40dd804e816b225405a87d8919f27a446787aa8b8f0eec2e346a59dd6110c77146098baa1a9430446d184461b4239ec4630e791d263a49094926316a46d3485f900e2a945854623a03212d4806403d83f6080401e862303b1214e0158d168f6f00bc0168d128dcf34cc4378d368663004c19845ff8d7e45a41c181b30bfe214a222c643088a163232fc5ab0dc10bd617a86e70fa9191e2af91c1248a217c1ab461d8366197a222c55f0f721edc92287e3088a0d22270c26906fa191c30e81f30eee13840ed448b9626122a484c0bf01722b1448b427584ea0c1209ec13d12c51d8e2d4890d07761d8a482c33f05292326008895e82db0f740b645ef88c62262094c12908ca03421a2c4dd02090bae23c803a85170dfc3ad42738bde0bac145827284f716ac89a40b784f624c405b802d142102de52280b71416004413d89310ac2001c0048029147d02de1a288c906fe09ec498877b0ee202dc3704735876a10f41d78735086d23fe39487330c5109ee49e87710ef623242ae88ff120a00ac50889f1141609ec52248ff919224f43b8877b0aba291447f8a3f004a28444f88a0b04f70dfc1a3827b0d6123fe52289090fe623fc49e8771119215844f089d5076a0d1c1bf8a0b002624dc4a449d58ac21f741d7493d927a1cac8de89d5129218a452249d5948628445bd8a4513aa002451f4a45948a3422521ca431292232401589050fe6242447f8937806224da521ca4300562412521c93d11921cac52181dd02ca08dc3f98025147e00245158551143a23fc21e86b3095224dc50584550e4a29162b58d00948701840eb81f9004a00ac4828043147f36f42b58db4808700240214345a37a1cac1a2893c93ab46f4395893d004a28441a2c6e50c52252209cd1c1248a04e41a244a38946275251ec33b244128d6172884494630a8c01e4a2f83ae127c04743d78ade0f5a3eec7dd13c102561c18094944f3f542b690e8944709ac38943eb87d601422aac26b0aa9186e156861a842300dc10886e2942737a40178e16941b169c89a4a09854e2b8a276c02f09d9192690686488a170b9c2854a058b524042501c5a91db103a613580e893ff16a47b049fd8b524302461c72b118503a607487ea93eb16a4370475184d21d424f9c1f90f65166e8e8866d0d0e178a115c22b0b35201640280c093db12fc028409d877624341a3843d06ee02724e6c24105e91bae1c180f4831f0e040d886eb031d26260ed84f102a90cc627c8ac506610ad61be82b512ee0d5a17ac1b302c5032617a80c889fb13f4337423988a208e2410c9cd104122ae1bf89888167136c059471189561c42452c1e9114903de19680f6875716a41d5433180260cc2035c57700d50bbe00682ee8cb715ac32d45458a8a22aa30bc0090c2d22762e9889c8f5f17743d74807872e201a3e8c56b0fa127a62b58ab29183176c46048ab89f622aa177c1cd05dd129625285db08f20e1c44e83290875196e2bb81c10cb616724f1c4650f611d46136901684bb250412e47499e2e3e7486480cd2251199e24e86668cc3198463745f584d617d2159c4550181091e16182eb048e08bc3a4875105652776836846521090e3e1c789dd204e119481d49dd88ce11ac80e48319d9609ac78e48219d1a09ac74f433784e2426a023c047066d19860d68e1e8a5314a433044d189a24742200c0050aca068441884011041275627d851f00a127066468eb31e1a04dc76f471f92fe337c0d78cb4813b1eac38f809c937b15e423c836c9377133c02849b78986113421a49b184ee09d40274805900a10da4d5c0110af22832219c5790bb611e44d7830b135612fc21949ab87ce0f8402884a708e1248e922919f1245269e2ed843a93470df446b8b630ab5266e1dd8a54931b)) (q (ReplayFast.packedGroup 6 0xeec2d488cf087a1d8c1218693046e1ef2148c29100090d7e378924501390a462b5833f14bd09863b98a790ef5011e39987f8800b3d8c0028f7b008e09841488f771f4e3e641a7c5ab0ab61dfc8b69197124a454c25a83bb07560d1c1a789e4852300a46ac8009005a141c6fd4261800a011c7bd82611e8e0bdc79e80291a8e0024283802d1bd109861488005008e3dec2fa826106be197c17b91bd1ede06bc4bd8e9286bf3e4c7bc81af06fa19cc7ac42619ef609842d5916d232e0bdc4f284671d250bde2d5835e84c33dec7bc8b2908c62d645ab85810f5217ac8a686db06f60de41ac83db1f3616bc22184411f4a0bdc3d0856b0c821fc435182610c9517d614880050bea3dec01487890cbe46f430c478998860024283862f805a316a30cc5ab124a45a431445f59ef62ca43d49145194606b44be8f58852300140238f7b1e7216ac1488f2906bf118c3174291805200b46a28a651bcd04f62d58af0808f00147bd80471f4e3cdc7c3813d05223dda17dc37d06be235a148cf99077616ac49291531396328209ecf7b1f4e16ac7a2813d1f223d5c3d49145114e3a7a09ecfa71e8a3dec2d5813d1f320eec492855b0b5e454c3bf843d087200b425882911bf504f62eb86e11f463d5c39b813c808f011c7a1429193921862023c005008e3dec7998b29052206bc2fa870885233d3c1358aa8808f00147bd804705220bec7c4445d9396325a17dc5ab1d2a09c454042919ef62ca402387890b023dec3d491450f1617d437087370f521b6c8a286ff229a32546498c7708ba06340c5846b0c06258c0d581a90c42288406585e905860bec90682908fd327846a9478b835a25f47a587f51ea11e267bd8b291ef600b42fa8aa318b6004419f802913c2310a023cf7b1e5a3ce42d5892522a6011c385cf311e520eec4e58c8e808f3dec023802d1bcd011e19f801113c2011a30cc0110f16246a2fac26b04e23a3a002c27f00090fce3148c9e87533e5c0c9c4430749011e0148d44806700440c98372800b3dec02380051eee3d147b380331f22215c7cc403380663e642d4899f1d3d0e9630c83a307521d3a019cf571f0e3e642d48f370dc21cdc0198fa3027b180c74f40338ad61dba002c0471ef6001479d8f3d1e8216a41dd892522a6272c64840059ef604f40028f33006627fc7af40339042118c1d285a907e6175401943a59f1617d47a8403388c61ea48b687b10db6465c3858f4e800b04f47bd8789000a3d6c7b084630b521ea48b6914d232e0e941ac4005800a00cc23183f30b523e743f48f5087e7118c46f40339ee208ec7ba40058baa21ac00283f3006616a44388e988067118c3d4916d0db6465c38584630f5245341ac83d50e7a451437f8deb00663a3a1f9c0031ee23d2c2d483bb0b5e09ac2f49183104e10f411b82ad01820fcc0ec48df92da3e723f4c44304821fa23c4cf7b1e4e3ca42318f3107762214647470b84d6237c0a7413d9ef604f43c4813d1e662ab42b8876f0e152ab67bd813d1e66178455691ef10422ac47bf8ab390ae3e02558cab10c8f0df432388c4956302dc2d4855b0f9e191a410cf6f1ee220847a5470b9eda3dfc7c28f4d035e0df4120870a888b3dbc7ba85f91e9508fe3238728827b3dec09e8f271eba0cfc7b085a91e9209ac370873710d61fac7b2413d9ef608fc556886b027a16a47a884451f2d04f63d48925228a454c558826b02792ac67a58f510776272c6494aad9ef60cfc7c08f4d0b5209ac540c709035a325a1aec24104d617a211fcf310b523c940e5c26b0f52451409ec18d03e60d748c140479ef6011c09e81cb1ece3e447cc85a9124a454c55641cb9ef6072c79f823f1e75072e7bd81cb0f133d7c4ff8f2683973dec7998789150206bc1358589046e2a942d481cb0012326c37588c483973dec6dd83cd077a072c4a947899e9e09ac3c485d51f1616a43d4916d23061b6c8cb82ad029e119c74b47899e9e3e3c22182410f123a5a09ec0471ef604f479b8f451ece3e447ab8e9f114e1ccc9228f99155b24bc650413d808e3dec09e8f5f1e4e3cec4ffc1af1e9209ac4ff8708827b011c7bd8f33027a3cfc11fcf410b5224948a9892f192104f619d8f7b047e04f48f78a8104d6122c05b85a915531c240d68c9895033d3c7a88e8f035e16a41388708904309ac2d485b5835e1c2211fc23f088b09ac2da423f9e9e3d340d7876f1d1e09c42228383192504f67c781af1d3a09c48c389c70e6207748ad813d1ea9011e7bd8aad008e08fc7b38fa3088616bc7cc423f9ec63dec5568047047e3e7422185af1ea209043c48e98847f3cc479a823b8b52110c30c4047955a3dec0238f371f3216a47d18f5710421bd2023caad1ef6011c7b28f271e763d847488a8104e23d248ad87ea808f3dec023823b1e8616a42d789250ab61ea421e916922a61dfc8a28ab084773d047cb8aa90b6a3d42023c66516662cdc7988f231e6a16a48b687a91d163c948ad914522de09c411887f912f608fc11d82ed0412011a558cab11f0a325c7a6824111292ac61dd834706ee177421c84b1005a0eac3148c5b07aa004448d4aad867621aa554cf4104e23a62552c26b0e112a8e0d68708880709b420187769533156c8e08a9388c61e5a547c24111a92a161ae82329387118c1c089c30fa91876231861c94731904351494b8786) (ReplayFast.packedGroup 6 0xe8c4d942c98afa3d0a148c1e31f1908fe2b1855b0b32470421e843708ae087e3ea8c9c83c700fc2bb8f43037f3ccc7bd809d09ea32720a6c7430d6104f645b91f904f9042e13685e8816309b48ae409388ce279201fc03f021611f4058403f8216024c09e803f1ece3dec7b085a90ab6470439e847b1bd900fe7bd803f1f3e0bdc7d0403f82163dec01f8f9910ae0b247c8403f813a118c2ad91c1233e1cf4216803f1f1a26e46fb403f86fa235c1cc803e827b3dcc0858f7b1252004c19d802d00520c42049c21f0126042c7bd847d047d024e7b1813d043e3dec049814d16520fcc7ca414d9ef60e547b78f790b563dc44929153125e3252049c13d043e042c5088f7b16520cfc14882eb061200b4014834f0776024c058c1e31ef5024e007814d037e03c40ff80b110aa0b3c1938409034e096404988a90b1222ac11b855918850d3e6fa87951aa50c267a887f519250bae19f802d005237bc3ca8d4c8523284420e413d843e3d8c09e8f7b02160cfc54e86e514220a4209ecf7b02160cfc54e89b90ad604f210fc10b1ef6087c1758f5d1efe0c245598f6c861324a411f42eb9ec63dec1758b29043e042c184855b248a0d3c1ed800f0f9e1e6c24343db867e0f6c42b8f7287b73dc446b83bd0fd10d3e7b783f31f150c267bd821f05d62ca47c6855b248a042c0098f7b0612121c497862e861307fc1a78855116e0c2413e434f906e07fc058822910ed0c464f08d1285d7087c08582eb1ef50a4624385a9090e0fcc14842eb8ede1b9404e8f63090e0bac1dd855b248a287c31742eb805a37ca10fcf7b043e0bac1a783111eb90d3e7b182eb043e3ccc7cf8f7b16520d3c1ed855b248a3e541dd89cb19390f6e32f87371e960cfc749883510ba3dd21a7cb291f363de41dd855b248a272c6514049a3820122175cf831ec6042c009833b043e3ccc7bd8b29069e3e547ce8fa11ea61a54120887905d50ea60048d54869f175c4b042eb93c23552164c9b9005a37ea148c02d1bdd04f6014813c843f042c10f8f7a847f00b46f8421f9372078e0168df6827b00b4148403380a20e1c0194131921a21f42f8410b800a3d0a04ec5a91f2900d629189a0800b00d404e821f000a042c7938f5f1e923d944738e9082173dec09e81310216078c2d58925047e454c475839d14b1078e0d78f591f4a3de4221824105d61a6a098c4450261001601a821f1ef600147938f691ebe3d242d587a9228a229c7484005800a027401a821f1ef60f6c21c85ab096a1114492916d22d2465c1a781af10a20ea40b089e508ae0b240d785ab00521ea48a285d30bc2260c384820704b2078c31f87390d5a47cc1f78552869f3dbc1a78f8a888b0cec2d587a9228a00a4222802d08ba229c6a48b6d1bd511766958a651b9511166a88009005a141c6f944399eb23e4c0d78ea11ef609a4594870887b73dec79c8f2f0b5624948a98f31125e323a09ec4231ef63ce4273813d1e69087e01a809d000a3dec1ed8f271ed216ac7a4821f1eca090433985e8843f087c7b443db806a02740028f7b087204c42228f7b096a16ac57883da888b3dec19d84b50b5600a40168af11bf22db46ab44399f42087e2d5855b2292467c8e4859513ca10f422b87ab113a1a4c356821e82633e6c11d8fa4813b3d8c01a8f7b165202740988f7f1f02156c922892f192d04c604e8f7b006a2ca40028f3302620e547b983f38776156c42b924513963262098cf7b16523e2c1f98f50813b3dec01a8005013a04c479643119eda3e0459483bb0ab6491422e41319f022ca47a68131088a3e12098d14906be156a04ec035000a14e40988f7b16523e541dd809d0ab649144e58f7b0b5e10f42ed8029062102767a5855b124a45b492287bf22b602747ba86031d250c4621b843908ee13941888c428263176c23c85f508f2176c0988437135626f421e84a50c3117d67a88e99193623541208a331f2d14e67bd8b29083a176c7bd8479005a04c44d58de6888b45b48ad86031d290e5623c85db01b204c421b8395135100d601a8f62875316a442b87a91e9645144538e92806b00d47998f7b075211142d487a9165e2492222c1af1ea23a64134861087e71ea48a288a71d310ea67c585a90f5224948a291690c523262175c37d05d60e6c31642eb8b3208fa085c1931f1d00d600280351e663dec08582eb1ef60ea42d4823b07b73dd44cf8e9c85d721ac2b5864d07b63e52148c0590f6d042e19d80050bb23dec435810b0b520ea2085c55b0f521b848b6919f228a1cac39b86f907e608ec29c8f50806b3e0c7b180351e66042c3b78f8d0c8e3dca11fc7210889042e00280350ede0bac00885d908f210dc06c85710bf618ec31a86b90d0a042c8ca40359ef60a4401a8f2d1f0a3e042d480a31e9900d61488581000a3dec01a85f50ede192c11f467384d23a42325cf7b0b523e740518f52847f3d8405b8f711ea2090464d837f047e2252051c2410dc2459c39580a28beb3dec0028291006a176423c876f05d610dc008843d0bea18640168dec8c333dec4868771005a2bfc39b8deb0c06372a2fac2eb0022121e0168df4806b16047938f310b521dbc01a841d924a454c3854291800a3dec326856b05223d747968f8123e20f6e12181dd03ae07cc24383db228a06240d3809b0b4210742e743db8b521da43e0809c8487))) (q (q (ReplayFast.packedGroup 6 0x140e6be8a6520c113ae27582eb006e3b0a27ec1af20aa0df446187710f7629642c590750b621b82275c0871d890e16231870e85d700dc447852a848729946be41f7806e223c0c9c027037d026e35d81f6810f021c29a81dd109207cc059809b0f3a33ea04dc5030136021c29a884903ba07cc3ce8d0b0326338204dc087070a14d40ee884903e602cc28184eb01361e7466e84a519f2090c67f826b2461026e2b581dd03e61e7425289b505d6069c04d8d0c89d717544b0884903e6117427587e109f913ae8b684f5232e00a42754503810e212429a81dd03e600dc2814385810e14d40ee884903e6155204dc385036a026a2aac79d19a500ce2ba847500650b7e438899e851f434c5328da4810f00dc0df8087005e42ba043c2df010e00dc0df802f0bba0d241a68ccb004e31340048c8304d215543b3828f0d6d0d2647f8261248a0d2216fc03705be14e48814087806e06fc017808688bb16a48784087810e11722aac76703ba1dd44e381ad19e50b7e16f8539806e14ae01781be8a5324ac76945038f3a33c216fc037037e140c16f8503010f00dc0df82dd004e43545328581010e364a291c46308ca3b7a289ca6518a9140e01b81bf05ba00bc82a8ec30a06418423282611995140e008850284c309843cb4503867627840138d7c897b13c43408988892300b40128d8887bf07cc4da43d987b20f7c24884bc89fb02cc67344eb98960afc42484d70a690bae231826b23061ea48b68761055a0bac51c44db822a136a273c43d0749136e26d89710df614ac1a044e5a33e135e0048341152a135c258830d085628c421e85ba89af28ac493834089ab049c30f44d1911e42b2043c0870482313446a8d3688730afc4248341152a13540a442dd806e0b740df8181057e212429a8439043608141868a94816702cc4b844a78b523c42023c513008d0d2622b8975069112962d48d06891746f439b8554890f16a4892445d806e41da20ec98b009d0f3e2d48ee6873313f434543858ae62bca16fc92b1ded0b7601b84ec83c30e0c3eb8a1e82b70cec5254101819a3b82046c02f005627e2043c33b1b46292c6d440378276021c01b8fec810f023408084dd1402236c043830e811b04ec01b808d02b606040f08f8282b70c3c04680370276353c0128df08203023401b813b1f0500de01b815b1402236c26e82dd010f0afc4248535010e014c08042dd8302078650083c909ba0afc424807305ba08120dbca01108e014c29a415b85be3d8c7a980311d3500de187803705be3cca03ac46504d222643898705237a470403a4037861e00da031c26b0ff500de22e82df006e352c0318d4d0266310a031c311154235441da8399188500de01b82df00c606dc7a48f5f02b63a420dbc133119a3262031cf63067a121c5a8813310b6328414a8c9e806f117416f841d006e184c2228f5b1e963dbc46188c500c6216c0d787bb070a1bb464a87cf087e008c0db858c806f0b7c22e841d0916117405584b1154200441f4803703c206bc0b08729233e10b422b836f082e0f3a0f0c2df1f1900de22e8aa1076a0b7c0f08f8b035e3d8464d8a1f07061da401b8a0689173d2c7b78f7704d6122a20ec33d06223d6c7a5885b1eea0a5464a841d1eed121e0998c9288bb0c3c16f845d1a9635240188d2a88bb0c3c22e82df004a37b40188dca88bb1174187c4dd057e212429a8a350bfa0c3c34644779c5200946bd445d85be00946f544458af227c221cc1db03b2086c102831b13290b7e0468fcd05be03340468eae884f15e43f24095836202521d3d19f2382118c319436786fe212a188c57513e10b7e7e1808d82760b7c04690b5026633ea16fc08d05be41740998cd285bf24ac76d82df1256233478442df85be216c4958423067a038478c82950e910b7e2f7846304d6288c39b8235233e2d720adc4650c7a229a099c37f109623fa087cd1f078639aa074c1ad0d620dfc036408d874e023453280e90056390a074c10f011a0e9c0ad802b01d204cc2ec87e508e615c4327863b04b238cc2458e70826731bc4bc8e711d0238cc73b88ff118609ac92286e1138e16dc50f40e98aba158c2bc89791ce23a0471980e910fe39fc11b8366821f0e9c19e857510d6043c0158e451ba6389c5478c62821f0e9c046815b0aea0e2419e886b0a9e00ac02c8a5f0456002408784a70cba0b7a046c3a70622060455789f100222a841f480ab0aea12c4099871f079e105c20d836f011a07cc22b86dc879f28fc1e98aa082670e9c55780ab09622a841da89f10aea15e42b1855d147e0fa400883a30622221c0998051079e106c1b7808d08ae109c21e8439149a009c6e04439946a1a0c0ec441d835a1eb21f9c41b01150fbe42d90a487b709a42c243a786220d3e83490a5019a3ba2188c34f0276299c18880271b650e8e1f384d0862315d41d18aa106210e8e1da9121005642d41cc8c6900121ad21ccca1f248a23121b3c009047108362b184d70732474438e836707ce08321ccc46f11950e563d789af0bba135c06c84750a52140c34784eb0d110d3e53389f102760c460158e6c85930b247cf421f847e3e0a0dfc23f007e3dec14881bf1f0602743d4914d06123d0c2bd8f9f08c6087a184cf430afa3dca175c563232e1d6211fcf7b007e0a440df823f1ec50b262bd8f42847f0b247b9823f074e) (ReplayFast.packedGroup 6 0x4462d485ab218d02de1258312800b017c00280870225026e10482ed05860a3404d400582222a0c121802d000a15d4705805f1bbe02dc4f383b8816f09ec0e58e74800b00b40888e0b00be00141dc91bd114e377a002c5d70bc20cec05b8ddf00be06041cb8269005e2a8c2f48029000a08dc61f844f145502de2d480b70ad1044602f81110af215d41ae8b210dc246f40168e371c5e07dc6ff435d822215e42ba805f005a0d741dc8e0b237a1cac02f81af02c609044be8e8486bb39d47038e7304f60d721f8caed0ab50ee637083b78b563a0a0fbc8bb1ba1044608881f71d92017c1cb885f124a45a40168ddb1bc217e46e641f782220edc0fb802d1ba10ede0888ec900be0444016839710be378c6e6826b154631621b8c5a90b5644f2088c111048700b47194111872e217c088805f04d200b402f86e10e1246f40528c5d11a6381a088c1110bb611e402f824304d200b47188e2712ea16ba121c11100be0e5c42f81f7005a31845518dfe83ef017c0168181072e00a4017800508f2176c19d80d9086e05c421e84cf048626f43ee8d231a4e34544468d1a8223017c088826904e2425a088c05f03ee00b408841f783ee017a175c9a50e2d05c6537817083ef0e5c0fb802d1c72165c74386f51c2107de2d5865f229246f439b86f1031a07cc0ed81d7055a07744b181f715463ee47e08fc50d2a171a0fbccd5198e33441dd806882e30f2c20b840f06d9044671b8e8518e62a3c70740b5a18a1f64861405f83ee28440fb805f022205c40168e330afa0cec3a3802d05d616a41b883b7016a115c7238dd30ef239121dbc5a9124a454c49783b686e300b417585a90afa17740098e751bb639cc13685e9124a454c72085a9115e115c51085e712190bae2be833b0e8e39bc6ee8e7b04da39e4321873b142e02d20b8c05f072e0356059852a816b1774198405f83ee28440fb802d05d638cc2be805f06e20e5c06a8e871d12004c6f2859704da1de405a85e908ae069c11b803b02e1035673b80d518dd0ede009833b0052001c0058c3e81ab16ac2ad9245125e390a02fcc6f00be004c19d802913c2346a02fc38307e2035402f83651bb903561c183651cf9017e2eb8383002615f402f83651cf5017e2d5838304da197c2ad87a90e0a00bc92286db01960d1c1db83b9115e115c06780d11442188406a851d15ee1b1c02f43f187e2378c6f28dcd1bc216ac2ff892487e30fc47088e891d0e17fc39f883487e316ac370872b07e2383c4e68e8487e309b42f487df1c150bae0fb88fb05d5093629f83f483ef07dc0168e250b5638540888e1b0ab6491470e892f18bd07de01683970166284a0cdc00d0ada175c12a824d089e08e44ec41118222066c1cb81f7005a284a0fbc1110ada00a40168d1703d6101c0e180428223160408883970b0202cc0fb43ab8ba60eaa0e4c1c907e10b862ae82e086570a9c195442f8a7e1c4207bc32701ed0cce28f833280f7000403d44138bb622c21f6c0290f6d0976217825c8007000c448406b8ada01aa043c15d010d0f1683c85d320f50eae2b68a9e869315bc3cf419385d60e5c1a48ec11f6e0a3c0fb88c91182414413685e90482413c33d819300650d26175839703ee15d4008834906e7175c0c988af006711bc01943499f6616ac824834908de00cc26181190a76040a1a4c575002248a41b9841107da0e244db805085d704440168e7084870e1c1c4819682230444121428f8b564132121c02d1c3d04461cb811103ef00bc14841118222044e0168e0a822301bc016811080df28443e980130aea01ba088ca110026202c3e98575066211d40fb8387051e1b3412184af07aa104c2b5859f020e069c258842f1c860444394877f075639da037c55f0bae090c037833f000e07dc23a84cf022614bc91784348223058c11b860f022202f2147c3870d9a104c06185a503fa256c0e08421009d07de02884c303ed090e2e5886d03821b620fbc11910d1065e02884c3086a141443441938986112a080c5411025021e16e8193010e00dc0cb8101220217740fb824319de0d2485642438bba434400888b1221609ac3b381dd0ea9065e29c80b30a72064c08080870a6a21240ee81f30f3a33da0c9c037032e0bac12181930bba320c1a48ed28327090c175819705ba00dc7708a650166064c69b424385d6065c08080371de1065e0cb81f783ee00dc27582eb20a907de1478243010e00dc0fb82eb0bba0d24667428f810e04041e2907e84870a3c16e803709fa1344175824289a3134401b80b3032513f6147803705d64182268c28f02020f1601b82eb20e10a3e043855520c909860148d8083ef17741a48cca820304041758101010e00dc0fb802f05be06fc424853503e607743ce8c8683ef0b7404381f714ca36dc014810083ef021c875410184c2021c01b810103ee427c2688529037d07de0438037020242b416e8a6503ee3622080c665020213f40d7869706fa231446181f70882470492287bb0dc20d5452c858b07f616c41e287810b59040616e828f14ca00dc13084fd111e04040df428f89fa06bc16e80370a06313427a88ff118649143dd81e1051d140e0fb84fd806e021c88344eb810e422a130c2dd006e098444781bf005e009c27e850284c313ac04390590aaa41942328261199d155604382dd006e41cc0148a651b01)) (q (ReplayFast.packedGroup 6 0xcec4f0802d005230fa184c929011633844fe8397069a00bc2ad86e10612467c016872b1c821e3c0b881dd08ae14d44f28e4885cb0904671408b81160b921b6c655009d022e002836f06da021c04584f486e701344ad80fc86df001419d802d0052243c1b789e11add0dbe002833b12522784136436d800a33ea1b4c02d00523462184c309007d0cc60aa81da864702fc48b80b885cb00147f6426d805a00a468f41e18e5e3b4a0cbc57d0ea504de80b882b1d6903562d4909081231cdc440408b8b5644b2044ca49207100ee0668eae806716a48224005800a0044209800500220cec8ba80330076425a037c1b1136900ee019826d007641dc002801107d22a8405584cb0d42012e1f9895c807709b4019803b005234c201dc033007609c47e183970066021c42f8aa319a500ee019800505ba401a019c00500220cec8ba803b00660014008833b0096065c0378efb00520242025c03b00660014008808907d22a840558a3f09961a8404583b5083604dc1e9804b04ca13a44e040898066022478c409193c2350a044c033007601be88a800500220cec06a885f13c209a40148d691546315201dc033000a0b748254033866201bc01d81e104d6065c2ba803315d217a48c180911dfa149c1588089007d02460cb803315d209ac2f4857504da024404482e5005234b2172caa30a3509b65328004812300bc0f1403384d600ca01dc1e100de065c136803310be072a019c575000a004419d85dd0ad2122c01d87e708ae00cc310854909821ab425d809080df0cc40374193801646b209eca0f208901be0f0806f027a065c2c08193205d04f62ba8005002207fc09e885480df15d40028011067617742b4806f007508366ae80291f910786106826b03c20b940e5820c85cb217c1728766841b001416e8ebd000a004419d917504190b96002801107d21a84550880f093e022a106c20d000a078416e82e5060341142d3904c85cb09b42f4855b248a1b84395915d055a07640ed81dd0646077411b800500220cec4f08845064a0b94180854306d23ebc120904086d3287c3c783c31ab50cc619d8005002245d2191d03d1f621e3c65f43018bae113c29b860a85bb15f45a241e18602021c16e848b06460cc43dd8771000a004419d86e106d2441c67881b103c10da68ba8fe2866327d40028011067645d44f080291ac90c8e19182dd215d0c8e4fe81ca8603001449482dd205e001449480b3051b00bc7a1420d800a24a480941978622001209bc137000a00441f480ab147e0ebc10684cb0116106c4a4846f088e0dbc25582e0826f27c40024089800a00441b940718696252c373406f948600ca002c005011201bc0388e3300e23a046ef81971d0609b40ca8e7680e300ac037c0050112065c09b806f1ea63e547a18fa10c4e169c2c2406f800a01bc26c887b0fe61a8438e82af07ce01c443441a383ae076418084710a59065e09d8005800a39840028ef7000a41dc0d1819710be0f6a13ecdad0b4e3692126c9311b49068e00280b300563dea0cbc005026e40ba0b8c0130afa0934149413791f601ba095c3e1070e1b32037c06f032e38ca06cc02b1ea501be0cb8ddf032e03640028e6102763a0c4608e8104da01bc70f83c10b0901be06c88c1032e0014730813b1c16390c000817110f604ac1da85d700de39fc7388241026e31ba0b8c57d1d0209b40028e61018a030c1f083e703fa05c42eb8e7f04821dd42c481dd034e07640d182c1064a09f20cbc0d9032e0004015828d09b221ec350871d07ce21a4284805108de10d41748322851b00941d4423f804a35ca0cbc0d9000a00940048da682571fcc0954171866211bc522843100a103661468171032e417484c8e3300563d4c0798b4f01b1065e11f8171032e3ecc7578e0b04d200ac3b380251e66359c26c887b0d42014c1f38868832f08fc0b881971bbe387c13486610c21065e1b4819706da00ac74d436d84d200ac24d8c9c86d300ac0cb8f4286bb222c37040d989b221ec1da877d087a10d41b486a0811315e423c85db01b210cc21b84cb075e0db44ce8088832f136407991d10e3a0da41f384350892065a189c4d9020d0bb6450859c847f05c400980f282e300140b88e61000a08260128da682e300147f2800520ee05c40028ef682e300147308005051a2874176802b047e05c410442eda22a09b48178cf110be2a8a146c28d05bb1ebc2278394851b0a34059808d047d0b0e50491d8851b001409d8a1d0586136c14642c385ba385a146c13b005608fa126c411049a20e213dcd8f0ef2362a0b8c4790af205c2104c11506761f741698057137a079c20f41f784d6017e38489450bd1006e2eb844f06910016017802903ee00b4002805f04f6372c00d820884f709ec23c85db005a07dc21b843d1bba37942d585a31ba509ee01481f7005a0014104805e8487122c32f42099bc634446e881eb04d61d9a0fbc02d03ee09ec10481f783ee00b40028397048600a40178d191bd607ac23c857902e20b4a121c05f005a0edc1ed41f783ee00b4121827b805e02cc6f5424383ee082602f8269000a02cc3b381eb07d907de02f802d000a0edc0fb8e3704e2249438491530052069c1048d190ada101a0fbc02d00be00141db802903ee1b82104ce271c6238bc4978c6083ef09a424587ed0ecd044e0be871502fd) (q (ReplayFast.packedGroup 6 0x13c1c4842f0382222202dc04d00b50a4e0158f6280b7004c14982cf1592016a167c025059e228c1448db7066706cc1c1855b0dc22494922872b0d7e0d8a167c013067627846c642939a0e07c4009829315923142149cd030b0e3382144c5a71b8907c62d38d0e82e3390c0cb8e7e81b7140422a408b89ba280406d8102809b022c834808b09b6013471381711c5e056c71a8e2b000a38b411d8e3082e331847158dff1c620eec14181dd0a6a11e2026c04d002605c42ec82cf00563d4c4248535057e07f40fc883b009e0a244fb417189b600ac7a982bf1092004c2be81f10526104449985191309013626d8013067601340b8802b1ea6212429a82bf09d60dcc003404d867601342b88a9c809b136c015804d1ea507c6002895b020a0ccc21284810a9e1462026c171109214d40fc82bf00260cec003857d1006256c0f8804d01f9136e71983f301b1022e04580979fae382c19d8013012d1346012890a872315dc1c8408b89a2136c045425384a61562045c4e30676004c4f0808b1b1a0cec00989e1032e13a406684fd07e6355227ec57d007e3704275c5351092056c34e817112b61082274c33b0026278469f408b8676004c4f0808b1b42347c1f9890a89c7438485284e3019a13a41f98f7289d306fc21c8d9a89c7138c1f98dd500563a4a271cee1005a375226dc4d10052136c27180251c85138e27183f3004a13a40668df689d3009c6f844e3804a398226dc0251bbd1356059813b037d1346268800502764352268c005005a00bc0598dee899f0cfc4f044c386fa3c3a260d05b06de334225dc0491fad12ae0248fce894b48ec50f4487890e440a24fd1150b5244e222ec45d21a910c64fe90ae833b12946784045801e07fc0ce81d7134a03bc3e680451092178c15e8408850f285431041d18d4a3b420d2c4630dfa17a42f38760829f118c0a740b1816243920d0c46308ca350a0cec19d001e07fc07789e103a206940d08a4f03fe003c2048557050e10c4336403b80763f420cec0f10012067224dc0c109f21b220a2c1450cd907460ff800f0aee178c4d281d088f300bc7a942ed85da167a15ac56b056911d65058a5688e341fc82b908111da35fa237c37d06fe33ba218c54102890bde00883e901560ccc08440499f9a01247f28cb106fe0d947fc4049807604ec17b8fb31f8640040248f331d5e09a40ca8ff880933f0c01d831f0d423abc7ff83d50092288a17bc2f70862382c0158f32886300ec1fac34d05f50bde17b803a85d7104c218419d83fe0674175435f878e24d20cec5e3057607fc0eb832d04461dac0ce431f89b2269a17dc4d90d4221ec38e83f70a7a226c4d642f7801e178c0ff847b134a0ba42bb81d185820c7418f81d105f900ee01d8fe523be0bdc7ff8fed00763f947e682fb1fea3fe411d855b22920d7c7fe42f79f8600ec7f282f71f66122c4fa8ff885ef0bdc01d8fe51f9a00b470589b91fea215c7fc42f79fda00ec7f282f7200100ee7e68fed1f8600ec1fa446d80623aba1facfed1f9a3abc65883f50e4e3ff21fac3f51ffe0cf47e682951fea21d44d1403b87e600ea1facfc31fda3f341fa803b80763cca1facfed1f8611b41ea8eaf0c360fd2236cfed08c63f348e884b1085a1e148a68a931961112e12c83048877156c221866915e110d6221894a88670ec48e8871d14a60fda218c1a3083f21140f881db063e0b0220bc5470a7e137a209c31b064e08144d2440f8a42210c27143f58f4a135436543f3836e0c3a1dcc3e305f10ea61be830886df0dfc184c7a9229a0d5c4bb89ee85e700540794017802e10ea115c38d04550b7646d8a0107aa0ed444142db8c2e01dc54a42b58cb208aa147c66313be14fc3e542638362270a12dc03710e9090e2ad919f08ca18c400c422f9292112416d41378ab6470492282b48223063c3d4409386fe024a052c2e90fe62132049c84b0ab5007e045834d026e04440088093014a0b74043801f005a3a22052c08b04d60e9421e849b04d6021c1cb822f0b56460c2f48709056200b40148237014a078c5158c3e845f00b463a40938222004409b808b0126081e0168e4681270044043828f035a25f4399919f005a20040498e48822304dc043808b06760d34088824305ba007c4f080291b91007e1d2843f035a16ac25a89251546156c8b689b50dd245a4131826904b6467c38d88951012279411e822f040e154c33e851708da1e4c92182f301ae054c00f42dd805a00a42898c72848709ac24d8087067600a412189e118ad0446088833b00520dba147c02d18c5044609b826b010e04445518ce0826f0b74184857501160cec09b828f00220e941d4856b23de0ee42ad85ab005a38921dcd19f005a389471180931b9d0ea6221802d1c410a3e16e83a9051e022c19d89e1005235e425a8d77105634ba1d4c13705ba0c24045815b075216a41d28443208d0ea60ad857501160cec2ad892313c200a46ba413785ba0c2404580050752406431185ab026d0ea60ad9015048228141cb802f0dc2078c3958aeb0a690b7601688a305ba0e860148d24872b00946e043878052346a1b7c9e11b210c26184836f070e40fc1c1836520890e1e184901286df3304184c08b061224a41b78387005a1cea1c3c013072e0cec2ad9245233e00b40b88457085a278401483a1143e34821b7c0131252) (ReplayFast.packedGroup 6 0x420c83b905d21160dfc2bb856b0bd62d3484b40d780860074051c3f320ed019e021801d009a019c05180d703670d3403981b307aa1a8453841b3869a156c8e086b105f6415206bc34d05f6332a051d08319a6417484a87271d9101ce5a7909880cf01cc83b40438146019c021801d009a035c4068c6f1c860dfc1db85d70611035e06b8c6f1cda0edc2ad924523820b7c6e9837f0d620e741a340d798de1cec06b81978fea39da06bd16d232e38fc29a8849057e135c1c340a380ce00740518067009a035c73081518ab6390c1b38c6e81af019c23440a387e63982033c02d0086019c00e804d101a175c05285d7215e33c442f836e80cf00b4026820f00ce440c42f8cf1215e0dfc496855a80cf010c02680a301ae019c2ad83672169019e19e8067052a156c12183a706ce3b7a033c55b04864704376836700ce3b5a06bccfb067a035c14a855b04860e9c64640d7848631fc4d18c86814700740268043004a028c35581f1067a0a5412b815101ae430400481971e21035e23188c7110a07e456440a3809a007402181f101ae028c35540d7941a44ba051c0a303ba21640ec828501ae05442bd85d30ca209d20a8d1430b4e44e206bc1dd03b20ab41c081b3074e17bc231861d0e8a1ee437782f502a21b1c322823512c6162c011823d04ce035c1098afa84af0a246dd41f183e2341a107c20f0039019e0d983810042019c1aa420f87e6009421c8da6814716fc3c781b30702019c247404384ae083c021801d1cfe398405185ab1d06038426a4257805a09cc0128241003a010c6d390af221e16cc4c3825684e7010c889420f841e39b41078ddf041e013402182df1cc1083e0268043005a444c8818181215e083c6784257887a016a117c3dd2225010e00e804d07ea010c73f89fb1c8607d473641f9876a247a021c257045e010c42d89fb0d561b82021d0b5009a007412b81f9048227ec3c6804283f30a840fc8181041e00946d9420f86fe090414b828b08861c9c076820f03661dc43b684590e6e1be48b182730fd507e642d81f8854300946c64257a252013400e839504ae432400e804d130e016c21e87251e2d095e19e8cfd19c6261c4f0891f00b60ed421e8c8b08ca1d5a117c01d00e70c3c50083c911b6137427882bf00e619bc07241f9804a313a0e0c22f134d06fe0128d48803b00747a9802b003a38ca0ccd07d10c641d20cbc725087a11942018a92803b00746fb84ed032e0074026813b033219ec1c884571c863a0c73883c10f61066609d8e7f13f61dc43fe824118de3a0c72182b107820dfc3b2834703ba39dc1da8872832f065c00ec1c1009a00ac0df81f909aa32747b18fa1003a175c073836e803b3e8474d81811f3a007401282c91f3e35547ca80e70bb6269c34a89a30962132c0cc8f8c83f3013401581bf03f23e0c64e8e9b1ec611947ca839f1f1a1b147d080e7048507e67c18f9d193a3a6c3938f62838307040df8df7004a2b246aa41c189da2b2455741979bbe39b40668e42825734141bf90be81cf169c7ca40979be2009c68f404d809a025a02dc0090b7619ac515404d80b641a402d8e53005a0132061c5d7089e2012058c4df0a9213ec1c5404d80b6013486a407b927a1eca021c07b03ae07e4021407b83ba1d9415684d703b5013603d80b1009a016c06140178bae005c18a40c38256030c0734171895e182a095c2fb024700ac7ad40e7884600ac09140c387220bec06185a701ce00ac12b40e780563252061c02b1ee102c6026805b018601ec01581c1067a00240958f6d21be261c08a85a702e23b8c0ee81e7032e0ab415d8765009e08dc2a880b101ce26c4328875e832f076c1a08a9509a60522095c1c1032e002419e812b1ee5095e1998f6e832f002419e8f5b2142428c08a85a702e23b440cb82370aa228ac20282ab053a10f412b89eb2151095e3af80e683830cf487390ab1ef20024095c11502e2065c11b8551145612a421e85bd0fba24742a28a5a821703fc44d886880f7013402d80c321f604ac03d802b067a0bec7ba8f710d2a169c4f08e93048215dc0858f770bb6269c25884cb033329740e082ad03b60764197819903fa07b41b68636838319fc8b1407b809a016c06190fb0056016c19e81c121c63db442090df0b4e1a544f08009022a05c40ee85e5076a01ec1d741c180b60704120885b1eb6002408a819702e107067ba8009022a05c40cb82370aa228ac25486d2832f07743b28165055a1ca427281da82e327cc0eb412b809a016c87d802b00b601340b890e10256090418b83f9214a0bec7b78f71192a1f3c34a81b3137e259c41f82a104ad05c61f7812ba1da43cc853812b19d9048e7bc831321cd030e02d80251b35016e061805b1c65030e02d80c300b6031601690768187030c0098ac8818700946c2405b809a016c06180130676398401489e11a49030e7218e83000a39b40b88c6f032e004c2be80c507ce0f8406181f903fa102c32d87d1009e014441f812314e5065e7388e770257169c199405b80b600b4009833b13c2082208ec0251899016e009800500b600945648db280b7016c0e08197002604ac2be80c3018a07f40fc83e7004a2b246e0811d1aaa033469f411d8b9e196c3e8804f00a2047415b82ce838300946c681c105250b3e26381028383030c0fc81fd0afa004c06289870642))))) (q (q (q (ReplayFast.packedGroup 6 0x234c8a284310f51011e2b682af0aea02dc2b6805f13e2109c3c182f7009e0af40ed81f3061a0d14023803100c707e468880271b95011e06a8dd31bda011c723405f8aea15b419d800d14c247bc53e838b00c6017c11580250499018e2488e3c8083010403180b5219e3b8c1348a290052365205ac04100c63b8c1348a291b2a009c0458f6c80c7010403180b503d62a1c0eb8535055a07cc916802f1d2502d605a80bd8052366205ac5a900520f6c69a40638082018c0f582651dd1018e0068041214a018c2ea856f030e09543c18239016a4352031c06300623ba2031c45d021901060318041017a07ac1328ed51e021fd464240bd8082018c0148d39040636c2048c1eb04ca3c0a020c063012201041be8f03220609a442587128083010403191011dfe09a45148daf004e022c7bf4091a16a018e020800d00c617542b78aa7030e09543c181a7019e024411c80b51dee00a469d88571a7902d6162867901170afc04540918baa2a9c12a8187034e033c00682891db215bc2d4872f1db5019619581ce80c7010400680bd0906018c03282df05ae024442b8f1480cb02d4232803109c2019205ac00d016a024478c40b59e1a2d447794063830209fc2918129072e08d41348a29079a06944eb8249218a02d4861839b00c509262d483bf04f6364211acedf1dae3b741358a030fb104a61248129116a08d2094cedf16a23b4a05ec041025202f416b837d0052215c1668f1085af0b7c783823b1e150b3613486f7145236f205ec5d91db609a451489fd22da17a4380915b232e08dc05e42038b520f6a094c041051204a416682d7006200340798ddf0e9a080c3a442d79dee119427042cd859a0196779910904d2019447b4129851204a416b818100c20b9e00682f285af0df40128ef704d21bdc5148da882530104144866502520b360188f0882533bcc5fb8bf502510a264788ed308620f6a124ced7116a42b20d2d0bd217642e413585a9034905be885846f02de442211ad0b321620a2466d414b8886052a115cd1d1cbe398c36a843481d7176415e86b901d5080e221837d0599033e134818b0e661cc4381919f22b602f623280d1019e2a6c2168235024e034c21e84b1055a02f4347810505cd053e18389de812323740a7877b0abe02420f0caf11e39070e51389c5086a365a086d0d721a610d46c940eb87321a42020c56d0f060abc05b80410baa09140c382550386079416b81a711260cc4075810d14a2076c426869103e6163c49f84b1031210f4399919f085639340128d94821b117455290f881d702dc2b682af008209140f282d704aa224c0c381a7038617542f08581001a08ac19e8a4f03b603ac426810d03e6163c0f081890e661bb41e08b5104d6080c1bf848d004609244e943c186ce3432115c5d50ada0f04135897d0e621f8c11584870e110f0624f83b787fe26d20f0d0cb12fa1cc43f1822b216901062b68783055e02dc006838b05ee013c15e83b7008207840ed81f3074e429487c826b1b3606348de90e103ea00940138df883c315b4157845d214a07dc03ad0fd1b3e43d421a90e4808302dc2b6878305ee013c1db82bd07160abc02081db03e60e9c03a81e116a209ac0c6873306ce080e64b8027189d078689580311e3101d603a8b51216901d672390b700ea3b7a020c0b70ada1e0c17b804f076e0e2c00681810082120c13f81e1040e09ac0fb86d5090e118c10189db045f110c1174207893e1cbc77d802d1bc5078621883c1040e07821e0c26b0862017a1dbc2bd001a176453086b90d2223e4345850b093508ae135820308c610f44c941c3830e070c12a80b70ada15cc4f4864d08a2182402786b9113a250411543a789ba280446d871d07ee14bc29e89ac873f00a46bd439588ce27544c04391871239921c5c783016e0bdc0aa841c828f092c0a34389804a36aa0a3c38902f6051c0e7438983ca229416b88f881770c9405d8125054603021b9c48514dd0db683383db1dcd0bde0f281c3132d050e0a182f6812f134404b436381e6060400a403d807a075a1aacec908ca41a21a8ca7d078a09c4761411d823a319a1a6c1a713690cbe0148d40862b3bbc397906e8627421c3978f0484c741bc66b9097211e42741319086831f41ac846909b031e335217bc4d30576041217ac1db03ca0aec02742cf800a0bda15ac54f05690b26002840c803f057400f4211867e45d20e2c0090b7500760ae801c816f071405b4045808a01320a9c15304210ade0a986e2850b0a1470541018a7a0402142c2851fda01347d9802d1fca3f0c2368fcc8543169c4a5429780623a92145c35115e1053e13586f311ba1d043c28777029e45ba094c2690e2611948e08703233e19d419a812908520f6421642898702170a142c005097509d675480051d4909ce2a083d284cf0014852420f841e43ea11ec0271bd905b6678816d1a1d084e234802504ad083e2d590d483f300ac59a41bf8b4e3c6a026c04d003a01220a7c7e3055a053a06bc0d71d9623a476241b39d9a237476240d792a223dc84640d5805600946a540c58b4e4262052c3c300d1028e01581be80cf035483b4043805600946aa401d808638cc021801d072e031200ec043009a007403380d70146175c0d980a51995035e0338043009a035c669834d00e607e4538809320b907e6669807306d6) (ReplayFast.packedGroup 6 0x267c47b907884f71d2422185f1074a240207bc06103b60abc15680f704ae09ec062909512fe3b24393906684f700c40df80271d3103de3d4855b0dc245348cf8737046603dc0238443062a2b3c7a5426784960944132c15504c30bd40eb423d82aa0bdc383804e829f053c2b0823c842b0c941608a870cf2085414e875e849307a4471423d801a06048ea414f802200340a7836310bd08ee101885e825711bc1be85ab025508a60c980110425053e0c08011029e02b40c9823b040608a211dc181002200340a780ad02fa08bc118c31d05520a9c14d80bf064614fc24e85b90c7108be006821182fa069c44981d585760eda0a7c01104aa092c101814f0aba157c2b6817310be1ea48a281cf83ae07640f989690421053e101801110be053a0bdc455024a0ce20a7c20304a2092c12a8237030208bc00a814f055e08a20a7c00d0302001c37085650ace1cdc0ea804f039e0aec0bd81db114a053a114c22b07da043210ec1e5242205ea0eac00d03ca05ec114821d0c2e0754156823303e908be101825104960954008800d03020bdc0278015046208bc25b8af120d608d67ba80cd1dd508c62b982bb000e159c0ec81db114a0c3418386370c7e041432987fe845f0abc115c22f07da08aa117c21b0056327210dc37f029a08bc4f74211851e0c12101c18105cd07be6458a991e3904be8e0919f153604bc49d8f2082b7024c64240f59dda32341bf80f50ab502b612a8187048a15bc00685d3075602b20a3cecf115a3b1a097c4c31ddd03de7658cd51c6a1ad4835837f0669036671783f118c102f60068327064a09440f788e2815b044c1a482a9025d019e1d68404808311c48314011802204ec020405f906209a419b40418022001403380b3008241840178f4a8083019c0088005001a01040f58a8703ae0ab40f9805f04ca0f3c06c405f800a0994770404180820044033800500be02b42d480bc815b00442b680050ab6491413383db06da3b944978c8080cf01042b680110bba02b40a380f700ce056c1dd84c082b70dbc09b8cce81ef00442ee800d01ee07ac54381d704ca0ab40f984a701b103de07b85a9019d03de07b836f026e052e2b683db190d051e05680110bba051c033836f1995051e02f81eb04ca3bda06cc6e10f4626d202fc0110166017c7bd40ada0ba10c4025c3db1db5010600881810096010400880b3055e0e2c1f6404b80220604025804080cb113c4c6405f804e369a025c01101663dec157838b0119010652180b3055e1e0c09285dd001a084406180df028e0794032817c80230044020908280230104025805f002202b43538202815b0abc02f8041011608c202fc04b0082003402f856f0a0e02b40a5843901b204d20a5c00d0a0e15bc09440ada0aa00b4713405f8096003428380410096017c157833b001a06040a580ad043504d609a8e3080bf056c1c5805f04370abc094c129164e38c2094cb270269017e82a82af00bd012e020814b0252086c02582348473422c76488f3212908d61c5906921161fbc764404ba0d215b42b7804a8463028c719421b825201041d38202842f35ec0138f4a840703647194129829601040068129040615bc2b6821709e207ac0eb81f302aa092c033834d02ed080e157838b04060e7c10d885704c1085e101821720ce08ec8354217842e086e0148d82842f16a442b908d086a3602101d06120e641d46be83c300ce235a094c14b0082080c2b68217005a04a471442178ada15bc830907320f20df437b8ec28407010415781f586d241da0d2d061132241ea0a5c04120b904d671a823b1c5504a671888571c5d012e845909506aa1f12023c55b04860d9c63e40418082012c023818103d602243b340418082011c0068507023b36cc0128e6c8123396c0128da080df1cbc031cdd9004a34e2025c041067629840068507008e012c13681eb03ae09940f98f011dfe32142d4806e8097011c048804b008200342838579067617642b48047090e1a9c04b404b808e01042bc833b0bb215a40068507012e0f6c3538ef0808f0104006815d008e012c283811d055e07ac55384390ada018a08ec041008e0474006804b0a0e0cec0c08135025215bc056c18704aa1d1c089832b015a212209ac50702b604a609483a5088600a46de41298b5208ec0e5802d1d090476006804b0a0e0cec0ae857914c2085c8f880d503d610e4031c26500c600bc63b4063874a110c031894281ef0eec1de8dba81ab03541d284430052314a06ac3a50886018c067c0291b75018e1b28383005a39ca025c063055e07ac2b6804a80c70cec006915500bd012e0eb81f300960994501405f872e12441c3404b8dc246f40c080cf1369011e020800d0302011c02f801101aa00c402581eb150e133455381d7055a07cc10280f7046e08cc3a08737228a062464481b103ea3c2a025c0310116018a008c3a306762a84008813507d21f2402540d59db609a4514805f0116035411e8d1a819f2a2c4f6405f8082011c006815d00be141c0678439055e07ac7bd81d7019a07cc7798c83029625ca067c00d008e017c28380cf14fa02343898f7b023a21240f9818d0e62456c118823701d6368c0128e5c81d706c437540b5816a3bca067c33b030215e410b808d1ef6212429a821b03d203ac10240b59a6e320c04a8dd680bf3b4c8568cdb04d2)) (q (ReplayFast.packedGroup 6 0xcec006800701be07943c1804f04c20c340e98105096207cc01a85070022177c3008074806b00640068783002206042bc80ad006a0c74512824b02fa0a6c36882a7017e02e41918505059211cc4c78638808f00343d489250dbe454c023872f164e0362023c0b510de0d2a01ac1810022003400c80ad0a0e00d442f916d22b61be40628113046e023c22185f1008e0ab411983a50c0d011e0c0800d002202b43c1885f043a013c13081f3061a187c02340c5801a00443c1803510be00640c080ad0f52451417b804f057603140be81a7031207cc13040c5846e0bdc00685070f52451404786990c82227c0d3816712320622047c00d1e2e1cbc71a802d20f100d600687830302004400c80ad0af20cec0038507109a098406f81f303ca074c452804f0286293c18680fd020a0464258803500eb084c023c00d136a011c3978af1211a06c466a404795e23c2c0d88c8a806b003401a889f0c72059c23982c5064500d62bc86250ca601441f08864803300d40088181021a00642b6816f0302035a00cc2af021a045c3c1800d006a0044023806704aa006410784b7036620ac03a406780ce19e200cc783021a0044062811702aa076c1608303008e003401a812b05f2023c1ea885f031e0062095c5490a9e05ea08bc00d04960cac0be4047821a00d4008853101da011c0a340ed801a061c195800d04aa05fc20283190761011e0c2804712fe42540769096821b0314006810d03d6185c04f856103ae01e4003409f83d6003408a809f0f06286c140410d806a00440c0811701af15bc2b68317090609fc097810d01ae04ac57486f708ca017c4e740d78f52156c8a69245233e035c0c7c6e107b6122c0f78efb120e3c82097c12f028f06cc0189068825f061411c4117801a031401a80110302045c09a812f041e1ea48a2810d0bc209140c38255034e044c0c582a9054e2a4405f84e706a10436107810d03660f6c1cf412f8022031409a800d022e00d40c0812f0bc209140c38255034e044c15482a7152202fc21e81470ab61c243028350825f00440628135001a045c3c1803504ca092c0be81a7054e02fc21e812f028f04ac47a8ae8825f156c384919f025e017c54d890714fa3b0a09ac783016e08f208bc783001a031401a801103020cf4132824b016e05f42bf81a7054e15a405f80b90bbe10f4228850507d6474425880f903b607cc0a340c58022060408b856d018a04d40b7c1eb02db02f42984135818a045c2b6856f006a00440468135036600c410b4135830a063c0518510818b031406ac1eb0c2e0b4c25981d6818b045c006856d0ade00d4008815d018a04d40b6820f0ab6070c07580d5199105b609a80c5022e00d4006856d0ade00440b68369033205bc0758cca82db03542cb812b109e05b206ac6e1091603541c84135822e15bc0088135036600c423b41b39dde074477382a11a690696664906520ce41bc0758862826b045c2b6856f006a004409a418f8f52090c8a681b2830b00c45a88f211e3a3c540c28d42826b04d40c7897f212e098c07685a72125063e3d482150886063a09acb511a1a13cc2218dc7004a3a12071c1e91629031608b8035002208dc125825102e609840ec81f3055a031442f87a90dc2453439b823301c5031621984b10189038e53a83690349031601a8011046e095409a90f911ca419c06280e2826b084c071824316a2078208bc181022e04d40c982e7011905fe3c391790d6608842a0852108b504d608b8035002208dc12a8203026a083c25b86e115e21cdc87e894720d504d612a8011055e04d20b6c371071104d642f822a822f1e0c008800d030205b40be817f034e04d40fb8117041e0754368821a822f00340bf817d044606040fd831d054e02e408b8205040d07de09a800d02da05f40c9801103ee080c153820f017e04342ad843d0c0904d60b68135040600340be817f0022060410882a904372a442b391d484230044006885f042108564f7809307c9081e07c81da83f700340be81a70f06098411483de826b00340b68193006a00442ef81f7016e06042bf884d026907de0b68011047608ba0b6c783006a004411b8255049605b4157826121f207cc472906b1af6419c837818588860a820b6c00d04aa00d40088181055e0054079813590be04d40fb8206826b04d41b4907b043605b20a7c25102e614c2046c08d07da3dea0a3c189030a1cca08bd1d107621c741b0853d07ed03de69880271d1d038e49286c101c6090c578906a81c7051c7654035802200340c0814f015a03dc071856d006a045c100821503f609240aa4117801a15b41e881d703b607ac16082ff120619e201ac14f001a060400880f701c61584003856d0abe15740568117063a099c042808104622a5408280fd09fe00d42dc84df08ea153c4a089a0806b14fc28f803484cf053c07b81810022038c00681170ada02b40ed8231863a157c2ae8231053e0a7405f83230a7e127438c42318abe157448183050cae0c8a08bc00d022e0992071c00d015a064c0be817f0f0608c433c832b02aa22940ed80e30b264762118c783001a05f4118826481ef053c125825102aa03dc0b981d681ef092c0a7825102aa08dc0c08011001a02b413380f710be0abc13d40198032053463e427b84f612dc0868af1005e3dd213dc9250d82156c8cf827b07b6) (q (ReplayFast.packedGroup 6 0x26e3d4914522ba17a404d818c81e7004402440ed900e004404391de81c7236c15f884912660d1205ec3b1152e0eba019c3750761007601980bd08fa007205ed00701c602f46609045205e001481c8033067603b480985d901ee40fc14a854d2092266c0178443026212c40798f4281ef0eec14181dd0a6a0a32076d02f005235cc0178a6501da3d0a07ac02b1e7d03ce3498a3a81db00140048115020202c443340e381da038c817901302ba04ec81c83f3018903b6822904d0602404c071902f067a408c019815d01da15cc14a854d20921a5442d8879207235cc2ed831f038221347a1835f00560162076c9a3207d03ae81b82431d75038e8119013208a1fd4660403382ba011480380e302ba01140758a0f205a0574022803301d7038c0ae804501d6007c81740eb82ba0114825815d008a404c75e902308d60f5c66040e382ba0114803815d008a02f6809815d008a038c82280bd1982001481c835d066608dc81f83111c3e00940158d7306a60eca072ca190fb5038e05e815d008a408c80980931981036e79e80d9819a3ada05ec15d008a401c0ae8045017a0c0406bc13b207102f60ae8045017a404c06ac301036e03167a180cd1d7902f60ae804502ba0c041878f43004e35ca05cc00906023af48098507019a10e47a140b7804a387a05ac0ad1bd200946a340ad804e214a054c1ad06fe202455d8723076a1b7c24b40a5822a136408540a3822a0024061409f80ee02844dd80fe812f0ebc1d884bf07d5025682c905f0222331a047c2af0ada02f2038c2bf11b613744248a77086608040724047805a174201ec55f055d006e0d08d9c80332a542a8812711c10046008804700e6011c82e8019001a01c402380050022006c2b6803d011e069200dc18100320cfc006801b008e00140038011012a41ac837906701be0abc0ee80a51af502560c08019001a006c0238011067e001c2ad8095212241dc3fa8cd2812b0d9c06f82af19aa335c66881dd014a3122047c55f06de1ea42ad8ccf229a491449c40478032001400880470122023c02040918d3e43ea047c85f00ce23bc1b381f080cf06fc788404780e2019c0088047001a0f6c2ad803d0ada0064002808f1dca03ac640408f8ab649143d4914d0abe006449c836f0295006e0cd801a80cf00343978edb055e156c922800d0e5e023c0388019000a019c1b68ee5190202a469a406780320034397855b248a1b848de800500ce092c08b817d034e0a9c4be80bf01ea10f418f834b13de21bc237408f8dc21cdc3c18071016e0554047819305e21c32047c0b700e2019e00686e10e6e1e0c0aa808f00ce08dc542408f8f06099203ac00505f501c600c8181001a01be002833f23a901962278245030e041c03285d702d60b8c535404b805a0e8200cc01900964172031c23702e6060a025c0190022011e0258041918e430200cc01903d6011c008818100e20abc00cc01900221aac031806f001a15b428380190ab6491402080750121018e006806f0a0e004400c86ab0032011c0478ccd00c6024c831408f801a00642ad872f248a3c047718d39112e3212037c0470032025a031d071005e3d32023c00d008e07ac55380d5022a0b4c04f803d22f202e425480da808f00440068019008e141c03786ab0ada1b843778063199a35fc716809520fd018e1ed806280df003402385070032004400686ab00de35fc0128e2c808f006400886ab011e011c2b680190ab64914020809187b634e40148ef0807b05cc125803c811f0044023856d00321aac2ad9245008201d61ed815b21c1011e00c80110d5600640068075026a011c0c0855b248a023c0be8113054e02fc21e89ef069620f488083bb223d023e3c1824b04c901d6023801904da0242023c78300320034008818101e60054132813504961aac0be8313008e0a9c05f843d13de0a8441e911e808f313c0498d94806b31a40498e4c8033006400685070022060401a81eb01aa011c038c56d02d9011e1578035803200440c08035008e003428381a3082607940b98067063a0b048ca4047803200342838011008e01c42cb802d018901c60238019001a00d42b78507025200d437086ef008e0064006856d0ade141c1ed8071016a110c19740478032003428380110426006400680350ada15bc2af855d0a0e00440c086e10ab6011c18e832d049608140ed808f00ea028c05680d718c203ac71740d7804a1e9c6c340ad9d8e3b2c21a8d308147023c182829d017e02e41918505059211cc18540758b0a112c03a408f85561b3c19140478ab6491437091bd01c615bc008826103e6063412c804700be110c1454075806209ac78c40478ada15bc2af855d068622940e74035803200342838035011a00d408b87830032003428380110302068c03380ed046e011c01880a3042638d468c84351c61011e07b82130dc21cdc0fc82331bca0ac46e54035803200342838011006a02b403a80b7049605f40d382a7017e10f4023859715d2035c0478b2120e9035e2d480c5804a09f2047c26903161ccc398919f072a36fc0128e7a80e324948a98071011d02b600c833b001a001c283818101be079403a831d049608140be81db054e02fc05c850501f20ec438e836080eb006400687830a0e004413081f300ea061c0d38189228a084c3d4408f9a7a00946ee40758032) (ReplayFast.packedGroup 6 0x105c38f83390ffe0ca431c809503160e3c4ab408980b6027c38f808303ce071c0f684af037e013402a8115068203fc15d814100ee013c4f085b901ba28f440e881b103e205c411863914f6022430a80ce814b299404f805b0106079c0e381ed03ba12bc0df804d00aa045400480a5068203fc15d8141009e0a8c06e8a2b017a0e34028850100ae01dc4f085650ac220642d0871e817b050423f80a100ae1abc20c85a50b721c7c31c81350e5602bc04a8959025229ea057c1611d4502960268055022a002405284170671029604181ed14d6027c02d81e7038e12bc0df804d00aa045407080af095213e412e84df0a8214941e5838d044e169438f894f11b225bc4a9896b122a0b2c27b80c88107013408a8009010502563a89003012a414a04fc04d022a00240f5808385a603f41e5806f8a8e140419c405b822a002402280f1039a07ac3d9404d822a016c026834101fe47441818954809b016c269804d01f605240ed404d952a0aec210805b159201bc0eb81dd03d6079c142804d009e005419080dd0aa208dc05e406f952a016c0e9861709660b4a02dc1b71592015408a8009123e016c2a2806f152a28bc03c921a80df020434381da80ab0454004895f00aa1364052805b81fe020c8e84055801204544af805b089a1124037809f00ae0ed402a81dd001e113c21e800503d604c409a872b000a05fc0e880491f8d0746404816505ca331a0e7c2d301fa0f2a037c00900de0024026805b0892113408a810100a207ac07ec61708360b4a02dc009039e016c07e81150185073e08a81eb0d5200f416988150c55072e515872d0aa1028e26f886880b728ac0e282a3067e2784051805b23d60b5416d41c3806e412207ec05b022a28ac18d82d501f906fe08a88fd04f20a7414c8550806f00dc21d409b806e026a0d9c0370a9503ae01b80ea812b00dc04a41b1806e1292049c037012506ae01b81ca834f00dc1f841a5806e0a1a0d0c037070904de01b8136833b00dc184419b806e0dba0ccc0370b69065e01b89ee831f00dc551418d806e278a0c4c03706d5061601b89d0830700dc5784099806e02620bfc0370ef905f601b85e882f700dc8cd416f806e1f1a0b6c03722d905ae01b915c82cf00dc8c1415b806e090a0a6c0370299054601b86f48297090401b835c828f090405e4143806e48ea09ec03722c904d601b86e081fb040c4a680fc82630074097c0491f5504ae01b87f6825300dc384410f806e26d2044c26b14fa09a404484b51e41033e19f833b13ba3b3205cc0b9002600d4026856f0aba033c0068908819f004c50482c3095a086205cc04d0ade39fc2b680b9006e39ac71f8e4d18d21fd42ad83671cb502e601b855b238202e471d8e4118c6374c1c08334817300dc2ad9245017100d601a80cf11f60132067c037009a15bc73f856d0ab6491405c8e3b1c8e033c63140b988861d6c3e180b8806b00dc026856d1cd631a471f8e69094a043c1dd8e5b14da004c01a41278a9e172c16340cf806e15b40674125806e48f208bc1bb155605e2089c0370f51033e06785ea81f300dc49240e3806e156a056cd110052375a035c03709e90196032806b1cfd027606a8df680d700dc49287bf22a6004470f8005013a1a540568e3b18ca0eec1b2892f0b820ddc72785c900d5027604e80051cb231d43fa8e4881af00dc4d140d5902200dc0a840cf86fe0e047204065813a0192062c03707b502f601b8790817706ac12f88d0817300dc6328e3b07e2393a04ec005013a38ec04e80051ca2001409d809d1c9616bc21e899906b502b6721819718dd027672180370bba0dbc6374091806e0ea2033c2af0089010680e8a55204900de04e804101c600dc033407387a602f201bc037008a044c0204067806e0114020809d020a06ec192813b00ce15242a78125001a092c0c382b280cf010404e8067075e474426283d280cf00dc022809d067a45d401b8067008202740098072811719c40824073917210ca033c037008a010404e8105063a1b940ff800f055e21242cd83b9081100de03380372025019e04e804100ce00dc19e809100e6022c8ba874d0189022e01b80f9008101ce01b809d0082019c0488073204602e404580c4812300dc8034073806e0274020806701760b747a1802b015a03547094067808200dc06b809c808300dc18080450082019c0398213001628740484073819e0272033c09d006e0c04022807301760d9c3a28067042607ac157800b14da075c03180e7832205da033c06701ce00dc180804501db1b942f9406780ce0114015802708d2095c37282ae819f12540484067860200de04e80bb019e23fc0768067000a004404e80370121019e008809d006e1aac008809d006e0104039803100cd03b6008803706ce0102067c01104b6027608b80ed10be04f404e86d50dca178c15e82ee813b027408b885f005600947bd88b30499027642f80cf0a6a00bc04e40cf822e16a40f580ce822f03b4022813c81db217c008808701da3f92086c0491fb902ee05d81f081cf039c7d040bb821a011405d810d022704140dd811183d629a205dc19d021a0444071810500021ed4007801302760c9421984c50176092c22a84a90cf10446488819c820b0734082410d833a3304085c011006d04160ab82b90d0103e67d98087003903de19f85731635)))) (q (q (ReplayFast.packedGroup 6 0x77402b84cf000a025c042812f03b60ab409a844900121cac39b8165046e1b3c305904922c6401a031c00d003600dc03081dd0276002482683b500a6030c82480692089018601d84cf0276075c030882f0a61018603c84b300fd010e29e854109a628b201bc00d003640e200ec5d7088e183425084368037007400d806700c6010c030847b05d200da030c075013a394a021c04500c201d40214063803a438467d8093216900de02281cd067a01c200dc04511f6011401b87f30ada438485a80d7012633da006c00d008a006c04c81350e6e01bc536800b03d60204031905c80df108c022801b013215b400e808f0aba00dc372856f0abe10cc25884d3098e2974039854f1282268485281a1219501060dd857700dd006e020803b008a010404c808f00fa007421984b109a6131c52e80730a9e108c022856f0ada157c2ae8941134200d4071919f030610b4012801a813301142f9804080fb011419e800f22e9010602281cd067a00dc033804100e3003c3e685c503fe05a417e859b08120f8c05340418846011401b8067003a022c038401d91f60112006d007013200740ae800d00fa408402080da8133056c75e407d803a0574006807c803b0074006812e80fb01f480440578076015a04ac1570089023e353803681130fa40558aa109620ed4092816d06ee465c072400da0260224283800d20260224047902f0a0e00240148d5a811f02246528aa106220ed40d88fae81130a1404481eb047e387a044c2851c3e0224016902e811309140e140839fa2004480e403f8b0603e200fc011007e3ccc2bc801e80ef02b4012802d1a6d010e01b82af008501c6219840f075e042427d8272806f01c4372803700ee020c09d8105011223ec09140898aba38ec05c80131555020e03b803700e21b940a780831c76001405c4083806e01dc04180050245020e038803700ee020c47d8f5a810701c401b80770106022447d9052811315bc47d90e121561b5c853408391f6428a03bc0710dca00dc14980768103039c0eb407781aa37b201bc0710dca15b42af803700ee020c04080d51be502060cd802b193101de0388037000a1b9424c8f72806f01dc2b7856d02ba244c01b908d1f1e03344b2403780ee00dc489407781ae020403b80710ade022447d906a811301c42b786e51cfe0094038856f046a004c5368dc0810300dc03bd0e100e21b940098a6d023901c60088077010202240388f3d203a004475e80cd200901c60478089010200442b7904906fa038c9228139088603ac038805711da35ba047c089010200442b790490ada40d479f808f00e2410a047c4b90305022603b8081002215b42af8089203e066c65e408980ee020400890230107157c1be80e3026e470439a8138810300448088f3b0ade41242af816d0e36020409d901920060ac42fb84b100ae0ec438e88bf07a5020603b80110102402203bc0830aba27c40388076810700442ae89f1016901de0f581a280e300442b790490ada157409d807113e2387c03b89372072110c0d380f480ef00448094071802204ec03880770103403403ec15b1d6901de008856d0ade412409d807101ae00dc81a40719e7a401480480d92039015e04781eb0a61013602b8178808300ec6b583c3084601c4814800d009a072403b83b1096201043a78255087a05c405f4077807601c4814804d03d201f438e807706c2074c08c86b304c2092c8bc407d807600346b583c3084612c426380410e9e0f4c12a8187087a153c16280be80ef1c74081811906c1013619e81d903ae0ab481080770ade41242218695013212c48e8804d22ea35ac04280b680ef0cf406f917480df298c2ce405b999241b4138818e80af08dc02ac13d046500ee0268055022a002401d81c50aa2016c21c884909e20afc0aa8341152a093c264807d08aa015c2a783ca80b700ec2a88237038a10f4026805500b6299403b850100de0b4a03bc04d039e013401d81c500b629942a88237087a0154037c1dd03d604d40b6872b232e0594057405b807607140268055022a00244308101014500ee0268055022a002401d8439020202c4434403b94ca027c02d808303ce12bc0df805501c201bc3328849057e12f41a08a950546037425884c9010228ac3ff81cb13c210f42f085d50aca18ec03b838f010e05ec01d4077905a2094123882880df020c0f681e7009a015408a800900de10f451583390546105c02782bb068101be0448a65013e016c04181e7038e07740268055022a002403784b1082e0ce427c84df0a820f2c02b8095026a05b43959197015e065c0b0846102f640d467b80a921b901be0448a65013e016c04181e7038e07b40ee84af009a015408a8009068203fc15d81d30282013c15180dd145604b40378317014a015c050807700a227842298401026a05b43959197015e05940cb81610726118412088bd074a448a057c03b0956290408640a5876a05fa037ca650012029402b806f0d5e014420c85a4814b29940508077071a27842b285610b410226532809f00b6020c0f381c703da12bc0268115001202941da80570142022404a834101fe0aec03b804f13c203742b28561071a168204ac4af00aa105c1c6822d0b4902260048115014a0ed402b80a100aa299404f805b0106079c0e381dd095e06fc026871f026a1cac8de80af0112) (ReplayFast.packedGroup 6 0x1c0ee8161035e0a440178cf0800f017400381d8802b001407c91690002021c01d8009002a005c060843d0d6605fc1da8032802f000404382370b210056002803b023e048429880530065004e0098005000203147814013802e003400a80130002009467880c50112316200bc0150002005c01380e3004a004c8cf91c100320d5c1ac816f085a0dec1bc850f0882038c3818c8315122a3413481850f32034200cc465002e004c641401780020cf4062885b119a2d446468c87052a322a00ac001018a3102009c02918a1003e0098003001e00340008011050a299400080110052359a009c013001e0034000801100060a1400b8aa106220ed40d88014802f000400880031fc900567df80311d55004e0018005001e00340008011050a29946b1801300523f7a009c005001e00340008011050a11147de81ab1fdd003e000801100920534089837f0002003c0098143068e13bc1fd81ad229a1b7c8a2835701d2008c01088330316122428a80c70416005401c82b6802b001458c401386fe065a007c37f032e000400d81ad088210fc21e837f0256038c09a8125029a00fc22f86ed0e5646f41da83d507f601b41ce8237004600840b083af01a600e40a985cd15790036002800103020034007803b069e00040088f2900063252007c00f002600540018cc8802b00040088fba801b020c001800c8027004c0028001018a3b8a009c013000200446af8029052e3f3a007ccd9000200440018fc6801b0014673400785b214c2002c01d000a000c64440058002006400e8199084600440038397005e087c00a800d000a003c0a88029007636744828d96801f007400b8001003204a40af8199084600440038397005e087c00a800d010e0014007906e8033108c0008011000e0e5c017821f01f245a400a800d003a021c002826920de00640b081af001f4194482906720d61d2c00740198002005c00e81dd02be28dc0874017800203e48b4816d0df200540068613003a021c00280bb02c605940d781a9002e09a4137906f174a2e84832890520ce41ac0ef86950eba0b442f684930c91005e07c9169003a05940ee80010a1a044a00ac015001a176c0008007072e0044211802f043e005c0cd80290076312200bc015003a000c6634015818a0002006c01d0002003484b8271031e334a006c00d000e00b40008269002a11ac0898129034a1bfc36180cb013500560008269084600440038397005e087c014801d022605f40c781850dfe08dc156801918a9003621180010022001c1cb802f043e00a4002800d002a00ec6cf4015800209a42118011000e0e5c017821f00520074002811302fa063c0b386ff046e0ab400c8c4a801b0074000800500b5001e0008011002a0124003800b8006334a003c007000600040628c7e800f00d40008015026600ac003800b001a052c64f400d800204cc09a872b004e06cc629400b82264534350887b09b20f541da835902fe115c4904007806a005c26c802b002a0004466813301c60314922800b001a20fc003856b190d00ae01a802b002e136426580010216005433d800908ae044c8a6835907aa0ebc1e381590946199c1298532805704d439b802b04820ff40a3402b807600dc01a8001018a042c008803d038203dc1af805900563a7201ec0011e3e3c4c02f81951d3900de00a803500020314466814b1e1500d6000801d006a41dc0a580c51df100d62eb8015003a42bc000819d06ee00d404380050cf6113c48281070a3e12142a382b50cb20b8201ac015215e175c048819b19dd007600a801b81e6000200ac0010022001421180151f76031413a4015800a004e0018cea801f00ec6bd400d8002042c008841f0a61002e000810b0022060417540078002042c2eb801d012e0ed45238acb0695000e0358001802a011400a800d039a000400d80030dca004c04a808d03d6002c03d400380020054006800f03d6002c2038193000608dc3e6800703221c341568055008e3dec0158e2a801f0054000800d011a003c07791748037000400a800d020a0c740dd8013080e023400785c503fe10241128541082a0512009c0150376000400686e502220232000c015001a00040598105057e14d42f18a87006a006c2b0817502e6001c05c8077002600b401284911b26368c0c68da0803700540458001802a07340008577037a006c0f48035009e07f40cf8277030e00d42b681bd0aee0bb40da8127044d00d62b6804114c606d4163401b802a00042b6804b05dd000600a81cd001a00dc2e280430002004c00d803d0f66046c025804f0372286c0bb855d046e0a9414c81d9060a0ab40268135005a1cdc01a823300ca38c2026c1350e6e08cc53a906119960624839404b83fa29fa00dc015006e171400d4043802a00dc2e2800d00861574157885903b207d40dd82ad0099010e00a80370b8a00340218325022e04fc2b0825903b22784156816b03e9010e00a8859006f005407681eb0037003402582091cc1005600d8015001a0a34817401b801a00a48174015807635ca006c037002a003426c887b00861c741e9854700a10036006801b2026038c01b8005001a006c02b8f3d06ce324202bc015006e0014006801b004e408c1b38c4680a300140e0837300a1005601b84cf000a003400d8015006e018c1d7813b001a006c03081ed0d7a)) (q (ReplayFast.packedGroup 2 0xe0018005000200447e64003801600040d5800500063392003c00319c200160078cd3000200440078007050a01240068507001231140028029195500160028001002232b40188c78800f004c00480010026005401d8007024a33c4008802f003e078c3e74007802600ec0008087002a03e48b48011076a) (q (ReplayFast.packedGroup 1 0x42c16784ba801300bc001c0090002000c0028ce10cee3b6a004c00520b9000e000801100060014793800100220014142803b003600342bc89f10419) (ReplayFast.packedGroup 0 0x3000e0014000801100123f22001c0010022001c142800301c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32910 : (runProg 6 (evenMask 217) (s32910,get4 s32910 0) p32910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h51 h55 h57 h68 h69 h73 h74 h75 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s32910 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R (R Z7563 u55 55) u119 119),(R u65 Z19 65)⟩,⟨(R u85 Z1188 85),Z5733,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2039 48),Z6624,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2989,Z7086,Z2989,Z2989⟩⟩,⟨⟨Z343,Z4903,(R (R Z7713 u89 89) u118 118),Z343⟩,⟨(R Z1411 u75 75),(R (R Z5990 u68 68) u98 98),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2238 u75 75),(R (R Z6770 u68 68) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3131 u57 57),(R (R Z7168 u55 55) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z5156,Z7797,(R Z668 u69 69)⟩,⟨(R u96 Z1600 96),(R Z6238 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),(R (R Z6869 u68 68) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3427,(R (R Z7378 u75 75) u118 118),Z3427,Z3427⟩⟩,⟨⟨Z936,Z5414,Z936,Z936⟩,⟨Z1828,Z6414,Z1828,Z1828⟩,⟨Z2628,(R Z6986 u89 89),Z2628,Z2628⟩,⟨Z3677,(R Z7469 u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4308,(R Z7600 u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z5784,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),(R (R (R Z6674 u55 55) u118 118) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7104,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z383,Z4946,(R Z7734 u98 98),Z383⟩,⟨(R u96 Z1450 96),(R Z6024 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),(R Z6791 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,(R Z7306 u75 75),Z3182,Z3182⟩⟩,⟨⟨(R u74 Z715 74),Z5252,(R (R Z7819 u55 55) u119 119),(R u74 Z715 74)⟩,⟨(R u96 Z1646 96),(R (R Z6274 u75 75) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),Z6895,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3488,(R Z7397 u75 75),Z3488,Z3488⟩⟩,⟨⟨(R Z985 u81 81),Z5543,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u5 Z1880 5),(R Z6497 u89 89),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2678,Z7009,Z2678,Z2678⟩,⟨Z3762,(R (R Z7485 u55 55) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z263,Z4756,Z7620,Z263⟩,⟨Z1316,Z5827,Z1316,Z1316⟩,⟨Z2141,(R (R Z6715 u68 68) u75 75),Z2141,Z2141⟩,⟨Z3052,(R Z7131 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5060,(R (R (R (R Z7759 u55 55) u98 98) u118 118) u119 119),(R u74 (R Z510 u73 73) 74)⟩,⟨(R Z1515 u89 89),(R Z6084 u118 118),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2327,(R (R (R Z6814 u55 55) u68 68) u119 119),Z2327,Z2327⟩,⟨Z3264,(R Z7331 u75 75),Z3264,Z3264⟩⟩,⟨⟨Z765,Z5305,(R (R Z7850 u55 55) u119 119),Z765⟩,⟨Z1723,Z6314,Z1723,Z1723⟩,⟨(R u112 Z2474 112),(R Z6929 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3555,(R Z7418 u118 118),Z3555,Z3555⟩⟩,⟨⟨Z1024,Z5617,Z1024,Z1024⟩,⟨Z1941,(R Z6532 u89 89),Z1941,Z1941⟩,⟨(R Z2755 u50 50),(R (R Z7031 u55 55) u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3811,(R (R Z7517 u89 89) u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z300,Z4840,(R Z7697 u89 89),Z300⟩,⟨Z1369,Z5869,Z1369,Z1369⟩,⟨Z2202,(R (R Z6737 u68 68) u89 89),Z2202,Z2202⟩,⟨Z3103,(R (R Z7148 u55 55) u119 119),Z3103,Z3103⟩⟩,⟨⟨Z618,Z5104,(R (R Z7778 u55 55) u119 119),Z618⟩,⟨(R u96 Z1558 96),Z6138,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2343,(R (R (R (R Z6844 u55 55) u68 68) u98 98) u119 119),Z2343,Z2343⟩,⟨Z3333,(R Z7362 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5368,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1799,Z6366,Z1799,Z1799⟩,⟨(R u113 Z2509 113),Z6951,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3618,(R (R Z7448 u98 98) u118 118),Z3618,Z3618⟩⟩,⟨⟨Z1114,Z5686,Z1114,Z1114⟩,⟨Z2004,Z6576,Z2004,Z2004⟩,⟨Z2946,(R Z7065 u75 75),Z2946,Z2946⟩,⟨Z3854,Z7540,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3881,(R Z7588 u98 98),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u32 Z1206 32),Z5743,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),(R (R Z6640 u55 55) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2994,(R Z7090 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R Z347 u69 69),Z4915,(R (R Z7718 u89 89) u118 118),(R Z347 u69 69)⟩,⟨(R u32 Z1419 32),(R Z5997 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),(R (R (R (R Z6775 u55 55) u68 68) u75 75) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3152 u117 117),Z7172,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z679,Z5184,Z7805,Z679⟩,⟨(R u96 Z1604 96),(R (R Z6252 u75 75) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),(R (R Z6875 u68 68) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3433,(R (R (R Z7384 u55 55) u75 75) u119 119),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5453,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1852,Z6424,Z1852,Z1852⟩,⟨Z2648,(R Z6993 u98 98),Z2648,Z2648⟩,⟨Z3703,Z7473,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4492,Z7604,(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1244 96),Z5801,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6684 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R Z7119 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R u74 Z496 74),Z4996,(R Z7739 u98 98),(R u74 Z496 74)⟩,⟨(R u96 Z1457 96),Z6042,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),(R Z6797 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3208 u118 118),(R Z7313 u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z735,Z5263,(R (R Z7827 u55 55) u119 119),Z735⟩,⟨(R u96 Z1650 96),(R Z6284 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),Z6899,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3495,Z7402,Z3495,Z3495⟩⟩,⟨⟨Z990,Z5560,Z990,Z990⟩,⟨(R u5 Z1891 5),(R Z6506 u89 89),(R u5 Z1891 5),(R u5 Z1891 5)⟩,⟨(R u49 Z2687 49),Z7013,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3767,(R Z7491 u98 98),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z288,Z4768,(R (R Z7627 u55 55) u119 119),Z288⟩,⟨(R Z1333 u10 10),Z5837,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2166 74),(R (R Z6720 u68 68) u89 89),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3077,(R Z7136 u98 98),Z3077,Z3077⟩⟩,⟨⟨Z531,Z5067,(R (R (R Z7763 u55 55) u98 98) u119 119),Z531⟩,⟨(R u32 Z1530 32),Z6092,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2331,(R (R Z6830 u68 68) u89 89),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z775 u75 75),Z5330,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6326,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R Z6935 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3563,(R (R Z7434 u89 89) u98 98),Z3563,Z3563⟩⟩,⟨⟨Z1037,Z5624,Z1037,Z1037⟩,⟨Z1959,(R Z6544 u98 98),Z1959,Z1959⟩,⟨Z2840,Z7036,Z2840,Z2840⟩,⟨Z3827,(R Z7523 u98 98),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z308,Z4845,(R (R (R Z7701 u55 55) u89 89) u119 119),Z308⟩,⟨Z1374,Z5930,Z1374,Z1374⟩,⟨Z2207,(R Z6741 u68 68),Z2207,Z2207⟩,⟨Z3108,Z7152,Z3108,Z3108⟩⟩,⟨⟨(R u5 Z626 5),Z5133,(R Z7782 u118 118),(R u5 Z626 5)⟩,⟨Z1572,Z6148,Z1572,Z1572⟩,⟨Z2347,(R Z6850 u68 68),Z2347,Z2347⟩,⟨Z3351,(R (R (R Z7366 u55 55) u75 75) u119 119),Z3351,Z3351⟩⟩,⟨⟨Z921,Z5381,Z921,Z921⟩,⟨Z1809,Z6380,Z1809,Z1809⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6957,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3633,(R Z7452 u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u85 Z1126 85),Z5695,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2016,(R Z6584 u118 118),Z2016,Z2016⟩,⟨Z2965,Z7069,Z2965,Z2965⟩,⟨Z3858,Z7544,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4124,(R (R Z7592 u98 98) u118 118),(R u65 Z127 65)⟩,⟨(R u32 Z1215 32),Z5757,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),(R Z6656 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2998,Z7094,Z2998,Z2998⟩⟩,⟨⟨(R Z352 u69 69),Z4926,(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),(R Z352 u69 69)⟩,⟨(R u32 Z1426 32),(R Z6004 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),(R Z6780 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3157 u117 117),(R (R Z7297 u75 75) u98 98),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z695,Z5196,(R Z7809 u118 118),Z695⟩,⟨(R u96 Z1608 96),(R Z6260 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),(R Z6885 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3451,(R (R (R (R Z7388 u55 55) u75 75) u118 118) u119 119),Z3451,Z3451⟩⟩,⟨⟨Z968,Z5480,Z968,Z968⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z6434 u55 55) u119 119),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2664,(R Z6999 u98 98),Z2664,Z2664⟩,⟨Z3710,Z7477,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),Z4584,Z7609,(R (R u5 Z218 5) u21 21)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5812,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2121,(R (R Z6692 u55 55) u119 119),Z2121,Z2121⟩,⟨Z3042,(R (R Z7123 u89 89) u118 118),Z3042,Z3042⟩⟩,⟨⟨(R u74 Z502 74),Z5020,(R Z7745 u98 98),(R u74 Z502 74)⟩,⟨Z1485,Z6050,Z1485,Z1485⟩,⟨Z2295,(R (R (R Z6802 u55 55) u68 68) u119 119),Z2295,Z2295⟩,⟨(R Z3233 u55 55),(R Z7317 u75 75),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z739,Z5269,(R Z7834 u118 118),Z739⟩,⟨(R u96 Z1654 96),(R Z6292 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R (R Z6921 u75 75) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3503,(R Z7406 u118 118),Z3503,Z3503⟩⟩,⟨⟨Z999,Z5576,Z999,Z999⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z6514 u89 89) u118 118),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2737,(R Z7017 u118 118),Z2737,Z2737⟩,⟨Z3774,(R Z7496 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z292,Z4776,Z7632,Z292⟩,⟨(R u74 Z1350 74),Z5854,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2178 74),(R (R (R Z6727 u55 55) u68 68) u119 119),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3082,(R Z7140 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5071,Z7770,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z6110,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,(R (R (R Z6834 u68 68) u89 89) u118 118),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7353 u75 75) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5353,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6336 u55 55) u119 119),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z6940,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3589,(R (R Z7439 u89 89) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R Z1041 u68 68),Z5668,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R (R Z6554 u55 55) u98 98) u119 119),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R Z2892 u118 118),(R (R Z7057 u75 75) u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3831,Z7532,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u5 Z315 5),Z4854,(R Z7705 u89 89),(R u5 Z315 5)⟩,⟨Z1380,(R Z5956 u68 68),Z1380,Z1380⟩,⟨Z2218,(R Z6745 u68 68),Z2218,Z2218⟩,⟨Z3115,(R (R Z7159 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨(R u5 Z633 5),Z5143,(R (R (R Z7787 u55 55) u118 118) u119 119),(R u5 Z633 5)⟩,⟨(R u32 Z1576 32),(R (R Z6155 u55 55) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z6859 u55 55) u68 68) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3361,(R Z7370 u75 75),Z3361,Z3361⟩⟩,⟨⟨Z925,Z5389,Z925,Z925⟩,⟨Z1814,(R (R Z6388 u55 55) u119 119),Z1814,Z1814⟩,⟨(R (R Z2574 u98 98) u118 118),Z6965,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3641,(R Z7456 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R Z1147 u118 118),Z5704,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2025,Z6596,Z2025,Z2025⟩,⟨(R (R Z2971 u50 50) u57 57),Z7075,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3863,Z7551,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4280,(R Z7596 u98 98),Z159⟩,⟨(R u32 Z1221 32),Z5765,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),Z6664,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3009,Z7100,Z3009,Z3009⟩⟩,⟨⟨Z377,Z4932,(R (R (R Z7729 u55 55) u89 89) u119 119),Z377⟩,⟨(R u96 Z1440 96),(R (R (R Z6014 u55 55) u68 68) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),(R Z6787 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3175,(R (R Z7302 u75 75) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u74 Z704 74),Z5225,Z7815,(R u74 Z704 74)⟩,⟨(R u32 Z1642 32),(R Z6267 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),(R Z6890 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3456,(R (R (R Z7393 u55 55) u75 75) u119 119),Z3456,Z3456⟩⟩,⟨⟨Z979,Z5524,Z979,Z979⟩,⟨Z1873,Z6444,Z1873,Z1873⟩,⟨Z2674,(R Z7004 u118 118),Z2674,Z2674⟩,⟨Z3758,(R Z7481 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z4734,(R (R Z7614 u55 55) u119 119),(R u5 Z251 5)⟩,⟨Z1309,Z5816,Z1309,Z1309⟩,⟨(R Z2134 u73 73),(R (R Z6700 u55 55) u119 119),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3048,(R Z7127 u89 89),Z3048,Z3048⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5046,(R (R Z7754 u98 98) u118 118),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u85 Z1501 85),Z6066,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2314,(R Z6810 u68 68),Z2314,Z2314⟩,⟨Z3250,(R Z7325 u75 75),Z3250,Z3250⟩⟩,⟨⟨Z743,Z5289,(R (R (R Z7844 u55 55) u118 118) u119 119),Z743⟩,⟨(R u96 Z1658 96),Z6298,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2467 48),(R Z6925 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3530,Z7410,Z3530,Z3530⟩⟩,⟨⟨Z1016,Z5586,Z1016,Z1016⟩,⟨Z1929,(R Z6524 u89 89),Z1929,Z1929⟩,⟨Z2748,Z7025,Z2748,Z2748⟩,⟨Z3799,(R (R Z7512 u89 89) u98 98),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4793,(R (R Z7691 u89 89) u98 98),(R Z296 u69 69)⟩,⟨Z1360,Z5859,Z1360,Z1360⟩,⟨Z2191,(R (R Z6732 u68 68) u75 75),Z2191,Z2191⟩,⟨Z3092,Z7144,Z3092,Z3092⟩⟩,⟨⟨Z590,Z5079,Z7774,Z590⟩,⟨(R u96 Z1548 96),(R Z6128 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,(R (R Z6839 u68 68) u98 98),Z2339,Z2339⟩,⟨Z3324,(R (R (R Z7357 u75 75) u98 98) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5358,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6347,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),Z6944,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3614,(R Z7443 u89 89),Z3614,Z3614⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5679,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1984,(R Z6562 u98 98),Z1984,Z1984⟩,⟨(R u113 Z2930 113),(R Z7061 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3847,Z7536,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z332,Z4877,(R Z7709 u89 89),Z332⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R Z5968 u68 68) u75 75),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2229,(R (R Z6765 u68 68) u75 75),Z2229,Z2229⟩,⟨Z3125,(R Z7164 u118 118),Z3125,Z3125⟩⟩,⟨⟨Z654,Z5147,(R (R Z7792 u55 55) u119 119),Z654⟩,⟨(R u32 Z1580 32),Z6162,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),(R (R Z6864 u68 68) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3394,(R Z7374 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R Z931 u81 81),Z5401,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1819,(R Z6406 u89 89),Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z6970,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3649,Z7460,Z3649,Z3649⟩⟩,⟨⟨(R u85 Z1175 85),Z5712,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2029 u119 119),(R Z6612 u118 118),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2985,Z7079,Z2985,Z2985⟩,⟨Z3869,(R (R (R Z7557 u55 55) u118 118) u119 119),Z3869,Z3869⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R (R Z7578 u89 89) u98 98),(R u65 Z23 65)⟩,⟨Z1191,Z5738,Z1191,Z1191⟩,⟨(R u48 Z2041 48),Z6632,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2990,Z7087,Z2990,Z2990⟩⟩,⟨⟨Z344,Z4904,(R (R (R Z7714 u55 55) u89 89) u119 119),Z344⟩,⟨(R (R Z1412 u75 75) u89 89),(R (R Z5992 u68 68) u98 98),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2239 u75 75),(R (R Z6771 u68 68) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3141,(R (R Z7169 u55 55) u119 119),Z3141,Z3141⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5164,(R (R Z7799 u55 55) u119 119),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),(R Z6242 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z6870 u55 55) u68 68) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3428,(R (R (R Z7379 u55 55) u75 75) u119 119),Z3428,Z3428⟩⟩,⟨⟨Z941,Z5415,Z941,Z941⟩,⟨Z1834,Z6416,Z1834,Z1834⟩,⟨Z2645,(R (R Z6987 u89 89) u118 118),Z2645,Z2645⟩,⟨Z3697,(R (R Z7470 u55 55) u119 119),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4312,(R (R Z7601 u55 55) u119 119),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),Z5785,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,(R (R (R Z6676 u55 55) u118 118) u119 119),Z2083,Z2083⟩,⟨Z3026,Z7105,Z3026,Z3026⟩⟩,⟨⟨Z403,Z4951,(R (R Z7736 u98 98) u118 118),Z403⟩,⟨(R u96 Z1451 96),(R Z6026 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),(R Z6792 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,(R (R Z7310 u75 75) u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z716 74),Z5255,Z7820,(R u74 Z716 74)⟩,⟨(R u96 Z1647 96),(R (R Z6276 u75 75) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R Z6896 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3489,Z7398,Z3489,Z3489⟩⟩,⟨⟨(R Z986 u81 81),Z5547,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u5 Z1881 5),(R Z6498 u89 89),(R u5 Z1881 5),(R u5 Z1881 5)⟩,⟨Z2679,Z7010,Z2679,Z2679⟩,⟨Z3763,Z7486,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4757,Z7622,(R Z273 u2 2)⟩,⟨Z1322,Z5832,Z1322,Z1322⟩,⟨Z2144,(R Z6716 u68 68),Z2144,Z2144⟩,⟨Z3054,(R (R (R Z7133 u55 55) u98 98) u119 119),Z3054,Z3054⟩⟩,⟨⟨Z518,Z5061,(R (R Z7760 u98 98) u118 118),Z518⟩,⟨(R u32 Z1520 32),(R (R Z6086 u55 55) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2328,(R Z6815 u68 68),Z2328,Z2328⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7345 u75 75) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z766,Z5306,(R (R Z7851 u55 55) u119 119),Z766⟩,⟨(R (R Z1733 u33 33) u50 50),Z6318,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z6930 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3559,(R (R Z7419 u55 55) u119 119),Z3559,Z3559⟩⟩,⟨⟨Z1028,Z5621,Z1028,Z1028⟩,⟨Z1943,(R Z6534 u98 98),Z1943,Z1943⟩,⟨(R Z2756 u50 50),(R (R Z7032 u55 55) u119 119),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3813,(R (R (R Z7518 u55 55) u89 89) u119 119),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u5 Z302 5),Z4841,(R Z7698 u89 89),(R u5 Z302 5)⟩,⟨Z1371,Z5870,Z1371,Z1371⟩,⟨Z2203,(R (R Z6738 u68 68) u98 98),Z2203,Z2203⟩,⟨Z3104,Z7149,Z3104,Z3104⟩⟩,⟨⟨(R u5 Z620 5),Z5122,Z7779,(R u5 Z620 5)⟩,⟨(R u96 Z1559 96),Z6140,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,(R (R Z6845 u68 68) u98 98),Z2344,Z2344⟩,⟨Z3335,(R Z7363 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5374,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1800,Z6370,Z1800,Z1800⟩,⟨(R u113 Z2512 113),Z6952,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3619,(R (R (R Z7449 u55 55) u98 98) u119 119),Z3619,Z3619⟩⟩,⟨⟨(R Z1119 u21 21),Z5690,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2007,Z6578,Z2007,Z2007⟩,⟨Z2958,(R Z7066 u75 75),Z2958,Z2958⟩,⟨Z3855,(R Z7541 u118 118),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3882,(R Z7589 u98 98),(R u65 Z67 65)⟩,⟨(R u32 Z1209 32),Z5744,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),Z6644,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2995,(R (R Z7091 u55 55) u119 119),Z2995,Z2995⟩⟩,⟨⟨(R Z348 u69 69),Z4916,(R (R (R Z7719 u55 55) u89 89) u119 119),(R Z348 u69 69)⟩,⟨(R u32 Z1420 32),(R Z5998 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),(R (R Z6776 u68 68) u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3153 u117 117),(R Z7293 u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z680,Z5185,Z7806,Z680⟩,⟨(R u96 Z1605 96),(R (R Z6254 u75 75) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z6878 u55 55) u68 68) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3434,(R Z7385 u75 75),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5459,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1865 u98 98),Z6426,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6995 u98 98),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3704,(R Z7474 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4512,Z7606,(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1245 96),Z5806,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6686 u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3035,(R Z7120 u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z497 74),Z5001,(R Z7740 u98 98),(R u74 Z497 74)⟩,⟨(R u96 Z1458 96),Z6044,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R Z6798 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3210 u118 118),(R Z7314 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z736,Z5265,(R (R Z7828 u55 55) u119 119),Z736⟩,⟨(R u96 Z1651 96),(R Z6286 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),(R Z6917 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3496,Z7403,Z3496,Z3496⟩⟩,⟨⟨Z991,Z5563,Z991,Z991⟩,⟨(R Z1892 u33 33),(R Z6508 u89 89),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2698 49),Z7014,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3769,Z7492,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z289,Z4772,(R (R Z7628 u55 55) u119 119),Z289⟩,⟨(R u74 Z1347 74),Z5848,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2168,(R Z6722 u68 68),Z2168,Z2168⟩,⟨Z3078,Z7137,Z3078,Z3078⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5068,(R (R (R Z7764 u55 55) u98 98) u119 119),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z6094,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2332,(R (R Z6831 u68 68) u89 89),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7350 u75 75) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z777,Z5336,Z777,Z777⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6328,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z6936 u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3564,(R Z7435 u89 89),Z3564,Z3564⟩⟩,⟨⟨(R Z1038 u68 68),Z5649,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6546 u98 98),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R Z2865 u55 55),(R Z7053 u75 75),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3828,(R Z7525 u98 98),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z309,Z4846,(R Z7702 u89 89),Z309⟩,⟨Z1375,(R Z5934 u118 118),Z1375,Z1375⟩,⟨Z2209,(R Z6742 u68 68),Z2209,Z2209⟩,⟨Z3109,(R Z7153 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u5 Z627 5),Z5137,(R (R Z7783 u55 55) u119 119),(R u5 Z627 5)⟩,⟨(R u32 Z1573 32),(R Z6152 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z6852 u55 55) u68 68) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3352,(R Z7367 u75 75),Z3352,Z3352⟩⟩,⟨⟨Z922,Z5384,Z922,Z922⟩,⟨Z1810,(R Z6382 u118 118),Z1810,Z1810⟩,⟨(R u113 Z2550 113),Z6962,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3635,Z7453,Z3635,Z3635⟩⟩,⟨⟨(R u85 Z1127 85),Z5696,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2018,(R (R Z6588 u55 55) u119 119),Z2018,Z2018⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7071 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3859,Z7545,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4148,(R (R (R Z7593 u55 55) u98 98) u119 119),(R u65 Z130 65)⟩,⟨(R u32 Z1216 32),Z5759,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),(R (R Z6658 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2999,(R Z7096 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z353,Z4927,(R (R Z7724 u89 89) u118 118),Z353⟩,⟨(R u32 Z1430 32),(R Z6006 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),(R (R Z6782 u68 68) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,(R Z7298 u75 75),Z3158,Z3158⟩⟩,⟨⟨(R Z697 u10 10),Z5198,(R (R Z7812 u55 55) u119 119),(R Z697 u10 10)⟩,⟨(R u32 Z1627 32),(R Z6262 u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),Z6886,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3452,(R (R Z7389 u75 75) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z969,Z5501,Z969,Z969⟩,⟨(R Z1869 u68 68),(R (R Z6436 u55 55) u119 119),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2670,Z7001,Z2670,Z2670⟩,⟨Z3724,Z7478,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z247,Z4620,Z7610,Z247⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5813,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2130,(R (R Z6695 u55 55) u119 119),Z2130,Z2130⟩,⟨Z3043,(R (R (R Z7124 u55 55) u89 89) u119 119),Z3043,Z3043⟩⟩,⟨⟨(R u74 Z503 74),Z5028,(R Z7746 u98 98),(R u74 Z503 74)⟩,⟨Z1489,(R Z6058 u89 89),Z1489,Z1489⟩,⟨Z2307,(R (R Z6807 u68 68) u89 89),Z2307,Z2307⟩,⟨Z3234,(R Z7318 u75 75),Z3234,Z3234⟩⟩,⟨⟨Z740,Z5271,(R (R Z7838 u55 55) u119 119),Z740⟩,⟨(R u96 Z1655 96),Z6293,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),(R (R Z6922 u75 75) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3505,(R (R Z7407 u55 55) u119 119),Z3505,Z3505⟩⟩,⟨⟨Z1005,Z5581,Z1005,Z1005⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z6516 u89 89) u118 118),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2742,(R (R Z7018 u55 55) u119 119),Z2742,Z2742⟩,⟨Z3793,(R (R Z7497 u55 55) u119 119),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z293,Z4778,(R (R Z7688 u89 89) u98 98),Z293⟩,⟨(R u74 Z1352 74),Z5855,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2181 74),(R Z6728 u68 68),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3086,(R (R Z7141 u55 55) u119 119),Z3086,Z3086⟩⟩,⟨⟨Z565,Z5072,(R Z7771 u118 118),Z565⟩,⟨(R u32 Z1535 32),Z6114,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2336,(R (R (R (R Z6835 u55 55) u68 68) u89 89) u119 119),Z2336,Z2336⟩,⟨Z3318,(R (R Z7354 u75 75) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5354,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6340,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2483 112),(R Z6941 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3591,(R (R (R Z7440 u55 55) u89 89) u119 119),Z3591,Z3591⟩⟩,⟨⟨(R u85 Z1070 85),Z5669,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R (R Z6556 u55 55) u98 98) u119 119),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2921 113),(R (R Z7058 u75 75) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3832,Z7533,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u5 Z316 5),Z4859,(R Z7706 u89 89),(R u5 Z316 5)⟩,⟨Z1385,(R Z5958 u68 68),Z1385,Z1385⟩,⟨Z2223,(R Z6746 u68 68),Z2223,Z2223⟩,⟨Z3119,Z7160,Z3119,Z3119⟩⟩,⟨⟨Z634,Z5144,(R Z7788 u118 118),Z634⟩,⟨(R u32 Z1577 32),(R (R Z6156 u55 55) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),(R Z6860 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3378,(R Z7371 u75 75),Z3378,Z3378⟩⟩,⟨⟨Z927,Z5391,Z927,Z927⟩,⟨Z1815,Z6392,Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R (R Z6967 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3642,(R (R Z7457 u55 55) u119 119),Z3642,Z3642⟩⟩,⟨⟨Z1148,Z5705,Z1148,Z1148⟩,⟨(R Z2026 u119 119),Z6598,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2978,Z7076,Z2978,Z2978⟩,⟨Z3864,(R Z7552 u118 118),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4292,Z7597,Z160⟩,⟨(R u96 Z1229 96),Z5775,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),Z6668,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3018,Z7101,Z3018,Z3018⟩⟩,⟨⟨Z378,Z4940,(R Z7730 u89 89),Z378⟩,⟨(R u96 Z1444 96),(R (R (R Z6016 u55 55) u68 68) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),(R (R Z6788 u68 68) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3177,(R (R (R Z7303 u55 55) u75 75) u119 119),Z3177,Z3177⟩⟩,⟨⟨Z705,Z5229,Z7816,Z705⟩,⟨(R u96 Z1643 96),(R Z6268 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R Z6891 u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3460,(R (R (R Z7394 u55 55) u75 75) u119 119),Z3460,Z3460⟩⟩,⟨⟨Z980,Z5526,Z980,Z980⟩,⟨Z1874,Z6448,Z1874,Z1874⟩,⟨Z2675,(R (R Z7005 u55 55) u119 119),Z2675,Z2675⟩,⟨Z3759,(R Z7482 u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4745,Z7616,(R u5 Z256 5)⟩,⟨Z1311,Z5823,Z1311,Z1311⟩,⟨(R Z2135 u73 73),Z6704,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3049,(R Z7128 u98 98),Z3049,Z3049⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5053,(R Z7756 u98 98),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u85 Z1506 85),Z6070,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2315,(R Z6811 u68 68),Z2315,Z2315⟩,⟨Z3260,(R (R Z7327 u75 75) u118 118),Z3260,Z3260⟩⟩,⟨⟨Z747,Z5291,(R (R (R Z7845 u55 55) u118 118) u119 119),Z747⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6306 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2471 48),(R Z6926 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3536,(R Z7413 u98 98),Z3536,Z3536⟩⟩,⟨⟨Z1017,Z5597,Z1017,Z1017⟩,⟨Z1930,(R Z6526 u89 89),Z1930,Z1930⟩,⟨Z2749,(R (R (R Z7027 u55 55) u118 118) u119 119),Z2749,Z2749⟩,⟨Z3800,(R Z7513 u89 89),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4804,(R (R (R Z7692 u89 89) u98 98) u118 118),(R Z297 u69 69)⟩,⟨Z1362,Z5860,Z1362,Z1362⟩,⟨Z2193,(R Z6733 u68 68),Z2193,Z2193⟩,⟨Z3093,Z7145,Z3093,Z3093⟩⟩,⟨⟨(R Z591 u10 10),Z5083,Z7775,(R Z591 u10 10)⟩,⟨(R u96 Z1549 96),(R Z6130 u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,(R (R Z6840 u68 68) u98 98),Z2340,Z2340⟩,⟨Z3326,(R (R (R (R Z7358 u55 55) u75 75) u98 98) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5359,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z6350,Z1796,Z1796⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6946,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3615,(R Z7444 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5681,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1988,(R Z6564 u98 98),Z1988,Z1988⟩,⟨(R u113 Z2933 113),(R Z7062 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3848,Z7537,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z333,Z4880,(R Z7710 u89 89),Z333⟩,⟨(R Z1408 u89 89),(R Z5970 u68 68),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2232,(R (R Z6766 u68 68) u75 75),Z2232,Z2232⟩,⟨(R Z3126 u57 57),(R Z7165 u118 118),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z660,Z5148,(R (R Z7793 u55 55) u119 119),Z660⟩,⟨(R u32 Z1581 32),Z6164,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z6865 u55 55) u68 68) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3395,(R Z7375 u75 75),Z3395,Z3395⟩⟩,⟨⟨(R Z932 u81 81),Z5404,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1820,(R Z6408 u89 89),Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R Z6983 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3651,(R (R Z7464 u55 55) u119 119),Z3651,Z3651⟩⟩,⟨⟨(R u85 Z1177 85),Z5724,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2032 48),(R (R Z6616 u55 55) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2986,Z7080,Z2986,Z2986⟩,⟨Z3870,(R Z7558 u118 118),Z3870,Z3870⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R Z7579 u89 89),(R u65 Z27 65)⟩,⟨(R Z1199 u119 119),Z5741,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2044 48),(R Z6636 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2992,Z7088,Z2992,Z2992⟩⟩,⟨⟨Z345,Z4909,(R Z7716 u89 89),Z345⟩,⟨Z1413,(R Z5994 u68 68),Z1413,Z1413⟩,⟨(R Z2240 u75 75),(R (R Z6772 u68 68) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3147,Z7170,Z3147,Z3147⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5173,(R Z7803 u118 118),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),(R Z6244 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),(R Z6873 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3430,(R Z7382 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5416,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1843,Z6418,Z1843,Z1843⟩,⟨Z2646,(R (R (R Z6988 u55 55) u89 89) u119 119),Z2646,Z2646⟩,⟨Z3699,Z7471,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4448,Z7602,(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1241 96),Z5787,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,(R Z6680 u118 118),Z2084,Z2084⟩,⟨Z3028,Z7106,Z3028,Z3028⟩⟩,⟨⟨(R Z404 u68 68),Z4992,(R (R (R Z7737 u55 55) u98 98) u119 119),(R Z404 u68 68)⟩,⟨(R u96 Z1452 96),Z6030,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z6793 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3191,(R Z7311 u75 75),Z3191,Z3191⟩⟩,⟨⟨Z721,Z5257,(R (R (R Z7823 u55 55) u118 118) u119 119),Z721⟩,⟨(R u96 Z1648 96),(R (R (R Z6278 u55 55) u75 75) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),(R (R Z6897 u55 55) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3491,(R Z7400 u89 89),Z3491,Z3491⟩⟩,⟨⟨(R Z988 u81 81),Z5548,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u5 Z1886 5),(R Z6499 u89 89),(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨Z2680,(R Z7011 u118 118),Z2680,Z2680⟩,⟨Z3764,Z7487,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z285,Z4758,(R (R (R Z7623 u55 55) u118 118) u119 119),Z285⟩,⟨Z1329,Z5834,Z1329,Z1329⟩,⟨(R Z2159 u10 10),(R Z6717 u68 68),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3060,(R Z7134 u98 98),Z3060,Z3060⟩⟩,⟨⟨Z519,Z5062,(R (R Z7761 u98 98) u118 118),Z519⟩,⟨(R u32 Z1521 32),(R (R Z6088 u55 55) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,(R Z6816 u68 68),Z2329,Z2329⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7347 u75 75) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z773 u75 75),Z5309,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6322,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2476 112),Z6932,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3560,Z7421,Z3560,Z3560⟩⟩,⟨⟨Z1030,Z5622,Z1030,Z1030⟩,⟨Z1948,(R Z6536 u98 98),Z1948,Z1948⟩,⟨(R Z2757 u50 50),(R (R Z7033 u55 55) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3823,(R Z7519 u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u5 Z303 5),Z4842,(R Z7699 u89 89),(R u5 Z303 5)⟩,⟨Z1372,Z5871,Z1372,Z1372⟩,⟨Z2204,(R Z6739 u68 68),Z2204,Z2204⟩,⟨Z3105,Z7150,Z3105,Z3105⟩⟩,⟨⟨Z621,Z5127,Z7780,Z621⟩,⟨(R u96 Z1560 96),Z6144,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2345,(R (R Z6846 u68 68) u98 98),Z2345,Z2345⟩,⟨Z3337,(R Z7364 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5376,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1801,Z6374,Z1801,Z1801⟩,⟨(R u113 Z2513 113),(R Z6954 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,(R Z7450 u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u85 Z1122 85),Z5692,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2010,Z6580,Z2010,Z2010⟩,⟨Z2959,(R Z7067 u75 75),Z2959,Z2959⟩,⟨Z3856,(R (R Z7542 u55 55) u119 119),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3885,(R Z7590 u98 98),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1210 32),Z5745,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),Z6646,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2996,Z7092,Z2996,Z2996⟩⟩,⟨⟨(R Z349 u69 69),Z4921,(R Z7720 u89 89),(R Z349 u69 69)⟩,⟨(R u32 Z1424 32),(R Z5999 u68 68),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2248 48),(R (R Z6777 u68 68) u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3155 u117 117),(R Z7294 u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z692 u10 10),Z5186,Z7807,(R Z692 u10 10)⟩,⟨(R u96 Z1606 96),(R (R Z6256 u75 75) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z6879 u55 55) u68 68) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,(R Z7386 u75 75),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5464,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1866 u68 68) u98 98),Z6428,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6997 u55 55) u98 98) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3706,(R (R Z7475 u55 55) u119 119),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4532,(R Z7607 u118 118),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1247 96),Z5810,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6688 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3037,(R Z7121 u89 89),Z3037,Z3037⟩⟩,⟨⟨(R u74 Z498 74),Z5007,(R Z7742 u98 98),(R u74 Z498 74)⟩,⟨Z1466,Z6046,Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R Z6799 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,(R (R Z7315 u75 75) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z737,Z5266,(R (R Z7829 u55 55) u119 119),Z737⟩,⟨(R u96 Z1652 96),(R Z6288 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),(R Z6918 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3498,Z7404,Z3498,Z3498⟩⟩,⟨⟨Z992,Z5565,Z992,Z992⟩,⟨Z1899,(R Z6510 u89 89),Z1899,Z1899⟩,⟨(R (R Z2705 u21 21) u55 55),Z7015,(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩,⟨Z3771,Z7493,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z290,Z4774,(R (R Z7629 u55 55) u119 119),Z290⟩,⟨Z1348,Z5849,Z1348,Z1348⟩,⟨(R u74 Z2169 74),(R Z6723 u68 68),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3080,Z7138,Z3080,Z3080⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5069,(R (R (R Z7765 u55 55) u98 98) u119 119),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),(R Z6106 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,(R (R Z6832 u68 68) u89 89),Z2333,Z2333⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7351 u75 75) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5337,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1765,(R Z6330 u118 118),Z1765,Z1765⟩,⟨(R u112 Z2480 112),Z6937,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3566,(R Z7437 u89 89),Z3566,Z3566⟩⟩,⟨⟨(R Z1039 u68 68),Z5658,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6548 u98 98),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2866,(R Z7054 u75 75),Z2866,Z2866⟩,⟨Z3829,(R (R (R Z7527 u55 55) u98 98) u119 119),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z310,Z4848,(R Z7703 u89 89),Z310⟩,⟨Z1376,Z5942,Z1376,Z1376⟩,⟨Z2214,(R (R Z6743 u68 68) u118 118),Z2214,Z2214⟩,⟨Z3113,(R (R Z7154 u55 55) u119 119),Z3113,Z3113⟩⟩,⟨⟨Z628,Z5141,Z7784,Z628⟩,⟨(R u32 Z1574 32),(R (R Z6153 u55 55) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R Z6853 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3357,(R Z7368 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z923,Z5387,Z923,Z923⟩,⟨Z1812,(R Z6384 u118 118),Z1812,Z1812⟩,⟨(R u113 Z2552 113),Z6963,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3637,Z7454,Z3637,Z3637⟩⟩,⟨⟨(R u85 Z1129 85),Z5697,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2021,Z6590,Z2021,Z2021⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7072 u98 98),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3860,(R (R Z7548 u55 55) u119 119),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4172,(R Z7594 u98 98),(R (R Z139 u68 68) u75 75)⟩,⟨(R u32 Z1218 32),Z5760,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),(R (R Z6659 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3005,(R Z7097 u98 98),Z3005,Z3005⟩⟩,⟨⟨Z354,Z4929,(R (R (R Z7727 u55 55) u89 89) u119 119),Z354⟩,⟨(R u32 Z1431 32),(R Z6008 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),(R Z6784 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3163,(R Z7300 u75 75),Z3163,Z3163⟩⟩,⟨⟨(R u74 Z702 74),Z5199,(R (R Z7813 u55 55) u119 119),(R u74 Z702 74)⟩,⟨(R u32 Z1629 32),(R Z6264 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2406 48),Z6887,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3454,(R (R Z7390 u75 75) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z970,Z5505,Z970,Z970⟩,⟨(R (R Z1870 u68 68) u98 98),Z6440,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2671,Z7002,Z2671,Z2671⟩,⟨Z3735,(R (R (R Z7479 u55 55) u118 118) u119 119),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4720,Z7612,(R u5 Z249 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5814,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2131 u73 73),(R (R Z6696 u55 55) u119 119),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3046,(R Z7125 u89 89),Z3046,Z3046⟩⟩,⟨⟨(R u74 Z504 74),Z5030,(R (R (R Z7750 u55 55) u98 98) u119 119),(R u74 Z504 74)⟩,⟨(R Z1490 u21 21),(R Z6060 u89 89),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2312,(R (R Z6808 u68 68) u98 98),Z2312,Z2312⟩,⟨(R Z3235 u55 55),(R (R Z7322 u75 75) u98 98),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z741,Z5284,(R (R Z7839 u55 55) u119 119),Z741⟩,⟨(R u96 Z1656 96),Z6294,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),(R Z6923 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3506,Z7408,Z3506,Z3506⟩⟩,⟨⟨Z1014,Z5583,Z1014,Z1014⟩,⟨Z1924,(R (R (R Z6518 u55 55) u89 89) u119 119),Z1924,Z1924⟩,⟨Z2743,(R Z7022 u118 118),Z2743,Z2743⟩,⟨Z3794,Z7499,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4780,(R (R Z7689 u89 89) u98 98),(R Z294 u69 69)⟩,⟨(R u74 Z1353 74),Z5856,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2183 u98 98),(R Z6729 u68 68),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3087,Z7142,Z3087,Z3087⟩⟩,⟨⟨Z574,Z5077,(R (R Z7772 u55 55) u119 119),Z574⟩,⟨(R u96 Z1546 96),Z6118,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2337,(R (R Z6836 u68 68) u89 89),Z2337,Z2337⟩,⟨Z3320,(R (R Z7355 u75 75) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5355,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6342,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R (R Z6942 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3595,(R Z7441 u89 89),Z3595,Z3595⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5671,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1977,(R Z6558 u98 98),Z1977,Z1977⟩,⟨(R u113 Z2924 113),(R Z7059 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3842,(R Z7534 u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z320,Z4862,(R (R Z7707 u89 89) u118 118),Z320⟩,⟨Z1395,(R Z5960 u68 68),Z1395,Z1395⟩,⟨Z2226,(R Z6747 u68 68),Z2226,Z2226⟩,⟨Z3120,Z7161,Z3120,Z3120⟩⟩,⟨⟨(R u5 Z638 5),Z5145,(R Z7789 u118 118),(R u5 Z638 5)⟩,⟨(R u32 Z1578 32),Z6158,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),(R Z6862 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3392,(R (R Z7372 u75 75) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z928,Z5393,Z928,Z928⟩,⟨Z1817,Z6394,Z1817,Z1817⟩,⟨(R u113 Z2604 113),Z6968,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3644,Z7458,Z3644,Z3644⟩⟩,⟨⟨Z1165,Z5706,Z1165,Z1165⟩,⟨(R Z2027 u119 119),Z6605,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2982,(R Z7077 u118 118),Z2982,Z2982⟩,⟨Z3866,(R (R Z7553 u55 55) u119 119),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4296,Z7598,Z161⟩,⟨(R u96 Z1232 96),Z5776,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),Z6670,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7102 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z379,Z4942,(R Z7731 u89 89),Z379⟩,⟨(R u96 Z1445 96),(R Z6020 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z6789 u55 55) u68 68) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3180,(R Z7304 u75 75),Z3180,Z3180⟩⟩,⟨⟨Z707,Z5248,Z7817,Z707⟩,⟨(R u96 Z1644 96),(R Z6270 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z6893,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3465,(R Z7395 u75 75),Z3465,Z3465⟩⟩,⟨⟨(R Z983 u81 81),Z5529,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u5 Z1875 5),(R (R Z6494 u89 89) u98 98),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2676,Z7006,Z2676,Z2676⟩,⟨Z3760,(R (R Z7483 u55 55) u119 119),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z261,Z4750,(R Z7618 u118 118),Z261⟩,⟨Z1312,Z5825,Z1312,Z1312⟩,⟨Z2136,Z6712,Z2136,Z2136⟩,⟨Z3050,(R Z7129 u98 98),Z3050,Z3050⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5055,(R Z7757 u98 98),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u85 Z1507 85),Z6071,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2319,(R Z6812 u68 68),Z2319,Z2319⟩,⟨(R Z3261 u119 119),(R (R (R Z7328 u55 55) u75 75) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z748,Z5299,(R Z7848 u118 118),Z748⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6308 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2472 112),(R (R Z6927 u75 75) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3540,Z7414,Z3540,Z3540⟩⟩,⟨⟨Z1019,Z5603,Z1019,Z1019⟩,⟨Z1931,(R Z6528 u89 89),Z1931,Z1931⟩,⟨Z2750,(R Z7028 u118 118),Z2750,Z2750⟩,⟨Z3808,(R Z7515 u89 89),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4820,(R (R (R (R Z7693 u55 55) u89 89) u98 98) u119 119),(R Z298 u69 69)⟩,⟨Z1363,Z5862,Z1363,Z1363⟩,⟨Z2197,(R Z6734 u68 68),Z2197,Z2197⟩,⟨Z3098,Z7146,Z3098,Z3098⟩⟩,⟨⟨(R u74 Z607 74),Z5087,Z7776,(R u74 Z607 74)⟩,⟨(R u96 Z1556 96),(R Z6132 u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,(R (R Z6841 u68 68) u98 98),Z2341,Z2341⟩,⟨Z3328,(R (R Z7359 u75 75) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z883,Z5360,Z883,Z883⟩,⟨Z1797,(R Z6358 u89 89),Z1797,Z1797⟩,⟨(R u113 Z2506 113),(R Z6949 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,(R Z7446 u98 98),Z3616,Z3616⟩⟩,⟨⟨Z1095,Z5683,Z1095,Z1095⟩,⟨Z1990,Z6570,Z1990,Z1990⟩,⟨(R u113 Z2936 113),(R (R Z7063 u75 75) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3849,Z7538,Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z334,Z4882,(R Z7711 u89 89),Z334⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z5978 u68 68),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2236,(R (R (R Z6768 u68 68) u75 75) u89 89),Z2236,Z2236⟩,⟨(R Z3127 u57 57),(R Z7166 u118 118),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5151,Z7794,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),(R Z6234 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),(R Z6866 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3397,(R Z7376 u75 75),Z3397,Z3397⟩⟩,⟨⟨(R Z933 u81 81),Z5405,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1821,(R Z6410 u98 98),Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R Z6984 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3660,Z7465,Z3660,Z3660⟩⟩,⟨⟨(R u85 Z1185 85),Z5726,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2035 48),Z6618,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2987,Z7082,Z2987,Z2987⟩,⟨Z3872,(R (R Z7561 u55 55) u119 119),Z3872,Z3872⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3880,(R (R (R Z7584 u55 55) u89 89) u119 119),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u32 Z1203 32),Z5742,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),(R (R Z6638 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2993,Z7089,Z2993,Z2993⟩⟩,⟨⟨Z346,Z4910,(R Z7717 u89 89),Z346⟩,⟨(R u32 Z1414 32),(R Z5996 u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2241 u75 75),(R (R Z6773 u68 68) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3150,Z7171,Z3150,Z3150⟩⟩,⟨⟨Z671,Z5183,(R (R Z7804 u55 55) u119 119),Z671⟩,⟨(R u96 Z1603 96),(R (R Z6250 u75 75) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R (R (R (R Z6874 u55 55) u68 68) u118 118) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3432,(R (R Z7383 u75 75) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5417,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1850,Z6422,Z1850,Z1850⟩,⟨Z2647,(R Z6990 u89 89),Z2647,Z2647⟩,⟨Z3701,Z7472,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4480,Z7603,(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1242 96),Z5788,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6682 u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3031,(R (R Z7118 u89 89) u98 98),Z3031,Z3031⟩⟩,⟨⟨(R Z405 u68 68),Z4993,(R Z7738 u98 98),(R Z405 u68 68)⟩,⟨(R u96 Z1456 96),(R Z6038 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R (R Z6796 u68 68) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3206 u118 118),(R Z7312 u75 75),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z724,Z5262,(R Z7824 u118 118),Z724⟩,⟨(R u96 Z1649 96),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),Z6898,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3493,(R Z7401 u98 98),Z3493,Z3493⟩⟩,⟨⟨Z989,Z5558,Z989,Z989⟩,⟨(R u5 Z1887 5),(R Z6502 u89 89),(R u5 Z1887 5),(R u5 Z1887 5)⟩,⟨(R u49 Z2686 49),(R (R Z7012 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3765,Z7488,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z287,Z4763,(R Z7624 u118 118),Z287⟩,⟨(R Z1330 u10 10),Z5836,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2165,(R Z6718 u68 68),Z2165,Z2165⟩,⟨Z3075,(R Z7135 u98 98),Z3075,Z3075⟩⟩,⟨⟨Z522,Z5066,(R (R Z7762 u98 98) u118 118),Z522⟩,⟨(R u32 Z1523 32),Z6090,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2330,(R (R (R Z6829 u68 68) u89 89) u98 98),Z2330,Z2330⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7348 u75 75) u89 89) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z774,Z5312,Z774,Z774⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6324,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z6933,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3561,Z7422,Z3561,Z3561⟩⟩,⟨⟨(R Z1036 u68 68),Z5623,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1954,(R Z6542 u98 98),Z1954,Z1954⟩,⟨(R Z2759 u50 50),Z7034,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3826,(R Z7522 u98 98),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u5 Z304 5),Z4843,(R (R Z7700 u89 89) u118 118),(R u5 Z304 5)⟩,⟨Z1373,Z5872,Z1373,Z1373⟩,⟨Z2205,(R Z6740 u68 68),Z2205,Z2205⟩,⟨Z3107,Z7151,Z3107,Z3107⟩⟩,⟨⟨Z622,Z5132,Z7781,Z622⟩,⟨(R u96 Z1561 96),Z6146,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2346,(R Z6849 u68 68),Z2346,Z2346⟩,⟨Z3339,(R (R Z7365 u75 75) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z920,Z5380,Z920,Z920⟩,⟨Z1808,Z6378,Z1808,Z1808⟩,⟨(R u113 Z2518 113),(R (R Z6955 u55 55) u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,(R Z7451 u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u85 Z1124 85),Z5694,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2014,(R Z6582 u118 118),Z2014,Z2014⟩,⟨Z2962,Z7068,Z2962,Z2962⟩,⟨Z3857,Z7543,Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3886,(R Z7591 u98 98),(R u65 Z126 65)⟩,⟨(R u32 Z1212 32),Z5746,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),Z6648,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2997,Z7093,Z2997,Z2997⟩⟩,⟨⟨(R Z350 u69 69),Z4925,(R Z7722 u89 89),(R Z350 u69 69)⟩,⟨(R u32 Z1425 32),(R Z6002 u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),(R Z6779 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3156 u117 117),(R (R Z7296 u75 75) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z694 u10 10),Z5189,(R (R (R Z7808 u55 55) u118 118) u119 119),(R Z694 u10 10)⟩,⟨(R u96 Z1607 96),(R Z6258 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z6880 u55 55) u68 68) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3439,(R Z7387 u75 75),Z3439,Z3439⟩⟩,⟨⟨Z967,Z5478,Z967,Z967⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z6432 u118 118),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2663,(R Z6998 u98 98),Z2663,Z2663⟩,⟨Z3708,Z7476,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4536,(R (R Z7608 u55 55) u119 119),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1255,Z5811,Z1255,Z1255⟩,⟨Z2110,(R (R Z6691 u55 55) u119 119),Z2110,Z2110⟩,⟨Z3041,(R Z7122 u89 89),Z3041,Z3041⟩⟩,⟨⟨(R u74 Z501 74),Z5015,(R (R (R Z7744 u55 55) u98 98) u119 119),(R u74 Z501 74)⟩,⟨Z1472,Z6048,Z1472,Z1472⟩,⟨(R u112 Z2287 112),(R Z6800 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3224,(R (R (R Z7316 u55 55) u75 75) u119 119),Z3224,Z3224⟩⟩,⟨⟨Z738,Z5267,(R (R (R Z7833 u55 55) u118 118) u119 119),Z738⟩,⟨(R u96 Z1653 96),(R Z6290 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),(R Z6919 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3500,Z7405,Z3500,Z3500⟩⟩,⟨⟨Z993,Z5574,Z993,Z993⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6512 u89 89),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2736,Z7016,Z2736,Z2736⟩,⟨Z3773,Z7495,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z291,Z4775,Z7631,Z291⟩,⟨(R u74 Z1349 74),Z5850,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2172 74),(R Z6724 u68 68),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3081,Z7139,Z3081,Z3081⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5070,Z7769,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),(R Z6108 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2334,(R (R Z6833 u68 68) u89 89),Z2334,Z2334⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7352 u75 75) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5343,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1770,(R (R Z6334 u55 55) u119 119),Z1770,Z1770⟩,⟨(R u112 Z2481 112),Z6939,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3579,(R Z7438 u89 89),Z3579,Z3579⟩⟩,⟨⟨(R Z1040 u68 68),Z5666,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1974 u118 118),(R (R Z6552 u98 98) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7055 u75 75),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3830,Z7531,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u5 Z314 5),Z4853,(R Z7704 u89 89),(R u5 Z314 5)⟩,⟨Z1377,(R Z5954 u68 68),Z1377,Z1377⟩,⟨Z2217,(R (R (R Z6744 u55 55) u68 68) u119 119),Z2217,Z2217⟩,⟨Z3114,(R Z7158 u118 118),Z3114,Z3114⟩⟩,⟨⟨(R u5 Z632 5),Z5142,Z7785,(R u5 Z632 5)⟩,⟨(R u32 Z1575 32),(R (R Z6154 u55 55) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),(R Z6857 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3359,(R Z7369 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z924,Z5388,Z924,Z924⟩,⟨Z1813,(R (R Z6386 u55 55) u119 119),Z1813,Z1813⟩,⟨(R u113 Z2557 113),Z6964,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3639,Z7455,Z3639,Z3639⟩⟩,⟨⟨Z1138,Z5702,Z1138,Z1138⟩,⟨(R Z2024 u119 119),Z6594,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7073,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3861,Z7550,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4268,(R Z7595 u98 98),Z158⟩,⟨(R u32 Z1219 32),Z5764,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),(R (R Z6660 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3006,Z7099,Z3006,Z3006⟩⟩,⟨⟨Z366,Z4931,(R (R (R Z7728 u55 55) u89 89) u119 119),Z366⟩,⟨(R u32 Z1432 32),(R (R Z6012 u68 68) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),(R Z6786 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3167,(R Z7301 u75 75),Z3167,Z3167⟩⟩,⟨⟨(R u74 Z703 74),Z5202,(R (R Z7814 u55 55) u119 119),(R u74 Z703 74)⟩,⟨(R u32 Z1633 32),(R Z6266 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2407 48),Z6888,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3455,(R (R (R Z7392 u55 55) u75 75) u119 119),Z3455,Z3455⟩⟩,⟨⟨Z972,Z5508,Z972,Z972⟩,⟨Z1871,Z6442,Z1871,Z1871⟩,⟨Z2672,Z7003,Z2672,Z2672⟩,⟨Z3756,(R Z7480 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u5 Z250 5),Z4732,(R Z7613 u118 118),(R u5 Z250 5)⟩,⟨Z1307,Z5815,Z1307,Z1307⟩,⟨(R Z2133 u73 73),(R (R Z6698 u55 55) u119 119),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3047,(R Z7126 u89 89),Z3047,Z3047⟩⟩,⟨⟨(R u74 Z505 74),Z5043,(R Z7752 u98 98),(R u74 Z505 74)⟩,⟨(R u85 Z1500 85),(R Z6062 u98 98),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2313,(R Z6809 u68 68),Z2313,Z2313⟩,⟨(R Z3236 u55 55),(R Z7323 u75 75),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z742,Z5286,(R (R (R Z7843 u55 55) u118 118) u119 119),Z742⟩,⟨(R u96 Z1657 96),Z6295,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2466 48),(R Z6924 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3510,Z7409,Z3510,Z3510⟩⟩,⟨⟨Z1015,Z5585,Z1015,Z1015⟩,⟨Z1925,(R (R (R Z6520 u55 55) u89 89) u119 119),Z1925,Z1925⟩,⟨Z2744,(R (R Z7023 u55 55) u119 119),Z2744,Z2744⟩,⟨Z3797,Z7500,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4790,(R (R Z7690 u89 89) u98 98),(R Z295 u69 69)⟩,⟨(R Z1355 u89 89),Z5857,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2189,(R Z6730 u68 68),Z2189,Z2189⟩,⟨Z3088,Z7143,Z3088,Z3088⟩⟩,⟨⟨(R Z588 u10 10),Z5078,Z7773,(R Z588 u10 10)⟩,⟨(R u96 Z1547 96),(R Z6126 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,(R (R Z6838 u68 68) u89 89),Z2338,Z2338⟩,⟨Z3322,(R (R Z7356 u75 75) u98 98),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5357,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6345,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6943,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3613,(R Z7442 u89 89),Z3613,Z3613⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5674,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1978,(R Z6560 u98 98),Z1978,Z1978⟩,⟨(R u113 Z2927 113),(R Z7060 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3845,(R (R Z7535 u55 55) u119 119),Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z331,Z4875,(R (R (R Z7708 u55 55) u89 89) u119 119),Z331⟩,⟨Z1404,(R (R Z5966 u68 68) u75 75),Z1404,Z1404⟩,⟨Z2227,(R (R Z6764 u68 68) u75 75),Z2227,Z2227⟩,⟨Z3121,(R (R (R Z7163 u55 55) u118 118) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z647,Z5146,(R (R Z7791 u55 55) u119 119),Z647⟩,⟨(R u32 Z1579 32),Z6160,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R Z6863 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3393,(R (R (R Z7373 u55 55) u75 75) u119 119),Z3393,Z3393⟩⟩,⟨⟨(R Z930 u81 81),Z5394,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1818,Z6398,Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6969,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3647,Z7459,Z3647,Z3647⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5707,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z2028 u119 119),Z6607,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2984,(R (R Z7078 u55 55) u119 119),Z2984,Z2984⟩,⟨Z3868,Z7554,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4304,Z7599,(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z5778,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),Z6672,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7103 u55 55) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z382,Z4943,(R Z7733 u98 98),Z382⟩,⟨(R u96 Z1446 96),(R Z6022 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),(R Z6790 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,(R Z7305 u75 75),Z3181,Z3181⟩⟩,⟨⟨(R u74 Z714 74),Z5250,(R Z7818 u118 118),(R u74 Z714 74)⟩,⟨(R u96 Z1645 96),(R Z6272 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),Z6894,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3467,(R Z7396 u75 75),Z3467,Z3467⟩⟩,⟨⟨(R Z984 u81 81),Z5537,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1879,(R (R Z6496 u89 89) u98 98),Z1879,Z1879⟩,⟨Z2677,Z7007,Z2677,Z2677⟩,⟨Z3761,(R (R Z7484 u55 55) u119 119),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z262,Z4751,(R (R Z7619 u55 55) u119 119),Z262⟩,⟨Z1314,Z5826,Z1314,Z1314⟩,⟨Z2138,(R Z6713 u68 68),Z2138,Z2138⟩,⟨Z3051,(R Z7130 u98 98),Z3051,Z3051⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5056,(R Z7758 u98 98),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u85 Z1512 85),Z6078,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2326,(R (R Z6813 u68 68) u118 118),Z2326,Z2326⟩,⟨(R Z3262 u119 119),(R Z7330 u75 75),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z749,Z5302,(R (R Z7849 u55 55) u119 119),Z749⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6310 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2473 112),(R (R (R Z6928 u55 55) u75 75) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3553,Z7417,Z3553,Z3553⟩⟩,⟨⟨Z1022,Z5615,Z1022,Z1022⟩,⟨Z1934,(R Z6530 u89 89),Z1934,Z1934⟩,⟨Z2754,(R Z7029 u118 118),Z2754,Z2754⟩,⟨Z3810,(R Z7516 u89 89),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z299,Z4839,(R (R Z7695 u89 89) u98 98),Z299⟩,⟨Z1368,Z5865,Z1368,Z1368⟩,⟨Z2200,(R Z6735 u68 68),Z2200,Z2200⟩,⟨Z3101,(R Z7147 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5097,(R Z7777 u118 118),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1557 96),Z6134,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,(R (R Z6842 u68 68) u98 98),Z2342,Z2342⟩,⟨Z3331,(R (R Z7360 u75 75) u98 98),Z3331,Z3331⟩⟩,⟨⟨Z894,Z5362,Z894,Z894⟩,⟨Z1798,(R Z6362 u98 98),Z1798,Z1798⟩,⟨(R u113 Z2508 113),Z6950,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3617,(R Z7447 u98 98),Z3617,Z3617⟩⟩,⟨⟨Z1113,Z5684,Z1113,Z1113⟩,⟨Z1995,Z6574,Z1995,Z1995⟩,⟨(R Z2942 u89 89),(R (R (R Z7064 u55 55) u75 75) u119 119),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3852,Z7539,Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z336,Z4900,(R Z7712 u89 89),Z336⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R Z5986 u68 68) u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2237 u75 75),(R (R (R Z6769 u68 68) u75 75) u98 98),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3130 u57 57),(R (R Z7167 u55 55) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5152,Z7795,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),(R Z6236 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),(R Z6867 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3424,(R Z7377 u75 75),Z3424,Z3424⟩⟩,⟨⟨(R Z934 u81 81),Z5413,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1822,(R Z6412 u98 98),Z1822,Z1822⟩,⟨(R Z2626 u119 119),(R Z6985 u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3668,Z7468,Z3668,Z3668⟩⟩,⟨⟨(R u85 Z1186 85),Z5727,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2038 48),Z6622,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2988,(R Z7084 u89 89),Z2988,Z2988⟩,⟨Z3874,(R (R Z7562 u55 55) u119 119),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32910 ok32910)
