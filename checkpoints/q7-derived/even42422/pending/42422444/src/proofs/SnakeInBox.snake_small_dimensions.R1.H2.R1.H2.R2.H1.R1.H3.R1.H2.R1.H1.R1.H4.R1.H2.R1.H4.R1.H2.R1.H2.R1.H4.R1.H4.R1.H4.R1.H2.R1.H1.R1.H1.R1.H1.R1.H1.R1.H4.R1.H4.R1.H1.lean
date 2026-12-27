import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s31169 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3473791) (lf 1126010968523882532) (lf 1106053)) (node (lf 1466419) (lf 7822320302841473335342) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 7748308125674411048968) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 115462278070354) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 783713206245908614) (lf 6198817661073102192664) (lf 945866984368259122) (lf 783713206245908614)) (node (lf 3825541145) (lf 9298239987019668127816) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415315) (lf 82472902688790) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138711704186634616894) (lf 882803388063301652) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 972878685320454280) (lf 7379454319987958022172) (lf 8781695129655400267858) (lf 972878685320454280)) (node (lf 1056825) (lf 1157516373765963798) (lf 1056825) (lf 1056825)) (node (lf 14832853149) (lf 111061815623718) (lf 14832853149) (lf 14832853149)) (node (lf 3522847) (lf 6567788570245471715350) (lf 3522847) (lf 3522847))) (node (node (lf 101716168335497) (lf 9298122870339612098590) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 1157555959406379078) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361844068098120) (lf 891795199121473558) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359067) (lf 134153572876356) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208351879) (lf 7822122127965194256400) (lf 9076599816266155704358) (lf 11208351879)) (node (lf 64324987412517) (lf 9372080992216517935150) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505596499) (lf 135249057988616) (lf 185823505596499) (lf 185823505596499)) (node (lf 16712130743) (lf 1108019658282156148) (lf 16712130743) (lf 16712130743))) (node (node (lf 7674638256168252850312) (lf 7379481339386699038744) (lf 8781541999571487998020) (lf 7674638256168252850312)) (node (lf 138001394393267) (lf 9372026969911710318676) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777753) (lf 91268860657684) (lf 1777753) (lf 1777753)) (node (lf 1056889) (lf 111063962533908) (lf 1056889) (lf 1056889))) (node (node (lf 999887088878010510) (lf 7896026204447548293148) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1450145) (lf 13288874054) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 945863683283238980) (lf 14967070927) (lf 14967070927)) (node (lf 3522863) (lf 8560181045397803286550) (lf 3522863) (lf 3522863))) (node (node (lf 7181131821) (lf 8855256902879259574312) (lf 7181131821) (lf 7181131821)) (node (lf 119860593524939) (lf 1157562559563251828) (lf 119860593524939) (lf 119860593524939)) (node (lf 1007723) (lf 15973073006) (lf 1007723) (lf 1007723)) (node (lf 3309923) (lf 127557442535506) (lf 3309923) (lf 3309923)))) (node (node (node (lf 110512261111943) (lf 8855220860888101011472) (lf 945866983562952742) (lf 110512261111943)) (node (lf 1499191) (lf 9371873831031705026614) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 7231925392399170682888) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854496202495295672) (lf 11140382740) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 47830836387863) (lf 7379535382582227583000) (lf 9224471022924181962820) (lf 47830836387863)) (node (lf 12685107357) (lf 1157522969896304648) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 945838394515800086) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 1126015363751493652) (lf 3547567) (lf 3547567))) (node (node (lf 160532187643941) (lf 8043735265026314502172) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630279) (lf 1157522971775352868) (lf 1630279) (lf 1630279)) (node (lf 106390194915959185433296928) (lf 1044950571666964562) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522881) (lf 108862657576996) (lf 3522881) (lf 3522881))) (node (node (lf 846773498580074636) (lf 8855364989270316662824) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432133) (lf 675618018558132232) (lf 14027432133) (lf 14027432133)) (node (lf 69826438094895) (lf 882796795959738406) (lf 69826438094895) (lf 69826438094895)) (node (lf 3195253) (lf 7305658340891777351716) (lf 3195253) (lf 3195253)))) (node (node (node (lf 112709673787525) (lf 9298113855443775946768) (lf 9224480013630762303526) (lf 112709673787525)) (node (lf 105015642841239) (lf 9371873833230728282170) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269854716114) (lf 9076689871766028861448) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2072701) (lf 945846087204503572) (lf 2072701) (lf 2072701))) (node (node (lf 7896026202252887867526) (lf 9371900836136794882072) (lf 9003083073541012045894) (lf 7896026202252887867526)) (node (lf 4228243487) (lf 1163297) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356811) (lf 16509927542) (lf 138003676356811) (lf 138003676356811)) (node (lf 3277079) (lf 13557219350) (lf 3277079) (lf 3277079))) (node (node (lf 11745435815) (lf 9297915704756752678942) (lf 11745435815) (lf 11745435815)) (node (lf 40136939708425) (lf 1157559255793827878) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958121) (lf 90169483231252) (lf 1958121) (lf 1958121)) (node (lf 3391821) (lf 135251071254566) (lf 3391821) (lf 3391821))) (node (node (lf 3288719377) (lf 7896161321232462676012) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 738665108095533064) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194321) (lf 1107983374398439474) (lf 16175194321) (lf 16175194321)) (node (lf 3195259) (lf 7748515306650433257508) (lf 3195259) (lf 3195259))))) (node (node (node (node (lf 9463472261) (lf 5829855753602429288464) (lf 9076743930354720194596) (lf 9463472261)) (node (lf 168229171806259) (lf 9371873826633658515502) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948559) (lf 9076473698983914684424) (lf 16174948559) (lf 16174948559)) (node (lf 138554908508340) (lf 135253487370358) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 927837191354310790) (lf 7600770210677578252312) (lf 1126010969463406642) (lf 927837191354310790)) (node (lf 12416639145) (lf 8855392031758801862734) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 107761670127684) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578889951) (lf 1071954575231434772) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10478164998020239958036) (lf 9297915703657241051164) (lf 9224444009022999085138) (lf 10478164998020239958036)) (node (lf 1564861) (lf 1157540563022135318) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1098969577939697702) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 7748380190965030502422) (lf 3309861) (lf 3309861))) (node (node (lf 128104447385737) (lf 9372080983420424912926) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 1157552661676752978) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712081641) (lf 1071939184216621078) (lf 16712081641) (lf 16712081641)) (node (lf 3318163) (lf 115462009143366) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 6198817656675055681552) (lf 8560172046994641551398) (lf 13356032135)) (node (lf 134702591025331) (lf 9372026952319524274228) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410953375891) (lf 909817293809418248) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393833) (lf 738672804676943892) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161436819) (lf 8855220865286147522584) (lf 1098989372907094084) (lf 14161436819)) (node (lf 1126004373065261234) (lf 9372026971011221946454) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973401625) (lf 13557137428) (lf 5973401625) (lf 5973401625)) (node (lf 2105593) (lf 1098987168514752532) (lf 2105593) (lf 2105593))) (node (node (lf 270367) (lf 7822257242551085383708) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 1654913) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 1107993269868871748) (lf 17114587351) (lf 17114587351)) (node (lf 3309875) (lf 1044946174291542038) (lf 3309875) (lf 3309875))) (node (node (lf 876603) (lf 7379535391378320605224) (lf 876603) (lf 876603)) (node (lf 14631420107) (lf 9396355080) (lf 14631420107) (lf 14631420107)) (node (lf 16980222125) (lf 747687707626749988) (lf 16980222125) (lf 16980222125)) (node (lf 3309929) (lf 137453047332946) (lf 3309929) (lf 3309929)))) (node (node (node (lf 110511187370117) (lf 9297978747454954586128) (lf 1107996570148585510) (lf 110511187370117)) (node (lf 30239992635415) (lf 9371900852629469298742) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 8560090965708674318344) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827377979451) (lf 1654804) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1252047979033067543) (lf 8855337958876459368472) (lf 1071967775277039686) (lf 1252047979033067543)) (node (lf 16980091061) (lf 1157533965012746248) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 1107967981101432854) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 1126027458379579412) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499013) (lf 9298122869240100470812) (lf 99517413499013) (lf 99517413499013)) (node (lf 179226167279687) (lf 1157560355171254308) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105567) (lf 1126015364959780946) (lf 2105567) (lf 2105567)) (node (lf 3260741) (lf 130852890460196) (lf 3260741) (lf 3260741))) (node (node (lf 7449468967) (lf 8855392010868080934952) (lf 7449468967) (lf 7449468967)) (node (lf 13758931085) (lf 801718808124735496) (lf 13758931085) (lf 13758931085)) (node (lf 16175194319) (lf 1044926382545371174) (lf 16175194319) (lf 16175194319)) (node (lf 3162487) (lf 8781397866791225835556) (lf 3162487) (lf 3162487)))) (node (node (node (lf 774704907479523460) (lf 9372026932528314974224) (lf 8560172053591711318066) (lf 774704907479523460)) (node (lf 135801968418967) (lf 9298239979323086733370) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 1107996568135319560) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227422780) (lf 1107975676205760532) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13745439023113) (lf 9298140881439586730008) (lf 9224471024023693590598) (lf 13745439023113)) (node (lf 12819325103) (lf 141298385403942) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967399051466) (lf 882795696313892900) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3408153) (lf 134150485868566) (lf 3408153) (lf 3408153))) (node (node (lf 1384489) (lf 7896017198347805163550) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 1157555958064201778) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023663) (lf 13557153812) (lf 2023663) (lf 2023663)) (node (lf 3162451) (lf 13557448754) (lf 3162451) (lf 3162451))) (node (node (lf 7583703081) (lf 7379517380278345973806) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 891787497707831304) (lf 122609439662223) (lf 122609439662223)) (node (lf 132506789224625) (lf 945863683417456708) (lf 132506789224625) (lf 132506789224625)) (node (lf 3342715) (lf 9076680879959936892964) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 13221601413) (lf 7379382255796850196496) (lf 9224443983734231646244) (lf 13221601413)) (node (lf 102816619585683) (lf 9371900848231422787630) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027432081) (lf 97865662087176) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 1098993767329726546) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10035389090458612408328) (lf 9297870665461944008728) (lf 8781695112063214223410) (lf 10035389090458612408328)) (node (lf 12416622745) (lf 9298239990318203011150) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 127552879427688) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578693311) (lf 891820483057057812) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1302559) (lf 7895990175650529263644) (lf 9224444021117626990696) (lf 1302559)) (node (lf 2105535) (lf 11007172644) (lf 2105535) (lf 2105535)) (node (lf 6376087631) (lf 891810592150044722) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 7231925400095752077334) (lf 3227943) (lf 3227943))) (node (node (lf 8560118009301034123428) (lf 7822203205952626606120) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 1157555961688080488) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712016041) (lf 11007016996) (lf 16712016041) (lf 16712016041)) (node (lf 3473761) (lf 135253218738246) (lf 3473761) (lf 3473761)))) (node (node (node (lf 40133852274697) (lf 7379454313390888255504) (lf 9224254833649393369126) (lf 40133852274697)) (node (lf 134702591025317) (lf 9150422830154240180278) (lf 134702591025317) (lf 134702591025317)) (node (lf 119860996235410) (lf 6567788562548890320904) (lf 119860996235410) (lf 119860996235410)) (node (lf 136905775554793) (lf 111060740915220) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46732801155093) (lf 7896017195049270280216) (lf 9076743947946906239044) (lf 46732801155093)) (node (lf 4094124061) (lf 9372081028500401651824) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 134149814779924) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 127556905664532) (lf 3252619) (lf 3252619))) (node (node (lf 1319071) (lf 8855337961075482624028) (lf 1319071) (lf 1319071)) (node (lf 178126521434181) (lf 15570575464) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587295) (lf 1044943974597197894) (lf 17114587295) (lf 17114587295)) (node (lf 3506487) (lf 9002956946363166375958) (lf 3506487) (lf 3506487))) (node (node (lf 4094009381) (lf 9371783751342576058408) (lf 4094009381) (lf 4094009381)) (node (lf 14027432139) (lf 891789701160681480) (lf 14027432139) (lf 14027432139)) (node (lf 16913105068) (lf 111061681422372) (lf 16913105068) (lf 16913105068)) (node (lf 3375473) (lf 137454523727976) (lf 3375473) (lf 3375473)))) (node (node (node (lf 110512261243017) (lf 7896107262643771342864) (lf 9002956955159259398182) (lf 110512261243017)) (node (lf 65424633159703) (lf 9298239977124063477814) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 8560172030501967134728) (lf 134704738771155) (lf 134704738771155)) (node (lf 13946297033705294348346) (lf 16375513108) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 100615985504407) (lf 7822347312344609701912) (lf 8560235114981610897478) (lf 100615985504407)) (node (lf 1564735) (lf 1319052) (lf 1564735) (lf 1564735)) (node (lf 67626341195859) (lf 11946524722) (lf 67626341195859) (lf 67626341195859)) (node (lf 3490065) (lf 1108019656671526932) (lf 3490065) (lf 3490065))) (node (node (lf 98967590576260) (lf 9372080982320913285148) (lf 98967590576260) (lf 98967590576260)) (node (lf 14430052551) (lf 882796790993436705) (lf 14430052551) (lf 14430052551)) (node (lf 1810593) (lf 1126027459587686504) (lf 1810593) (lf 1810593)) (node (lf 3211591) (lf 97867675353126) (lf 3211591) (lf 3211591))) (node (node (lf 105015105872015) (lf 9150548923247225389096) (lf 105015105872015) (lf 105015105872015)) (node (lf 61029271330887) (lf 945833996200853512) (lf 61029271330887) (lf 61029271330887)) (node (lf 17114718415) (lf 1125991175838187558) (lf 17114718415) (lf 17114718415)) (node (lf 3309943) (lf 7231925407792333471780) (lf 3309943) (lf 3309943)))) (node (node (node (lf 918828892453707908) (lf 6862891440528599253016) (lf 9224254840246463135794) (lf 918828892453707908)) (node (lf 9076653869361651925142) (lf 8855365006862502707272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907539) (lf 9076743914961557405704) (lf 65427317907539) (lf 65427317907539)) (node (lf 16980598973) (lf 891803990382395412) (lf 16980598973) (lf 16980598973))) (node (node (lf 84628054252200188107194376) (lf 6715326497336932417564) (lf 1108000970611015762) (lf 84628054252200188107194376)) (node (lf 12819292319) (lf 270356) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 1044925282899525668) (lf 6241869901) (lf 6241869901)) (node (lf 3391773) (lf 6567779563046216957974) (lf 3391773) (lf 3391773))) (node (node (lf 57727112224777) (lf 9297978755151535980574) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 1157533969039278148) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023591) (lf 134149948997652) (lf 2023591) (lf 2023591)) (node (lf 3342675) (lf 134152364916786) (lf 3342675) (lf 3342675))) (node (node (lf 11879702673) (lf 9371765740242601426990) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125265038) (lf 1107960283042840584) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867061) (lf 1107993270003089476) (lf 68727597867061) (lf 68727597867061)) (node (lf 3441021) (lf 8560181053094384680996) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 10134560903) (lf 8855121781696298680336) (lf 909824992404193318) (lf 10134560903)) (node (lf 102266796662930) (lf 9371909855430677545006) (lf 102266796662930) (lf 102266796662930)) (node (lf 1728595) (lf 115457848393736) (lf 1728595) (lf 1728595)) (node (lf 1684412239320891446) (lf 1108013061212389480) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 97316511015049) (lf 7895963151853741735960) (lf 9224443991430813040690) (lf 97316511015049)) (node (lf 16711622809) (lf 9150548947436481200212) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 137448484077690) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881518900173848766) (lf 1071964470836232212) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 105014031999119) (lf 7379508363183486566428) (lf 9224480053213180903534) (lf 105014031999119)) (node (lf 2105533) (lf 11946696754) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 1098976175009464370) (lf 8523604047) (lf 8523604047)) (node (lf 3424553) (lf 9002893895968383074326) (lf 3424553) (lf 3424553))) (node (node (lf 8560118009301034107016) (lf 6863008542915004121128) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262138234951729288) (lf 1157559260625666158) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 13288718406) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162467) (lf 15973564526) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1188989886728896521) (lf 8855193839290336739344) (lf 8781541983078813581350) (lf 1188989886728896521)) (node (lf 1098981675520925874) (lf 9371846809433940754486) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48933972369429) (lf 7748380183268449107976) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641107641) (lf 1098960780235292692) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1243039680132481045) (lf 7896026202248525037592) (lf 9224416979728653418564) (lf 1243039680132481045)) (node (lf 8389107757) (lf 10805641224) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 738672811656380438) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 1044950569250865172) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 7896134290838605381660) (lf 1351717) (lf 1351717)) (node (lf 116561924391109) (lf 16509837430) (lf 116561924391109) (lf 116561924391109)) (node (lf 761937) (lf 1126008767890014278) (lf 761937) (lf 761937)) (node (lf 3375425) (lf 9076897045045469675542) (lf 3375425) (lf 3375425))) (node (node (lf 103915460010125) (lf 9298059825442386935848) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1071933686255829000) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 1098968478562287652) (lf 69826572574799) (lf 69826572574799)) (node (lf 3482023) (lf 137455329034356) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7379454317793297612932) (lf 7822347307946563190800) (lf 9224416963235979001894) (lf 7379454317793297612932)) (node (lf 101717107957911) (lf 8855337977568157040698) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 909835985507368968) (lf 134704738771141) (lf 134704738771141)) (node (lf 139654890217690) (lf 801730896981164052) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 118209782210711) (lf 9371873814539030609944) (lf 8781695123058330501190) (lf 118209782210711)) (node (lf 8523341883) (lf 91268861403174) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 14094008402) (lf 138003542139091) (lf 138003542139091)) (node (lf 3277077) (lf 91269531746326) (lf 3277077) (lf 3277077))) (node (node (lf 161631296618535) (lf 7600815249972386922526) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646665) (lf 111061814788129) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 1108019658147938420) (lf 2105553) (lf 2105553)) (node (lf 3342663) (lf 115459861659686) (lf 3342663) (lf 3342663))) (node (node (lf 1071961176731410574) (lf 9372026945722454507560) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405666967755) (lf 1107963582786486280) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132323012656) (lf 945853787812806706) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3449251) (lf 8560090981101837107236) (lf 3449251) (lf 3449251)))) (node (node (node (lf 96217938927759) (lf 7895909108658213191704) (lf 8781541989675883348018) (lf 96217938927759)) (node (lf 3825655849) (lf 9298113886230101524552) (lf 3825655849) (lf 3825655849)) (node (lf 52232641372183) (lf 9003083039456151584776) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 1071947978161569812) (lf 2089087) (lf 2089087))) (node (node (lf 828750302635278472) (lf 8855148809891132719132) (lf 1108016363773804654) (lf 828750302635278472)) (node (lf 17114325151) (lf 141300532297748) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 1125990076192342052) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 7748371183765775745046) (lf 3522845) (lf 3522845))) (node (node (lf 101716168335525) (lf 9298059819944828796958) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 1126007667169984545) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 738672811790598166) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473749) (lf 13557596228) (lf 3473749) (lf 3473749))) (node (node (lf 16174686381) (lf 8855274920576303972398) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 6124994647185017716744) (lf 7583965263) (lf 7583965263)) (node (lf 1675405039931916340) (lf 1071965572495687750) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3359103) (lf 945866983428735012) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 1204357) (lf 3506559) (lf 8560235096289913225252) (lf 1204357)) (node (lf 32439284441139) (lf 8855337970971087274030) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 8559964864919107715080) (lf 7583965201) (lf 7583965201)) (node (lf 138555110105300) (lf 127556905975912) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 927828394321764486) (lf 6420178589958019465240) (lf 1044946176170590258) (lf 927828394321764486)) (node (lf 8120639529) (lf 9372026963314640552008) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 1163404) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138711704186097745982) (lf 891810587452260372) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1286173) (lf 7600815248872875294748) (lf 9003056058540317540434) (lf 1286173)) (node (lf 401441) (lf 801729254424723478) (lf 401441) (lf 401441)) (node (lf 14832804045) (lf 945847190608822310) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 7231871356900223533078) (lf 3178789) (lf 3178789))) (node (node (lf 97318121808009) (lf 9371909846634584522782) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502125705) (lf 1157559257941311558) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098088) (lf 111060741898262) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3391835) (lf 135253084520516) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355835527) (lf 7895909104260166680592) (lf 7305793449980110340134) (lf 13355835527)) (node (lf 64324987412501) (lf 7822239241346715402292) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953392339) (lf 137448081276936) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310192311) (lf 1126034056791670900) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252833928) (lf 7600842268271616311320) (lf 9002902928456405270596) (lf 7674638256168252833928)) (node (lf 138001528610995) (lf 9372081013107238862932) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401685) (lf 97865930522644) (lf 5973401685) (lf 5973401685)) (node (lf 1056881) (lf 945864778902454292) (lf 1056881) (lf 1056881))) (node (node (lf 999903581619609750) (lf 8855256896282189807644) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 2105521) (lf 17248600134) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 1044942875085570116) (lf 17114587355) (lf 17114587355)) (node (lf 3162419) (lf 9002902903167637831702) (lf 3162419) (lf 3162419))) (node (node (lf 876589) (lf 9150404808059149271080) (lf 876589) (lf 876589)) (node (lf 119860593524939) (lf 1157562559697469558) (lf 119860593524939) (lf 119860593524939)) (node (lf 16980517069) (lf 16375726196) (lf 16980517069) (lf 16980517069)) (node (lf 3342691) (lf 130855977467986) (lf 3342691) (lf 3342691)))) (node (node (node (lf 84122371432581) (lf 9297942718657935556624) (lf 1044946175365283878) (lf 84122371432581)) (node (lf 31339772796951) (lf 7896161326730020814902) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135158293) (lf 7305712368694143107080) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056315) (lf 11945787412) (lf 2056315) (lf 2056315))) (node (node (lf 47832447000599) (lf 7600959361861928157208) (lf 9224480030123436720196) (lf 47832447000599)) (node (lf 16980091067) (lf 882780298318979080) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 1044917586318131222) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 1071984262045827092) (lf 3383707) (lf 3383707))) (node (node (lf 160532187676709) (lf 8855392004271011168284) (lf 160532187676709) (lf 160532187676709)) (node (lf 47834058006599) (lf 1157552658589745188) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 1071972169431236690) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 13557334052) (lf 3547567) (lf 3547567))) (node (node (lf 1433647) (lf 9298086847040151207976) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 9530572808) (lf 14027432077) (lf 14027432077)) (node (lf 13503584177088541573166) (lf 891803995214495782) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3277173) (lf 909818395200110628) (lf 3277173) (lf 3277173)))) (node (node (node (lf 112711552868493) (lf 9371900831738748370960) (lf 7305793456577180106802) (lf 112711552868493)) (node (lf 135802505322675) (lf 9371909862027747311674) (lf 135802505322675) (lf 135802505322675)) (node (lf 1098997070630109380) (lf 9224263824355973709832) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14020102025499227619420) (lf 1044925280483049492) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7896026205551489900678) (lf 8855401009271242670104) (lf 9076870049835984470086) (lf 7896026205551489900678)) (node (lf 8523341871) (lf 1319054) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 16778363002) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293463) (lf 115458787917846) (lf 3293463) (lf 3293463))) (node (node (lf 12282306727) (lf 9297933719155262193694) (lf 12282306727) (lf 12282306727)) (node (lf 57729796874311) (lf 1157560355305472038) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023657) (lf 97866064740372) (lf 2023657) (lf 2023657)) (node (lf 3359055) (lf 137450094542886) (lf 3359055) (lf 3359055))) (node (node (lf 7583703087) (lf 9298122878036193493036) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491851) (lf 747672307484491784) (lf 131406606491851) (lf 131406606491851)) (node (lf 16175194289) (lf 1125997772907954226) (lf 16175194289) (lf 16175194289)) (node (lf 3219847) (lf 8560172045895129923620) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 11074084997) (lf 6198790635077291409424) (lf 9224317882944665042980) (lf 11074084997)) (node (lf 102816619602099) (lf 7896161322331974303790) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448465) (lf 9224047651573859532808) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 137452510625914) (lf 2023543) (lf 2023543))) (node (node (lf 1225005489071464456) (lf 7822131139562495524888) (lf 8560235103986494619698) (lf 1225005489071464456)) (node (lf 12416639129) (lf 9150548944137946316878) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 108861181755462) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578889919) (lf 1098976173398310932) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 120958896832669) (lf 9371702679952213475356) (lf 9076897078030818508882) (lf 120958896832669)) (node (lf 1564857) (lf 1157555956185153558) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 1107976777194455078) (lf 16980353181) (lf 16980353181)) (node (lf 3326245) (lf 8560036930209727168534) (lf 3326245) (lf 3326245))) (node (node (lf 128104984289417) (lf 6715398561528040243240) (lf 128104984289417) (lf 128104984289417)) (node (lf 119310502109321) (lf 1157555960211685458) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145161) (lf 1098960781980893206) (lf 16175145161) (lf 16175145161)) (node (lf 3375457) (lf 127556637229126) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7305658333200028598407) (lf 7379409277394614468624) (lf 8781532975879558823974) (lf 7305658333200028598407)) (node (lf 103915996995749) (lf 7379535399074901999670) (lf 103915996995749) (lf 103915996995749)) (node (lf 119861130461395) (lf 7748371176069194350600) (lf 119861130461395) (lf 119861130461395)) (node (lf 113643749955258445950812216) (lf 747680004065902612) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 115460667523219) (lf 9297942723055982067736) (lf 8560235113882099269700) (lf 115460667523219)) (node (lf 137451705696443) (lf 9372062999808240975958) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973385289) (lf 115458116829204) (lf 5973385289) (lf 5973385289)) (node (lf 2105585) (lf 1107994367903711252) (lf 2105585) (lf 2105585))) (node (node (lf 270365) (lf 7600959364060951412764) (lf 270365) (lf 270365)) (node (lf 1459212463857270853) (lf 2105546) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 1126007668378386500) (lf 14967038111) (lf 14967038111)) (node (lf 3326259) (lf 1071967772055814166) (lf 3326259) (lf 3326259))) (node (node (lf 1342130966965370924) (lf 7822257249148155150376) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1679437) (lf 747674513084563464) (lf 1679437) (lf 1679437)) (node (lf 16913400012) (lf 801730903155294244) (lf 16913400012) (lf 16913400012)) (node (lf 3342697) (lf 130857453863016) (lf 3342697) (lf 3342697)))) (node (node (node (lf 110512261111941) (lf 9371765723749927010320) (lf 1126010968658100262) (lf 110512261111941)) (node (lf 65424633258023) (lf 8855401025763917086774) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400632852) (lf 9002812823478508863496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727732002907) (lf 14093533204) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1252047979033116695) (lf 9150485864056349065240) (lf 1098989373041311814) (lf 1252047979033116695)) (node (lf 12684992669) (lf 1157552656710696968) (lf 12684992669) (lf 12684992669)) (node (lf 9150562459341049888920) (lf 1125982379610947606) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3326217) (lf 1099009158747635732) (lf 3326217) (lf 3326217))) (node (node (lf 98967590600869) (lf 9371909845535072895004) (lf 98967590600869) (lf 98967590600869)) (node (lf 179226167328839) (lf 1125990077601628196) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810649) (lf 1071984264059142248) (lf 1810649) (lf 1810649)) (node (lf 3293509) (lf 134151425392676) (lf 3293509) (lf 3293509))) (node (node (lf 11142328850567662002214) (lf 9298113868637915480104) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8117504253868195217548) (lf 882783601417551880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194287) (lf 1071947980309643302) (lf 16175194287) (lf 16175194287)) (node (lf 3211639) (lf 9002758795676143108132) (lf 3211639) (lf 3211639)))) (node (node (node (lf 918820095555379332) (lf 5829873772398985314328) (lf 8781532982476628590642) (lf 918820095555379332)) (node (lf 105015642742935) (lf 9372026955618059157562) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587207) (lf 8560235080896750436360) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025498824769596) (lf 1125990074983677972) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 48929945329673) (lf 9298239960631389061144) (lf 9224480031222948347974) (lf 48929945329673)) (node (lf 12819325087) (lf 97867340562482) (lf 12819325087) (lf 12819325087)) (node (lf 1126020867820241098) (lf 891802895568650276) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3424537) (lf 135249997512726) (lf 3424537) (lf 3424537))) (node (node (lf 22542605918217) (lf 7379517371482252951582) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 1157559256599134258) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958087) (lf 115458251046932) (lf 1958087) (lf 1958087)) (node (lf 3195219) (lf 115460666966066) (lf 3195219) (lf 3195219))) (node (node (lf 7583703057) (lf 7822239238048180518958) (lf 7583703057) (lf 7583703057)) (node (lf 131405532684431) (lf 945830694041583624) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464106941382832) (lf 1044942875219787844) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3375485) (lf 9224254832549881741348) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 13221798021) (lf 7600743184681767469072) (lf 9224480012531250675748) (lf 13221798021)) (node (lf 102266796671155) (lf 8855401021365870575662) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948553) (lf 107761266884616) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 1108000966584483922) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10035389090458612408328) (lf 9371657641756916432920) (lf 9003056040948131495986) (lf 10035389090458612408328)) (node (lf 16711622837) (lf 9372026966613175435342) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 130851414311022) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099734106334) (lf 111063828299796) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1288063580436160534) (lf 8855220867485170778140) (lf 9076897090125446414440) (lf 1288063580436160534)) (node (lf 1548473) (lf 17248321572) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 111062620930098) (lf 6376054863) (lf 6376054863)) (node (lf 3260711) (lf 909824991330451478) (lf 3260711) (lf 3260711))) (node (node (lf 8560081976655523119240) (lf 7895990182247599030312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 1157559260223012968) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638012073) (lf 11141234726) (lf 15638012073) (lf 15638012073)) (node (lf 3490145) (lf 137452242026566) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40134926016521) (lf 7600815242275805528080) (lf 909835987520634918) (lf 40134926016521)) (node (lf 134702859460773) (lf 9371783759039157452854) (lf 134702859460773) (lf 134702859460773)) (node (lf 119861130453138) (lf 7231871349203642138632) (lf 119861130453138) (lf 119861130453138)) (node (lf 136905775554777) (lf 945838390622994452) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46732801187861) (lf 7379517368183718068248) (lf 9224317900536851087428) (lf 46732801187861)) (node (lf 8389107771) (lf 88520216608776) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 135249326424084) (lf 5973286937) (lf 5973286937)) (node (lf 3285391) (lf 134153975529492) (lf 3285391) (lf 3285391))) (node (node (lf 1319069) (lf 9298059818845317169180) (lf 1319069) (lf 1319069)) (node (lf 178126521466949) (lf 17248878696) (lf 178126521466949) (lf 178126521466949)) (node (lf 778333) (lf 1071965572361470022) (lf 778333) (lf 778333)) (node (lf 3522871) (lf 9003056025554968707094) (lf 3522871) (lf 3522871))) (node (node (lf 97318390243469) (lf 7600959370658021179432) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 111060070760456) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554572898476) (lf 945846091231412260) (lf 138554572898476) (lf 138554572898476)) (node (lf 3408241) (lf 134156391448686) (lf 3408241) (lf 3408241)))) (node (node (node (lf 6198790635083801870468) (lf 8855337954478412857360) (lf 9076743931454231822374) (lf 6198790635083801870468)) (node (lf 93694038668630720082395158) (lf 9372026953419035902006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330785989) (lf 8781532959386884407304) (lf 121510330785989) (lf 121510330785989)) (node (lf 13946306040904549089338) (lf 16509747220) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 118208171548823) (lf 7896134288639582126104) (lf 8781596043866528170054) (lf 118208171548823)) (node (lf 4228341815) (lf 1147009) (lf 4228341815) (lf 4228341815)) (node (lf 12765696389844770185298) (lf 13154484292) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3522833) (lf 1126034055449444372) (lf 3522833) (lf 3522833))) (node (node (lf 1368103) (lf 6420223629252828135454) (lf 1368103) (lf 1368103)) (node (lf 14430101703) (lf 882796795087323174) (lf 14430101703) (lf 14430101703)) (node (lf 1777873) (lf 1099009160358297710) (lf 1777873) (lf 1777873)) (node (lf 3227975) (lf 107763280150566) (lf 3227975) (lf 3227975))) (node (node (lf 131404458745999) (lf 9298122875837170237480) (lf 131404458745999) (lf 131404458745999)) (node (lf 1504262754990161999) (lf 1044913188003184648) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 140203773255855) (lf 882803393029505074) (lf 140203773255855) (lf 140203773255855)) (node (lf 3375481) (lf 7305712384087305895972) (lf 3375481) (lf 3375481)))) (node (node (node (lf 87420906365063) (lf 7379400274593406222360) (lf 909835988325941298) (lf 87420906365063)) (node (lf 9076626847213796245654) (lf 9298086864632337252424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 9224317867551502254088) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549821) (lf 111061814788116) (lf 16980549821) (lf 16980549821))) (node (node (lf 101715094462601) (lf 7379409283991684235292) (lf 1099005865984163944) (lf 101715094462601)) (node (lf 17114325175) (lf 1318932) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 1071946880663797796) (lf 8389369947) (lf 8389369947)) (node (lf 3440925) (lf 7231862349700968775702) (lf 3440925) (lf 3440925))) (node (node (lf 57727649128457) (lf 9371765731446508404766) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745161) (lf 1157552660737228868) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630375) (lf 135249460641812) (lf 1630375) (lf 1630375)) (node (lf 3375445) (lf 135251876560946) (lf 3375445) (lf 3375445))) (node (node (lf 16174686383) (lf 7379535394676855488558) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 1125974681820758024) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 111063963123782) (lf 66528305913909) (lf 66528305913909)) (node (lf 3473789) (lf 9002902910864219226148) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 11208302727) (lf 9297843639466133225488) (lf 7748434242956652068902) (lf 11208302727)) (node (lf 1482805) (lf 9298239972726016966702) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 127552476479496) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537855774774) (lf 1126027459721904232) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 114908697059465) (lf 8855193843688383250456) (lf 909835989533900868) (lf 114908697059465)) (node (lf 1531963) (lf 9298122900026426048596) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 82472767504404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105473) (lf 1098986069003108372) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 9371756723147742019612) (lf 122606218043535) (lf 122606218043535)) (node (lf 1515697) (lf 17248436274) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 1107983374264221746) (lf 6375989279) (lf 6375989279)) (node (lf 3522857) (lf 9076680872263355498518) (lf 3522857) (lf 3522857))) (node (node (lf 3959808045) (lf 7379517376979811090472) (lf 3959808045) (lf 3959808045)) (node (lf 8560262142083443769480) (lf 1157560360137310318) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621220008) (lf 1654926) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195235) (lf 16376217716) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1188989886728962057) (lf 9297915697060171284496) (lf 9002902911963730853926) (lf 1188989886728962057)) (node (lf 1098979476296319140) (lf 7822347328837284118582) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51132995625029) (lf 8560036922513145774088) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302812360888) (lf 1107967979624251412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1243039680132513813) (lf 8855256894083166552088) (lf 9003083072441500418116) (lf 1243039680132513813)) (node (lf 8389107741) (lf 17248092168) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 747680010911137814) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 1071972167417741332) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 8855364982673246896156) (lf 29140078370853) (lf 29140078370853)) (node (lf 112163609419908) (lf 17248993398) (lf 112163609419908) (lf 112163609419908)) (node (lf 729169) (lf 115462278053970) (lf 729169) (lf 729169)) (node (lf 3408193) (lf 91270471270436) (lf 3408193) (lf 3408193))) (node (node (lf 12684992677) (lf 9371846801737359360040) (lf 12684992677) (lf 12684992677)) (node (lf 14832738507) (lf 1107962483274858504) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574767) (lf 1107975677817045028) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506545) (lf 137455463252086) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7379454317793767399558) (lf 9298086833846011674640) (lf 9003083055948826001446) (lf 7379454317793767399558)) (node (lf 135802102669491) (lf 9150485882748046737466) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 7748524298456525225992) (lf 134705007206597) (lf 134705007206597)) (node (lf 139654890217658) (lf 882795691481792532) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 6715326495144419672198) (lf 7896161310237346398232) (lf 9003056051943247773766) (lf 6715326495144419672198)) (node (lf 4228309039) (lf 141303619879028) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139083) (lf 15570403432) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293461) (lf 97866601611286) (lf 3293461) (lf 3293461))) (node (node (lf 161631833489447) (lf 7822176178857304195102) (lf 161631833489447) (lf 161631833489447)) (node (lf 44535120453701) (lf 111061815533606) (lf 44535120453701) (lf 44535120453701)) (node (lf 1712289) (lf 1126034056657453172) (lf 1712289) (lf 1712289)) (node (lf 3457353) (lf 127554489745446) (lf 3457353) (lf 3457353))) (node (node (lf 1450033) (lf 9372062974519473537064) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 1125977981296001032) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991730552880) (lf 1044932979615137842) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3506553) (lf 9076599815166644076580) (lf 3506553) (lf 3506553)))) (node (node (node (lf 113810124972175) (lf 8855139800492854706200) (lf 9002902918560800620594) (lf 113810124972175)) (node (lf 3825655833) (lf 8855401035659521736776) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 9224443968341068857352) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243729007) (lf 1098969576328445972) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 972865490711134344) (lf 9297870667660967264284) (lf 1126030762283319406) (lf 972865490711134344)) (node (lf 516129) (lf 141303216979988) (lf 516129) (lf 516129)) (node (lf 14832853205) (lf 801732002532704294) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 8560027923010472411158) (lf 3359007) (lf 3359007))) (node (node (lf 92919941079177) (lf 9371873817837565493278) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 1126007667640188996) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 747680011045355542) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490133) (lf 115461874925636) (lf 3490133) (lf 3490133))) (node (node (lf 11879653521) (lf 9150422825756193669166) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 6567716504954852261896) (lf 5436465169) (lf 5436465169)) (node (lf 1675407238955171892) (lf 1098987170259959878) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3383707) (lf 1044946175231066148) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1204359) (lf 3539327) (lf 8781596025174830497828) (lf 1204359)) (node (lf 168228903354419) (lf 9298059828740921819182) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448525) (lf 8781325793804024987656) (lf 14027448525) (lf 14027448525)) (node (lf 138555110105268) (lf 130855440859246) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 927837190414786694) (lf 6641539518842936737816) (lf 1071967773934862386) (lf 927837190414786694)) (node (lf 8120639513) (lf 9372062992111659581512) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 90169484083236) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457138711701987074490430) (lf 945853783786012692) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10478164998020239958036) (lf 7822176177757792567324) (lf 9076843034835289964626) (lf 10478164998020239958036)) (node (lf 1056817) (lf 1157522970835828758) (lf 1056817) (lf 1056817)) (node (lf 16980353237) (lf 1044926382411153446) (lf 16980353237) (lf 16980353237)) (node (lf 3195173) (lf 7305658333195195957270) (lf 3195173) (lf 3195173))) (node (node (lf 101716168319113) (lf 9298239963929923944478) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 1157560357452955718) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551554600) (lf 945838394650017814) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473755) (lf 137452107808836) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208417415) (lf 8855139796094808195088) (lf 909834888008990758) (lf 11208417415)) (node (lf 64324987297813) (lf 7896026217641687826484) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211795902611) (lf 7231862342004387381256) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144050661371592886) (lf 1126035156303298678) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12013723795) (lf 7822203197156533583896) (lf 9076689904751377694788) (lf 12013723795)) (node (lf 104466222637234) (lf 9150666042126304673878) (lf 104466222637234) (lf 104466222637234)) (node (lf 5973401673) (lf 107761535320084) (lf 5973401673) (lf 5973401673)) (node (lf 2105599) (lf 1044943972181000212) (lf 2105599) (lf 2105599))) (node (node (lf 999903581619609742) (lf 9297978754052024352796) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105505) (lf 1654817) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 1071964472849842244) (lf 14967070879) (lf 14967070879)) (node (lf 3195187) (lf 9224263832052555104278) (lf 3195187) (lf 3195187))) (node (node (lf 483375) (lf 9297978760649094119464) (lf 483375) (lf 483375)) (node (lf 13826097355) (lf 78074721927176) (lf 13826097355) (lf 13826097355)) (node (lf 16980517037) (lf 16509943926) (lf 16980517037) (lf 16980517037)) (node (lf 3178857) (lf 134154512400466) (lf 3178857) (lf 3178857)))) (node (node (node (lf 92918464454789) (lf 7379508356586416799760) (lf 1071967773129556006) (lf 92918464454789)) (node (lf 31339772698647) (lf 8855392018564662329398) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 909824990390927368) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827377979499) (lf 13153894420) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 47832447049751) (lf 7822320290746845429784) (lf 945866985710436422) (lf 47832447049751)) (node (lf 12685058221) (lf 882780302412906504) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 1071939184082403350) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 1099005860212703252) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 9371900838335818137628) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 1157555957124677668) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 1098993767195508818) (lf 1827033) (lf 1827033)) (node (lf 3178821) (lf 115459727441956) (lf 3178821) (lf 3178821))) (node (node (lf 3288719399) (lf 9371873823335123632168) (lf 3288719399) (lf 3288719399)) (node (lf 14832738501) (lf 738668413341433864) (lf 14832738501) (lf 14832738501)) (node (lf 13503584176538449985582) (lf 111061815640102) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3309941) (lf 7748380198661611896868) (lf 3309941) (lf 3309941)))) (node (node (node (lf 112710479093893) (lf 9298122862643030704144) (lf 909834888814297138) (lf 112710479093893)) (node (lf 100617327796375) (lf 8855419042361449857082) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 945866981549686792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14020102025499227619388) (lf 1071946878649925652) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 7896026205551422750854) (lf 9298122867041077215256) (lf 9224444002425929318470) (lf 7896026205551422750854)) (node (lf 8523341855) (lf 1163393) (lf 8523341855) (lf 8523341855)) (node (lf 999920078253867210) (lf 747687707492532260) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 127553416003606) (lf 3326231) (lf 3326231))) (node (node (lf 12282355879) (lf 9371729702649489375262) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 1157562554328760358) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908935) (lf 107761669537812) (lf 1908935) (lf 1908935)) (node (lf 3457359) (lf 107764085456946) (lf 3457359) (lf 3457359))) (node (node (lf 3288702993) (lf 9372026947921477763116) (lf 3288702993) (lf 3288702993)) (node (lf 122609439694991) (lf 801715503818244104) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175145169) (lf 891820487888912452) (lf 16175145169) (lf 16175145169)) (node (lf 3244411) (lf 8781532974780047196196) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 13221568645) (lf 6420151563962208682000) (lf 9076843009546522525732) (lf 13221568645)) (node (lf 100617462112403) (lf 8855392014166615818286) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027432137) (lf 90169080578056) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 1044950571801182290) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1225023081257508872) (lf 7895918115857467949080) (lf 8781596032871411892274) (lf 1225023081257508872)) (node (lf 16711622839) (lf 9298122896727891165262) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 13557153932) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578824415) (lf 1107983372787269652) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 990895282853224588) (lf 7895981168451274506268) (lf 9224471030620763357266) (lf 990895282853224588)) (node (lf 1564849) (lf 1157559254720086038) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 1125991175703969830) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8781397859094644441110) (lf 3162407) (lf 3162407))) (node (node (lf 128105521160329) (lf 6862972514117985091624) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 1157559258746617938) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145129) (lf 1107967981235650582) (lf 16175145129) (lf 16175145129)) (node (lf 3408225) (lf 130855172161606) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 7822131135164449013776) (lf 9002893904764476096550) (lf 1122313)) (node (lf 134702859460787) (lf 7600896327959819272246) (lf 134702859460787) (lf 134702859460787)) (node (lf 981902380739747986) (lf 8560027915313891016712) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 113643749955258445145505848) (lf 882787994900283412) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29139004497941) (lf 6715425574329711493144) (lf 8781596042767016542276) (lf 29139004497941)) (node (lf 137451571470514) (lf 9372081014206750490710) (lf 137451571470514) (lf 137451571470514)) (node (lf 8120901717) (lf 127552744914964) (lf 8120901717) (lf 8120901717)) (node (lf 3187075) (lf 1126008766681628692) (lf 3187075) (lf 3187075))) (node (node (lf 270361) (lf 7822320292945868685340) (lf 270361) (lf 270361)) (node (lf 1459212463857270853) (lf 14094180434) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587343) (lf 111063963107398) (lf 17114587343) (lf 17114587343)) (node (lf 3359031) (lf 8560235088593331830806) (lf 3359031) (lf 3359031))) (node (node (lf 1417261) (lf 8855274917277769089064) (lf 1417261) (lf 1417261)) (node (lf 182525104881741) (lf 801717708613107720) (lf 182525104881741) (lf 182525104881741)) (node (lf 16913399980) (lf 882795696448110628) (lf 16913399980) (lf 16913399980)) (node (lf 3244399) (lf 134155988795496) (lf 3244399) (lf 3244399)))) (node (node (node (lf 110511187435657) (lf 7600959357463881646096) (lf 8560235097389424853030) (lf 110511187435657)) (node (lf 65424633258007) (lf 9371909859828724056118) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400518164) (lf 7305793433487435923464) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827243499579) (lf 15570108436) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100615582834835) (lf 9298059816646293913624) (lf 1107996572296069190) (lf 100615582834835)) (node (lf 16980091053) (lf 1157560353292206088) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 11007000612) (lf 1794139) (lf 1794139)) (node (lf 3440913) (lf 1108016358136594452) (lf 3440913) (lf 3440913))) (node (node (lf 94569275629700) (lf 9298239962830412316700) (lf 94569275629700) (lf 94569275629700)) (node (lf 118211393167559) (lf 1157562554194542628) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 1099005861823414376) (lf 1810641) (lf 1810641)) (node (lf 3342661) (lf 135250937036836) (lf 3342661) (lf 3342661))) (node (node (lf 97318524477583) (lf 9371900844932887904296) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 891790800672309256) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 1098969578073915430) (lf 140203907735759) (lf 140203907735759)) (node (lf 3252619) (lf 9076545771971115532324) (lf 3252619) (lf 3252619)))) (node (node (node (lf 918828891648401540) (lf 6420169582758764707864) (lf 9002893911361545863218) (lf 918828891648401540)) (node (lf 7010591510958326464662) (lf 9372062984415078187066) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 8781596009781667708936) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599029) (lf 801731996492808212) (lf 16980599029) (lf 16980599029))) (node (node (lf 84628054252200188107210772) (lf 9372026936926361485336) (lf 1044950575827714130) (lf 84628054252200188107210772)) (node (lf 17114325179) (lf 141302814589032) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967331868874) (lf 111061681405988) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522841) (lf 137449020801046) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241189) (lf 7600878300367170224158) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 1157560356110778418) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958055) (lf 127552879132692) (lf 1958055) (lf 1958055)) (node (lf 3277139) (lf 127555295051826) (lf 3277139) (lf 3277139))) (node (node (lf 11879702701) (lf 7896026214343152943150) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 1044909887320129544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 1071964472984059972) (lf 2007157) (lf 2007157)) (node (lf 3391869) (lf 909835987386417188) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 882795696314450053) (lf 7822104113566684741648) (lf 7231925408891845099558) (lf 882795696314450053)) (node (lf 100067639189650) (lf 9150548926545760272430) (lf 100067639189650) (lf 100067639189650)) (node (lf 14027399313) (lf 108860778528776) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537923154006) (lf 1071984264193359976) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 79724190736521) (lf 6715371531134182948888) (lf 9224416969833048768562) (lf 79724190736521)) (node (lf 12416524441) (lf 9372081009808703979598) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 134149949194356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099733975230) (lf 945863679390810132) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1288081174635479071) (lf 9297942725255005323292) (lf 9224480049914646020200) (lf 1288081174635479071)) (node (lf 1548465) (lf 11141390374) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 945853787678588978) (lf 8523604055) (lf 8523604055)) (node (lf 3309863) (lf 7305793441184017317910) (lf 3309863) (lf 3309863))) (node (node (lf 8560118005452542083208) (lf 9297942731852075089960) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 1157560359734657128) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 11946541106) (lf 136905372803273) (lf 136905372803273)) (node (lf 3514795) (lf 14094516306) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 7822176171160722800656) (lf 7748524314949199642662) (lf 40134926082057)) (node (lf 846777897163571364) (lf 8855337975369133785142) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1744981) (lf 7305658325498614562824) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 1044917583901540372) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1243022086335823893) (lf 7600878297068635340824) (lf 9003056050843736145988) (lf 1243022086335823893)) (node (lf 4094074925) (lf 141296774742024) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 137448349712404) (lf 8120901657) (lf 8120901657)) (node (lf 3318163) (lf 135253487173652) (lf 3318163) (lf 3318163))) (node (node (lf 1319065) (lf 9371846795140289593372) (lf 1319065) (lf 1319065)) (node (lf 117111747322053) (lf 17248927854) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 1098987170125742150) (lf 778329) (lf 778329)) (node (lf 3359035) (lf 9076843001849941131286) (lf 3359035) (lf 3359035))) (node (node (lf 11879686309) (lf 7896107275837910876200) (lf 11879686309) (lf 11879686309)) (node (lf 121509793849541) (lf 945832896689225736) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 1044925283033743396) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 135255903092846) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7379382255801213173892) (lf 9150485859658302554128) (lf 9003056034351061729318) (lf 7379382255801213173892)) (node (lf 93696104730989123407757334) (lf 9372062982216054931510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206611) (lf 9076680864566774104072) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067032763) (lf 16778215444) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100615985488019) (lf 8855364980474223640600) (lf 9002956972751445442630) (lf 100615985488019)) (node (lf 4228341807) (lf 2105484) (lf 4228341807) (lf 4228341807)) (node (lf 1558312547588472923) (lf 13288702022) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3178773) (lf 1126035154961088532) (lf 3178773) (lf 3178773))) (node (node (lf 30239724216359) (lf 6715371534432717832222) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036103) (lf 1157532867514368038) (lf 14430036103) (lf 14430036103)) (node (lf 2105561) (lf 1108016359613055086) (lf 2105561) (lf 2105561)) (node (lf 3260743) (lf 108862791794726) (lf 3260743) (lf 3260743))) (node (node (lf 855780697969049742) (lf 9371909852132142661672) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12322920488879407095878) (lf 1071934785767456776) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1144046262788145326) (lf 891810592284262450) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3408249) (lf 909824992269975588) (lf 3408249) (lf 3408249)))) (node (node (node (lf 96216999387271) (lf 7600761203478323494936) (lf 7748524321546269409330) (lf 96216999387271)) (node (lf 9076653869361651826838) (lf 7896161336625625464904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 9003056017858387312648) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664395965) (lf 945847186716147732) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 119307280507017) (lf 7822131141761518780444) (lf 1108013065238921320) (lf 119307280507017)) (node (lf 12819226783) (lf 1056788) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 1098968478428069924) (lf 8389369941) (lf 8389369941)) (node (lf 3473693) (lf 7305649325995941199894) (lf 3473693) (lf 3473693))) (node (node (lf 89464347826477860678582280) (lf 7822320294045380313118) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877768) (lf 1157555959272161348) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1108016365787725990) (lf 137448483930132) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3391829) (lf 137450899849266) (lf 3391829) (lf 3391829))) (node (node (lf 11879686313) (lf 7600896323561772761134) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 82472499068936) (lf 5436465229) (lf 5436465229)) (node (lf 1675407239156768852) (lf 945864782929084486) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3506557) (lf 9076689887159191650340) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 13355786375) (lf 6198808649475800924176) (lf 8560090982201348735014) (lf 13355786375)) (node (lf 31339638579237) (lf 9372026949020989390894) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823237144659) (lf 130851011411976) (lf 185823237144659) (lf 185823237144659)) (node (lf 17114800375) (lf 1108016359747272814) (lf 17114800375) (lf 17114800375))) (node (node (lf 7674566190327676371080) (lf 9297915701458217795608) (lf 7748524331441874059332) (lf 7674566190327676371080)) (node (lf 8254873651) (lf 9371909876321398472788) (lf 8254873651) (lf 8254873651)) (node (lf 9076798002144061472918) (lf 1146900) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056895) (lf 1107993268392067092) (lf 1056895) (lf 1056895))) (node (node (lf 122608365592719) (lf 7379517370382741323804) (lf 122608365592719) (lf 122608365592719)) (node (lf 1515681) (lf 13154656324) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 891820487754694724) (lf 8523603999) (lf 8523603999)) (node (lf 3244331) (lf 9224254824853300346902) (lf 3244331) (lf 3244331))) (node (node (lf 385069) (lf 7822239234749645635624) (lf 385069) (lf 385069)) (node (lf 8560262142083443753096) (lf 1157562559160598638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8255299691) (lf 14094024786) (lf 8255299691) (lf 8255299691)) (node (lf 3228003) (lf 16510435446) (lf 3228003) (lf 3228003)))) (node (node (node (lf 92918464454791) (lf 7379481334988652527632) (lf 9076689888258703278118) (lf 92918464454791)) (node (lf 1098981675319574692) (lf 7896134305132256542774) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 51132995624981) (lf 8781397851398063046664) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445854497302812229816) (lf 1125982378402168852) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237015) (lf 9297978751853001097240) (lf 9224444001326417690692) (lf 1237015)) (node (lf 12685107381) (lf 747672307484598280) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 882787999732498454) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 1098993765584617492) (lf 3482023) (lf 3482023))) (node (node (lf 1315079681447624741) (lf 9298086840443081441308) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 116561655931012) (lf 17249026170) (lf 116561655931012) (lf 116561655931012)) (node (lf 1056849) (lf 127556905959528) (lf 1056849) (lf 1056849)) (node (lf 3440961) (lf 97867541135396) (lf 3440961) (lf 3440961))) (node (node (lf 11611185293) (lf 7822347321140702724136) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849485) (lf 1125976881784373256) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856700463) (lf 1125990076326559780) (lf 62129856700463) (lf 62129856700463)) (node (lf 3539313) (lf 6567788577942053109796) (lf 3539313) (lf 3539313)))) (node (node (node (lf 7379454317793767399556) (lf 7896161305839299887120) (lf 9224443984833743274022) (lf 7379454317793767399556)) (node (lf 101717107859607) (lf 9371846811632964010042) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 8560181037701221892104) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 138555311210682) (lf 891802890870751252) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 7895918115861830975622) (lf 8855392002071987912728) (lf 9076843028238220197958) (lf 7895918115861830975622)) (node (lf 4228309023) (lf 88520753528854) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 15973056622) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326229) (lf 107762206408726) (lf 3326229) (lf 3326229))) (node (node (lf 161631833538599) (lf 7895963155152276619294) (lf 161631833538599) (lf 161631833538599)) (node (lf 48933166964805) (lf 1157552658723962918) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445732885817342951584) (lf 82472901722132) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490121) (lf 130853024677926) (lf 3490121) (lf 3490121))) (node (node (lf 3288719405) (lf 9372080988917983051816) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 675614712372822024) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161131920359472) (lf 1071954577379409970) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539321) (lf 7305793448880598712356) (lf 3539321) (lf 3539321)))) (node (node (node (lf 113811198713999) (lf 9297861658262689251352) (lf 9076689894855773044786) (lf 113811198713999)) (node (lf 3825639449) (lf 9150548940839411433544) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 9076897037348888281096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243728991) (lf 1107976775717404692) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 972878685320454294) (lf 9371657643955939688476) (lf 1108019662308687988) (lf 972878685320454294)) (node (lf 1056831) (lf 141303619682324) (lf 1056831) (lf 1056831)) (node (lf 14832853197) (lf 882796795825520678) (lf 14832853197) (lf 14832853197)) (node (lf 3440927) (lf 9076536757075279380502) (lf 3440927) (lf 3440927))) (node (node (lf 128104447402149) (lf 7896161313535881281566) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 1157540566243360838) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 801723206573899798) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539285) (lf 127556503011396) (lf 3539285) (lf 3539285))) (node (node (lf 16174686377) (lf 9297996778346138517550) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 7231799291609604079624) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028021) (lf 1107994369514717254) (lf 139104933028021) (lf 139104933028021)) (node (lf 3408255) (lf 1071967772995338276) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 9798992004) (lf 5756068777307456864272) (lf 9002956954059747770404) (lf 9798992004)) (node (lf 168229171789875) (lf 9298086850338686091310) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448521) (lf 9002686722688942260232) (lf 14027448521) (lf 14027448521)) (node (lf 136355885252788) (lf 134153975742580) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 927837191354318991) (lf 7379409281792660979736) (lf 1107996570953891890) (lf 927837191354318991)) (node (lf 12416639157) (lf 7896161339924160348238) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 97866065477682) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578889967) (lf 1044932977064558612) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1279072875734892573) (lf 7895963154052764991516) (lf 9224416987425234813010) (lf 1279072875734892573)) (node (lf 96718788214909369626001440) (lf 1157533965952270358) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 1071947980175425574) (lf 16980353229) (lf 16980353229)) (node (lf 3260709) (lf 909818394260586518) (lf 3260709) (lf 3260709))) (node (node (lf 128105521160357) (lf 9372026940224896368670) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 141302815080552) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361843598065704) (lf 1044917586452348950) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3539291) (lf 13557612614) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355901063) (lf 9297861653864642740240) (lf 7748515307749944885286) (lf 13355901063)) (node (lf 101716973740197) (lf 9371765743541136310324) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410819158163) (lf 7305649318299359805448) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 10066509844) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 7895990173451506008088) (lf 1044946177378549828) (lf 14161207443)) (node (lf 1126004373065261234) (lf 9298239994716249522262) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901719) (lf 108861046964244) (lf 8120901719) (lf 8120901719)) (node (lf 2105597) (lf 1071965570347876372) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627843072142) (lf 9371765730346996776988) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445588753034933305504) (lf 1654945) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 1098986070614114372) (lf 14967038159) (lf 14967038159)) (node (lf 3277107) (lf 945866982489210902) (lf 3277107) (lf 3277107))) (node (node (lf 876591) (lf 9371765736944066543656) (lf 876591) (lf 876591)) (node (lf 14631403723) (lf 76974940913672) (lf 14631403723) (lf 14631403723)) (node (lf 16174915757) (lf 16778379386) (lf 16174915757) (lf 16174915757)) (node (lf 3211625) (lf 135254024044626) (lf 3211625) (lf 3211625)))) (node (node (node (lf 110510650499205) (lf 7822239221555506102288) (lf 1098989370893828134) (lf 110510650499205)) (node (lf 34638307680279) (lf 9298113876334496874550) (lf 34638307680279) (lf 34638307680279)) (node (lf 51132995510293) (lf 7748434226463977652232) (lf 51132995510293) (lf 51132995510293)) (node (lf 69827377979483) (lf 13288128532) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1252047977422454807) (lf 7896107267041817853976) (lf 1044946177512767558) (lf 1252047977422454807)) (node (lf 12685058205) (lf 1157532865501102088) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 1098960781846675478) (lf 14564270233) (lf 14564270233)) (node (lf 3211529) (lf 1108013059601661972) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063557) (lf 8855401011470265925660) (lf 99517145063557) (lf 99517145063557)) (node (lf 179225630408775) (lf 1157559255659610148) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827025) (lf 1108000966450266194) (lf 1827025) (lf 1827025)) (node (lf 3195205) (lf 127554355527716) (lf 3195205) (lf 3195205))) (node (node (lf 61026184060967) (lf 7896161319033439420456) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 747675612596191240) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 945847190743040038) (lf 17114734831) (lf 17114734831)) (node (lf 3342709) (lf 8560036937906308562980) (lf 3342709) (lf 3342709)))) (node (node (node (lf 112711552966797) (lf 9298239956233342550032) (lf 7748515314347014651954) (lf 112711552966797)) (node (lf 135801968418983) (lf 9150666026733141884986) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269854716100) (lf 1044946173352017928) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 114852675792889672658288700) (lf 1098968476816801812) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 9371909843336049639448) (lf 9076897071433748742214) (lf 1253401)) (node (lf 12819325111) (lf 2105486) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967399051474) (lf 801730903021076516) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3375385) (lf 130851950936086) (lf 3375385) (lf 3375385))) (node (node (lf 819750800968704134) (lf 6715425577628246376478) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57730333745223) (lf 1157552659529269298) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908903) (lf 108861181181972) (lf 1908903) (lf 1908903)) (node (lf 3539279) (lf 108863597101106) (lf 3539279) (lf 3539279))) (node (node (lf 3288670225) (lf 6863008546213539004462) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 882780298318872584) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175145137) (lf 111063828906052) (lf 16175145137) (lf 16175145137)) (node (lf 3277179) (lf 9002893903664964468772) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 11074117765) (lf 6715299469142098378768) (lf 9224416962136467374116) (lf 11074117765)) (node (lf 102816485367955) (lf 9298113871936450363438) (lf 102816485367955) (lf 102816485367955)) (node (lf 16174948557) (lf 91268592222216) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511223) (lf 1071972169565454418) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1225023082331373585) (lf 8855148807692109463576) (lf 9002956961756329164850) (lf 1225023082331373585)) (node (lf 12416622761) (lf 9371909873022863589454) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 115458251522130) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578824383) (lf 1125997771565187092) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 990895282853224588) (lf 7822203199355556839452) (lf 9003083092232709718120) (lf 990895282853224588)) (node (lf 1564833) (lf 1157560354231730198) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 882803392895287346) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 9076545764274534137878) (lf 3211559) (lf 3211559))) (node (node (lf 6789194545579406164104) (lf 7379481348182792060968) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035209) (lf 1157560358258262098) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016073) (lf 1125982379745165334) (lf 16712016073) (lf 16712016073)) (node (lf 3440993) (lf 134153707094086) (lf 3440993) (lf 3440993)))) (node (node (node (lf 22541666230281) (lf 6862945479326081286160) (lf 9076680881059448520742) (lf 22541666230281)) (node (lf 134702322573477) (lf 8855274924974350483510) (lf 134702322573477) (lf 134702322573477)) (node (lf 117661972979858) (lf 9076536749378697986056) (lf 117661972979858) (lf 117661972979858)) (node (lf 113643749955257345633878072) (lf 891795194289242132) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46731190542357) (lf 7379508360984463310872) (lf 9002956971651933814852) (lf 46731190542357)) (node (lf 137451705688242) (lf 9372063014101892137072) (lf 137451705688242) (lf 137451705688242)) (node (lf 5973385241) (lf 130851279847444) (lf 5973385241) (lf 5973385241)) (node (lf 3219847) (lf 115462277578772) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 7896107269240841109532) (lf 270353) (lf 270353)) (node (lf 178125984563269) (lf 17248698450) (lf 178125984563269) (lf 178125984563269)) (node (lf 14966972575) (lf 945864782794866758) (lf 14966972575) (lf 14966972575)) (node (lf 3424567) (lf 8781596017478249103382) (lf 3424567) (lf 3424567))) (node (node (lf 3288703013) (lf 9150422822457658785832) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082885) (lf 882782501905924104) (lf 114912724082885) (lf 114912724082885)) (node (lf 16107798700) (lf 891802895702868004) (lf 16107798700) (lf 16107798700)) (node (lf 3285391) (lf 135255500439656) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110512261177481) (lf 7822320286348798918672) (lf 8781596026274342125606) (lf 110512261177481)) (node (lf 34638307581975) (lf 9150666024534118629430) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 7748515291257270468616) (lf 119311307530437) (lf 119311307530437)) (node (lf 13946306041455445885018) (lf 15972810772) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 118207768879251) (lf 9371846792941266337816) (lf 1126010970805583942) (lf 118207768879251)) (node (lf 16980091037) (lf 1146913) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978131) (lf 11141218342) (lf 67626206978131) (lf 67626206978131)) (node (lf 3457297) (lf 1126030756914511892) (lf 3457297) (lf 3457297))) (node (node (lf 98967322140804) (lf 9372026939125384740892) (lf 98967322140804) (lf 98967322140804)) (node (lf 13893181639) (lf 1157522971909570598) (lf 13893181639) (lf 13893181639)) (node (lf 2105565) (lf 1108013061078171752) (lf 2105565) (lf 2105565)) (node (lf 3162439) (lf 137449960325156) (lf 3162439) (lf 3162439))) (node (node (lf 131403519221903) (lf 8855401018067335692328) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806791) (lf 111060204978184) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507191861423) (lf 1107976777328672806) (lf 132507191861423) (lf 132507191861423)) (node (lf 3277175) (lf 9224119724561060380708) (lf 3277175) (lf 3277175)))) (node (node (node (lf 918828892453732493) (lf 6715317487938654404632) (lf 9076680887656518287410) (lf 918828892453732493)) (node (lf 9076653869361651925158) (lf 7822347338732888768584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641470535) (lf 9002956938666584981512) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980599005) (lf 882796790993436692) (lf 16980599005) (lf 16980599005))) (node (node (lf 84628054252200188107210760) (lf 9372080980121890029592) (lf 1071972173591986258) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 141303217242222) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 945846091097194532) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 6125057705276382412822) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241161) (lf 7822239229252087496734) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 1157562555134066738) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023623) (lf 130851414065172) (lf 2023623) (lf 2023623)) (node (lf 3293523) (lf 130853829984306) (lf 3293523) (lf 3293523))) (node (node (lf 11879702697) (lf 9150404811357684154414) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 1098953083653881864) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 1098986070748332100) (lf 68727597867093) (lf 68727597867093)) (node (lf 3416479) (lf 7748524313849688014884) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 9597689991) (lf 7895891089861657165840) (lf 7305712385186817523750) (lf 9597689991)) (node (lf 102266662445202) (lf 9298122879135705120814) (lf 102266662445202) (lf 102266662445202)) (node (lf 16174948497) (lf 13557104648) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537923153974) (lf 1099005861957632104) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 114908697059469) (lf 6862945483724127797272) (lf 9076870038840868192306) (lf 114908697059469)) (node (lf 16711622825) (lf 8855401042256591503444) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 135249460822134) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099197104318) (lf 1044942872669356052) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960982613844549654) (lf 9371729701549977747484) (lf 9224471046013926146158) (lf 10551960982613844549654)) (node (lf 1548449) (lf 17248337958) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 1044932979480920114) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 7748515298953851863062) (lf 3326247) (lf 3326247))) (node (node (lf 8560118009301034123400) (lf 9371729708147047514152) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 1157562558757945448) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 13154500676) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539297) (lf 15570911336) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1188989885655154697) (lf 7895963147455695224848) (lf 8560181054193896308774) (lf 1188989885655154697)) (node (lf 9002857885867424759972) (lf 9150485880549023481910) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369477) (lf 909818393321062408) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641238713) (lf 1071939182068416532) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243039678521868309) (lf 7822239225953552613400) (lf 9076843027138708570180) (lf 1243039678521868309)) (node (lf 4094009373) (lf 1157507576733286408) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 10067476502) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 137452510461972) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 7822347314543632957468) (lf 1319057) (lf 1319057)) (node (lf 117111747289221) (lf 17248977012) (lf 117111747289221) (lf 117111747289221)) (node (lf 778273) (lf 1107994369380499526) (lf 778273) (lf 778273)) (node (lf 3350935) (lf 9224443976037650251798) (lf 3350935) (lf 3350935))) (node (node (lf 11879686285) (lf 8855337967672552390696) (lf 11879686285) (lf 11879686285)) (node (lf 13758980293) (lf 1044912088491556872) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574827) (lf 1071946880798015524) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457393) (lf 137454926381166) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7379454313395251101828) (lf 9298059812248247402512) (lf 9076843010646034153510) (lf 7379454313395251101828)) (node (lf 101717107957927) (lf 9372080996614564446262) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 9224254817156718952456) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204578660539) (lf 747687700647411732) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 118208171532435) (lf 9298086838244058185752) (lf 9076743949046417866822) (lf 118208171532435)) (node (lf 4228341791) (lf 91268860657697) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439179) (lf 1654924) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195157) (lf 90170020102166) (lf 3195157) (lf 3195157))) (node (node (lf 1324087980348211239) (lf 7379454321087469649950) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 963883583378350214) (lf 1157533967026012198) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1777825) (lf 1126030758122569838) (lf 1777825) (lf 1777825)) (node (lf 3293511) (lf 13557350438) (lf 3293511) (lf 3293511))) (node (node (lf 1071961176731410598) (lf 9298239969427482083368) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858300615) (lf 1098956383531728904) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 111062620946482) (lf 1974385) (lf 1974385)) (node (lf 3424633) (lf 7748434241857140441124) (lf 3424633) (lf 3424633)))) (node (node (node (lf 113809185431687) (lf 7822122132363240767512) (lf 8560181060790966075442) (lf 113809185431687)) (node (lf 9076653868811560468630) (lf 8855392028460266979400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003799) (lf 9076842994153359736840) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513900345000124) (lf 1044926379994693652) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119309428007063) (lf 7895918118056491204636) (lf 1126027463748436072) (lf 119309428007063)) (node (lf 17114325167) (lf 2105364) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 1107975677682827300) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 909817294748942358) (lf 3490077) (lf 3490077))) (node (node (lf 97318121824421) (lf 8855337962174994251806) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 1157559257807093828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 10067492886) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 108864805060676) (lf 3424597) (lf 3424597))) (node (node (lf 11879686289) (lf 8043618181331607306286) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 6051207670890045292552) (lf 5436465225) (lf 5436465225)) (node (lf 1675407239156768820) (lf 1044943974731415622) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3539325) (lf 9224263839749136498724) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 10134610055) (lf 7379400270195359711248) (lf 8781451911086266007590) (lf 10134610055)) (node (lf 29140480991253) (lf 9372062977818008420398) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505580115) (lf 134149546344456) (lf 185823505580115) (lf 185823505580115)) (node (lf 16712130775) (lf 1126030758256787566) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674638256168252850316) (lf 9371702677753190219800) (lf 8560181070686570725444) (lf 7674638256168252850316)) (node (lf 11585104751533025091634) (lf 9298239993616737894484) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076798001593970114710) (lf 90169349013524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056893) (lf 1126007667169984532) (lf 1056893) (lf 1056893))) (node (node (lf 855771900802154638) (lf 7822239228152575868956) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 2105529) (lf 17248583748) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 111063828889668) (lf 14967070935) (lf 14967070935)) (node (lf 3326251) (lf 909835986446893078) (lf 3326251) (lf 3326251))) (node (node (lf 483373) (lf 7896026211044618059816) (lf 483373) (lf 483373)) (node (lf 120410416455883) (lf 1157560360539963508) (lf 120410416455883) (lf 120410416455883)) (node (lf 909419) (lf 15570419816) (lf 909419) (lf 909419)) (node (lf 3260771) (lf 16778870906) (lf 3260771) (lf 3260771)))) (node (node (node (lf 110510650499207) (lf 7822203192758487072784) (lf 9224263840848648126502) (lf 110510650499207)) (node (lf 1098981675520925860) (lf 9298086854736732602422) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 9076545756577952743432) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302006923448) (lf 11006148628) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 30238650343447) (lf 9371765728147973521432) (lf 9076897070334237114436) (lf 30238650343447)) (node (lf 12685107373) (lf 747672313591545864) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 891795198987255830) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 1108000964973576212) (lf 3514795) (lf 3514795))) (node (node (lf 160531650773029) (lf 7896161312436369653788) (lf 160531650773029) (lf 160531650773029)) (node (lf 116561924366468) (lf 1157516374705487908) (lf 116561924366468) (lf 116561924366468)) (node (lf 663585) (lf 130855440842862) (lf 663585) (lf 663585)) (node (lf 3473729) (lf 107763145932836) (lf 3473729) (lf 3473729))) (node (node (lf 12684992653) (lf 7896134297435675148328) (lf 12684992653) (lf 12684992653)) (node (lf 13758980237) (lf 78074452541448) (lf 13758980237) (lf 13758980237)) (node (lf 61030076637231) (lf 801732002666922022) (lf 61030076637231) (lf 61030076637231)) (node (lf 3178869) (lf 7231871364596804927524) (lf 3178869) (lf 3178869)))) (node (node (node (lf 95117487743109) (lf 8855391997673941401616) (lf 9076897053841562697766) (lf 95117487743109)) (node (lf 105015642841255) (lf 8855364999165921312826) (lf 105015642841255) (lf 105015642841255)) (node (lf 990910679573217476) (lf 8781541966586139164680) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 139654822838458) (lf 111061680554004) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 7896026205551489900690) (lf 9298113859841822457880) (lf 9224416980828165046342) (lf 7896026205551489900690)) (node (lf 8523341879) (lf 141297311662102) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 16375709812) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211543) (lf 108861718052886) (lf 3211543) (lf 3211543))) (node (node (lf 100617059377319) (lf 8855193846986918133790) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 1157555957258895398) (lf 57729259987013) (lf 57729259987013)) (node (lf 2900074) (lf 1163284) (lf 2900074) (lf 2900074)) (node (lf 3539273) (lf 134151559610406) (lf 3539273) (lf 3539273))) (node (node (lf 3288719401) (lf 9297978762848117375020) (lf 3288719401) (lf 3288719401)) (node (lf 122609439695047) (lf 9126969352) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194345) (lf 1098976175143682098) (lf 16175194345) (lf 16175194345)) (node (lf 3187075) (lf 909834887874773028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 113811198828687) (lf 9371648634557661675544) (lf 9224263847445717893170) (lf 113811198828687)) (node (lf 8120639541) (lf 9298122893429356281928) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 9530605588) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243728959) (lf 1125991174495322132) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 7969822190145161576584) (lf 6715371533333206204444) (lf 1126035160329830518) (lf 7969822190145161576584)) (node (lf 466993) (lf 141303753916436) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 891803995080278054) (lf 16980353243) (lf 16980353243)) (node (lf 3490079) (lf 9224110709665224228886) (lf 3490079) (lf 3490079))) (node (node (lf 97318121824393) (lf 8855392005370522796062) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 1157552660871446598) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 882787999866716182) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424599) (lf 130855037943876) (lf 3424599) (lf 3424599))) (node (node (lf 16174686353) (lf 9371783754641110941742) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 7305586267904576503816) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 1126008768024232006) (lf 136905641074869) (lf 136905641074869)) (node (lf 3441023) (lf 1107996570014367780) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p31169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a943548a5514ae15542a785ed0bde292423383b7066a166c5c34237865604f63a691730285012e35586a70b560eac2d681ad08ba1aa418f831902d2012c3018605086a115c10d8145046a02a410c829b04fe159c2b18561027a0c8c18f831906222cfc5a48b450d6e08dc5a5413d827a1c0c38486ad0d6a1c343a5833302b62d5213fcb4316e609fc09e46af8e12071e3c4874a80971a9402586ab0d4e16b418f8319038e2ddc513427f8e1646a4199423782b6167438787130d5e1acc3f087cf0ca6186c26684690865071e35286a914aa28e425886ab14a60ffc353845d14ae1a6c19183110be209fc5c9862f0ace15843eb8b6117321aec3da85dd038e075c4f8404b8b261a9435586a70b5a16ac56d845d0d52295452b831f172617c451382370152012a56dc6a90d4e15642aa8603066a164c8fb445d8d4a1aa452a86ab14a61a9c2ac85550aee15ec2bc89a7147211742d685ab0c0647d419a839288bb1a943558a530d5229542bc8a390af6269c2bb85590aaa0c8c18f845d032e28ce2b9839a88bb117435286a914aa1a9c52b86ab14a615ec4d3831f0b5a08dc51385f116d62b6c0bd8b6123d21adc5d08a3295b71a943548a550d4e295c51385f115b52d1e5b58adba3ce2d1a22ec45d0d4a1aac52986a914aa15e451c857b134e15dc054821500971aac3538323063e16b40a281990082012c003445d8d4a1aac52986a914aa15e451c86a723e216b42d5845d07920cd456d4b8d8fb21fc256dc6a70d4a295c3548a55149217bc56d445d8d4a1aac52986a914aa15ec4d3831f063211745bbc145047d1bb636086ec88bb1a943548a550d4e295c51385f1171a15542a7845d16ee29242208afca3e31a943558a530d5229542bc8a390af6269c2bb86a70ab215542d691f123ef0e4c8fac6a90d4e0c8c18f86050ae647ce0a28190a3e31aac35385ab0d4a294c3548a550af228e419a860297432e8414e8b6aa3df0cbc3a2c55f0e8a1f7c3cc51ed8aaa0c9418f80fd003204028f5c10f124d47a65b0831906221adc15451e7843e2bf28f2c29d22d1478e35586a70b5547862ac8555002200241ce51df8e1a1b163ef86c4a3bb45c40ae51a18e2e46841a451db844a050a8ecc6a50a5a15728e7c40d239d475e2a086810ff21e2a8eac2c723a704cc08551d1885e13928e7c3350729473625f8460a387101c29091c9238615741cf91cb897e0cfa8e4c4fb09fa0cfa8e1c407238615728e3c18f0ace066239cc739060d47160a28198a3870dec1f751638d821e5a36fd1630dbd470635d87d69317269c171898a821b04cc284806780ce04323bac7ef0ee91e4e35f87930a811ce639c87f98ff61fe28dfc39f09c946f63f186dea377065c014839aa373131431f51b78546097c10951b58546097c10c4b4d83ea0b140a281c096972d2c5a68326846f05141628236a3670b140fa832681f304d407c40ff826a03fa08fc13105d6047a8d8c02b000d462e8c5870e8d0b1a7428a86848e6b1fec39a51af8d3a1a128d6c7cd0fc9469e3d887638ff61d8a8b6d17102b11e6e3cd855e966f1c4c370c7af0dc12c4e2a78549064a0c4427380a702452aee2a785490152139a4d7c559064a0c8c031809e935b1aac35489af135215e44d6476d8f121d5a35bd16d0eda1a9c352865b0ac22ccc35b816902de05b455d8b130016053c107912d15cd2cbe3148b368d6f1db42b48b3b0d4e1a9432c8b2b09c62cbc8d38473099a1aac57383e70baa070c0ac871708421adc3b851aba28a1c328cac6ab0d52465238fc6b70e3d46a635b874ca34f1db42b58b22a34b1adc38b51a38e2e0d2c8d0c6b70eb11d4635787510695467e00c8056a33b123c01380e4a337002c0a6515ba2b605728abc24b22ae452a8ccc00d0675465e0068006949f1aac354857d0afe293a8cac57d0afe2a928c9c47323230d2c8c7c421231b1d448c5c7e30ed51db635386a50eda19628c4c4611491460621f917aa2e71adc385476da2ca1db45974af78d561a9c8b7479f80220ee419f476d8d4e45b42a7854922ca139435586a90aaa0c8c18c876d0c0644e422f879f038216b23cfc6ab0d4e0ee42d5476d899a1db45cc9181083e1da4356874522e51db659b84cd0b3e157c3cf86b30eda107c2218af6a30f44cc3b446d58fbe1b528c2c24b08e645a28c1c019000d46062218afaa2ff081c8b3841ea2fb1e243b75179a2f2157a8bdc55f083e45e63cf91778f5e1db28bac39f0b5545ce35586a70b560eac1db8b75087e0cca8b8c55f0e1e1f8c3cd516f876e16aa8b6c6a70d4a45ae18c8311054a196a8b4c4210412459e3b787890e5145962718b2aa2c71f8c392516182da056a8afc24b227b157c89e8208a2bb0044003515b8e1e1abc3928208a2b302c457e515782ba455688e8724a2a708148a8c725229f1abc387815aa29b0924587514b849608228a4c79f0abd451e39191458fbe1c0a8a1d143227a157a8a1c221040d4506111913f8abe081c89ec79f0e4f1ebc393513b812a005c0424a1f8c26287a89cc6a90d4e08bc30251378046001a89ac6af0e1e055a899c7df0e8944c6052912f803e001a896c017000d44ae3cd91298fc61d4238ec7cd0e391ac60ae86b10e21449e35891258f3a157a891c6af0e1e0572890c48f0865447e3e6879ca23b1f8c3874b0b83922c2a88dc1c91721) (ReplayFast.packedGroup 6 0x1c2c07641d58e7a0c1a06bc5550a9215cc24e40758d4a1aa43558aaf0a920c9418880750c222aa406b812280eb1524192831100ea048a046cb6d0d561a9418f8319001e08d45a48aff043e28a203ac0bd007a054c35286a90d562abc06688ed050a12d43538ab10d36153c19283190622023408585ed129e18ac27c82bb0fa61f5436186b90e5a1fb412a866705a6190c1548a6a807b00a435586a50d522abc03a803d000e07544c380d501ae2dda0eac6a70d4a1aac5588319007a01d401480070a9e0c94085894f05760334476808d0bda029405e86a9155e0a1425a812d0d360c8c18f831103aa1ae4374873b0faa03bc317862b005a15dc305819704de2764024817314ad075635386a50d562ac418c854f064a042c4a782bb09f20334476812d0de2041a046c6a70d4a1aac55886a9155e15542a78325063e0c6405280a7047211840858a29154212c42f88afc807b01d401486a50d5603344768549064a0c7c18c8311007a001c0ea83eb07de023411c43ef8d561aa435386a50aaa152418f8311227209b4301804901862aa421284970ade12621f5c6ab0d521a9c3528a290c0a1a9c35286ab15621aa455785f10a9e0c9418c83ea83ab1a9435580cd11da00f40148075000e1a9c55886a9155e153c1928319012628a42f881d507d72bf4056810b129d0756066803d0d4a1aac476802900ea001c29c80938d561a942a48325063e0c641888235011b08340248123017e261a045c0bf009101d606685590aaa0c8c18f800f001200440c78073947247842b28394807f119c11f8aa1123628a201ec03d16021aac3528adf007e287458583eb0ba900fe19183110ad6075a01ecadf16022c1c066803d038600fc01486a50d521aac55780cd11da0a1425a812d005a002404a80ef10d2014c02a86eb02d20d6435d81590d9a1c5404686b507f61d5c1a3403f86220c8c0eb856116e100f658086a50d56033450e803d16e21584585403d8d4a1aa43558aaf019a23b414284b5025a00b404a80ef10d21bac0f0808a80531a943558029007a007c010807500ee28742ea803f16162c0201fc6a50d5600a406688ed007a01cc4c380771526146c03a8a1d05c2008c00b802116e215dc00f86a9155e0a1425a812d0d361dec305862d0fa61b0c37d8114807b1a9435486ab155e15641928323014200fc01e89bb0b362bb2014c6a50d5600a400b83110032006c00e80cd11da0c8c0ea8a1d15d22b7c0e4877b0ad22bba014c0930d4a1aac43480cd11da00a41f78a8300622ad4002801f0042117455b85630ef50fbe3a5809280530c8c18f80290aca065a049c6a50d5621a406688ed025a276401781e7012628e41f7808b8d761b3404543ef83ce00bc35286a90d562abc14284b5025a1a6c2ac85550dd61c643eb80ef017a0fbc1cd857702ea18b40a9860b0ef50fbe0118ab481271a94355886913b2079c06688ed005e00043548aaf050a12d409686a715621a6c2ac85550a9e0c9418c80170032007400d805d07de024c36686bb0dd61f5c077877b0c1618b431585770bde0e4c5508335021601aa1f7c6a50d5615642aa854907f6478c54983ef07e20ee42b083928e97164c3a54b73825a03c404986eb0fb21b325b8c5590aaa0c8c18f8197073628e23bdc6ab0d4a15542a4831f0622127413a8aa90186012235fc6bf0ef503368f68b7116e61aac35286a9155e033c0668b7795520124312861116751cce360873296e72dcc0034b758ff61cb25b9c555064a0c7c004810096e30c9418f855501f92d5e0f185dc96ab2d545ab835f22362d725abcb5703922e025aacb7503922d525b5c021000d295e16e8306949b0aec08446b3949a1acc5b8836916e526ee35586a5137615e452b49bb8d561a944dd8a8296c32d143c546cf8dd61f643c746bd8d7a1b3a5a5c7b1168b1fec37d4b43971a1dda59fc0f10e16042256dc61b15971c943e5c7e30f952b260bd814e958f459c1024a4d8d660dbc5264a578afe27624ddc57b137529563088aa8949b0d845bf4a398d561aa42cd86a5155e23b44ec8a830afe00d45654a2796da45345b149f186460c7c2b3818e934f1844587491b8be24562425c38d06751f8619987b78d5e05023dac045008e166a3ccc6c10da51d6e895855e8e9715642aa8323063e01048dd471b8e8a0cca387c7990abd1c2e37887ef0dd11c0e35e87b68d672b24563835f15951ab63dc875a8a731aa43538604896302c4057891a895b003c00344a7807a001a22ec323063e06440cb800b22590cae360871a84ff02940034051a2661d3a024c6a50d52295435586a70aaa153c2d5804900a212b42588a4914720cd422f406783d6100c2ee405180921aac35385ab0b5a1a942a7832506320cac0288067124d014622e86a50d5229543558a530d4e295c34d8555064a0c7c27c82bb0cd609fc3f682ff05060a1435c89a7117e1ecc08085dd00a20ffc51c432b8d4a1aa452a86a714ae15542a785ed0bde462213fc2bb09f218bc33587d500971fbc3f640498d561a9c2d585ad08ba1a943548a5514a6295c34d854f064a0c6402589a7050607a413f80490c5e1f543eb86b90d761fb43da85dd0a72100c335884b0576018c8f540498d4a1aa452a8555064a0c7c25384ad096212d45268a49147222fc212810123da0124003427f80961aac35385ab08ba)) (q (ReplayFast.packedGroup 6 0x29b48f1857914ba0edc1c9460d8e961aac3528a5f0b76298224bc56f0d521a942aa85490c4a125c10c404786460c4401f81d7038a15dc595857515ce0c942ac854f0a920c8c18883e100460ea41d280850112139c0918b13091e001c1ab8061008d07160e285671665176e120913c838b07142b18b32838b0c8c188803f03ae2b9c18c82ab1656071433e8b330aca176c3d18b17079a2cec30682410b422cd433d85c50d621eb23d1cb1703922cd233ecb9d16ca2e8c5cb891b0b3e15944d7860d8aaa152410c860d092f029405484968bb71aac35483250ab20c8c18f831107520e9455d821904ea007c042800700c21ed405141c586460c4401f81d706320aac595808b0f46071433e85db162d19f635586a70d4a27fc4fe864722ea27da2edc5a110d207248af8b68838b0c4418f826f0d4a176c43481c516be19ec3a58a608bb71aac35486a513ea27fc4fd89f913ce183c2dc8b9a838b0c4418f826f0d561a6c43481c9038a2da41258049145e28b433e83f90bb6469c1e947a396ca246c4f6403f965600fc573471788e611768bc8420854f1aac35489a3149e28d42bd8a36807f0f9c1d4803f157615b435586a50baa070c18c8311055608641208b1702ba1c5c39b87a3167a16842af403f87ce0ea42b683110ad20c7c1378319054e1aac35285d5038615842a7854909ce022c01f845d135a2c5a22ec56d0ac21aac3548323063e28bc518857b0af22664515845d032e0104589804f010526b62b585690ada15844f7801f014e001c22e87d3135a05b40b789f104962d040058ac093e32d240058acc93df289c1258251160927b65d1915716dd00fe5ae803f22b62d9a4d1c6ab0d5226844d1857913352796006827e93b745c40ad49b1801609fa4d7c24123b9269e35486a51376276a48dcb9d03922d9237bc67b0b89183635486a50dee246c307860d13d9246e35286a90dee01243088a1890d32e6c0e48b629097468c0ae47ed8f46157a3ebc6130ca51f5600580068fa715642aa839307361dee00b91968ebf004419d475786be0cba3a5c5c10b7a00a202ec55f22560d1a02dc05d0002016a39dc12b015e0a04078472d8d4607a42be85dc8e1707dc04f47018a461a6237dc52909291bde4f78a1f14291bc6130821905d6036a1ccc41703fe02821cbc3970aa60e62375c40d09fa1572369c6a30bb51b4620a809e8d9f078c2ec46c38c02141433b410f8266043a360c327044e070235dc0e501be006414881008d7302a42194669857619a235ac53105f2158c34c46b3801a212a316c4b90a4e101c2ae462b803e02022f8c54116c2045a084c12b056e04222f7c5410d9e03b229cc4bd01f909fe00c827e8963005c04c818300ad12668d0815a87df0ee403543eb8da61d0c3af439d8f2a1b42154c1eb0806023a138c0a7000d09b6004800683c300341bf833a820b13e415d866b020a066e3fa87950ded042e2b2839c808f011c05140cd87c20ea2049c0a722410236360870081172cf414e8b1a80eb00a435486a514da15ec4d8403f96ba2e541258b66807b0c7c188826d0ae209c2014cad50d4e1a943558ab10d522abc06688ed025a12d4142808b145200a401e82a880531a9c35286ab15621aa4557808b145217c403a8987019a23b414284b50d360c7c18880bd017e012401482710c1618ac3ea86b90de200fc01e894e807f04b427c80ad149900f62a783250632042a014c6ab0d4a03344768075130e030455480bd007e00f401485550a9215c406a8498811700fc35286ab007a00a406688ed011a15c40459139000e0294054820d01260784024408b811a00fc35286ab00ea261c01480cd11da066c00380a5041a022c586419b811a00fc35286ab00521a9c55886a9155e15542a785ef1542118406ac0a9000d023601e8567007a02342ac80d50aaa28cc046803f0052033418f831900a6025411a808d007e05344d791e2828b04b459f40d5807e00a406680591471023635286ab007a0c7c18c82350472159c0bd814513ca023406a819a83c31a9435486ab155e15542a48b0f093229520cdc6a50d5601d44c380cd11da012405f803d00521aa455786a70aaa15242b985710c06115c24a8aa901c6269a06ac6a50d5600f418c831102be28740cd82a514d5023635286ab007a15642aa839d150615cc35940738fb21baa01fc6a50d560334476831f0632003c008803f0a7208d435286a90d562abc06688ed001e004401f85ed050a12d434d832300120c7c03981990aee18bc3eb86bb0e7a1f4c361872d0a7201d44c3803d02a608040468049017e0b74129403f8d4e1a943558ab10d522abc2aa854f063e0c6401f407580521a94355807501ae001c008800f019a23b43538ab10d522abc2aa854f063e0c6406a803e81af15241928311014a048a06ac07522720c8c18f800900e627c40cc408d807a1a9435486ab155e03344768285025a1a9c558869b0416057c5358a1d05660b5418381e103ba21a402f89e480e7004400480cd0ab21554039407580521aac35286a715621aa4557831f06320c4403a808d04e20354003800f046a28a42f88539168d02362b8803c80eb00f42b88049007a00a435286a90d562abc06688ed050a12d409686a71562153c192831f063201d4003800f011a08d43088a291552035c05e810b0553253c27c80ad149a) (ReplayFast.packedGroup 6 0x8c40bc814e8fc7088c10247df882202821e3c3c7067d1f6619e87d786b20d223e9c205086a1f3e10d86068f9b0d841a447c388e611dc77a47bf887e110c72d47b99fce110473347b582e204fa3d7c169027d07560f181d48f5b45f438447a3843e1e8a3d3cac708391e9622087808f4708143d0d14702851e76052826504311e5e31487958f361f2c30c4791887e10723c7c79310051e36009833e8f1718a422185f88f1345f420e4783802605423c0c41d0eff461c19946df840a1b7c0644777814a08623b7c5d90ecb1c0c36747618c36108433c84cd0cbd1b0610181428d6b0b1436046a58d4a1ad2082c12b02091cee257873a8de3029437846698d3e19a23aec6a316ad1d0e14791b28c5f1a8431741078256041a340c69d0d011a0e34e86828ccb1a7c332408f825e023a2eec6a30bb903c609680f081db04b407640ef825a03ba333c69f0ccd19ae34f866a8cc71a7c33145d98d461762390c7430e411be63a186f88e6f1e543ae46ff8f2a1bfa395c7370e551b9639b86e48dbb1cdc36e46cb8e6e1b2a371c7890dc51b6e3c486da8d931e24364474b8f721d923a0c7d90efd1cfe3ec87768e5f1f64397473d8fde1e0a396c7ef0ec11c663fd87808e171ebc3e146d98f5e1b62380c7e30f4d1b1e3f186c68def1f7c3df46d18fbe1e922afc7a10abd15063cb85408d9f1e442a046c38f1e150235bc78d0a811ac63c58540860f1cfc183411582520452089c129022502460978090822f04a408b46ab87fe1cb2354c6a50e011a9e35386c28d371aa48dc4699826e1c2a34bc1370da10fbe00883ee8a7304d429c469580260cf2258c00b09610aa609782a880cf1a8c033469380162b2233fc4bf239d028e09b80a2813b04dc04e40a1826e028204fc137013d049e0988126824704c409145eb8d5617aa080c135020103ee09a80fa81fb04d407e46418d52190233ec6a50d3118fe354863e8c7b1aa431e463b8d5218ea090c1310241049609881248cef1a9434b46478d4a1a52307c6a50d2518363538676873304dc1cc45db8a024752086c2cb021915ee0ba83070e7a15e63ec87188ab30c1c2a091630e81155618387430e81153e04a806c8a93025404144978abe44f43d0879d0f121f343b787e50fae1082192c55f223e1eb2191c59d0ded0c7e8948704863300341cd4311804a15e2020c59d0cf60102153d1290e49084623d834a838b006c8cb41918c5218620b1c725229505863d787ce81af1ebc3f3408b801a460a03ac7cd0f59012688e8746808f19ec32940418ca600fe89387e4807b167433d87cd0f5a1712014c03d005215c404540298d4a1a9c01e86590cb61aa42aa854f0a9206442b3856d0ae6125c5738559092a00a4108820f01ae0294302846100820124599803f16fa2c1c5c18af908ee011a01fc5730aaa152424a854f09ca1aac353831922ea0084354808902c200fc03a85b9147a183c54540758d561aa4552860f149501262aa854f08c21aa45c88b8117162bec5cc8319008f110c3148a98808315542a78461064a0c7c07e8549092a2e145c78aff161e2e7c221847512fa290c05f88da805315cc2aa85490ab21254010856d0ace1aa43e98b35167607141e68311008205940b08029054e184c02440418ae6011c132816300820c645be8477160d010601480410b7601d218cc47308f62c2203ac6ab00e9011e00386a90d4e15542a78323063e0c6410a8167028e011a188c6a50d4e15cc2b38659099a2dfc8c98b88838b159c2b987d30d561aa4188816502c20714599457984ca03922acc6a50d4e459432c43118042001c192854906460c7c1888089010a048c132821502ce051c02291c6892f1a94353916b0079071615380290c26183c55285b91515064601e808b8d6e2c5a03ac9cf232a29ea014c6a90d4a00a44dd89a70afa2a12024c60f13a2465453e4047a38e003422f8603047d010635586a9008d00fe35486a500522aac2bd89d4807b00fc59581c5007a15cc2b88b3d00822cd42bb86ab0d521a9c35285590aaa0c8c18c8b3b164619ec2d585ad076e0efc1c98b1f03820d7c89c8b2f1509010659e803d0ae2071418c8311055600fc352808b00822cd459d867b13fe058403a4041807a2cf40458573038a0c6418882ab1656010430686ab0d4e19f42dd8a690c8e45d45324041967a022c2d0803f16d2176c01f8b69007a15cc5c08aef0ae22e6c0458b3d0b42054c0e2857706320c441558b2b0ab21554024867f0082078c0e587210e861ef40c88af707250646354869b0322183c52d83630d9d06465188579145501265cd85770d521a9c35285550a9200a453680490af218a43088a5d1732298c3e98603084a1252023ca15132615ec50940418d561aa4533860f227900f601f8047167a00f418c83110556125c12085a1166a2c5c0e491dc807b00fc0e28047167a0c8c18881d70aee0c6415586ab0d521a9c352854f0a920c7c04586b113fa27ec4fc89ff0c8e15ec2bc89f7131a27cc2738191032e010400580070852029c01e86248d63022c01f8b3d0b421ac4120874b039244f45a7474ba27a2da2358c0470ade00fc04581c5167a15dc18c831105562cac35586a90d4e1a942a785490c4a2cd40e48ae90c1a19f42dd8a690c8e29941cf84e70852108c3e9833916aa296233ec5770d521a942ac85550052))) (q (q (ReplayFast.packedGroup 6 0x2b745be8aeb046a087c48c5245a266451419880b10281490e05780ad1729490658e923f80222b4203ec40b00f948f6224923b86de18a4198922d0b0d48e600781bd02a1108e27d851f084548de0298059082a1a6224fc287029d126e24f8545093548d625c8494a4670b8408b4531851207bc0af8196824f14c40935231803203928f6c0a923da086408f82eb024a122c91851ed81520bc48f6812524631494219475f87721d7a0dcc1bb036a0aba0d9c1b303720aba917c41d230e0cc2916c1c70f5148ae1f083a4a4530f9c1d2522788ea1072912c40b244714841f85221801e0efc0de806c8d2f006c00586970522053a34bc0530d2e2d8a583c2f90a6204920f8c361160d01f60f8807d013d191e29186570c8d487e26284c10d29174e17b85d2a43b147c19384b9096e1a5290dc013067e0e9c57c84bf0a4213ec2038326a3ef147c8fb45098a562bda087c509021d48660a8828f0299485e20f92159736264a909c00b030a053a908c4b70939104e20985eaa41f0b248e75209801605ec904520d989241dc1b09068a417140c1935209829a0b140a752078a5a19da2e9c52d0ba5481600d818102cd480e1b4920181d200ea8ffc62923c2161a8fec35f066147ee2718432a3f346ec06451f789721baa72cc4411cb10b0616091d2a3eb0ed41bd8326a3e30a248f551ed85e203642958126a3d707d415f82aea3d311241984b7d826204d45be4a3394660cca8f3c3ab066528ce8c3841e8d4f05ac0ac8a330e19168e00982c90b461a9c19f45078b5a16bc16485070c19478e20485cf03e617aa8f0c76d0f51475e2a3854d149e13928e7c5b10b5a470e20785eaa3771b943ac51b9896e46ce293832696cb16845b251a98006000489486c7223a0d2401d815b08d24656073824101c146261758525024545e688e9129069218440ad5175812a00242a7806b05970b2c8e9516b897618fa8b2c0a7092210ba311c52905e6188c3235163876e0e928acc4c9053204028a7c1ff01452d260b785871692056a8a6c4c9097a18928a3c4b9098e0382071c4c901f9037e06f800501c544e627183a6a2570f243af512789fa140c218512180e201ac0fb80a0954b177c2d7402980522a9226cc02909b11bae01486ea8c5b00a431646b580521ad23a1c029238515760148742864f00a42ae42af80520c9a156c29d1c8508f61568309055d08ee11e83130475447e004801f01ea2e2288dc47306892e8e26683cd07512e861d58b9f879a0e923e2c1c70f892e762fd841f173745f43e24b998f5a107a5cbc72b040d2e563db8330972705a40a74b918a3a0b948eb4b8f85ca1a0a5c6c51d05ca15625c5c22316ed23c647b80bf10f121be47880c110dd108e21184e49713025402a4b878d7a1bd25c2c16f02b12e0e009814c970311ec128849896ff09241024b7d84ca036a2a7c0090a9d0c968a2814086470c941914b1f887e0cc230acb1f0c292dde8a48b718e4e08123ecc7d906612dbe23b845c96db006c0034b69a2660cca5b3c3b907492d9614e913c8f2b09343ca4b638036002c0bd805896af002c5ab46158cf618525b0c6f70e1d2d7e125884a96bb05b40ac4b5782f605325aac22502812d3e8d58158969346943d54b4784822d0610d821494d705a45354b3f8fde0d2a59ec473084101761af805c967718a430a413d827a0cba29cc3e11619033e0678538966b1d141984b3383920562597c04b0d6d2cae0e4815c9647185c58fc16122912c6e2db855e962f453c3824b138f361c042c34b0f8d961d62400c70310012c361df83a496170d7c5834b0980a20d1a583c347145728ac3a74b0586be47ba2e9c5d30cf92c06146863e95ff04bc36786c30d7a01cc04882ff01e12bf62a58545098612f48e84afb89f613a257cc01306752bde17a812495df029c21745838c52160a576c08901062ba60f880a295cf12f40804adf88ee107256ac435099a10c2566c24b02b52b26128815a958f11a4560c435085d2aee234843508552ade1e6834a956b0a9432f4aaf862a0c6c11c4aab849a0822554c12301112a9616281ed064d2a66314858682af092c0ab4a93887e17ea545c24b040917de31485f6950b05340b48158950710fc73d4a7d84561f9a536c4c301f929ae10d814e94d3092c533c15b02d2298a532c1610e25298e514814e94c3365c1b08bc294bf09040ad4a5d86c2306a52dc47306911ce639c868294af08bc10a4187830e2956118814e949f02a410c49f9871a27e2526c65d0cb60bcc3544a4b8152085a3ecc6af027d09de218842b000611a43ec427384ee0c2c1394a3d8cc217d251cc24d227928de22b833c946b05bc0ad4a2d88ae0cfa356c3770d5a1b3a26fca2d0861136626c84df0ab928ce8a289fc9463115c517c42f145b000c19f4a2ba2660cba514c21b0409289e1ac8338943f3e042218e449433110c20e4a15849a279a509c43513ff00341bf833c93fb05ac09f49fb886a45dc20e49f9801a0cf24fbc36117ed27d601180271af127ce128815c8ec305843b049f18f121f424f7c75b069127b6266842093cf088410249d186b210d419e49bb82d645b24d7c6190afe056a4d6c35f06911e3e3c78682934f0da41a449a386de30524ccc21b132718a42fc498d8f12157a48dc33b067e0d64434c4350ff70d243f7d18d08391f9e15082168fcb) (ReplayFast.packedGroup 6 0x4b9e1af805186620144972c475069146468c8834b099a1d3c1d3913307561d5a971c0f901fa131c02b52e1896e117a96fc52115f54b760b6816b17a54b6e936832707ae0e9296cc7c50bf11f7e03487df00e14b5e2d9839900d94b561b7817117294abe1af92aea5a712dc23352d18bae166a967c6c90e114b3636a80b8a59705a40a04b8d82522e32964c5a10e1d4b1e1af8b34847702a411d5167a2ce10722edc5db00e14b162cf87eca5872854960cacb03214afe17382aea4db0ecc93642cb859601b295ec6290f294aee32a82c30c194ae62cf8e04a3670ea445791b2a56f0814512c0c3017125a62a1854508cd259e2a6855308cd22b65128967018222b2458c525024122164428969017e22c295acdfd0c5237da6efc28b01f9221606280c3110935c621792b5086515fe2bf8d71043e377a95ac4fb08cd2dc65b887068fbb057c04687dca567040c03852b1837e06dc15752af86c22f4a956c70b0bf115fe11082251ac515ee8a291330dee0504198857f0bf10b4e169857a8c830a5c32052ab84ca13b2954c1c916b94a9e0548214a54b167c2d08e1ea5470d8419852a188e6263294fc16b02b5479e26691e6a53b13ec28183a6a53705b494b5299848213b2938d27113254a5e128815b14ca06426b5cd6b24c238426b5c43f1ad54a566fd84491acd4a4e2668b7ca523069c4f9528f87b20ecc1d2528d890610ba945c4cd23214a261a59287879a27b41d4528586be0cc40288a5aa5070d7c584cb0906614a06198927f80a20d2293ec35f24b549ee271913924f3155c1d45277a4ee45b28c5c16d2316069c93bc7ed22e6067409f518b82da2d748b6870d228a068c09f4b7fa3161072232c22116fd118e232854b08c546ae8d58140a4eb0124198527388ea2c62938c70b0e0d49be0b6835f1729479e8f383a6a4db0ef41934b9b973617e2935d1f7075135ae2248d6a94670e941d483ab099a28ca934c4e316f9499e8bd92658e36498e26683ab074d498621f84411ae1494621f841d0ed61da4894913306662e841a54b8d8d3a2e3230ac59d0c291dd625787748e5b1a8c396476f825e1dba5c8c12917211a5e0bd8696a3eb0de48fa521ba4360e9290ec40524a12e260f1921c893f0a2424f431d876e0c725c3c0091711041634f8104832b100c5c34193832a0c6c0c9455187121542334c4f90cd1491e05292468cef0bb433b4af385e22bca575c4c115d5049e17c8126a29f105c8a7525f815210ba071c29901c5191e1768646a2f345e42c3525d87560e9292dc43f0fdf296c23987eea4b30dbc1985257852a03f292ac3b703c1494e10c82bd047d4946203833aa49f115c217924d80060cf2276c0a5042913ae276854309d5492e221917aa49311ec1a4524784d20852921c4ff0c19490614882388b1b07f42c68750a47f003c0de814ca43b16f4369520782aa03bc12a8b750dcd19de32b85230ced1dd605780f1089a1ba63ba86e88cd713e4335476589e6198a396c4030eca019a1d6c6b70e5a0eb28f8c5690bd547062d4865ca37311cc48d4b8f87ce0ea25c3c1eb0bb11dbe0f584030edd2c9e33d861a95a32b445938b7d877e0e9a598cb8701211d062398b3e8d8714745c7447d8d861d0423e43078d7a0c1a596c3b900222d9c1d3922b0e860cea3dfc47314311ee63df87b8964314041654b1d825a04a423a80c696330d7c4f74b1585222c4626181009607158433e4af381b214ac0914aeb852617fc3204ae383ee028a56ec45908b60c9a55cc3b7074d2ace1eb83a8923303ec25e84c3085523ce1628234919f0b340f681c0915f0e9c20283a890ab19b432e48458c1a0b0c1158a4a8f431c0438247518b921cc620485ea8b4716bc2d185b08deb167c2af46f389fa1a54206921c8ddf08bc30443c780220f1a311c217050e08622e7c3b90745042e2a2854702160d5a2adc2e702a247c40a74557880a449c21991b908611546227833c896b110420f43ef8db21c1a190c00922590c768b18521074d0c5e3a8876a861f11048bf4285845e053a09bc47722d104c609b81310267008c1f08082815b2c9c5718ad10aae04dc099855b07de0efc035922b00120e540568b1d16420d8455c41358f42081a089c21f040d02b62ab81370266154409a923f15a2003c0048113103e204457980af015a213c42284670bfe18042f6885510ae0a1425a82bb09f2041c58e8ab916221bcc92191c102e218ba0afc51d05ca0452089caf3247e2c74568800f16222b440048ab90226057c18783310e8e1b1c01d817102d62cc42b38b14861f000409b8131026a044c443813310e62b4457180810106003c001831d062e0c3c21a84f7016611044578b2d046a10c410588b305ba0c8408382bb119a19541554321826a04c4443830f0dde1bd45a286bd022a0aa428e88c9119e173c32b920682bf04d40988887026621cc568800f00060c7418b88c105ae0ac40af843509ee02cc2208107115e2cb43778235085e2d1439a82010432045414f851d0c86188c467415f86621d3436e80b90436087c10b8b1882274904000800315a2003c0048113005e2ae2089cb11063a04c40998317064204d492188f31202063c0a98ab302be036c48e80bf04f60b7448c82350402094c39886ff022524660998919043e08545814ab3826604c4588831d026e0c5c0408ab301d2)) (q (ReplayFast.packedGroup 6 0x4e9c22093ad0b3e3e649ec8da0a75b499c9b38f9c8bb72df41df81bd0bb648e29cbc40b220307ec0504ee78b3e168479b4b938ad6040c9bb939d27aa3b9a3f4c66d10aa196c8e7830d0d51194e117923882af1fa4329410397264f7c0ab81030ade15ac2b29397262244149ca9100a72f15ac5c993df020615bc9cb9009272a40129cbd3df1726040c0a9856f275a4ecc9cb53e5a71a4ece0d481a722b54d4e33693b297274f7c0ab81030ade15ac2b293e5268e4d4c5c953e58ad6167c9b94b9380061fb47d391a526aa4dcc12581c917262dda9f1c44913254f8605e80aaa7bf040c2b98f58a7af0efc2d853d396fa0efc32a85b082af15cc2b581570ade4e9e7298e41272a393a87cc21b02d2454a0abd3410207055c9e993a70ade15942b58441000a000c9eb821f21f2092c54587a30e521c8c0d686db038e451405d80b906660cc4995810301ce0eac1ac816902d605b40388059176d43e687c816d1f5d43e6220932b0e1245149b290f90e1d4f5e2b58f4d049611047a4859f171645ec8af8b651e96133414d88551e9d055e9e9856f27ae15942b58156a7bb0be433e41578e3a393c726859f039205b43f691a502ad4f6e3948a8aa7af4e9c71f53958b3e4e529d9c6090c0a4a749d940478b3a011a9d2c59d27494f4e9e9856b0ae64f5c7ab53d38ae639029d3c56b274e4f4c9d793d9279d4e46336939110a91dfe220877f07494f6622083e124561dfe1d483ab099a1dfa9ebcf5d27ab167c9d753d3a74e15bc6af856b0ae639041f083a9099a394c727824b0b3e2d945bb918122f6395410d8e51086a4f463368608a79f167c6d050f98b3e43e29d3d3a7279b15ac9e5c59f1f311dfe3bf84b4a79303a406453a79c9211042b9856f0ad61fb439591a500063e749d38f57151607245c9c21b1726055a9e3c6c924014f162d0904aa21316842cf910895a30e9c56883bb064d4f0e2ce8f9ea63f086c98f8606a6c709249b153c182d248fa9b1c29d26c54efe8b9872b0286067c10353bd8b3e4eee2d08ecea7731cac9dbc29d040d4ed60e392589e57167c79553b38982117a9d8c67d0cb10fbe1f78140a75f11049335387849a4e1a9d6c249049a414a98bc00500064c5a5b8cb7126554eae8af87ed234a06944f9471da3163b1a360c1c9224a1e6c387871d223a45140d586c102b92dfe4f9847716fd4ea677580a51ee53b9e7b780a51dcd4e9e387917b2266133419983ab074e3e623e7c6270f9d4e968a48161164d4e8e23b916715554e862b48ffea73f46bc08b808d100949ae77680a51ee904c609883e124d648aa9cecf6927370294770539981d2086c05c478988ee1e229cbc00327194e563cd8251223a2caa9c5c24b0f362ddc88e938aa7272e4c0ad538da2e24e329c8c659271f0bb433e4233846605429c6c24916ee4e2e535815aa7131824301916b852645aa9c3ceeb04923d829c1c66127054e160e489f2a707086c3045381875648aa9bfc0a51dbd4df676f80a71f113fce1118ff2a6f71c8c9bcc6f713254dde72180a51c4d4dd679e80a51dad4dce77380a71f454dc62cf8eca9d773aec0538e36a6df36740548d94a6db03a405c536b86de48029b4c32709b21154215444582e24caa1eec3e907ba0c9a1b6c36d088a0cc2191c59d06454ade3d283330e9a1b7439592b693e327c40c847d1a2fa1f429b3c47713194d960e3917d24c70ccc931841ea6c707248ad53619d020294716535f86d203a40b7803aa6bb3a040548e949faf3f5c05380a91de14d6e221841ea6b33d940528edca67f4cfc05380a91db54d5e7ca80a91ed14d567a280a71dad4d4e0b6932da65a1fb29a8cfa5014e3ba2093cf7b014e3b7208fc8b1023e049c32f4549822215229a7c35f269b110459a534b888226329a4c43f13194d1e7d080a71dc94d16095812d01694d0e1af92e4a683392c0538e269faf3f5c0528ef88af711242bd533981ce4ce299fcee3014a3daa99eccab014e326a99dc52f02454c46988816d0e1a4514995533986b2016299bc43f244d4636972918d244d4c562209314a66b110421f8cb0a6671bb43fb5331843e32c28fecd4b07ce32423dec443244d0cae0ba832b0f79464621f91fc974711d41af919117464c328f3d1e709691196232915526212e1e25f84c3170d4bd697a83a8962f2c5c995532fa2723d8a996d1732657087c0a0532982d64c9e58b8140a60f0eac983532587562e7c1a3532386be1d643a6834717421d5a990c45108554c2627183ab26114c7e3138586877b000c1de83a70a0201c298ec16d02814a2e1e6928aa62305b4988531b88ea4c663b6917d250e4bc298bc09500a54c5621f8ec4a62705a456653118492056a515ca2b25c903c610d8140818f031c065827b01e14c3e3ac877125114c3623a918f25c94c2e0b68b54a5ef4bdc3824adb849a2b6a984c3a9260f0f3458543ef87de02e23f4c72b0fd14c163d68b54a6070d848f45301a2e62d5297fc44106614bf63ad92e480a30d842208050a5f70d841a352f98eb64bc292bd25700ad0fb62a1854d07d94b8e9718052a5ef1b1c97952f5800a4bd2967c17125e64b3c5aa52f5812a44ec2928082a277001489d52f386d205c490052f188ea0d2a977c43f08823aa2945c47525150c5e23a8317244d4bb61e68b08a277025489d808325d70bd409152e98882) (ReplayFast.packedGroup 6 0xc9a98dd31b067918e631c84c901c20374178826ea64b22bc8ec83a8a3ef47dc1da862d07514c6e19f91f708614c662908326a4170cf419d84b724151ede3db832ea5070ee419d410f87ce28ca032c065021d39fe12493b31cfd47f61b0816b09311dd627b87748e5b04bc396476f8d461dba5c8c69d17211a5e18d86968de71bcc3c64b8987f22e228eec009012a005c02b51678392167c8ee50f982a243e40a65123857e0a92759c66d0cb12e4e51a804924b128ae72e800b17d128962208e7c8e830eac1e683a08e330624005814e8d83110421f8eb2818f1c6422087410d8228940638f97250a3e723a0c5610e3211043608a25018e3e647ce84730b3e263238cc0c71c911b060638a250ac639242b48f991f2e0d7c2cf934c818f1b04063874127522e4c38c847326ee110451547418d82031c5c9871926ee158c9418740963b11cc515cb1d0efd1d067b680a51dc91c669bf8f668d8328ac360877f079a11043a086c108824d9437a91230efe1c647da83e70bb6325a891ca2b0d8211049b2877f0e32158c37a92830bb647f2515c6c108824d943bf8b930dea28aa38cc6c108821c642b8931926363d3494285671e8d1c6689186c108821c6479d51238d82110498c928326363d1c2b18f4d049611cc8b3841d034a448c3b5531b8d82110438c53198d8211045c98f410e33087c9cd91730e56050c10381a1275d1b0638c8b931c8e1b0471f80032632394c12593b327154c662b485631c9e39342cf86f506be2c14965c76d26491b0636087199c8215c47298b931c8e159c2b68e4d1c9e167c38c46c1a31639342b18e5304964ecc2b0915f1c9e067c36052918722447a2edc0030bb54a0e220835f24d74bb43bf52638b56171c32c50898b3e4322825d055250a417a5d1c4cd09691c661af87190abd2c761e68b3e94d31d543ac87270f0f4694534421d88e608723c0c43f0ff51c66582876d1742446a088c66102211bb618682a4862f1dc43a6843f24c504460d685b0818f28940638441244e1dac894911d26861bb418b81111f2e158c7ce85610ace3e647ab85bf13e51bb651280c708821e02063ce49018e289498d8ba30e2a39342b18e532522159c72042fd8e4e46945334111944a11d49a580c7944a11d40888643131a45242af843b086e1b848bb876d163a108497892e50a220fdc1b084d50f0e1c64376808d0d62031c17e81149cff09245cfc79b227a4474565c1a502b928965c98f871726391c512877f0b3e28ae7c683e71b3128969d793e88fbb462c75247a384364b2a2a4c6090c06086c31382051596186224bc66d0b61044624b8b931f26395422081111ec6159c7d8835f16120f343bf8f9e843b459c20e876b0ee244743959319151504465c984971f2639542208f9f0efe0f349418b93092e04447c9821d1e9e3954220926b000a000c1e68b0906b20d847d88c23031201640a780e7043602e42b186db27b63eea10ec49702223954220926b043e3e7c9d7939b22e61f72088c497022239542208549172641fc3c0908882231e8c10e8441231a0d7c08884970f02412c2b390f68fbb068c0a1421d892e1e8c10e8e7f0fba125c2b38ec8843b125c10e8e6b000609249f2421d892e2e7c73f87a3144a10fc21b8571043a1f761af8a2b261a0eac26683a71d6d087676a824d08ea08742cf8ecf1d6e06a48b48d75099a2e3a10ec24d08ea1e6c5bb8795237a1f2c10e862f01961f7430d4b9f8f4611d424b8249156e3b242b185611daa3b3c2cf93aa956f0d7c0b68498944b1e8c24b87811d6d1e8e24b8b930f463fdc75684410006289455b8249276528964c6938d08ee40fc2b890ea8f472e4c24b8ead0882087c51287a3156f40fc2b690e4944b1c3c4c68b770daa2892533c24914cd125e55b8b9f092e16849d7939c816f04ac05b53198436080c9c940b7825a02da5cfcb9f053a168424b87ed0e56081c10d821f1e8648e691c8cd6a56f15a47cc52b38ac63e5a8b3c47322ce452a5cfd3df092d044622092270ee21cac3b5911d237a44a423a8005000609241a4815d02b6032410280cb062e0d641b081c302d2039c10d821f02220f3402c814f01122f1255bcab7092e15242d08441173e11d44c64b9f8882157c5c9936520e52ade24b8441156e11d42d0898c956f125c2208b930b420a7455b93a3275e433255bc571156e16845c993af20652ade1248b648f4709242208b930006087c3d192b7040a06b41d587290db64d9405d92b31a59125e2d093e92632157c3b69377053a2e7c7298473156e125a5cfc5a10abe1db42b18e4d06be2c141a383ab173e392298cd3e908ea16842af93191c912ade2668e49156e0ea29f5c35925c94fa65c98e46a7cf159c2b89114a7ab11cc20e478188ea1e045d08316a7371d343b89262a7070f9c3bf46318c62180a578c72701ae2bc41034af582d2059a578d3830ca104de12681368a934e6c72a82010b422e4c723937708ea2bd45788005131a1e6c8a4843b086e44a48de917725e24b9421083cd06c20d6c2688bdf0a82357c37680c70a9232729cdd3d527ce11049cd8475131a16847cf53d5a7ce11049ea8441040249ac2d09266a7cf2e4c7c38b931f264f7e2d093aea7ab0c5c1e6877ea1cb16842cf90e4972710645c953ad8cda16aa9d3c477252d193e33d864e97272e4c2b785730ad6)))) (q (q (q (ReplayFast.packedGroup 6 0xd7c52e49a393463e2aa4ac05900a610541c9549386de05c40a094918f42161aa47c24b1691523696c8332958311a456083308f6f0dbc0b887b697431db40e3834717420cba86acfef04424352a3ec757065e0dbc62d45f996c217e29cfc4e308614d9635c9365280146be2aa87f70cd12cc659881088b2f07f42cb91f0a34f09e40aa82548bdf04b427b80af0bdd2e2625c834d28f90cae35580330afa0caa390c51d0b824e7a0e5d1af0e42072a5a5cb8905c22d2a1eac3f90b7a2e248d383d4a9170a8c32f82f30431041e27c82bb020d0b7616e851b022d12ce018827b096603ba7a5c21f04463d2a57fc45309bd233e2d588cf0b5d0c661258b16846315a43048603046218fa182c33f06320ce2056c0ad14ad0c0657f8301060a2dca366c6cd0d7a01cc367830101dd2cbe14b82ae8cd70aec335469b8a320fdc3c943e9825613e45978668872b07f42cc841286ef165434d42d78afa0dda085c10b0729045616b811482170fa4085548982520feca43c51b0be1453e2a9806128b2453c2d640ff8532132407f499f8a0625562068326912b1044a2c48819102255444c80c51129255605f80c1133d22064ae8881018625520eac6a303a9521616f8680a907121c05380930a4a0372a40c2bd05d20aba3a1d16315721d0ca1c547f889e0c9aa3ec407073550563ad8a5aa7cb094423d80c8a0b7115c9f2501f8816505256dcadb1555300e82d8221203d2d2e5a5811697ef300c5fb816d17f151ee72b816f1cc551e610f8be2a8ef05b45f154759e2a3c841b78bfea8e705ac5ee54719e0a3c3c2398f08a8df0a747dd546d86c24912146c28d04dd04860908124a8d70894651546989b60e9a849d469043e089484954699d8a08847434e8f9d1e088476954678a220fd41e9546583da075a9fdc2bf054a0c340e0462f99c60a746684283850605b43174c758066024226ac51107ea13522e6c5cd0cb10a2e06e80e509860a2a295c20b27f5142e292852b0d7106060bf8181055d0b3e28582cf23a52fbe5f78c4b044a2f925f7c221043e2fba616cc75185a088462452df885e4b7c219546388ae4c6a196c35f06594c6e98d842ea8c300140425421a346056291dc2bd055d156e0b7923a815b02b42ad53e9815a4fa298dc0ad2635482e056920aa81b02b4a065365815a4d92992c0ad264946ce05691b2a7cb02b49f25279815a49e295fc0ad257d4da60569420a3ef02b48fb5343815a4da21eec0ad07b949ee056927aa4db02b493652db815a4b6a958c0ad25612b760568adc965b02b459641b3815a06ca0dcc0ad03711bce05686f28aaf02b42ab51eb815a47aa8fac0ad23e9486e056921a805302b401444d9815a1362375c0ad0dd518b6056862c8d7702b435d46b5815a1ad23a1c0ad0e85476605691d88abb02b42ae4327815a0c9a157c0ad055d0df61d783a486f702b4011835726860ea21bcc0ad076e0ce41be837b06f20c742b58ab9064e13fc2d585b128bf07e4209545d87c2458aa2dc269043151660318ae28c7b004c0a6940515f20cf42d3859b0ac613042ff82930c79515e0da81fd0299514e06e828b85160402177c2ef010d4c6605680a7001a0dfc247835728a60cf40499127080a113c98c545586b20cf2a29c34f067551464788920a89f138c1d4433780060cdaa26c003084e0cfaa25c4352319512620f8347086a289aa23c4e3157151161ac8694a88710d434a522f888248baa20c43524bd50fe0b58140a34346840ae543d8eaa05840c8543b86a60fc25b8c21f16e150e61db833a866f0cdc2184b498c522d22a1bc20302b950d601a8814a86749643e28992a8630bb4155542f8a061182a0cc179044e50640a749f1888627c2a16d21f0c7d47861b4858723c20d22a15c22f0c0d503e0098183281e016aa14c35f25014fce05482eb27e5509e36a936ca84b506c07e5423a3760d22a10c013280a47ac0a8541f8cfa1aa429486b8a83b0a44953541b897a130c217541980060852a0bc3930736003419f541583f6028aa09c29d1e79503625b8505064d048617880e102414fd6164860c90034fd439ec123024a1b4e00f80e08a6f006406d44d589e2135435b437586860dd2181c56d28190bee29f830305f614dc2dc86d310021a0a26ac73d09a9134e0fb81c08837106c269541185ce09d22adc22f0ab5503e0fb814ca57f0a1c95f4a8580022a12283c5e30a0d4dae33688550cb6148c27d84e4935f1f2c88e912908e6092c4d78a5aa47b28d40b791df26d522b60b7923c910b22144564b4f82d62d3c0a0540d8ace17aaa05c25f04ca048aa04c5710ae6126aa03c02501b55016009814ea807097c0b35401815210c29b2d29d26c9096e113825b254d4ffe27e84e8a7fb08bc0a553fba4624fe658a80dea7ef095c052802527ee13b2188c0a506212a0e5419027205a110c7374a83a7f22a0c73a53f98892110482853f784b20a4406d53f5814a048a9f9c2f104314cee040933b01094fc60108166900b105c2f547338e6620129f7c02504ca059a9f6c31523a51c863908804a7d30014000822f042a156e2ad8216a48b1b140b5924500754f96002842f00024c6a9efc2050e4a44a492453db8c12180c26282930c7d4eae08080daa74716bc2d59393859a4e2e282860ca6ef115c2175279a4f20e9a9b2c4b723654d0e27d84b70a3e) (ReplayFast.packedGroup 6 0x497c33686030c860c1c43788b3064e14342708eaf11ee224c45b880f116a22f434e83fb09460fa247bc0af29b522ce25084c510f1148627e8521237d17268ac84c901c648c42928326860f497c400808701be3612171c49727a219b430185ad29aa13f41608657057a16240a28469081e0a4c32182350462151425084c9098a18cc90f82b90bc617242b6856b055e4afc17580df05c6065c0a3830709c610bc1e5913b1aee21e643c80c501862224443886b0d86224243cc86f10f2145c0608893116622d445e869d11330fdc1f4487992da25ac4b886c38a260fdc34f83e8860f13f427280ab077e44b46608e1308f63e22171c54508d2053491f80010006002c8a78e39085e384c660847b213a41d481a90d118b60c1c72342b9881e1bb2118c49727a20af433686030b5a162420782310dd9051624b866d0b5a103c30193d10526535427e8145295a136419385230a4a147c270865b057a0b042c4863f0c1615c42b491f10b2e18840ed81f303fe1bb40438643041e1aec07e91af1d5e0ae4057894b122224e449088f705c623c439042b9914e22e444c81dd82aa371a0a2c4970cda16b4207860327a218d40a28315057a17ac2e3865a828b4f4433686030b5a535433686030c6612ec26284c90c6a128424b84fd0b5a103c9e882930bda190c323865b058205141578751257e52042f582eb0b6a0ae454d8a9d13c2282c53a88db127e2a1c521897d0576077427c8a7e8573517c36182b71292252c4978879121a244449c892111ee0ae40ee8a7f87ee09ec5c642b7825602bc46388e711ca234c34e86630d361fd20a2c1db03fa07cc0ff91af28be31d453f89e311ca274c4a48281006a0adc057814498eb1a7c33187f10fe61fdc39f86bd089631d443c890d120e244409682b905021554171894a98eb02bc46388171132100463a51af9536534c54e89e1138e282c46d893f0d3e0ae414082e3235d53561498eb310aa0bb415e82af0bce178c30e863f0a8a4e42590c29314fe278c47283772982474c026802d12922c84432473984f21ce2a2fc4f709ea2522361c6c30895147650594d5153625f454e89c711b627840ef82b90a3a0a0439c46c38ee61afc3fc87f50cc626043618aac8ddb1bb42f546478cda16b432385c70fd14c2601a8c51a86a31440b68c32a5970e2c34a84c300a947e613484910cef4a9c35c925f0cee158c57551cb8a3e12742a584e8973308a411682ae90031494400415782ae2aaa598c3b7239650e23dac20119ea088c1108c9e82232cc40888b9923b51b161af8b052596157a253c00f247e176c25392208c7b1d348b98747223a056c1cacb4702810c1e124923c856b11ec074836923f24922154d23f079244ac0de83950b5d093e0c4838d0c790916007823483cb05bc1b4847525ca12643a7824f048a1b148a286d100721ed40a0858503ca0aa415a8306a5d719b419d849728be16aa849c66d0b593cc698491389c73020c9758084917f05ac0b88e76912722fc06288928dd338bca6b8e3a84fb09f471c8f1908823cc213ec27d1c66112478b468582e2424a13ec443087e38b212ac61305be09ec061827d0e66095213ec6130d0903b6058827d08961ba407654dd88021adaa6dc0c1018625baa6cc8e111b6184c45b491f923e24fc3098944a9af11cc71954d5825204b444554d3825e04ac41054b18d121a3431f831b0bd551de1708720a8c3077c0178090a86b30947f1816f1f7d4cc63ad924897c32fb4a3b8be08e731a7439c45158a2614544e2429989920a6431f498b93160b7c16d89969d170e740484aaf9f7e3f1c1af8fc09353518439e4863908e50d44274847806600bc462482d90c620b440a884705c602fc39048979b5a05ac5e5482f955e052a018c9a9112e00c44174e859d0a3a2c21f8e80a60302bca584d199cc23af41108e848d0b0b7c3424cf599ea4cc468c41cb82aa072a172c2e50d01019616380648f8f08944c9816d26021f1aa68c3af064d529e1af91e8a45f0d7c917528396ce4a0c3cf8407294d533e0b69326a99b13045758b01042919de52786250ad219daa65c0010a42149404454c988ae10c21bec3d706f9531e18e8add07b6458aa62c35f2491530e2438b9d88a60c9a5b0cb6113252cc6221822517392c860f28b3080d701ac590806c878706f41e18496a983158c2b7839a95832b044d654bf87b60e9219bc45706720cdc19e54bd814e120c07a80e0a533086c94c5345803e457236bc12d025e4d1401b86c70dad52ee28183268faf1f5c02c54b9849a4f7aa5bc35f14b552d605480ac87332c341df81bd24420f9c1cc85ae84eb09d40bb82aea8330c3412f819695ef095ca0c44eb8a4a2bdc27384eb00fe13f41d24af78a4a2bdaa59c59d0abd52c613d80c301d9483e15781b9241e0542333c6671686112a95fc2bd257d52be1079122a95b14842028326a9570b9c0a8814f051247aaa54c38d00b1124e24983df06ad4dee111937b1515529e56e833509c20e9aa52c1cd02cd5096a1284c31bbe5072a51c3c90d65511621a9444a943000ca2e8742854f08441538aaaa93f10c421784d709020c9a90ecb7d161a14841df80112872487419f84bf23920c9a589c629162552761058a4c94db01645368694a937092c51a54998e86525e1db9228a03f2c3c01d4a5d8c56407c04449a39346)) (q (ReplayFast.packedGroup 6 0x7ae0f58230811f1adc08287f31222208c49786bd03be100404741d5858a0a4c15782d1087a12a413c851d0d0225145088aa315420aec8d3872f0256075228ec7fd0ffe012c39791a7121e19a450744a9949225bc4f59477147510f605e80e283c710f44e3899d12b603140f1443d85ca1a043fe880300961bfc35b89d3134a25844e180c505b90b964ea89dd138a276448584a30d3e072e1fc83e881df4f44336860302120b1414985ab0c6618741e282af0d163acc32d851f0a1a151c2b891f3021a13f4a5682eb29024afc168860b0bda190c0e580ef03c60b9434089d5113e27744e289d9095204b43fa42e58ffa1ffc02580730d6e274c262889d0a3a26920f1c9cd12b62644a3b89bc81df182c32185bb025a03bc0168035005e530444a8851109a215c42981e3087903be14082e50dfa03bc37387f90d0225cc90389648dfb12a4257897c85cb0a0437e872105ca1ffc03980ef095212bc543472185022a3c5048a410952481a37ec2810e421ce408b86fd00e61cbc07791a7095212bc5214739922e28845088a1d0d3e12bc1fc85ee8e430b94a3b87ff00e603bc25484af141516ee2dd886b10da21d4a3b887e8b7716ec39088a511c251dc4454721825613dc39087b70eea128c4739477114d16ee09588d711b2228c45a88d5057616ec0ef87388f6f0fe4476947711511dd62e48b9111dd1c86416888c83974f44336860302120b1414985ab0c6618741e282af0d163acc32d851f0a1a151ca40810d09fa52b417592bf05a2182c2f68643018604ac390945900c600b45a683cb11020ca43ba87b703962024416c891111e22240f1c3f90d21072e47388e31172229c46981e30b7a072a404c0c5094622d445e88bb0feb0fe42e447b7916e236c062888a8eeb0a043ba94db017f25f405f8a428e433acc27e94ad27a219b430182930cb6520408482c5055e1a2617586f88c3b0ec41dd832709c21a2475943c5821207b40fb866d0c0618cc2d5861d078a0f0419386891d6652b429286f9810e366a376c16d1789187e5f088bf28f5187633686030c3e187432d46918946172230fc66d0c0616ac30f86908dd312ac1f446b789ea198a2e4c69f09ea1722348c109036e0c3433686032246497c2f1861d1d651a1e2a58553079518e632e865b0a4613942a5854d09fa18fc2d586870c4307e42f545e389fa13942a383ca8b970b140de92b1054608d22e4c6b70096198a2cbc12f094a537228ec4a3260113262a184fd272110e60628b4a881f09e40aa82db04a50cae17b8028846309e40aa832a83bb3acc27e852509c9051e27e851f064d051675988550d2248ea084c66d0b5a180c2c4849703ba3acc27e93d10cda196c15e81450b5a103c30182930bda190c0a3863f295a0c9c305857123e2165c2b786210c3e143429284e103b607cc0ff808704621bbc10782c10b921aec08484391b0510f642c882d107d10e628e8439087a030c05785cb11ce239446988170d3a13222e5c8930d3a172c0628b91101e0fec45a45cb9012224444484c987f60fa2061d45110de0314061886a8213021c3218e310a3a0424a2884751c8d0426149863f0c16103c32184f7021214ec25184ab095e04145904109864e14342648329021114768d794db1116031445b44c991020e4c02d8be1117e3582118c1dd028e19b430193d10526196c15e82310469113627a844d1686198a262c93d12a223ec48a892505be1c82084c10928be13dc27a88fb018a2492084c44d0ee61df435f87f90df21fd433184c5099204244a89485124913264ef80c512c513164f181091291051e24b81dd27a219b432d82bd028a10642d6840f0c060a4c26484bb028e083c37685e3257e0abc17582b981be02aa0a3c66d0c0618cc25d84c5099212842a2849703ba3acc27e84cd0cb6051420c85ad07564f4410d85ed0c86051c10586ef05461cf4160852109ca2e6406f83b703b6178c0fe81f303fe016c15c83070efe3b72183ce291c6a38b43db8bdc8573016c43c9451235e517c15b82b9048b091472742b997e23a7476387b71cd109162cf8b6e828f19b430186330976131426484a1092e077475984fd099a4f4432d82bd053605142d6840f052617b432182b9000209140328647079618e41cf80bd0dda15ac8c485b50bc6172c95f82af10f20b44a288307046a051c441851c8c8f1a5411a46398c6612ec24b84fd0cda16b420783cb073e1bb42f1856d0b960abc31c82eb011235da15cc4bb098a13f426682bd053616b4149821b0c860cf41608235029a0ae40b4858d03fa15b42b592bf055e065c17592310c8e3b6c20c820722fe1c94394911d22fa108476c86e9159a110478d46478976131426484a111660c1c323916922fe23c4441d45f056d191e7b984210ed644a488e8ac9203a405ca5b9014860f394c7238137261a3a1c1af8e8083bb125c33685ad081e180c9e881dd09fa148c19386350c66191a171cc091dfa3cd43db8f1a83bb125c33685ad081e0a4c42a82bd05da0abc2f385e303ba18749c841dd8a8a52c20a2c66d0b5a180c2c481450cba196c30e8646828b4f4415e866d0c0616b42c4814508d2125c20782930c86535427e865705820b8c92f820b041e0a8c15781fd03e607fc2e4880101be148404383071dc611a444088b3018a030c31f88830ae20772183c4691002) (ReplayFast.packedGroup 6 0x158409b866d0b5618c426493d10c060a4c2b3811702123acc42a939105da151c0a292b103ee0f2c4fc80efa2b222040774137817e19b42d586a50cb63acc0ee8aef2311045ea4e8a4d05ce09ba077c0c10cda042430193d10526037c077865b0052021c6c1402985d200a2077d3d10cda180c14981090656021c06f8d83018302fc33686030c6a16ac1d883bb064e13841d440bf8cda16ac9e88109058a180c14985ed0c8603bc31f829922d64f6c2a98545094202fc1958117027a04dc1df810d041603045a682370b6a4f7433e808705e6037c4408d76853f07d48e240c1821a05a402d80c1056604b401a829f056e0be416a851307ee1724183886685ab24ec16a8a90860f04b428985c9129a13dc057830085f3251c55382d58e764ccc33442b790be250c54f8a971512100434f82b6853f00d414f42b382d2016c16b8401056621dc46e88df11b6234435182b78a260fa2159c401025e0adc47588e30566235215bc033053f15f460d40c1821a030416b88c5119a231c46488c3025e0ada105c1f728b2027c157801705f20222060c12d021a082c0ca80c10ada4f72105c12d021a065406082f9160e09bc4d440c1805e29dc4278a7514de29e450089750d4613e4060402f89ee02bc017885314f62a045388a0312ee1a7c060c2e101825222017c6a3005e20f4426882b07f20b84428812d0a2603042f8402f83d20a04017840316e5065640f8931125624bc49982b7125904f608b93d10cda180c1498109017e0cac077863f094215149ed916b053216ac16285ed0c86497c377810d027a0bb4105820f0b96157433e873d09a616d42b6856b00b608dc30f829f032a21cc40f8931125624bc499892d025a0ade20182b38a261a4214fc0df053e00d415980c317ed0ace01a80af176e15f41598a97185e1f0c61542b382da303a14fc08705ae00cc5e386ed17a504f633685ab02124f4408686ef0c0603bc8b5925f0402045c14980bf065618fc25085450a964f6c14c83ab058a06b410d85ed0c86197416a83bf22de07045a684d3061a076c35485b50ada15ac09e4195848a1a7c335819509522042122c8cd015e29e20cac7f10fe601cc3818195119229dc017873a846f147411b8831137226d44db89b309f20c1a11bc237098a100434f866b07d21fcc3818195139e144c4e04237906e20cc361883a827b016c122813d053e20c44d1844c827b187c11b80af05ae0adc4d18441027a3d1211bc863182630344d18236848b016c28e82450a42199435b82b31251148643e8521126509163f587f30e6a1c0c12281950d56207a122c87b048a14864d193088a3b240c480881d120a241c484851307ee04bc2e442d5a4be139214fc4c5020a0aec33587eb0fe61cd4381829f032a02bc44d429f9356264416a829e898b272c4e989c313ae13dc183444d903a202c41a883b015e1132254c0af10ba2164430884f0a26226221ec825015e217a187c669015e2a7a122ca591406091449842b7856e211c01988cd118e232446184f5060f144c3b742d7902e201c40988110d86206a15bc2b711c623ac43d88dd11aa232434f84f50cd2144c0258596856f100c2ec87b10f761cd439b82d711822284439824585aa0ac414f41178cda03bc9ed93d10c0645ac149863f0b56042408b865d073e04dc92f8638826f4f4408482c50cda180c14986470d0e06f411a4117817e19b430193d1052603bc31f854505da174433e40bf8cda180c9e8829301de18fc2a9854b27b645ac2d581090cb63acc2e580bf073e148492783ca817f4f443368603052604242d580ef22d618fc2a585450cb63acc9ed810d099a0a641d5821b0bda190c08b8137061a06d40f681f503ee448c2ea805b24be082c40084e501be021c8b780bf060e36143bf8d7e846324743098934817f128445980c3110202fca2f82b7048a08c205fc0bf29b108c67308eb902e22faa09bc11727a219b43018293021216ac077916b0c7e196c75993db0b960434266829b05320eac162821b0c860abc95f82eb0546037c3238687289e08c445982e3026e3daa171c24d0a9104de09b8e430f4a3d92118ce271db63b741878ee2822f4f443368603052604242d580ef22d618fc2a585450cb63acc9ed829907560b1408b8231055e4afc17580df1dd508c610d830d036a07d40fb912300b6497c105880109ca037c8b782e2822f19b432d8eb3017a462430193d1052603bc31f93db0b56042411881b703da07dc08b42318cda196c05e855327a20424162860305260abc15186470b96070434382310292513ca2c809f078b02ac89642318cda196c9e88603052652047599189022f021c64b40ef8cda16ac9e88109058a180c14986330c3a0f14157868b0cb63acca4082eb09fa52b4077832708221be2077d3d10cda180c14981090ae216ac319861d078a47cc16282af0d16196c0868eb309fa52b41759481257e0b4430585ed0c86143428f80ef03c6075411881cb087a128c262812b09ee12a408b898915621a8c1fc9486822f1a7434088030dfe1e4c1fc8117130912a651f8a95140e1a0439991a68397128c35b87eb0ff22d1434084a90396031408b41cb8d3e23f44c381cb12f512a634f8a41124e072c5294231858a0a4c15782d10bda038c05e82310d6e1fac3fc8b450d02045c4c14231942e260455694771519))) (q (q (ReplayFast.packedGroup 6 0x4f4433686030526042403285ab021a0b1405f86350c620304039802900c6159c2b081170b1e15942c880670aee17b432180ef1d66051c28f83f30762127405e814503720abc47981db04021be4069813d025e072c3f58b75046207ac45d80af148907ae13c81eb02aa094a118ca0d015e22a20f5c2db05be2872097c93b129a253c49888251286244c43d84f50a3212ac09780330d9a51820e5c30f0cd623aa09ec6a3027a03fc09587bb0f66012c335823703aa091410580af09ee1a6c477414580521a22082c1d50cd21fac3f98b450e0603fc0e5408f811e04144998827129a24540f5892481df14a49c74065817e1584336863100ca03bc09bceb30a524e42077c0650cda180c9e8829302120b142d580bf0c6a18c406080730052018c2b38561022e163c2b2859100ce15dc2f68643028e147c32b810d07e6125424e8419017a04dc0a2823703aa13dc07780d30416112c3be87790f321c0c07f886714365184475420b895e12ac46640ef810e03ba0eaca79153e291c43081eb141d03be09585ed09ee07540f480ef0f761afc22584ab041628120eac9851502286c55882e109561a74a434145817a13e433487eb0fe21fcc5a28b750e7e1c0c0a280ff0396112c29a84ab140648cc4bb41cb951225fc16e8a44828b02f406982eb055e076c2ee912304020514506840f1489051622584af0956232209bc0bd0bda04dc06982eb055e076c09e893b129a253c4988825128621ec28c84ab006613d4180413d8bba1ec43dd87b30ff20e7402581450d6e04f411b41459042218c048413d92a2249416f85190b721a0a09bc5ed010e023c0828237129a082c48a41058cc61adc2998943126e243c5a588f4811f1fac3f98b450e06023c07fc1e90bb9023e49d892305ba23e2032c66d0c064f441498109058a16ac05f86350c620304039802900c6159c2b081170b1e1644032854707624e4409b810d011e13948e88003000a029c02b80ff018638c2047c66d0b56180c05f86350c62030403993d105260424162802900c604f42f6810480cb19b430193d10526042416285ab017e18d431880c100e600a4031813d0ace158408b858f0b22019c2f68643064e143408e80650a461384086814513f2016c1e592b1036e0b4411881d50396023a118c1050d3e247c35b84f5011e1fcc02582310e061aac2cb8824828b042433685ab00ca043405f86310182180c31a832709c2136403993d105260b140148063023a04f42b38561022e163c2c880670bda172c8ac85e301be1a5415940658cda16ac30180bf0c6a18c4060807327a20a4c08482c50052018c193811d027a159c2b081170b1e164403385ed028a06dc0da82b707960cf44fc8001000601948ac80e505670acc08280c2856f3acc33685ab0c0602fc31a863101824c92159ce2b28e638a213dc7650d6e19ac4a041f782561a7c1f48691094a29da08ec5610d4a14947594063882207dca2c8063013e0c9c157811d002e022209ed3d10cda180c1498109005202fc31885670ac2045c2c785ab0c6a0304039859100ce08dc13d83270a1a04f213dc66d0b56180c05f86350c62030403993d102121644033858f0526159c2b08117005208dc2b2857707e6151c1d89391026e195c04381dd154e286c528898515620314309947683bb07a40f185dd0f761cdc0ee423794e628fc503885b03d62a4209ec0bf0cda180c2c785ab0c6a18c406080730b22019c2bb813d1502219c5538a9f09560fdc01981e706ea0fac048413d8cda4f443018293017e18c42b38561022e163c2b285ab0c6a0304039859100ce15dc09e81e283bb0774105c5bd1add078e42b88651092210c1a181550b7a40e209ec1e901de1eec39b87b10ec60fe409e81dd941e285c50284a300660dd209ec3f90b7a0f4a094c65d0a46196a077c3f90bb903062b084c880e71014a5691d91d65019e3368603017e18d431885770b564f4408482c5052617b432180c10aca15842b3858f022e1324077865b1d6600a408681470a3e0fcc208849d017a019c06982eb055e076c0398129139627744dc89a51212227434e84ab04f6270c28c85ee82531adc335890480e71fc43f980730e0617744db889b107212cc4d040ef8aee190c352832b0a520c9c24e83f3082202f4086806781de14cc03387b30096198c4e1851b12c1019e094851b1066019c4e0412992be1d744a940ef81de240c4d98833138226f44e184f909561cb2077c12901de275c4ca8b4b12c104a64ad899116962722077c1290d6e17243f584ab168a255c919898e818302fc33686030b1e030433693d10c060a4c05f86310ace158408b85770b5604242f68643026e03bc1f9841103ba0cac09481e3137e25744da89c713a6146c09e41e383c6144c28b895883c7078c34889c313ae26e44ca834307a9078e4ce895b132226f421c89c8825304a4097882883bb03bc1f980bf0ac204dc33693d10c060a4c3188567022e15dc2d581090bda190c32d8029021a262c105851503c6077434f82370c2623fc4cd86e9133908de17289cc841726fc4ea89b5138e274c4e782fb0a3204f625585c881df02fc2b0813701de04f433685ab0c6213249e88603052618d408483270a46196c2e583ca83bb277430989a481df19b49e88603052602fc31885670ac2045c2d5810913f22254077413d817e) (ReplayFast.packedGroup 6 0x1a145f7443d82d650d221cc17702f20aba214c35f1741066e1db8b3115720cfc8e494c708c1041e334819b020d109e19e942f0675106e0fa8b2e882f4b944e89226881f48a45c783e709fa0c1c08d84e6880702a493d440186be50521ffc43f17361e42041c52701050fe6128847b07ef50f44d643f38e1e1fb48a291a50282056c10d8241254d0fae26e84d728fe497a1f4c245063f0c7c4d343d588d251021e5c17123c10e763e293e286f71e443e8819086eb2e64179434382fe05d219ac473261d0cb60e58d70861f1a7c35085f4860f007c044430185220402144c289051e4a9a17fc411013907ee18681fa85f70efc91442f98c522c8a17bc6710b590bce3f3821504ae0aba176c8af15a10b963cf875f16ce4a7425f82e187ca0c9a16ec2e105ba000c17693551e8e3d142b085630ace02a47a48f4d1e763cf47a08f3f1c7e094417287150e261db43939249040a0d6451b8f4a85db0b8416e800500063d047a38f3f0ac2158c2b38f491e9a3cec239930f0dca46941728e3f26ea09449f28ac92792039c0b494a918190b961258b2a85c30b740638f471e8a031c2b18f4d0ace15849aa8f411e923cec170871527090b8606393550ac63d342b38f3b1b2211ec00280030eda1b8c10892490f9a4f941e68359181a039c1d4805900aa10a421384d709ba164404d84cb064d0b7e14d82a685bb15947a342db877248a20fdc1fb26750b5e5aa87ad14310b563f681358352068c09a42bb84960aea168c59f16ed0b06982935a857745444f342b784964ca2071c0e31b810ace26b8326853f181430484c116010a0600e826c84f70da40b7870122f104be28082c0821704bc19a867f0046042a13ac32708be0f042f085aa84ab085ca55821484a70d7c1968ac7069109160b88140846f00345364235803e2972085c547021508c605392788417029429541eba6d600ba08ec11d254d030e2f680c280e707ac03940ed895e03b20ffc28904e907e6221937a83ef0f841bd41eb817a4e1a0f4c5a30f05079e2ce864e83c7003496541df861650620eec2e9295d076e013948283ab0a3c14f41cb803252f20cac45709bd05d601094a4828f009c2494145803a4c6209ec01328ad04be25f899e825b13fc95d412b814a516a027c415009e4402092c36902de407c4d3411d8032007c92f91ed27f1045e052802504ca0382086d48b2761032689480c90691042625d8326819344748de80c9006a056a082c567192103fe336804a81c707246f640d383923a62062d3ab0939030e74284430892419a060c441254102fe0ff8804815f1ed467a946b19cd024618a81d6811f51c4047903d08ea414a047c47708f640d2039ced904963baa033c4351319019620e8063886a00ba019c033043e088475440339fe63972017c66d0c06042401781f9006616243a84033a7a2042401781f90cda180c14982c5055e018c17582a300ca00cc20b858923e217ac14c856d23e6172c11a8ae3013e052400b805880cb04243368603005e07e42ca93db0ad2104a019c66d27a204241628603052600bc0fc82af009600ca031c66d0cb61a2c34785890bd6154c31f404b85ee0ba432d4033821200bc2d383a50df100be9e88109058a19b430182930bda190c2d580bf0aee18c431a80c100e6164403385650ac2159c2c781170096197432d81290d4a0cac354832700c60b441f983b123ae00bc37d849d083202f4086808f020a04ac06180af00ca0244062866905fe09e43f98033101d024611b889111d6024445540c389ee030c11b80d308961dcc3bc8b450e0603fc4c282dd14a1034e29a84ab12f22a045a58a04818713dc09580c5057619a413c86670fd614d42558b4512d648cc4f4402f8cda4f443018293017e18c42b38561022e16ac0608635009604a419383b10cba475c1f9865b0d520b4408482c500e60cac03186a50b1e15942c880670aee190c0178065858a0a4c11a80e322b205248cf402f810e17b40868065025a0a0406180c5046e075410580af005e077401a8867060e2a9a062c69f057619a43f987f70e06155407f81df03ce2102061c0c3011d0196062806503ce00cc3f986b70cd621da062c237112223ac45e88e511560314048c51b1695019616b881709462052025c66d27a2180c14980bf0c62159c2b081170b1e15942d58635018201cc084859100ce15dc16285ed0c8600a40318065021a034c08e86a505da195c58181b9055e143447981db041e1aec071805b024a012c0488703006603fc40c40918fe61e1413d88e903aa2394277841a80671af4381809101fe00cc464404b824a021c096814500962f1c09e80ff025e05540a3413d9d161eea025c43d01fe1ecc025827b03c608da092c53f0a7a14ec09282d7095205140ba8820824b100420183fb14e1047606993d10cda180c149810900ca16ac16280bf0c6a18c406080730052018c2b38561022e163c2c880670aee17b47598125027a0fcc193811d09c21be20bac53f015e06541ff83f705a905164318035015e065209ec10d052600a4321814503d204f20a2c14503ce077c21e880c824b038c8ac801900ae000c04286bb0a4a0bac0924145825e05140a3c2311225051613c8155028a251c49d894f10f6170412a414583961fc42bc817510c602bc47188eb11aa144c0fb412f91762914057892281a7)) (q (ReplayFast.packedGroup 6 0x2047ce82511dc2122c2b08f99030e004c98d83c7070a0f0457c41879f2a4a9c7a1823f05120a440c38c17071a003429941879f2a4a9c10d81c9169d04367ab8f95021a061c7b4828306b7092c12482b79f3a12447704187830e0a0e2b086a0830f3e540408f9b028e3e1c2348e490892158c7ce825125023b841b08c170016006406a410d9eae02047cd8f951e8615842b18f991f3a061c7b4822104960adc60b8d9b021a39240538425047611241398a22830f11a40a38f871f2a02a414191fd030e305a141cf9d0482094496291730c65061e6cd810d8642335a067c0171b3502060a38f871f2a15842b18f991f3a02047bc845713f2392460b80cf1e86004c37984872635033e60b8e4902d60d5460b816b1f2a11a4067815b0e26058459384c51f3d033e82d80a90482094495384a5149e3b84114848302021bc426282aa8103158c7ce85611f32051c7c38469021a3d0c0408f690496366c1418c1700161c640c48017030e086c1028725000e44a406787d685070d840e491a0810315842b1810d1e8611a40a38f871f2a02a49f4822f296a295c38c800f04822bcc60b83611b3612648d0816903864ff4040808908162b8a086cf9d1f3239240868f690496087c168410d9f3a11a432784231f2a10947cc810d274a3e7ca45941f1d6504360a38f871f3a11a4327843525020d741ad84231f2a10947cc85ed164a2ca41208251254e293c77086010536122c0868f9f2786157c020861507e61c6c3b684f105060d2c3ed83d10f25193e7cc86831ed2092c32746839f323e5434182410c9f4e943274683a80213347cc8a4f05360104327c02f1f3d121e13b80a70eaa3b8437080e927c90d5618c8f6886a31f341b0874f248a39220a3c5730d063de42b28f971f2a3d5c0a3856b0ade3e7472483551f36121c7a1848d1ed20d449bd8a13182d12360098f9924be07fc21a821b0b3e2d82243c16d0f8e0c6421a925f1ed10d567ca86831ef239242b78f9d0aca3d5c0a38f9708ae4ddc92789ff26ae029c1ac8c1729363b840b793c70e290d46125949b0e261c9c3f18e48828f3e5c234847f090e123c2468ee11f3a0d541a881471f361a7494b8f4302de004c57c8c170c9e10449054147828e335a341c5730d0615947cb8f951eae1aa42b5856f1f323e743428f9b0d561a447b48f9d014e10bc724843526f51aae7cd925f086a156c60b801d00160352342c56f1f3a15ac7cc8f970d563da41258685014e009c217843517261f5460b46ab9f3a02a492f86b9045e53342668a4b0c0a0a6c32a80411f3d1aa67ab8f95091e12347708f9d04a215ac350d1671f3113d627a8e488d0715947cb8f430d423da42b9856f1eae3e740b68682809349640248b848d433e547a185651f2e15cc2b58f571f3205b435046a38f8e3922350c59f07e51a7e37086888d3b11a4246929b1f3917a62f4859a8d3725a457d4691a72a3b82347c24917163922345c21f1c911a269e48e488d0b39fc770468384961a0658b8e488cff092451a8f9701d23e1c1b085631f3a49248dd93e48cd33b840748f570e2a1b6c371867f0cd248f47cb85651f0e4f942b18f9c8cff1b8c3b6846927921f341288f87091a3e72335c5651f0d19a612082491ed2497c9538435273114ae27f84e883ff4a9ca558a4a83bf08bc52b829f03be09940ff82c3042d0e2e1c5852a8ccf33341228ba88ccb110c950466386b2492232bc15b06be49d21f7c21f07dd015626184bf00a9101620294ba8c9f495c02a41098a3e0422323c4cd053a461207ec55301f918fe2ef83f082bf1d9c046815e8c73468c0ad42ad855a08947b841218242037231aceb30a5a4e42319c201273a085466b8ee11b36086c00f8321095a305ca1f8f4281f7506c07d46318c4a038406f801f160d18b6006819a8c3b30e4635816d1855184ea4f84dd08610ba6008806a81230ba404882aa8be34e8c2f7c40922c5178e22b8a310c5a0ce22eed16f157217742d743db87b614fc035841506750f6e227845323661ae2170c3db05c117862d785ab0bbb0b3492145d98e62458a2eac0a72339172e25f84b924bd172600887428b7b150c2a284608b77135c57f45a780060cea2d1c2b3074d165e1d283a707b20aca2cac34d06fa28bc29f94a108651646a2980e48b1f140ca3f44d989b210aa2c4c085010e007c091d3f3024515f601183568af32c342904555803a0d5a2a4c023010914fe22782b28a7b3d9c14e8f928a77115c2154535881a0e4a299c01900b10f1e25b8b9c869b11fc243851d078e121c23f851d07ae0d34a618338878f0df415983a0870f0c9c94e949e8137003400b8387013601520a3c01108ae28b40a389550679051e22983c682630df401180cd07c248ac09881f70a3e2d9c0a389ff0a4114ae1c38326892707242494195832a47dc19b452980224a0a290ce3901462ba41868aa88a3b0ed4a68451b82da0c6228bcddf283a03f228ac51f0a4e0e82286c629292114061e08387233113d696087e2899348ac27e80cc828f009c1f08147075e13241ab44e5931a2744a0a44df88ee08942219215143113262428326898b115c01744b398a250d421e8171205112be67e8baf02de348a254c50308bd129610c82bd04290ace26e82b289470eec1d8832689433e1414e8f64892709444f98a650c351136224871a8897) (q (ReplayFast.packedGroup 6 0x293c7cb821b04520d7c5ca816902ce52040ba8d9a83173e54040925f086a051c7c38c1706c24a0423d8ee1022e0c04955410d9f3a3d0c7ab810d0496392410f82050e4a44740ae82050e4645140ce8142821b3d0c7ce8f5701023e547b4925f086a062c7cd810d0d463e5a086cf431f3a3d5c0c58f9b1f2a02047b4925f26ae04341418f79089e00341c68e49044a0c7c0b4818d264e090492992a6863f3e747b4810d1f2a09fc28b80cf819e0162141cf9d1eae062c7cd9357021a0ca4141831f02d24c9c1128e48863f3e7408693571ed2062c18f8ee10ac24e547cc431f865202047ca86b905d60b440048cd685d7172c6b842d18032016457e8d70850702047ca824104a20cb4770418b9f2a02047b4925f086a4d5c0a38f8726ee3de40c5820b9f2e05b41af863d0661062e08685611f323da48b38f950102497c22886b909f6090412892a7149e3b842ff820b05d6142c5cc832703160e3c2f4410d982e05ac04d815b0e2a1c340e39145050604347b4428382d61a02086c081028e3e1c7ca925f086a4a8c7bc8457063d026e0408f95048209441258ee11ed24d5c08e925f254e2c540704081810215c404d40d58d3e1d5204dc0d51f36026c1e38f9681ab3e7406a82830102051c7c38f95021a3de40098457296a1f942b3869526363da4a168359014e181c770821b27bd043606a828301023e54086800b0d2652d42b6821b1ed20b447cc410d828e3e1c7ce8283010211a460b87cd0e9e1d54899872702c2043430c86270ace3e5c3e99258821b305c7ce82830102051c7c38f69021a099404d8ee11c920ad47cb40d5810215c404d8f9701aa3e6c1e3c08108d20a0c7ce8797056f15b49e540d5856e3de47ce809b1f2e3d0c141808108d2051c7c38f9508ae39241f98c17001a03545b6833d1ed2029c1ac821f078d0fce1e587cf07d10ade7ce809b1f2e0a0c23481471f0e0adc1fb8f9a856f11a47a1809b1f2e3e740a38f8706be0a0c04082b71ed215b47cc93a51f3e1a2c7ce8283028e3e1c1e38f95091600bc2119390878f4f7c77042b7810211a404d8f97028e3e1c1af8f95021a09949408435280200bc8e5428381023e54120810d1ed20adc141800b0ae23e741268ee105fb029c5b64283810211a40a38f87182e0a0c7cd85671f2e269c1b4874f0eaa1db4368816105fa18a459d8581163615b47cc4283982e02042b882b7048204347b480811f2a3e741268ee1014e122c012856705063de41cec013000d0a0e23481471f0e3e5c4d3874f22663e5492c843505050ade0408571056e3de40a38f8708d23d0c120810d1ed20e747cd822101363e5c1f48c17001a3e547ce824d1dc2029c245931b0a020f1a1cec2b71ef23d0c120810d1ed2020423481471f0e3e5422b8e49043e026c7cb83e9182e003498d80a71dc2093417ec5711f390ade7a18241021a3da40a38f8701363e5c1af82fd1f3a0adc7cd82211c920e748f4435b95321e840a042fd8ae2020215bcf95048204347b48f9d049a3b84053848b028e3e1c7cb8f95010215b47cc8283086a108c963939127850a0e9c48431005e14aa13bc435166904360408469028e3e1c7ca80a9254e293c10d810d15ee295c7cd8e490ace3e5c13b8f7900264c6c21a8029182e269c3a786d50dee4db44c982b6805305ec00d8b570052059a13bc1471f0e11a41af927f294d04367ca92a7043602a40408469028e3e1c7a1810d1ef2159c7cb83e9038a305a086c08108d2051c7c3809b1f2e15b47cc859f1631026e2b3808188d2051c7c38f951eae02047cb810d01363da413b8f9b09ea3e742488ee11c921a3c3f18725225244742b4834b02ba16fc7cc427786b63de42348f5701023e5c086809b1ed20e147a181471f0e0a0c7ca84570de64c6c13b80a70eaa1d6417e8ee0870b05b4340435b81363da408680811f2e051c7c38f5708d20d7c4d68ab709321d547a181690e4e0a0c531409b821a02047cb81471f0e3d5c2348f950152061c7ce849109021224770835b1e860a0c1c28f792636026c72443859f2a051c7c38283296a3e6c1af89ad0e9e44cc8f48e4886b73e542348f5701023e5c08681471f0e05b455b916109323de43868369228a305c00680d5063f3e6c144cb551c91035682d80d4830f3e5405481471f0e061c7a18283296a3e6c1fb81911ef21f2437b931b03fe10d44cc42838016004c60b8f7906de05bc24c41879f2a02a40a38f8702da2adc8b084991ef21c4c1b48161182e064400694631f3504360408f97028e3e1c7ab84691f2a09041ad8f6926ae4a9c0868f79030e004c98d8e49089e0a0c7ce849109123b8404dc517078e049460b809b1b3504960748124850702047cb8f951eae0d6c7b493570482061c52b8f9b028e3e1c23492a7021a3de4009931b086a086c12889931dc21f04245827b078e140460b4187828e3e1c2348f5701023e5c1208f9506b63da49ab92a7021a3de47a1816d030e3e6c1418f9d0ad23e647248b550e0a4474954428388d202047cb82411f2a3d5c1ad8f6926ae051c7c392a7021a3de47a1816d030e3e6c94d86291dc20f2c4f28c16830f3e54953821b028e3e1c22b931b001a050418f8c16821b086c4d6874f228a44cc98e8f4314ae3e6ca538e4881033d5c0868f79010215847cc91671ead02062b182411f2a0d6c7b49357094a) (ReplayFast.packedGroup 6 0x6240c58f96832f00e40a38f78831705b40c586571f0e4f344ed418b8072031c120821504364c7493791451f0e4f3438741899f3a3de401c8e49088215947c392a1030f167c0d9403b82d200ea067c039019e3de460b8f570ac63e5c2b78f87030e2e4c97382411dc205bc1b78039018e49643fd874708d21b1c01d80e70da6366a0c3c1470071033e7bc8c171eae3e740678f691eae092c60b8039030e3e5c0a38b92830f19ac01c847306c21fec0a3c4411c91033e7bc80cf1f3600e421f855b1f2e037c33540cf819e3d0c01c80c7030e02b2075c1b927f9033e0b580cf04962b3488e93b30f35037e1b0925a819f3da401c80c70136033c9e68f86819f00e42398350813705ac3cd870f223a4514040c15b168e50fa01cc0cf01d6026c0c58ee10072020400580cf271a03562b493ca8103033c2b88c170136051c7c38f571c920204770824903123e5c9af91df146902060678039182e03547ca8e491eae026c04080a726ee3e6c0c48f9701be09043f191551469037e8b2844f014e4ddc219825b280a1e0c0fa8641032e189418582950a461cf406f425b814e459458a8aeb0c6106262b180ce81ab39247ab80d51dc23de404d81471f2a19a433f40d59ef23e540679165086a051c7c3836116120cc40e3855f0ac63e5c02485bf256d033e04d8201007202040a38f871f2a3e74067818901aa159c00d817b24123e5ca02821b04b63b84126847b297213d41ac924f1f35096e05393770472490414380e081ab00e40c480cf0016026c7ce81471f0e02047ca8f5704960354770847b21f2093c7cb84f51f36115c51885a905c50626067809b1f3a00e40a38f871ef2035477081891eae159c7cb835f2972086c34941899f3a051c7c380d51dc211ec04d824d1ef200e4067800b1b36005c0c48f9706be26b45c0875502d21c9c5314189849a002c38c8189043652e410283590e4a01648de820b81ce4f9206acf950072033c00580a72305033e04d8f9d0072051c7c38c1701aa033c7ab820b1dc2093423d8e49056a4f247cb91bd02fa1c945149404841700e40098f95014e009400340cf807203540098c1701363e740a38f870496033c770847b01921c9453387150dc61a22067c03901aa004c06740d5982e026c7ce81471f0e03542b38f9704163b8412682b51c91082e06a80251f2a029c01c8187000d035604d8f9d1eae092c60b81471f0e3de41b0818b1dc211ec06a9248836715847cc418b8072033c0c3c00f19ad033e7ca80a7000e007c6cd409b807202047ca8f690136002c067825b0cee098c0c381ff04560abc0c18b830366335a0c3cf69019e3e54040867704c600e412d809b001652d492f86b909f64d5c4b4846715f6172c53e82af0962366a067c0cf1f2e00e47ca8f690136002ca5a8f9b01023e740c38f57031615b4246418b9f3a051c7c3818b1dc211ec7ca8f69019e3e5c040925f086a50a47bc4187828e3e1c0c58ee108f6033c7cb8f6904a2061a0c5c039013626c47b440cf80723e547b4809b001652d4040925f0d7213ec9ab81890316509412784670722033a0c5c189001652d412786b905d60b4204dcf9501023da40a38f87182e026c8fc86770ae23b841208f5703163e5c51a87150d924d7c724418b8ac6026e60b80811f2a3da435c925f26ae00e40a38f871f3a062c7cb94cd06d206347cd862901363d5c57b856d091a39245888397022e232c0748ee08137051c7c38c1706d2026c5a4418d845e295c525829f05ce195433982aa8317159c7ce8f570ac2026c350410d8e8a4c0a01ccf951e8604340c580391c92029c770818d1f2e4c440754039821a03ac7ca8081028e3e1c7a1810d031600e42178435031a3e5c724821f038a3de49bb8f9b02da1194a6783ef1dc20904073801901c1071693780eb8ae23d5a01cc18b1e86051c7c38f95182e06347cb817100723924053932b25ee3b8201cc1471f0e305c0c68f9706d23d0c0b8818b1f2a04343058081164a2ca421784351c92087c99583ef07d24b5438287090e0e03a40758f7922521b1c36d870b26ee0d1c01c80bb1f36144c1fd847d09f217ea0c5c10d1e8602047ca8f690ae23d5c0c58f9b0cee09040c68f9702da45843869145051106362b1810c83173e540868f6926ae020492f85711eae10d47a181471f0e4ddc7bc8563041504367a181471f0e3e74086818b031a3de41418f9b0ace3e5c0e28ee1049a11ec96141c5831a3de408681c5001a0bf47ca41c59e86062c7ce818d1ef20a0c7cd8221028e3e1c60b81c51f2e05c412283690a190a0e04081471f0e3e549bb924f1c92029c1ac821f29723b820c6cf9d031604347a181471f0e063400d81c51f2e0d7c04081471f0e3e54724821f29723b84053842f086a0cc43a686dd0e5602e48ca8204831b062c0868f9d1e86063460b41c58ace04320c6c1471f0e392410f85671f2e05c41f494930c222dc20c5c10d1f3a3d0c9ab818d182e062c0e28f7883173e740c58f9b1f2a02047b4925f086a051c7c385671f2e0d7c19887470e9244a4385924913263b8410d92aa831b062c7cd8f9501023da492f84351c9208942b38f9724e209120c5cf9501023da492f843526ae051c7c3937708a23de40c5818d04ca3b8423d928106be159c7cb418d80364d5c7ca808126ee3de47b4925f086a051c7c38567254e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cca030c4b107c248ac0a980610efe187a030c3ab00461514063913700c2152471c81c3090a0d5c1ac9147065e090489a874689630f842a28281070612c2098c0cd09c213241f0922b004604c48fa835685cb0ee4a5f82e489e707242cf916c87171dec1c585a689cb531c01744d9a2e64e6a26ad23500b512c688f913a893b316c24cc59f039226ea246c66d092e16ac0db875086a7138c24683a9115e0d4c1ef9342891b11fc9904195832a14ea244d24d23ee10aa243c405093a1362240c01904d911f612c821487df0fbc7da856d1ec111c67a684658ae23cea212cf6f0ada3d42211d1a525510fde7ad856d1f550fbe2b885691eb90f761ca916086e330641b88d9c878f45dc3b0438d843e4eda1c2d2ab0f464fba1bad05b232d0dce2b6856b1ea90dc61908cd886bb1d6c97d435588f61e5a1a8c24d16ed0cf6010915c866f110c5b0432d849a08845bb431f9ece531476d42eb99ba0bac60e42fd99ba0bae1908da085af369c16b8c2285c72c3c90042d9888238fa16bc32119c50b460e482b782da45b215ac21b248d01260e4804885530c348e3429588ae0cdc92783390a3e4ffa0d9c47303650a266bb8cb706422fd2139c0a9014e09ca12dc4a504b50a0e9538a4f057a096e155830b047d00f601e871083eb13340fa421d9b3230541908cd483f330446ca832119a107d623486b8807305b44ed4035806a0adc01c41e181b6142407041c5802602ea092d17727a903ae57b80ea81e3509c3b4403981e200e205dc47309c900e67ce81251f0e00e423980bb09ca004466b41b380220f2448d40bb81763de20c5c361166906268da8374828f1fb43878b3522e61b4421a931f028104962b9803481e315c401a40d588e61f3205dc039006a02ec7cb85731f0e051c96340bb8ace00d2033c435254100d601a85690176019c1548cd680cf019c7b48f571e8603c47cb816d1c92087c064c1352659019e01a8039024a3b842b78f8701aa019c1ac92fc80cf03540928ee1007202ec01a80c90ade3e1c23a800d00ce0cf206ac0d50069049605d89e50193032477080f11f2e305c7ab80391c9206247c38475024906262b7803481e3158c01a40c981923da47a18e49043e305c7ab80cf82d64cb40d38b4e81933d0c60b8f5702d600d4923821b0ade3e1c2b18f97048a0da438291a9038900d601a80bb01e200e47ab8f9d019e3da40648f8713fe078428185651f2e0dfc72481f91f3611640c484690aaa0f746cd4189806a02ec07880391eae3e740678f6901923e1c4ff843504961e9c20e821b0ed6501488e9312819f03c401a8f9d01763d5c01c80cf1dc211dc1288e49049e3e5c0c489f11f350626006822f050a484c0b4942d159250ac38a84350f1103c67ce8f5701e23da41258f4303123e747ab80f11ed2092c01c8f43006a02ec4fc8565086a3e1c2398e49043e1e9a078cf43017600d400680391f3a3d5c0788f9702da033c77082511592276c38a917d279a2b7c7c3843528aa2e02067c0cf006903c601a80391f3a3d5c05d89f90aca10d47c3847327aa2cfc3b587cb019e3b841288b7f0c3617040d940cf93ca02ea01ac0391f3a3d5c05d8b251652305c06780f11f3600d47b4824b01923e1c2b28f97293605bca4786290e2a1c3438989db06b20dc41b9917d0da21bdc393816116ca1a542c1914b0322185c21a85b705b211c420f85f509e61e3a064c01314d2062a01ac0f11f36305c7ab8039006a3e5c0b780c9274e3b82064c039182e03c47cd80351f2e3d5c0b781f51f0e029401380c883eb11cc1b491ff134d03261ce80ba806b3d5c01c80bb0aca3e1c239803503ea3b8412880c917021dac1ac9443083907d605d8013038b44c46cd40358aca3e1c01c8473017605a4a028e490436110c3df87fb0ed200d496640f19eae305c0788f69038a3e5ca4d87130e4e2a2c10d9238838b02ec7ab803903ea05a456687150eda07120fac0bb1eae00e4a02821b15161c9489481c58cd6062e009821d288a296a078c0bb0026305c7ab8039040202b41428e49273a05a408340cf9eae305c7ce80391e8605ac7248107030e3e6c1aa8ee11eae05ac01c8201273a03c47cb80cf279a3e1c239836910d20fca0c3c443044a2d5416b93270e0e1844956410788ee09449e48b37159103c60c38f5702d60294067c9db0fda09048b980f1042902ee7ab8f79019e02ec0838e490ade3e1c01c800b018e158c7cb92e923063b82083cf791e8615bc7c38039020e3da4724821f0882071495941078072392408382691dc24ba495941078072392422080c7042a086c93792b281773e7401c8f571ef2033c05d818b020e3e1c0058f69028e0872083c00b020e00e20c5cf4303163de47ce8f5701763da412580391f0e11cc724821f08821e9a0c5cf431f3a3d5c05d8f69049615940c4c3851f2d02ee7ce80cf1ef200e40c48f9b031602ec7cb81f524fa3e1a0fac0391ef2002c083c0c7003a001a05dc0391f3610fc7ce87191c92086c2b28f870f7e4a843b486d50dee02ec54985611f321674083418b83123e6c7ce8f43031600e47bc8f431f2e3d5c21f86a2832f2c7c9168a9883173de40c48f9b1f3a15947c38e490072496c1ae8473087e2c9459487a525422cfc1d5856102223e642ce84d48313033c01c8f79018e06247a1800b015906260cb8f791eae) (ReplayFast.packedGroup 6 0x1c3c70c914502da4cac6b942738aca367c28d8d5e84e315cc6c9419d9c1215942b98e03033a371208fc2711bba09c42b9811f1bc636ac6df82731afa029c35d427384e615bc6f042738b3a45c435042718ae6047c1a082730c3e36a46de936313ea09c46bc42738ae6047c1398dcb1c3e15bc3538e1c84e715cc08f8273014e369c6c993631aed09ce2b9811f04e616740038027003a0d4c3cd911d1aee2f0c124929e86a735ec2b7859d1b9e0a7451c42739ba2001c013801d1b1e2f6c124816b162e35d211dc21f1ce5047e35b86ab00ae138c04985730d7a0ea455991390ade047c1ef80cf06a609cc215823b080a130c65d80af11091af693d86aa8d77009c00346b7a4d21aae2b986a99b8a1a2c6d8425b84b6085234dc6b90d36497a353c24b16c91a8e14e915e88cf506c23346a184a245842b28dda8d3f4ed42af42c984ae097c17982af0592527234ec43514790dbe0b8836f028d1a4626381208d1f08845b04685843e11245b0418d815206320efc17d03bd10f60a9843c8b47113c2d145dd84021a12061c32901850f6e00883da8af70edc9d144bf876e17720fdc2250af507be0f781fa856b0ad49aa42f3a36a0bca085c4bf021516ee1db85b0876b0ed42dd4399894e0e62345c1390845044622181108d13087c7374685843e3a3a341c4350e3519e67ed80a51df919de1908be88ce7343c1908c408a6714cc652458f8b1e32b2334c32118890b961af82e50eda071c560465998ee0c846a7438187020d5a327c59f256e3e722e2c0571f2d169e10f844125a9165668b83211891163e1908bec8b0734f41908c668a9f002404a92e28a5710d4221802f2151145e1908c5c81873a140618441211d069e62c84992191068e0b59277034e068c35344f9843e0b569df82d48963316c1908d2e81df1964077865c8913018c8514487888245ea242c52b0a9d0b8e17192e48847015c01a43dda1e215a487743cb8c520f2a1c8c47b25350dc63b689a685170a2c21742e582da1c2438a83dc85bb0984157420b82da297a0cec51b1ad101662b28c9080af016493480571999033e293943a80c33cc416e405980ae01847a24057819e016493d80a700ae39fc65b40cfa4d201660678061033a015c10080cf00c233642aa80591f1213e460c85a71f4205b49919173234a07c633b813e80b314e466c4057819e018402b84e3080649ec89c83a9115e03340018005014e4cfc1f280591eca163c24440599ece0f341d581f1161630447b685631ee6121c108858307221d540b480590dc2082a02bc0cf00c2015c0cecf7b05ca336202bc0611ed6033c66c85550a96151429c8f8909f230641b88057002e02548ba80a51f424c1c71c40578a8a336460c8371002e0254004839125224cfc02b8e390ac605a41e685831f4d033e641926900c23672040c3b70b2901860678061010206741728f3e833b018471f8061033a3d040678081018e0c8460683610c790676067853901033644030c0cf243a033c2118061010215540ce84b1090a304a258cedd08ea005c04a80090a2e0f341f392f11efe1d4c3ac859f039201d48d29421109617144f98169048219e47c1914d00a50676067842300c202042aa8e45033a304c040848589320bec7bf419d817a0c8494893591efa032610f816d0191020606383210682020427c8bf5033a11d44d18c1b28521e0421a8668833b15dc5fa8683272a19aa040c0c706420d0425889a317420204242819d0d09020605e80c7040202043398bdf0882193a258c0c7064212c4242868509f305ac27c81a324ed1a160638bdf27060baa242c59f090a30445ef821f277e1fb2242c361090912c6063808117be140c3354061819e108c2aa806102a63ddc3338565096212cc2794061819e108c2aa80c700c2087424c82fb1f1919ce7728f6d0902020460d44239b2e033c33980c70846368434284811aee15846cf835f02da2e042b48da48d0b29845e18ba1033b05ac27c8715033a0562341cc1d0ac2306a211c0c70846367c3408d77090229845e18485974205ac2424681a72a158c6d2442388464c8a339c6731b3219fe2b58da08ce72df42668b0d077e167c6cc8d972302368c2b2848c8ccf3ddc2b58f7e819f033c66642b5818e3cfa067c6731906106415a862d193a33445d4821f019d0ad664186730832170433f867319061dec5d4816b056a2ccca4b8cdc856b2ea45678ad30e2a1c342ff914519c2158c66d81e50cce0ad465b467f990619cc0988cd48ce7320c669867319aa3274220850319c2158c66d835f02da4c8c3ec91a50cef06745ae467387c21dfc64e466b8ac63082334c02f183d193e0b68657253249ba320c59f20d518f6220926a8c7328cc1b092ec8c670e0c37546318cde4732312c5691b75187e6d786178ad636da308c55f0bff45f43b68473251117a61b08ba08b83000c0cd45bf8ad23fa22dbc16f09e5169e19092910155160e128847b0c7115562aa83a507521384936455587ca0b8493694688a93029c93d453386422f9a295c359035a1ebc8ee452396fa0efc03540a1a2424fb40504517a5ea0c82289c3b71572458c26683cd2891143655c9163099a0f348c945098ac6346a281c441163913e61b089fd17421c22040c16b06c22e843848715010113d63b6917d09934f544e88a5a80c3159403044858e2a)) (q (ReplayFast.packedGroup 6 0x11a413b842e80f736440c6807a82af500490886b880f70b641ea807b0b3e0d5a03dc2d900f60f540ab818d864233320abcf3d24f63d3ca09927b1e9e055c76b936308e1055e2cf867b02ae13340c6415782ae3b5a0c6c43308d2107414489f681070d840c6407b810600d416c862503b6364400f807b08210d5e606836106ad104600a913083b70f5416c841103b5108e0e4915683b749ec79e8f4f28263cec0e481db22ae19e47a3441d84ee10c2208c59f24f615c47a78c0d1e9a504c1b08b3515aa01021eac6251e7d0b6616c83d51b6e0c8467943d585b210441ea8db28823107416c86250d761b6c10083410dc609bc37084230dce10442b18cf7064236ea373c0571e75104620883211b5210146de46e38b3e1b8c23a801b04da4d2c64f46e3803609b465c46db9b5a0c8467446bb883a0b6431286bb0db6167c3718ef108ea39644c646e38dc239fc6d4832119c91b866bc832119711b6e7798fd11f7e4d8c7f580571fbd1aee16c86250d760b6400d859f083a09b42b38cb924e633c235dc01b04da33a2021c57104ca44b41a18043023214da30fc6bb14ca2caa29bcb990429107616c808389023332021c0190a6e48c407a80430106125216ccf490c4a3d1479f8c0d05b211cc20e8f3b1e9a076c2b18f46883b0b64239861e85b30d841a4875522ee0b6420e41238002532c09180888923124421946258c4a00d2366d4470a561b0e1ed83b722c62ae425f944d0bde0acc29f833907122e2421746bf85c20ea235ed1411ac11aee2398b268d6f4ee43f6425b84b60862355c35928951a862cf86108cff0d643af440588f61012208cce519de32e423984108cf3158c7a646338006123a312d21d1999187e2b88f4c8b6f487467b45a3a25245dc28943db876e0ed42db426f84de0f6c7f68fc100ae16847fb43db806a09bc1ed85a31f7a18cc55786331f7e18947e285a11f9e19e47e58569005e3f3421a93d5230e187a33cc0c71f8e15a47e6847306f618a41208b4107fd18ce3128fc50ad214347e646258b42100c7e745a38b4609ba264c7710991178e1af84410fdd16fe9428e688b47168402b8f4e8a570edc00685010b460cfa1edc3db0b3e3f221edc05705dd0c161db8ab9063a139c2a5854d253a0c12177c5a10b3e4042137c26f1e810b1e2209265096909be13783db1faa3fec1638ff905de3f7c1af941527410bbe7fc93a10abe3f0c7fd82ef1852003427a42c79ff614ac1638fde8a573f0c7fd85bf1ffe397c8fc8ef70abe1b24054935f0a5516fe7e18ffb05de30a40548423884636c21edc5bf0bc60f6a30fcfbf25fe395a2f1c5690c223f322dfc3db0b7e15a42af85790bfe19e22dfc5e30b7e36d473193831fc516fe2af84291b5a33a42df83211849178e30885691b760b6c67b45798abe45f423a928725f10f6e2bc85e307b63f622f1cdab0bab0b6c67345799e8e15e479d45b78bc6458a163c35f058e2c622bcc5790b6d16fe17785be84a7157c3b681c704a516de6c88f3f24520eac58245798af23d14054877b1b2115e6a4b8bc505de1892137c26f006914ae614877b1b6109be7a38f491e823cec13781db0a56157c0e38f3f06be4bfc71f452b8832124e006848f83361d0a23fc44123cd108e1908cec87b71b147e843d5802e09b4677426f806a09bc7a0435387720f6c3cf426f9e8a3cec79e80a904de0d4c8ae8ccc86a70d4c7a3435793de0b1e1ea8b34825f0b8425183a480f74d9426b80a9161a0efc170848328361bc407080dd04b201ec958806f23a604bc163821686a71b1479f426f84de3642177c27b0f3509be7a38f49002e076e2db8c0c831b2e842af41479d9600bc76741458a563a4a085c423200103ce10f913e812705b40a340738e561e1a026c07300460634247804d24be00d41f0922b0126042c1ab404d831a029c24780730046013401a83e124560d5c085842e809b024c039818d091e008c053856f0ae60132049c18d091e01cc01183e1019a0514915404d86a6024c21792df15f60d5c08d81db0baa03cc02682ef04dd119e111943288ab11541168608831b063401a441199f233cc202c67b092509ce2cf827287d74e8c19f43df82de45b21ebc24d16ee1f3c3ca4383853a3bb21c0c5a121fd0d4e1a9803481df4b4c33780ee86a701cc1f0944e869b07f48e742718306466a0c6c07300460f8406683a509ba38e420882b308fe0d5c1c1857881032d547404073810200d403980a904e247b42b7834d091e009c0c6434d8cfe15cc2b78d931aee4e546d2418d8aca024c06e925f031a135c2334073806a15ac039848f014e47ec2b78da51b4e36546d08093099a0a7402040738ade15ac6d08d950ae6364c0399166851319ec56d414586ae1374319411f8b42167c87d4081823e02042b2856b0ae61aa4705811f0ade38246d88e031b8a05b4702859d0fda46945648d83014e05145e7949b0136375a139c56b1ff909c61be834d07d61ae20cec29d0b42450a08fc11f0ade369208fcd91023e09c40ce856b1b4202a42ce809b272a0a246418481178506766d380350806047e2b58d95023e000c0ce8e0506a609cc6c44353823e15bc0ce80031c0a49ec70e824d16ca387a139d27909ba135c0018001091e0484a0d82b325b600541eb8380833b364408f856f033a09c4001927b0ade09cc712859d0aca) (ReplayFast.packedGroup 6 0x51c17e832d07d3167c7da432d8ae2338419e854685fb15c4308859f065a0fa417e86ea87d3104455c83b70dd207bc71b432d8ace0084308859f0f3a4aac10d832d028617fc384432d88e606b419683e927a6352c93e8d2487d3443c6a983e9066f09b463c432d957219542dd41ef899a04420a3c0210ae20624017866d09ca4a7422f935325c2130ca4e80e103de05d2061c56d066e0cb483a8147211a010c840859f0006159c845819b01850cb62b68571066e051c37c832d21a6010c86b90c50b3e12341a8937c865b15c401a85c10006066c7d3832d0ace3e947d18fa11ef6167c342432d9c9e4d04728859f0659170602185670006066c33685c10cca06b49eb43378ada0cdc0a380c700061904831819b20e5190619b8147018e010c32087210de64192390c59f21091bce02186410ae2000c05d90868c8315c406386330c8241bc950855f0af210d48be9361005e1efc8364337866e00d2094c02f0cda04a456e4337828e164406380430ae21bcc31990a10b3e159c19b909e8de718cc379859f018e3dfa379c6330abe15c406386c18bfe3e0a35fca4d02cd12c62b39082877b01847e94147828e00d20a2c435005e1b040a242458b3e34fa0a3c043028e091483a8567211615b4846859f077a030e83380c3258d0ef619e8d14848b051c1de8043091a15b486986f90ace0914868448d843643542729352848b167c3f69173048a12c21dec56d028e1be41de848c8cf304bc27086be891b0084021856d0ace19e41368b0d077e1234225813f035a4f5c037c5af059e02fc037444b8e124514387859f215a17a4636413f827e112c0a14679808615b42b386659a42350c6558d410dea0d7c2cf81c7166a47a421a802f1a8917069a9821b0286451438784d98b3e3e8a1dec147067a33620d0c5bb0c4245ba0a3c56d0086170431285710ace051c0d0907920c641dc37a859f22fa1c3c741877f096a07ec1f284cd272241ea0d0c56d077a030c26c859f0341136674490910bc6425a0d0c1a1258e0c8468b40c3886a00bc06143bd8c8241bc834879b08e644a44d386728343157c37985e908822f920a3c5670ae218942e0856d0086051c1de84d90b3e068475344d98e424bbc93343bda142427c2cf8337a14a3a44390821f066e428a0a3c5670ae218942e0856d00860ef432186650b3e051c0d0c21f088213649cd81a1172d051e7618ecd06be4a1492d8435028d136610f844109b2050a332c70f22921c8489991770cf20eac1d384cd230212d421084731da10ef62b385710c4a17042b68043004219941368b7d161a0efc266848d0dd60ef2332c0430ae215b4332859f1a4919963908d29194a19946934721805e10d494e845f22f6151426693908dd7167c7bf8fb5183a037c7d946258ada16422e0c5710ef6189419e856702a62ae42668cd5077a14341f7c59f07dd0ef63f6914922e645dc59e86ea808715cc2b683bd221217043908043077a08047bd8f89267e15c47d3847b1632159c7d04721877a442437c80431f523e8c7b582d50ae2087c9a0829d0e420a2427c8e528e4328e486b4711826240122e0c5c100691c0e0988fe4877b00d438180430ada2df458683bf07ca139c1de84ff036e16ac2b387308e07010c2e086ff818e334a37ec47308ea33222e0c5c100851bee2cf94148df301847f746f3966a4b1c90640438ae6010c01a427d9e2e3cb413e92c68abb0da44f7441d88e6107223fc0950012014a182c56d00c1010e2b8856700863e242b690e5060a1c3c8a4913322ee391c23f8f768087010c7d386f30ada159c02191090f3644a466c8321161a0f342ae8f7a808715b42b386f300861be488c85a10a8d1be623986f90dc21bb491793ba80871bcc2b380430b3e151e7d78f83269e394a021c59f08e645248bb804313da2df2021c56d00c2010c8a491770e4e11cc9508421099a0e9c1d58547088212840898f648df3393c95084411efd1bae7d78f7318421114729404396d600542bc86eb04ca010c12d46f38ace0c12377c5a121311bb62d091108dd711cc6618cbd245e326a374c50d1e711b9ea1193c88dc3168485e417f89a607040bf805a8bbb2ddc89e829d0bb919e658293150665121e24384e68abb268c97d911b18310cbe4d1832e8a8f39547268e450b3a2c1207bc25d01ee501a243c54707ca2bb20ccc28f0332157411f81fd212504c6098804d0b6a1642098c0350b6a121c2c88057026236a42da86e68263015c09886e0890f3d146c882ef0b2219e43748e3f090e3cfa374c4cd019a3d0a33cc6790b211b9e2b985908dc7006c1364491814e124235cc0610d711b861f085731f7e3f143bf8e568db70edc97546bb88821a7a35cc04d1e8119e6a2e80348b2301847a041f786fe27fc1be81f68a5f15cc6d7431b86160c6a293c361174252ca1d9c3b3297d11c6053912e87ab0f6c1ea431b8636096429b44658a8a149c2978590883b0d8422087fa88232ae4945916287ab458c18e84bf0bde0fc21abc435076e289a030c07b08220d5c1ea80610069104603d862506ae3d240548f3d082210647a7935526c61192208c0a91e9e504c15a82891e990d5e03d83d5018e3d12144c47b05110b661af818c80f701ec7a4427786c206363cd9129031a0d220edc451251904de0e48b5e81df10cc218813701dd01ee03d8034831b))) (q (q (ReplayFast.packedGroup 6 0x1434164c5731b3106868b785ef03410ab61e68a32828f158403040cfa50a3ffa03fc5a1200101b603683051b2a00d42b8856d019e0b24156807f028e0b2a067c56d006a0ab41648d9709c64f3c89c83a9115e0eac067868308550bae10f93be85930b2403f8d9d018e0b2e3718c828593365c156c56d00da01fc2b382ad001a0d042808035288e0f6ca1c8b31076e0684a0b85050c1a15ec18a85d8855b01fc0368c83055a172470042ad8ada00342e483c9067e10d495c92a1047d0596280800d28722cc41db81a102ca18c4a0b42938eb2132213ec54507e108fe2b88e08837f172464741958eda45f428940f38b4231ea03fc07f1b29028605082cb224101fe0368341006a2f0c0798d9d037e01fc6d385a107b6365c2b3836f1b3d01fe6ce8bc30ace138c6cf81951abe365c22286af00fd06fe5e18035041e369c2d08c830b922c341df8b7d1b2e0f34293805d1b42367c2ef8aa50b5606fc921420f89c62df464140f39786159c6cf83690ada15c46d086fb1b4901fe2b3832f075644e2036c52f0ae637542b9807f1bfe0a742d080f31acd013e027806c83cf168435b407f8ae6375403f85731be506660089462831315348e641718ada422203fc5731b5e05c464585c924d201fa0b8c1711bf6159c6fb8c8b24f614a43718df51bca2f342d38d66830315b46fc41718442322c93d8df50b9237949df831682cb140433681a0828315ac0268710826b088c3c540c39bb2031c6e9407f9bea031c6f2405f8262399202ac571007f00d402180210ada015401f84e3288e49ec2b38b7d075218d466884e30752017c061822122862ddc387829b0482451432f81410ba62bd202fc4e307520f3489c83ab014e013403f859f00bd01fe02690bb21c23cc4887405f8e1e157c899876d00be439c85f87572225017e02f8f2300660d4202fc2111e662c1478c403f808600fc02f807e8133167c377405f8086059401fc03f00aa15b4021804d013204d47b981710ace046c2af876d00be3d920b8c0990ada01342b39279099a135c26e812f090610bc21a8171009a16840c08b611d0e41a42ca810d20ed06062f68225055a01047444171a13241fc83890950b3e4b1a09ac03f00aa04d42b681711f761684a37914282e3046c3f6872b142a0e0c8a1413580aa00fc02181350042054c93c84d709ba04bca0d848301c209041f78170826b015401f80430042159c93c84d709ba04bca0d848301c210bc1208435026a16840b8c5ed0bb904d60618b8b0d1e3b22061c221026900fe021803f02e201fe2b680c30ace046c2af876d014e013403f8f6482e3010c01f8165818601542b681478ace051c08d946f0fda1cac103821f1ca5051e08d80a7009a1064892855f0fda46b43b6872b028e0a745558207043e3aec99e9293008d051e0a3817102ca14f20b8caab040e087c71e4165870611ec4d68fb0828f12845558f1c8187000c36183b7063a0cfc229838a807f010c01f8f710ada054c2b39279099a135c26e812f08a210bc9c4866102363dcc7ba9125235a079c212403f808602642b6804d0042030c01f90bf21ce05942af85e918fa09b46ac403f8ada159c93c84cd09ae13740978451085e4e24330811b28de3eec01f8650818715b4061814702cb167c2d09116828f44948d680990ada01340109279099a051c7dc829d008243846a98277066d051e86090bb0942011a061c56d24f2135c26e812f0aa6114421784690212120c303821b0186046e2cf85a11f6d030e3f683d70e560e0c10340998ef61b0a02ac56d00a901fe7b6831f1ee5017e18f8f6c80ab1ae4021c573008501160988ffc808715b401a81471f12051c06180430ace1be40b88021008a15c402f807f00aa046c7bd407f8ae208042b3807f0132046e7d3847b1f420d7c9408fa50892392a04cd35d215642bc9678c4e80ff15c42b3802f0cda4d4c94e845f041e08a42a287e90cb6075433e832b2805017e100933e80ab000c0179353253a117c02a820f045a2e1c26987e8808b010c06180210ae201fc05e849b16d606248da81710ace051c2318045039a05941798219094a08fc148829300be00b413686b5239e19541d483cd1f4e08443b686f505d5017e1cb801509961552022cb6b236a159c010933b017e011400a83bf00be16ba022d1b500424cec5b58045013101fe02180c30312051c2b3817100fe3cbc2cf827c80ff010c06191b5028e159c37c81710f3a4aac03f82a10236112a0b8c0430ace18cc27283b7157252fc0d086710caa086410b8257047d051e06180430c4a051c0b8856d0ae2159c7c8800326fe06040cd80348303031c74890a1213e167c26f848926cd05c62b680c3028e18940218189006a159c2b881711dbe3e4423b81810b3e436487084df1d4d06062af917d084213345be8cd482e3159c2b891b50f3a4aac03f82a104361c14383914522e6046c380870b0e1e167c87190d921c2317c3148317132605c42c383572141051e2b681470ae200d431980c71f061a847bf41478ada051a04cc0210ae246d49f8933b01320b2208dc265004215c41a18181055e059c14893f701c2046c03c84d480ff4aac10d879d070a050c0e69481035a4fdc8e7807f0caa0ea20a3c0c30c4a051c01a41898ace15c48da8189005e19b418a94cd0c0a52741a1819902e9051e2b880430ace) (ReplayFast.packedGroup 6 0x34e45de80f11995021e043830f018e334c1878087014a06262d08cd5082232da043c08704a9028ea029439076e06242cc83ea810f021c01a830f0a9e028c1828453996232946538ba701be32ca182c087006a0c3c2a780a3060a32546458ba5192e037c6444305861e021c2a78304814716842b180a307fb32bc0e48ba707be32b2051c0a3060b16848988007060a0e666928bb91a660144662430583921e6c3f6911d0e3e05745428241035a0c1410c40b7888202da1bfc33b239a0cfa051c153236232241cc8c9508a63242043c37f006a15a418784df0ac20ff404385a10a2635cc6b684011ac9021e2b0839708c615a4113863b045644c45c7922907ce03e424d84fd0996028c1d8812f0a4a021a1fec55500690dfe18780350ad2086c2d0856107fa0dfc5c783e7099a109e3bf924b1a4d0ff601a856109be06221bfcc95088615ea187c03503c601dc2b584df1f464f0427941e389be336204fc0770069007600e800b06fa0dfc0fb89ff084e078c261940f013d06260099439076e2cc41cd8189067d02de2d0850125924d248c08b350daa1bdc237846b099e0ff405b830f0759187611392128c2f2f449a28c0081e3110c07887bc8a0f013466a44df89be141ca2380348a0f137c00980a9263652d42098034814706d42834087855e028c0e980868af732445b08c968827004c026852b0af650e42aa813d0b16104a2efcba9193a336c4568ce089bf137c05485df001617e68968c8284e30abc0dc827089bf177c0268cd509be177c2fc8cdf296a145c01a45f989be17e42ef8ba90c2e11a43e6874f22664c0c64e4617815247ec01a45f98bbe334a26fc5df009a33542ef803509be334a2efc035009a01da2eec7df059e4b5a2e3c157009a472c34d4157a80225a40ab4513893a4a546f2449d9bca37dc34f8bcc848b4ad42fc407380e6334209bc2cb018e4422039c54f19a61274039801d0016040c003407399a6171c24e8617026e17742cf81531cfe01cc1228caf1a9633141af863d0a26350a039c631001600d4310856900e5177609b849d0b3e002c73f8561198a18748c141378c2e171c24e81370c62002c2ef86c51a82177464845df8bbe34ea318c0351e62336a09bc49d0ac218c401a84e324f6158c66e83a9014e33841e68cb708f604da318c00b006a158c3108073991e01cc64b462189a644b230ec0c726e5185e24e800b1cfe32fc645912d08e2031c69745138a2615d22f8c0c726f9171e6698cd519c616842e380350d8a336a2e0c5c12221177e654934f1a791776063912c8b8f127438c821b03cd17062b491148b7b004c0cd459583360edc5989439067e11842de854d239219bc1cd83a10c7e45ba2c1c0130aab0edc598833728720cfc2f8839a826707241ef40858ad6008c1f08133010a0bd4a32453b8d1a09d227dc545097213a429d44c18cda00bc2548497275a052430284c108be153427d86210b8e3aca24ec49d19a6153e01a8547876e486a297c01328c514a622492c68a2f000c93d449d893a2ea2289c4e309211276668849d0ad615bc28985650a2e092c9d98b9e8a2f35546598d4f0b3e1aea289c04d19b1127624e8cd489531a1c25445058ac234c2272c5a11d6d12765d484e5093a00d427180830b3e0ea464183e719b91406964844916d1139601a84df9752020c26ac5a119c5134e0638cd8893b12745da849d09a62ecc2cf8ba70c7a0d7c5dc8561176d134e24e8ba708822cd4950835f1776158c5db449d99b2127401a83610c7a167c65785691966328c264c24b276512761b0934d19391236a5582168733001c0138c8a866b0e641654077866a176c2568b0d00ee4882244c5171bed11fe6f9832118b111562c18e0288a710fc1af844b855a2c2219ac399161a48849128b7c80e701cc19a44458342104c18a860c887b12748694425842a504410b44118f3645248bb9129082d005e00b854e83bf05ec0ef43ef808618721ebc02d0879055e026815687ab19d422a438b802e11fa1b8c69700d90dbe0218fc480ab0154036403f807e01b2081c04d02050d5e09c806c8087010c036432d80da36a41b8836f06ae36cc19683db1b610cb66de83571b6601346d780610ad236ec2b08db50b4236b41af9331065a35e21b7cdbd1b7201b41ab8db3009a36bc03085a106de0e16026835086df36ac14e86bc86af01b46d4837106de36b4063806d1b520d5c6d780611b7a16846d88351190a36ac73f8d790902020c5e2437180ae1aa21b7c3571b5e01846d885690a1a36ea1abc1310c2d0d46100832e868715ac1bc857b0aca17640d083152715051e0a3826e866f177c25f432f8ac209ba196c0a703190bf62af847b06e106fe77c804d1de901b62b880350ada01b417e832d037e01349528d990152365c64182770dc62f0a196c06d080606fa17ec56d00da06fc17e832d0152360c012915d19190bf6196832f2572382417e9330865f06fc196804d1be50cb603681bf08060cae02683d4837f06fc01a431788823a820dfcd9d0ada15c416481bf062e387418fc4730ace38549178d6e862f36942cf86f50eda45f423992a10842110426683170ace35b218bc35f160a1d0488d4305853606aa0dfc1bf1b2d0b2e2cf86e0837f0b2c70081bf059715b42b882c90596382495c941505fb0d648958c8c85970b2c2e48c968597)) (q (ReplayFast.packedGroup 6 0x3a840838f1e830f068c0d98c6882b30c840ac82db087a1a2c0d18c710c2e31cc2028c6c82b3068c632403d806a1dec01e8159003a1a2c0a98d37176234e4653816b030e041c69a8cbf298e0edc18e80af0672183c69985750b26162c0e4867b119e265a0acc77b03d209540e4850d177605ac0ac81950e2909562868d5483d31a2c5c780af099a1bf422e403d8ef61a2c6a38d49176a05ac1db916324520f346a181c9007a2cca0cccd550ac2353a057c01f010d020603980810ad2007402b831d0ac62ae40d084ff09cd0206039825501024d1419081990ad244ac1ac81e921923c7c75080af18b107a600883c9067e10d48958359231a462c2b18f288333182c895835907ba31947938eaf015f07240b5920123be0562040c56303c501ce04080a91eca02a4001803500e63342040c081015e3d941ed81991a2502be04081e9015e089c669832105cd09c609784d705d9089e00e815306a2089a057c29f07b61a2c05785610332078a057d3772992147c82d845706ea13a414a91cb0a960f5489383ed09fe0c6c301810106ee1bc415582af149e16cc57981ed0111020600e8271015e3f4483687ed22e619cc0b58080815f09c401a877b058609fc05742c3803a015c0a983bd066e09ba057c7ed22e600745d680af287d0a0e0d18c4484e309c4161828305cf026c6094283803a054c1c2822684e300d414f801d00ae1dec141824106a6525c04d82708543349c652930b1a4509c63f691a516562ee20f4c03504e20a8401a82711eca00d4138829f03d20b0e1908cd283d307a42b491f918263ddc7bf8e451dba2ccc38a86c925e6158c7be42a181523d9214fc01d02a609bc14bc5610b2109c6295827104ff0044039427199a200742b4859101520d4c04d8ba884ab00742b48590846705ac93b422780f63f7210bc01d002907a600e81530ac612ca0f1c01d19da462c69e40df8902361a04bc00b012e037a0cdcf6b018e3d920c2c21b0d6d060e336923f037a0f0c2d681830bd503c6336923f037a0d342d640df837208cc1384097830a295200ec035004e0072039c79f089e0ed41dc82e10b9e14fc04b806a809f003c91f81bd0792013c8954049803e12b200ec07309be00740248051845e037c028935281bf08bc3368605005e194c0f582a30542037c25484970372106c31b84c10509037ea02829726d1012601a8049004f129c013404981e201240f1800b042e334a024c1e303d201242b2856319aa337c5d480df19c101260f181e9033632742208cdd19b601245d4419b833607a400581e3042f031c2fc41e981e2334a099c0a50265066e2b4856101e2334c2ef8cde83171874052808514fa09c20c4cc4f21563a5484e935f1e2d04ce113847c81e3007426f8013006a0edc319837f01724724337948b037216ea05cc227093e0852042c2a304c21dda034cfa713e63b8a02ccae701c9009e00785db00ee488491f8b0d226e4e5a00ec01d0ca600741878035243a009c078830f004e00d402c856b277a007490e800f226e01a4930926680d3003c89b8d64804f00d402c856b061e007490e800f09be08040a98027014a031c09b80b91b2e003c04a83e122760214034854323aa054205cc341018e452436c8c1326b2287c333936d14d613ca013c30f006a01642b5801d001e44dc01392a5275d009e0a9803500b215ac00e800f226e001c0138281061e487419a80e322921e6c36c911d179635fc6f7815d01d2110c1208b410171016601a8077003b0c3c00e8059031615ac0cd93bd0312002c2b58ba70aca04ca0cdc18b00b20074187819b0312000c52b82410ad6459c6ab419b861e062c02c801d0312000c005819b14ae09042d08565088215ac8b38d4b0d3e2ee20cdc5a10006002c2b28a570482066a0c5c1e9196a07a402c801d045e0c3c2d082170006295c0c582550ac6329c0018a57048232bc30f8cb284ab002c1fe4133995e04cc656421781e202b20f4cce300b20074117830f006a16840c480030016295c120818b042e158c2d08a57048207a468e8d250c3e34a210bc19b03d311043cd917b0e3644a488e84cd075605741d181c9079a2ee497d8d328337054c25789da8317085c17385690ac20a7c16182aa83131bfc0564059803a00d426f8051802618cc056401d806a0c3c02880591906137c00e818881e3031c722405980b2062c1878051001603c464c418b80b2014418781890b42002c2af917d191209fc6458c95266e32020c4c00b01e31bfc89640a3876e068419f939303d1016601a830f00a2137c02c8c990016066a02cc00b04fe0622028c30f006a01442b58059277a028c63f8cb1194a0f8421f925d0e35016601a8051061e01641a18c9927b234aa02cc5a100a215ac0788c93174a07241ef805881e300d402880a30b420c3c07881c90aca4f645d783df1a4503c62b593d91a49028e02883430069014618780510026028c07880a300a2004c18785a108a609546528ba7266a062a12ace9117d24bbc34f85631d49028e671830f00a2004c6698cdf016e3352043cb8f2452103c27e84eb090d0146187808701460144078ced31d3e2fcc756843f01be0d8476a8b350ad24ef2028c08700a2029412a4051861e028c0438d2b1a722ef40288cca814700d426f8633006a137c0518087061e086c0788255a25e3262078ccb51ab6) (q (ReplayFast.packedGroup 6 0x1f1c93790d683a735142b585690ac2074c88981e3a1b6140c87941d38ad615a469a81cf88820d7c31e87ef21f9065e2b585690ac2065c0e1cec51d523b4475e8e6706be1a2ca0a85a11da5065e2b585690ac2065c75c81b39cc23afc751816d0c520d7c1c8858706b638cc3d5821b1a32469410584ec832f15ac2b48561087e065c72e85bf1cc5065e2b08cad087e15ac2b4816d032e3aac93792e70cae086c1108e3b048213b4746419782da15ac0cb835f194d06366528d27030e348467485690ac2348c0c4c2250d16110c0b687c716aa0b048618707228a1c2c387864b0bf5061e2b585690ac215b45418189030e3efc816902f1cde409c8148225242a1efa0c3c56d0ac215a42b58189030e15b42b085690ad60624541818d20aa417c2f19050831b15a42b0856d031a414c1b7904d0c52089496c94a6831b15842b68d050ad215b41af925b1a15062654190351f82408c81b903d207639c41128629242e523426683ab074e40ca0c3ce7b1cea39dc93e8e7c82bb4a1473e415982623f22095cf0502563c1c5968cba825704ac7838027197504ae7818f051dde013478480c702560a0465d412b809a3c245fc85651e16169c715410f96c227445894107874e488c1d2409b9ce217a45f14091863a2b741bc407b8c2611441c3405f80be01ec01e80910136037e06f8233018e0a042b58bd509e6159496e409b812200f40268d9c812300f404885390069024601e805f00f60244016809b018e041c9ec85652316163a083c56503c5026e01e856b0aca017c01e804d1a860b446a04091809a08cc5da8bb327b22e9a03dc03d00be024403d918b0aca3df2048c03d00be024404d856b1a4a07242b282b71a45026e04d80df8aca462c648409b83ee00d2048d18b046615945db407b965a00d202fc03d00f60074048809b065a15ac9ec805e813700742b5809b165a1c0a04dc56b0135024600e814080f701ec048409b803a04c46794091803a011203dc56b007b00f40348f66807b0a7c034803d00f6026c04840c389020c846c0409b818e026c06193af0cee359a061c55f22fa0b1c653409180d20a7c04880a91f11024693b816b043901ee01e829f00d201ec86280c7013631646f98d2d062e1fb48b9871b166a0eac242407b8152026c23f8d2c80e710fc0874069807a01a408380730122321c19481a3018637648c5807b1ac5024693b8169012200d42af80df23ba0d645d040df834600d462393af17c9024668a918b1a2e328c22092a10a1101ce0348d95012200f4083806901be068c2af918b24ee05a40fc8f6d18224c5c8ee84c706b20e3c159807281bf01a4668409180d2375c08380690832068c68993570cd101ce3b681c706922aec1984069820e00f403480730152031c6ce407399061c3c8a2809b00e62f0c6cf84810ac235dc3408da080f7157c8be8441244e4f5403d856317b212046c6407b81be2f4a034c03d020e1e6c88e870f228a00d403d809105f604ac06380a51f4607240ac806882571c3c8a2855f22fa026c03983211832306c5ef844127aa19aa048c4d30e1e4514039855f22fa336466d8c9d08824f542b18ce080f71e6c88e80a904ee063403d82fb064202a400e805702a60b5c4d18c1d0ac607245958c21048227cc1918a4f094a2fd41e6809102ba0aaa03dc0a904ee01ec3cd911d025602a400e805702a6337416b8cdb03922cac2b1824119c2293c25289f3064602441558cb7079a05769f9830682b3031c0a385631f41051e0b681f0825701ec2b08cda820f00740a9814680f702a4172403d807a01ec6e9807b007a041c2e48c86820f00f46eb807b807a365c01a803d00f64874645407b80f6000c05480a50abe1db48be8d9d082e35da03dc07b003a0cb404d921d076e1acc5d2407b803a0cb4387914500e64874648407382da0e5401c403d853e00f403980751ef63ddc9ac8cd30346056460940758c6600d201ec073007a01d403d81a30ce501ee03d90730ef6310c0b584f31a220b6c83c407b80f61dec083934503462eb2083c79b2252041c0d18bfb175a19fc9724107a43a345203dc77b050501d601e801d1fa23f4c03d85d5003a3f5401ec073007a041c03a812b2142072468e832113763132095c12b00ea0bec68e412b80ea426a040c01f094a08640728119055501d601a80810256057403a8321030e13cc0b58c12830f068c62940758d161fb48d2912500ea34a46958d2508e650540e4867b0c2a13cc95483590b86189c0b492d11a45057617d868b0256061c20780af0386073c0e9802d0fda46940ae82410a6e2e3c26683e7084e14ca0c3c187025742c409590ad03920622095c68b02563c5c20781c30313348419089bb189d04ae12880390ac242aa040c0350d1615a40c481b3248e09a4095801f057a02042b181e506420c04a18914c83cb348c0b684f31a4906ce0d9832103ca1fb404d879b0abe46945618ac517fa314c894917d255211d497c92e5244e10841e883cf0956133c35641e58d162dec5bc8f1d18ae07942b190b8831342b40c492470436158c855816d23564aa20c4cd210642313c0b58b330e2a1b242b18188830f06cc1908186836715e465e4187813615e45fe4159a4ee1e6c0b4912927d64772083c03d044d020637882aa807b01cc040829f007a056490e8321268a061c62c816b219a) (ReplayFast.packedGroup 6 0x441a039c56100c600d490e8d410ad2018c01a921d1a8e092c00e80570a3600e42d08ec080c715a40318073012602dc04780632316024a05bc01d23163fa2047c07300c600742b58fdd011e3f7a049c07300c600742b48561216e3f8c3458125217101ce03185690ac201cc049868b016e441c88281258b421a8c0f440b78126462c031409380e6018c00e856b0ad215847f7832d20060d7c05b8cef01260c8205bc56900e6018c00e90090ac2400c196856b1fde30ac13d874728fa0eac9148ff8812700748049003065a3fbc05b816902de024c1f740b7803a2e049aa4093a62e47742638535072615348ba4073828e02dc03185690ac201cc00e900d003a3ffc00e8057202616843624073828e02dc063806300e615a42b08093024a38640d18658824b0d7c225843517421c243d4812481271a2c1c090f506be024a0a3c0b700c600742b585690ac23fd4099d18b21b902de031856b0ac202dc099414582d63172099c133026a1684032d18b00c904ce0998135a2921e6c01e8727223a092c565914a826700742d08fed00ae3fda05bc063003a01cc2b585610ada11cc05b835f296e1fec3a78755086a4514368872702c20494099821b151609ba099c01d0c0e189c30c824b04dd049698e816d263d02de05b80630ac2049400e85c4824b033c2d085031d91033e2d090f6816f018c3cd911d00be092c565915e811f018c00e832d1fc215ac2b0856d00ae2e3c13786471fd5019600e8ff10d16437a031c08f06e615a42b68063205e11cc2b0902916a22d4c03985b500ca0d9c1b180b72292157c95091770eda10841a5851109de1b3c3a583d2816f40bc23985a1204a40c40178435167e0f345868cfc80cb023c2b4856d00c640bc1b980730fde505421a85a1005e40c2031c373011e15842b685b500c6168403284730abe0304950876d22fa10ec21b8421099a134473b835f160a446c1d583cd07ea519c1d0876316b22d6c35840658ad215b42d0856120ae0d7c5128b3480c7023c1b980cf016e01cc2b485610ada019482b835f00c6112a032c0650ac216d41fb406588e652dc3aa917700c902de2b0856d20b215a483080b7099a2e3c6e840cf86e6023c2b485610ada033c9e2906108024162067c373011e15a42b0856d2092410c0a29284816f11cc8c794b6811f15b40478dc705f6340a047c56d208101ce2b585690ac215b4092808f026601cc05b80cf1d8e3ae4752847324a23ac2067c01d0366007421f80cf0b7e3972067c68b02da033c755815d1d59033e0b6843f018e0d7c937865724b6086c1108241042a3a3205bc01d038501ce00e856b0ad2158403980b7019e442c803851b0d1607a488640cf8ad615a406781cf2195033e220801d0ad615a402b8a3327360f9c8b9832d263a073c10f81e921d102de88981e3220501ce2b080cf00e602dc87682fb1c1902de2b58561016e04d486340b7816e04d61df81ef16f902de3458561016e43da039c01d0ac20cb480180731ff5033e224801d0ad615a409a832d019e40247f7855b26f60fe46158fd70641033e00e80ce826b11240f2822502da1f1c93787e105820eac26683a7219904ce2b0856d0ad215ac092808f003a04cc7f090ab21623a54345851b03d242ca099c5610ada15a42b58125011e007409981971fb904ce2b085690ada15ac092808f026a007409987b90d16051c74b8e9b1d3e05b40aec2bb03d1051e3458561088642d4860851b03d104d600e8e9d1fd242fc0c490b68267007423981331cb63a5c74d816d07964a6c15d8be726c20c846b24133803a4f543b58769223a45140998fe7028e42d2099c473167e0f340998b0d214d04ce9ea87690dee1dac3e58473003a06244d7899303223f4410d824104a213b4779408f9506023c816902f1cde408c8139029031a1efc7df8769044a4de2047c08f206a414c8268e7520a20d7ca5387470e921c043858a99132605a4112923f06dd023e0999037207a40ec73881d3011e04d43b4841f099a2df48194135818e1bdc0fd8993026a3f0410d9017001e07c2099c1332096031c0ae90570f7e1dac89480d518760c846e4415d86be529c3a4917727aa2c2415690488267057473b41258ad615a42b0856d030e0074541818d026639ec73a8e711cee39f48c881250e9104ce2b685610ad215ac0c3818d003a2a0c099905520be4144942903a826715b42b085690ad6061c0c6801d1506066481a9053209a18a41af94a70e8e1d2489487010e1649242c389931e1205a410d82230296406c0dd81b502660b7427641998ada15842b4856b030e063400e8a83033233fa0f8c48d09d9074e31480c706f60ffc120821b0446085480b4199803a15842b68d050ad215b400e91910e9245dc9ea8d0a831b0074541902d205e39bc8119027205218a43df84730ed61da44c691290f961bdc4d381911676264c09a85f51866090410d90150c8a002c9098213206205440a782a323d5061e0c3818c832f427c74881892145061e0c3819703a607c40fb81990d1611242b5856903f207ec3e3870f0b4243aa0fcc56b0a0906660fb8225089215a42b085b524de34f4281819883ef158419680731ff6033e1968073089215ac2b480cf1fd907c60e984490ad615a42b0856d03e24024801937b04dd07c62b585690ac207946a041e98b42017a0f2c2250892))))) (q (q (q (ReplayFast.packedGroup 6 0x112a05fcea721b241e487190e125de119a04cc0950a8e134c6694095835a015c025802d03820b1416682bf012a029c31980a500864d4c541865d099a026438480bf027e050c2b0859f180502fe021805700c6056204cd17d083e3d6204ac1c1057e0b34184804b005a49ec021865d09c2136c04c912f025e154c571806303ae18ac04a86a50cb50256025802d0129026693d80570086364a04ac1a1002902460d1804a811318e4025407f8b4240c203ec59f0b42417202dc3b7089e0ce202bc01d00ad006600c848301b9012e025805b00fa1a2c00e80570b3e15847fe407d80fa012c02d801d00ae1a2c1398fec80fb012c02d801d0d16054c1a0826f0096016c345801d00c2015c2b484c91ffd01ae05381da80b701fc2d0859f0096007402d806b20220cb417d8cf880d716842cf807d1c3e355c00483bf16fa0254035407d8ac216848c58e1b05f6354202dc07f0b42016c03e407f8096007403f811f0ac2462c067405b977a0bec5ed404b806a0244025804300b6100c02a405b8122012c021806d0ada008403e8055015209b407e4053808602a4036936509ae1374097941b0b960084136856d073e159c02980bf0b1a016a029c5ab0b5e0b340bf404b812215b404880350096014c013859f1771014e013801b001605ec2b3920916ae053c029852b076e18b40d0833f246e1804920405382f6002c0a7821b16ae159c2b9801b004e014c04b87e501de044403c81d127e209041788089079a0f941388451005e026487282cb1dce0814392912904220d1c1af86ed0b3a4f9a088c17b012e2d5c005801b004e04440b380ff01fb167c2d08d5681df05ec00587e5012e15c45ab85670ae6006c01380ef0222059c0e882f501fe48dc09b829901ea039424a85430a2a117c2d4860281df006c1e28079a5c648dc07e869880a705ec0058b57029e15c49048573004e0514077856702f6002c00d823906e20a441439205225a2d8c029949500f212e415c40ef89c608e40778287240a07748e083a6828b05ec005814f043615c49048573004e0264872814504720dc4148847116c63b9c1ac94b907d105160bd800b029e4824013813716d603ce1b88238809700d40488af7009603cc0a2807d0016159c0858285029e097c05180290432293c09b41458ada024209ac56b0b0503ce025809102f615b403ec59f01e5012e01a80910ae22bdc01385670ada15cc025807d02ee021407c8133236e46d40ea822f015218cc8e7863b2812118c1cb866f099619e4641413382ee06e421c8671239d0216042879d25560af421c407d812200d402585730ada2bdc03e8085004a09943ce92ab014a4fbc0dc948103e605d42d685af03c219541d8810104fa0ea203ec091006a012c2b9856d0ace15c457b802701f201f40dc80eb1706052c0a6863b072e08ac28b82af2812118c2658c8302ea5274337867880fb02448da800528060744641404b95ee009c00d800b02f62d5c085818b2806012c97185a900fa0e92088c49f04d606e2085caf703722d5a05bd2bf0051024601a85a1012202dc7b18c0f02163d4c2958f58821715ac7aa8f590ac23cc47ad40b78122106403140918122167c05b904f021640ac06380c90642341a085c59f016e41142d0905d24aa0edc35981648193167c6e540b78b3e41142d0905d09c62df468340918b3e30f2039c37d0121018e2b0856900c601cc05b8111026604d408580c9028a051a064c56900c648742b08073016e04440998135021605140648d4e828f462c87a4145843e0c6428d8a8b02d61ca42ff84f5001a319a085c135022202dc00e80730ac20cb40ae84730496042c7fd8057171e0514807410b816e04d40ae8073022211cc00e832d135e051c3b58421099a2e3c14e810a82bb02dc00e80630ad216dc7ff4147935e058a09ac0b7003a15ac2b0856d04de00d405b80630ac2487434581e923163542099c063016e007409a8057243a04cc0f48cb48267018c09a921d016e044403985690ac2051c38e813302da32b20a3c0b7003a04d402b811100e615a41968e691cd6191c5c74145899a479209ac0b7003a15ac2b48e5f0d16139409a8eb48267092c2398acd22a61c54389821b22fa1c9c0b093d50842452c30c861b086a0a6c31385f30c9a0f1c3038ed2822302dc00e856b0ac204443ee8e5c822302dc2b58569022204cc866856b0ac2051428d90c6828b15ac0ae4133828e04460318493016e04440a385610ad605142b481330632057634581e9219d05160b68144828f02dc00e856b1fd90446031856b243a458c1f38c8a816f02dc0318111065a525c2b680b71f86044603181110ada39cc90e8ca0822305740a3807300c615b408884cd199e00441e4837f0cde498a088c16f1a0234241db811082df48741e48111208d05760a38063005e116c336845904ea14ec75984e10069051e2b5856d028e40cc2b68063243a15ac67f814780e6018c2b4856d028e143490e8d0a828f02dc03980630ad215842b6815d001a412482181471f85057603980630ad215b48248d0107920cfc21a93c52541051e2398c370796269c823875513f60fca05bc03500c6004c247409388c250bc8e483a0811f09349e440738ada018c0398d03243a4102039c073003a00d402b856b0ad20a7c80486a7201501ce8c580730ac200d400e805703d2) (ReplayFast.packedGroup 6 0x2a413b810b0131039601880df1b260234025807f009a37946ff8df701ca09041338dfd05f219ec0c040e5811a012c0368af7009a4a9c527802904362f346b38449286615c46fe40df80620346100805e811b00c4100807900be364a03cc0a9019601b202ec01d1b2601fc02680d10006159c03c805d08ae28b434a840d0736152c2a384fa80bb01346cc8031009a0344001801d1b26159c03c839700fe029c3f280f908324dbc5708ae51b4e365c6af8d771786367c5308b0516321a7c02e80e908d211b423c8435088e0fd48a4842b0a821334458808d15e2045444340dd86c20da46f5407981a2000c00e8d93000a1f940538b5702f648fc03c40db847a230206cc47b049a1b9a068c52f009a365c6cc80d100a2367a068c01d019f159c6c940cb94ae099c05fc25f03be03aa025c04b017e381a064c24d0dbd02fe90e8c9480d32bdc0bd801b00f22d5a025c03100d2373400e804b1bf601341968def01be3842034c04b0ae637ea025c0bf019600c400e832d0096388c1a08069040215fc35b40bf8062388405f8e111bde35ac95040bf817e03246c5806d1b9a39fc03f81e91c45032601880bf1b1637bc0648e1706be4cc4710801d019715c46e640c9803a159c6e640bf814e37bc05f801d1b9a00943ea803117ae020c70340bf80da3734196807f1c4604948c58e210ac6385a05cc36905c502766f880311bd60da42ae933108d235fc8f6831081332f045ec8bcd298a2f4a04ac0310536292c527821b048217dc32482f8812700c429440878062127203fc059009a083c6f9405980b215c41078e09041e0164036807f247e323203fc031041e01642b38e0300da05a40bd8bcf06d22c4c703802f098a10d434f8de680fb00c458c4059809601346e18059014e02a46bd8dbf00fa138c89c88af07520f3403f83f10a5a197c1db829b1b820a9c7988dcf0ac6372203fc3cd09c601340258dc30ad217446e782df0cbd01f60258dc480b3012c93d8dc480a300c416c404b803a1a2c19640318062018c01a804b080601fa025c035006215b403e4031823600c401a807f00b2100c0214031806200d40138c9c806300d403f8087013a0144018804b005a0edc0098b3106760cfc2ca834f012500c604c8035013a018c01380590ae6012c018802d0b3e0e6202cc0590129026601a809d00c6009c04c409d80fe021c01a94470152138c28b939f23f6522c05680b912ce25a425b940d0372128c2d84087806a009c26a407f80fe15cc043807f00aa167c013856d19b902461b083691ef9021e03f8091010e05c2048c07f006215b479540878c9e012c043836906ca0244126847b0b3e06a455582a715b61c9428c91bd07a6057c0654091896201fa043c07f24921d5439381a9155615b4390407f806a01646678059161a02541f38d9280fb016403e85a100fe0bec6e8407f819e016600e80910262016417780571ff901660488059003a054c73f856b065d016600e80310b423bfc02b8ef6806300d402c804b005a02fc0648031003e48a42b682fb010e0edc03f821708e100c6068809d0762039415980a7090610bc06880e509ba02741df83b10566120c02c804b005a02fc2b580d901b60e5c17f80a70192130c2288121004a01fc00e83d7065a064c01880dd0239039611880d081b7158405f409d817e1584025802d00b2032405f80d101b2165c24180a7074a0f8c06d8121004a01fc00e81930ad60e5c196816b00020e9c26b83d901420274018925f023a114406ec24102b61c348a282a0806308f4250803081b7034405f8597014e506a06cc0a7076e0c743a185970002120c348805a81a3018c05f40c9817e032402c92290b42369a064c04b065202fc02c802d077e0324057856d08e2005400e80cf8b423432064c3bf190502fe02c811a81130e2422240858906459414684ca80b3022405f808500b20edca2385af008617bc09e8302810b02fc04485670ae2125c849856d0fd2470c186831503fa07cc9f782a480b302fc2b68059017e033c042877f146610fc9b840858832010c0138cd280b302fc06784190086022402c8003014a037202cc0c907620e7c05f80cf0832010c2b88027004a0224025802d08c6021423284a30ae6012c016802508ca0fc406d81190ace0e5c02c825d01b2034431d84ca80b3159c02c81790265036e012804b005a03dc07284bd0ace036c077826b01f9039607b8025009600b4072826b0ace03bc07ec82f0e620bdc15740ef8a6208d202cc0250ace012c016882f02ce473c02c85d30ce2074455a4085804a012c01682650f3a2bdc04292ab27de15cca4081cd07e207842a28300819f033c26c84e3014e155ca2740dda43205440a6856702ee1cc42d686710471033e1d280c9817e022406485170086159c2d791e30e6216349f7882e81930324021847100d903260a685670b5e05dc39840bf80ae0254044806309c6029ca2784330862155c1f183d9281a17342d940998b3e350a04ac59f1eb902262a48089036a167c0218057019d02262a480950112018c2a480270086015c064408980ae1524586806307c2167c0138043243a39e4815904f20721104044405983b2078418582f500b1025604c8095017e015c2cf80cf80c63d7205fc547004a15c4003814926a60bcc2b985470ace15b46698cd90b3e012c05f8361266a)) (q (ReplayFast.packedGroup 6 0x111c22480b303ce000c10d80ed0d26053c01d8c008167007476c9351086a4cfc3219341014a0a741038121043603b405984cd0d26182448c82cf047a21c205cc0c726824cfc02ec21f03cd005e349817b00ba005a054c6c7005d02960bf80c70302159c0528f7d006a487466d40a5821e000c0548181008602940a781690d2605fc06381850306391460980b91eed043e054817f018e080403a9358814b061c05481810086159c0bf80a5043608bc0878e271dca0534774410f81520604021822f0436061c57b80050ace05fc06380a508ee043c7be8fad1c9a110c50c876b0ed244a436a936d183615cc0bd82370cc63e2a087c0a90302010c117821b030e05fc063810f1f02287c09b414d888604da087c1810152010c57b820d04560534002810f02ce074400d410f830202a4021822f0436061c0bf800302d205ec0878c1f1ca202e42b98f8e830f06042b8800302fe031c1008f83275202fc2b98f90829b00140018439055e05340f68166830b15cc0c0c181030702a403a418181be05fc0638f5282ff037c0bf80a91eb105fe0548043006a176c66c4129804201b204ec129078202720bcc0630ae9047e126811e826711ec0994177809a34b20bac04d0ae905c6738821f202d05be1ed803482d7029418d416580be405a0b1cf55181e3d8c2938f5c82a32e3c266815082c303dc01a40fd86c203f403383cd24ba00d201ed21d006900c6018803c818300c4060410f8062043a0afc031089905760188610810700c4041415b80621a7a0a9c0310af105460188716829700c499841498062094a0a3c03104ed00e60188038828b00c451c413f80622cd209ec03124ed04de0188b60817700c405d413380624af2097c031258d04960189348824300c4578411f80622e2a08ec0311609046e018871a822f00c45bb41158062450a088c031131904360189148821700c40d54105806244f207fc03122bd03f6018835c81ef511c1da83b707b603dc2bb80fd0342183418a82cd0bb216ba07ec3b72452364a07bc0f701130cac02dc3db076e0ed4a5f831d097e0c9c044805a81ef0f6c19b8f5a81e700c48a1870f228a067c8ed40ef80624d3206ec3211b2502fe0188410813b4eb42f2812880d3406403482d4810f00c43f6407f80620432034c23b20310176148828f0715013e01882fc803701b4034804b0ae60174027801b1baa194c641401b8ae60174027856d003601fc6ff405d80d2012c02e806c80ff01fc027806d010e06f46454087806206140a8407f809e01fc03680130ae6159c043404f809e02742b8806d001e004c03f8ba5192e322420e8c7e816f02fc52b409d80da03dc027c07f00da02740bb817d016e013c01381bd1bce03741d585dc81bb00c45828e02816f00c46468c910e861b14644409d80da48fc646874319120234082407f80da05ec91f8c8280d301b42f68069005201fc0bd8693241248fc079407f80d201fc014856d013a2f545ed8bc9053a4b14395820704462efa04ec06900da027401280a7073a01b407e82c90ace037403685711c06323491f816901dd0276164856700d215b4036809d01ba03f405b8d8281fb009c64140b78062157c3b682c9249208fa04ec07f013901a616483410ada006c03680690ace02762f6801301460272034c56d00da03f4005856702f61a4c5ab9209247e06d41b8920f016e03fc036800b04be1ddc03440ff8bda08e207ec2c900da03fc01380310abe071c6f380fd1c0103fe64480310592157c0e38c8f01fb2c7c2b392ae81df00c45898e08813b013c64640879bea359c6f28441010d025e95780dd1795019e01891ee805f00c43cd401b8ae2019c0368df5003637940278c8a80370ca4017801b0ace021a00dc06d0ace1a4c00d821b013a012a033c57100ce03bc04b80fd06be159c70c40fd806200bc59a4097805e03e200dc06d0ace19b40c18097003605ec3498371061a03fc05b86be81f300c4950402f886a10fc01740ef81de384a07bc00f191d03be01880f71c1a0d7c38786d101de05a458985850096175c58283ab275903be077806c81ef01b40be80efa47e323a033c0671bd2384c2b3803101de012c0368e0d0c5245243858e01076e068434e878c81df19b42b381a11c01019e0338df100da013c64b40678ace00c4239806d00ce37ac2ae8bcb02f648fc644406781de01b4009804f00ce012c36d8c8c80cf00c4036847300ce013c34a8359192200c42af862922921e6c3b681610e020d1459d85b90b0103be7078e1d063e37b401881c500d900be017804a81d7110404c40e580621c3a068c0310abd02660189266811b00c4362405f8062017a014c02901be364a014c567006200a40688d92805315c40368099002607fc115821b01524c6c21a808d00962bdc026809d0052097c21c81b9170502760188244805301b404c801303fe293c57b8029006201b404c801303fe02a498d8b15086a086c046804b00fe1c3c04e84131c05027601886f70daa264c5ec8d730aba4db423481171b19026606f8d9300da2bdc046804b01ca02649538a4f005202749578031015209dc59a8449177d027606f8d930132293c0368af7254e00a40728bcb0ae2027204cc03101ca037c6c9808d009609041328267013237ac6bf83551be1026601880df1b26099c026879b225201b412f826501ca) (ReplayFast.packedGroup 6 0x154005817303522ecc0468bb6835302c404180511a7905ce2b3802a8163013466a8173004e02c2050c00f07720ed457c80a1082a101c17485ce833b004c081419b801e040a0b9c02b0162013469681971be502c6058802b009a18920a4c1cd03a20aba058c02b040203b2015c0b10055028e0a4832c805700ac02d80f1006a028c07b817283331374138417399fa341c0cf829d0512342c2b180511a0903ee005810e814700ac02d8569033e2d941268d0a8057028c01a80f1009a303c07d80e70056020c13f8f5281f7364c01a80f101f6052617d806081f7303c01a80f102c249a47b1810d01061c9c1c68e6e81b7051c7a940b180fa016e01a805b0036016c058832d003a364a058c19b00b7080402d805501c2003c65b405b80b603ec00e8173016203740a4838301b63c6408a8ef281b703ec00e80db171e13741f3922902e60b6c1d7851d0a4200042a88cc32316333207dc17300b603ec0a4c08317e9036e06e80b100b605cc06d8149003a01840418c0b033a301a0a4c08317f1036e06d80fb81ee3c0a06dc0dd00b605cc00e806101b6302c24c8f3681b702c414e81151e3209fc66340b180b605cc0b780b101b63c0c5fe801d0346018206dc0b100b605cc06e80db003a018407d81a3181503ee02d801d00c205cc0a38087180a1c7c9df813d053a072409d810a81b7016c0b9814717f102c62b0922905f60eac661805b02de052476e405b809a3c7c06e82010352016c0b9804d17fe0664791816f1e2a3c9414e8e2f01f6159c7909475072e056c0f380b101b506a60b9804d17fe106400e81a3037d06660268f1f033203747924199809a079c1118e2e82e706a4005810f035200746c98199035215b400e8f0d02e633120d4c1a903360cb20d4c0d9196d06660cc804d018632fa0cfc03501ba3d8a0ccc199033e007400d8d92833f16d4030819b85aa087c6ae41998b6a0364087800b00c213e464d41978042039a0b4c50b091605a20c9c05f2029059602681648323053470c40b3849602ca0c6c1cb0029062e62e856318c1062626e807a82ff03a412c848302fd061e0098006809f3c4c6229083210e013c83940c581b2342a001c0030189061600184248033000c00c405180060142065c003019502de00180b68307000c24441818006096a03dc00300f5020600180808187000c0614049800601220bfc0030da505ee001845481f7000c07d417380061b8a0b4c0030515057e001912e8293000c0a4414f80060cf20a3c003028d053600186588117000c045414580061202095c0032689049e00184a48243000c3bd40ad800602b208fc00324f1043e001912c8207000c5b640e98006506a073c003095903860018b6a81bb000c93d40d980060c82064c00301c1031e001842c8173000c8ae40078006001a05ac00308a2181c25d842e81530ec42f285e1115d026e0af809b01a102960ae90210ac6023480e40a38006037204fc0130145024600e889680fb39fc02f407782de018a03ac0030c4500ee0019136806f05c40f34017865a2e3c2c840038006017c0018e7f0075001663e816f18a9000e08180a500ea031c05c809f00aa01dc01d8003023e02440a7821b0152001403e80e906d2036436b8b39010e034408b86cb0dba1cac3b68243048e480401b936d016a081c4d3834702e60fec27b82b108f211b42ac40058122029402a8003029e086c01d80bd000a369400b8ce0800b00ec002800308f652e499c80c88153029402a856700763ebc23d94b901920d6407380e916c6306a048c0a500aa159c01d817b0152306c7d780e908f603640648091044605bc7d640a9814a01540bd8169007601f4054920280fb308423d813300fa043c60f411f8ae2027a087c16f1825040e04f81030ae2394a081c09f00ea031c05c85671c9a01dc01d847b026601f4728816f1c89027e03b803b00ea031c05c804d013e16442b085691f8e3f3423d813300fa3d7c0b78fbe813f013404f8cce80ef040c052805500ea013401a807719a102e605c80a5009a3d9a05cc0b9009a391a05cc0b901e301347aa40b98172159c2b6811f0ae2013401d810f01e2335208fc04d0076029429e8571028a01347c8410f9f22047c7c740b9809a02e42c840c7818e04e40528054818f031c081c0a51ea1031e03a8e41006a087c66783bf03ce4cba053c32501c901d605293e1007701d49a080c7003a01d401d80a70206018c388410380ea00ec05380a509f23daa063c03b014e040c7ac807580ea00d4a508035018e01d46cb853919a501d608780c7020600ec053812100ea3d4a090c1210076029c03a412180be007406380a51c8a3cfc345821f0942081c8c58729006a3df42b186c0821f031c01d80a700ea3dda081c03b014e01d401d8103014a029c0cd41038ace043c0638103006a17c40469346821f00ec0538043006a176c66940ed8272015205cc0a50ad200fa02dc12b1e0100ee01a80030076526402d803a8167087c08b40ab80be3c0202dc633288e000c319805b0e8500ee01d8e2d014a3c440558f03003a3bcc10f805703ce3c72055c5710ae600ec78d8f1500760574093403b818e4cfc081937d007602ac7768057016644e2055c0a5015502ce1d58ed90ace04749a3403b818e4cfc081937d268202e415a801d1db2159c9a3835f010e043409f86cb0e56))) (q (q (ReplayFast.packedGroup 6 0x433408686290e16035c30a809503ea011a002c005004a05940158019003a025a00cc005004a012c02680310032427c7ee918b204500660188005004a059401f804d0032013c01c8037207d00e6032829d231603fc86e4019809a00c4002802502ca00ac01f849122ca10d400c8ff7065a3fc45b2815b1fda090461381cb03310066002802502ca00ac8b28435009a00e400c90371b26013406c8c3502e24b5200cc04d000a009401c8005004a05940158491009a462c6fb90c70766062400c403999fe462c69840318ac600c401c404f9f823fdc3538ff480730134002802519fe00140128165007e013469c86a71a6d00c60188005004a05940158039006a00645be4039809e0cb40268005004a158401c404f800a00940b2802b017a01340274031800a01340128165005602f403585610d7200c401c804f81862f3201ccd93093237e2018c025000a013406c8031034e01a2018c19916f9009602a8025000a013402d8d10804b00c4002802b004a039c0bb4031803600ac01c8005007e0134015853d004a00641d383a907760b8424180c70986022c0644005809600c40028055009e006c015807f007200ac00c811e80ff065c68f404f8062001402a802b004a001c007804f0ace336a027c08d006900e60358038800b00c40028035009e0cb400e8d93009f00ac0538b8f033201ac00c4031809a00c47a880550082013c622804f00aa009c5d6404f809e015400d81970106344a027c04b1ec900e60cc811e800b013c02f8005009e00e402cc087234a4efc0d29436807303fc2b080390b6a00fc8c585c0807315a42b0829d231603fc0d18190800b013c8c58039000a367a027c04b027201547a8803f1ec6013c34481e6809f051c0f3821f1b2600ce0198ca08097012c29580348097021403f8059009e012c0b0408580fe016402f8d9280ff016403f805f02c101fe015803502de006455c405981da013e02c807f0ae2013a03fc059033a0152027c03f02de016402a8085011201fc02740898ace0162042c05900aa00940c3407f826a027a02cc035009a03dc1db801d065a48a42c8404f809a01640274049804e00d2020c00b020500fe06e8034806703645f14019899a06642418019006648a42b694970ac20eac01f816500be405408e901c807f497c21a80df02363d4a019c033099a066400c848301ba0134020803f0102022413280df199e3d4c06c8162807f00fc02f8f50808313340cc801901ba47e42b8808902ca158c02f8f5f202a39b4049901c806713340cc801902be013400e8013001600cc8fc8571009100ce26684dd0332006400e815f0026002c241804d008200cc2b380499ebe4054736901700fe30c2019c4d709ba066400e815f0026002c019848301ba21140bf80810ace09840dc85b10b5a0e7c8a785e703ae1622020c01d02be004c005803301ba05d4020831128160202020c085009241ac250906f008241c2042c04d20fe41f429e804120f1012606881c70106312c62494a717c900ce02692290ada0eac7af809b1ea50066024856d003200740504019a4520eac2b094970ada0bec0af818d0482080406e80d1010e071c39580330412081425080830eae0ccc0338c2d086a0d6407a808502320062019c201009a14f4043872b0066081a045c2410209012602480dd009a080429e801f0906041412080e90191012606e820102be00140458091014e01840248013001602c405984a118a631540208c56816703440e38c1f1836529c5ef40b1810606aa053c09100c200e40504091840204e402a8039000a00d40cf829d1eb604540468090807300d4002801d00c2029c0458039010e03948b991a5016205b45ae808d2656034a058cec7216e51b40a64039849600e40598e4c814f001400e80a700c1022e002808b003a01840159165086a029c026918b1efa336c09f80d91345029e015801f02de02e434582010c5e04548c58d4c811700ac2b8801f014e022c05c8cce814f0014015857122ca10d40978f5a811715c47a94005800a00740308087027a0b548d2871f05d604ec72781c91656080c08540058056159c002809700c1001600280fd0ace022c6c980d9199d022e2b38577157a2afca3c80870e5645cc0a180a7022e081c0d881af04f20b4a002c56701620184002808b01233d7c0b78f52811708840f3819e800b00ac048801f01620184002816f0172022c14e811519bd022e3458ce2800b02c4030868b1f0a02c404580610ac60a7408a81a318a6108c0024091811602c403080cf0096024409e404b8d1608040b7804b0afe03cc0d181e717e5022e2b381331b2604cc05880610ace0804345808b01c612842b1915b049637c2099c0d919a6022e045802a816300742b380a18056025e6c98049199d00ae100802b00aa05cc02dc1970035016602c805b005602c4100805502e602842b3824d032e025c0b7804b02662d9470d409780b600ac058820100aa05cc05085670336065c04b814a80b300ac058820100aa05cc0cb805881430804015805502e602840be923e81430804015805502e6066c0cb81ad014238220d6c201005602c402a8173032e38640288df08357334c64181a98042061a0b9c02b02e6001c0108c8282e7080401580b100aa016c00981731a3e03742b68d2b1a4a0a7414485711a5105ce100802b0162) (ReplayFast.packedGroup 6 0x406c6c98007006a33ec00f879f0ebe1aac055401b802602ea00cc001003a003c7ac801d0032006c2398013003a003c0038293237200d400f86e507722eac65d808f1941006e00e800f1ec100666c9800f8002006400d40098042006c0108573004200240cb800f00023362007c00f0012008402081970ace15c400a802506be03bc5d3802f225203546594025802a00942208cac804b04fc07c836118ed003e0108009003603840078cd2804300240108049003a33f2010c0090042000401a801d004e340a010c0350132002401a8441004e00746504009800200240218fbf006a0004021836f01d6395a004c00100123f840008ff900020cb40a08015004203640418c2a804300046774009865a00247ef80210a7233a2010c0091fbe00540258ce88013005c196802100120cb406c80150b2202342b08cf08043000400b805f1cfe015c1968009002a0184025808d015e158477d4017808a002e0008062801304348bb800906b24e04033400987c215f423489ed0199000e00480170005002601a800b002e00240108025002a054c0418e2b028a2f8a012c02101d60022010c00b243a3d4a005c021004a005c00a802f225200241008cfd1a1603540058d92804b005c00a80d10042158c682842919f9008600b8009002a04342d1802e802f00240108ca10ade342c00b8f5f044a110c09b85651a09005e01a800901ca44cc086917719422b5c56c85651a0a01cc67e844101de12d4088836d02360dac00b4021806a14e46c9401789e2143c1d6400980023d62001c139002a00d40108017004a000c7a984f9011a020c0ae8e770ac60022012c0170326005401080a50069005e01a8017243a33ea00bc015004200d490e8ca1243a04e40798f5f002e3d8c14e8113032a1ca200bc3b7002e4fec24b40218002406c00084f91ce9005e000807703d619b404e81a0802b000400b8043004a000400b8043002a00d401e9023004240d200ac0150069009667f80151a59005e01a8547002e009401380eb1a39009600080271a5d005e0138ca6802b005401280290002017c00e8fef00ae3fdc0868b6522ee09246758ef502563f7472e8ba3002d00a60d1805700be318c8c5829d01fe062a012c0011bea322c2e48de501d6359a00ac015005200ac02b801d005a017c0188ff103060092018c001003a00b48c5832d0242043c7ee8a2b0b220f9c3bf8fee805700a400e8015218e462c7f64029806a00a40008041008500a601490230242364a014c001206a00a46c94015802a033c00a805f003a0cb404382eb1acd005601680150ac6002a00ac0010ace00540158035206a00a4811402b803a03646968057052e009669c805d194d0056006810f0d660edca518c8c801700d4005805f001203ec61f81971775002600080430011002e012801500be00ac0058031018200040218032806300ac23985670062003c6674031821e30c405681251ebd002e000800b0ace30e2005c00101b2043c00580431a0500ae000802b0ace40d2015c0290ace30d2014c001021e002c0218020804b017c000802502420364087800b008633f2012c015004a159c6194025804a30d4618802900222eaa014c001004a30e489880bf17f1009600080198352010a00ac001002a00640bc402181d639c200cc001008600840708187032e002c00c8c4717d6316c6278093019631ba00cc0010086002c09c8019145603ac6264019977603443b694b7175d005600080150032065c0214019802a036402f8c3a802b017c6828001008603840058bb6800b0554085400386ae364a000c035003200140008571000602dc01f807902de03849b28039002a0664029806b016a048c1168148803300d40028003007e000403c80d90ae202dc01c80250056097c9584001800200d2004c0c5187d000600280df199e000c00280df02de00641df800127ae0b3c038800901b6303a000c03116fa135c0018005009a06dc00082b308a2497c08486030b4a00dc2ba82fb005100de5be84d7000a000c159845124be04242e583bf0ca600fc01c804d0ac2166c08380d9031d000601f800500724ac40db8031161a0efc0018653009a154c94783b3080e10242ba80370b560004004818f0202166c37885fd030900c65be84dd0006001403d83b30051000e002803f0006011c01a8b7d004e00e426b80310302098c95893d6808f00140018571008d00e61858313055601d2001c0350d9a00e466980050d9a037c0018f528097009c05140398032014401c80350032159c0a3804b007e001406f85670ac201341df80a9020e0364607404b800a011e06f8cce807300e40238cdb0007009c00140478072001406f801920ae34140688147161a1db461d83cd028a084478540398032051c0bd4037809a0efc58681070816148a00cc00501be03c42838005003201b406c80030056095c12f92b1006a00962b683bf27ae159c037400380da0364001814f000a15c401f80250302055c12b825f09ae4ac49eb8031800a00fc9fa812d1495000e094806d000a00fc132800303010066283800501e215c405b8027003100ae094806d000a00fc9538127149e08a40a482ab0552059a001c0050ae200fc02692ab04ca05a4040806b02d608b4527800327e60aaa012c005007e171a00cc04d219600142b690c9007e433c2b38571218e)) (q (ReplayFast.packedGroup 3 0x1e0008009065a002c0098011001a005c02b80070b2202bc00d40078ade001a009c019002a002400580130b220cb416d801b80fa32e200cc0151dee01f4005401582be0cb2009c03b0659002e004800f02b215a4003c007002a004c1968023001202e4098800b19e5004e0038009003a005400780130076364a003c0090032001c0008341001e093c0bc401980160182003c00701be002400c80210036004c00781871b26007c05f8f0e8043000400790530002004c00780351a06364c3af815f06b2052c7844019800e037c004800f1f9a00d400080df06de01840a8832c800f002c00480610002004c00e800f0032) (q (ReplayFast.packedGroup 1 0x1c00080870e3e1cac02c82d5041204ec002400380be00060008003000d000600480010085002609c8007806a001c00e8009001e364c00080090b7a) (ReplayFast.packedGroup 0 0x1c000813d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31169 : (runProg 6 (evenMask 217) (s31169,get4 s31169 0) p31169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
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
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h51 h57 h74 h77 h85 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s31169 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R Z7545 u37 37),(R u65 Z19 65)⟩,⟨Z1254,Z5544,Z1254,Z1254⟩,⟨(R u48 Z2048 48),Z6772,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,(R (R Z7145 u7 7) u37 37),Z2991,Z2991⟩⟩,⟨⟨(R Z347 u69 69),Z4921,(R Z7705 u37 37),(R Z347 u69 69)⟩,⟨(R u32 Z1430 32),Z5784,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2218,(R (R Z6885 u6 6) u7 7),Z2218,Z2218⟩,⟨Z3234,(R Z7238 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R Z617 u74 74),Z5078,Z7819,(R Z617 u74 74)⟩,⟨(R u32 Z1638 32),Z6244,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2378 112),(R (R Z6963 u6 6) u37 37),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3467,Z7321,Z3467,Z3467⟩⟩,⟨⟨Z1023,Z5301,Z1023,Z1023⟩,⟨Z1851,Z6588,Z1851,Z1851⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7059 u7 7),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3733,(R (R Z7450 u13 13) u77 77),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4761,Z7586,(R u65 Z126 65)⟩,⟨Z1316,Z5586,Z1316,Z1316⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6791 u13 13) u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u115 Z3034 115),(R Z7170 u7 7),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z404,Z4969,Z7737,Z404⟩,⟨Z1499,Z5849,Z1499,Z1499⟩,⟨Z2242,(R (R Z6904 u6 6) u74 74),Z2242,Z2242⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7257 u37 37) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z772 u77 77),Z5132,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1655 96),(R (R Z6314 u13 13) u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),(R Z6994 u6 6),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3543,Z7364,Z3543,Z3543⟩⟩,⟨⟨(R u21 Z1051 21),Z5359,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6708,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R (R Z7078 u7 7) u13 13) u77 77),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3773,(R (R Z7468 u13 13) u77 77),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z177,Z4822,(R Z7605 u37 37),Z177⟩,⟨Z1360,Z5686,Z1360,Z1360⟩,⟨Z2145,Z6829,Z2145,Z2145⟩,⟨Z3104,(R (R (R Z7189 u13 13) u74 74) u77 77),Z3104,Z3104⟩⟩,⟨⟨Z519,Z5002,Z7767,Z519⟩,⟨(R u96 Z1548 96),Z5988,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),(R Z6925 u6 6),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3339,(R Z7277 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5173,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z6360,Z1765,Z1765⟩,⟨(R u48 Z2471 48),(R Z7016 u6 6),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3619,(R (R Z7402 u13 13) u77 77),Z3619,Z3619⟩⟩,⟨⟨(R Z1142 u85 85),Z5393,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1962 118),(R Z6732 u7 7),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2807,(R Z7097 u7 7),Z2807,Z2807⟩,⟨Z3843,Z7492,Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z286,Z4887,Z7632,Z286⟩,⟨Z1398,Z5731,Z1398,Z1398⟩,⟨(R Z2185 u74 74),Z6854,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3158,(R Z7208 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z562,Z5041,Z7791,Z562⟩,⟨(R u32 Z1580 32),(R (R (R Z6109 u7 7) u13 13) u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2335,(R (R (R Z6944 u6 6) u13 13) u77 77),Z2335,Z2335⟩,⟨Z3427,(R (R (R Z7299 u13 13) u37 37) u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u115 Z969 115),Z5206,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1822,Z6440,Z1822,Z1822⟩,⟨(R u115 (R u113 Z2602 113) 115),(R (R Z7039 u7 7) u74 74),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3672,(R (R Z7421 u13 13) u77 77),Z3672,Z3672⟩⟩,⟨⟨(R u32 Z1209 32),Z5488,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,(R Z6750 u74 74),Z2016,Z2016⟩,⟨(R u118 Z2869 118),(R Z7126 u7 7),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3867,Z7524,Z3867,Z3867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4734,Z7550,(R u65 Z62 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5565,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6777,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7150 u7 7) u37 37),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z352 u69 69),Z4929,(R Z7711 u37 37),(R Z352 u69 69)⟩,⟨(R u96 Z1444 96),Z5819,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R (R Z6891 u6 6) u7 7),Z2227,Z2227⟩,⟨Z3249,(R Z7244 u74 74),Z3249,Z3249⟩⟩,⟨⟨(R Z697 u6 6),Z5086,Z7829,(R Z697 u6 6)⟩,⟨(R u96 Z1643 96),Z6268,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),(R Z6968 u6 6),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3495,Z7325,Z3495,Z3495⟩⟩,⟨⟨Z1031,Z5312,Z1031,Z1031⟩,⟨Z1858,Z6632,Z1858,Z1858⟩,⟨(R u115 Z2659 115),(R Z7064 u7 7),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3756,(R (R Z7454 u13 13) u77 77),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4768,Z7591,(R u65 Z130 65)⟩,⟨Z1337,Z5649,Z1337,Z1337⟩,⟨Z2122,(R Z6798 u37 37),Z2122,Z2122⟩,⟨Z3054,(R Z7174 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R u65 Z452 65),Z4975,(R Z7745 u37 37),(R u65 Z452 65)⟩,⟨(R Z1515 u77 77),Z5859,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2249 48),(R (R (R Z6909 u6 6) u37 37) u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7262 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5141,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,(R (R (R Z6319 u13 13) u37 37) u77 77),Z1712,Z1712⟩,⟨(R u112 Z2433 112),(R Z6999 u6 6),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3560,(R Z7371 u37 37),Z3560,Z3560⟩⟩,⟨⟨(R u21 (R u5 Z1062 5) 21),Z5363,(R u21 (R u5 Z1062 5) 21),(R u21 (R u5 Z1062 5) 21)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z6716 u6 6) u13 13) u77 77),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u118 Z2780 118),(R Z7082 u7 7),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3799,(R (R Z7473 u13 13) u77 77),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z182,Z4847,(R Z7610 u37 37),Z182⟩,⟨Z1374,Z5692,Z1374,Z1374⟩,⟨Z2156,Z6833,Z2156,Z2156⟩,⟨Z3109,(R (R (R (R Z7194 u13 13) u37 37) u74 74) u77 77),Z3109,Z3109⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5017,(R Z7772 u37 37),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5996,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),(R Z6930 u6 6),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3357,(R Z7282 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z926,Z5181,Z926,Z926⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6396,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R Z7021 u6 6),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3637,(R (R Z7407 u13 13) u77 77),Z3637,Z3637⟩⟩,⟨⟨(R u21 Z1161 21),Z5399,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u118 Z1969 118),(R Z6737 u7 7),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u115 Z2819 115),(R Z7101 u7 7),(R u115 Z2819 115),(R u115 Z2819 115)⟩,⟨Z3850,Z7497,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4900,Z7691,(R Z294 u69 69)⟩,⟨Z1402,Z5748,Z1402,Z1402⟩,⟨Z2189,(R Z6861 u37 37),Z2189,Z2189⟩,⟨(R Z3182 u54 54),(R Z7213 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z567,Z5049,Z7795,Z567⟩,⟨(R u96 Z1600 96),(R Z6120 u7 7),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2345 u77 77),(R Z6949 u6 6),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3433,(R (R Z7304 u13 13) u77 77),Z3433,Z3433⟩⟩,⟨⟨Z989,Z5241,Z989,Z989⟩,⟨Z1828,Z6520,Z1828,Z1828⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R (R Z7045 u7 7) u37 37) u74 74),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3697,(R (R (R Z7436 u13 13) u37 37) u77 77),Z3697,Z3697⟩⟩,⟨⟨(R u32 Z1219 32),Z5522,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,(R Z6755 u74 74),Z2021,Z2021⟩,⟨Z2885,(R Z7130 u7 7),Z2885,Z2885⟩,⟨Z3872,Z7529,Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4741,Z7563,(R u65 Z68 65)⟩,⟨Z1292,Z5571,Z1292,Z1292⟩,⟨(R u112 Z2071 112),(R (R Z6782 u13 13) u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,(R Z7155 u7 7),Z3009,Z3009⟩⟩,⟨⟨(R Z378 u7 7),Z4935,Z7719,(R Z378 u7 7)⟩,⟨(R u96 Z1451 96),Z5833,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,(R (R Z6895 u6 6) u7 7),Z2231,Z2231⟩,⟨Z3253,(R Z7248 u74 74),Z3253,Z3253⟩⟩,⟨⟨Z724,Z5109,Z7839,Z724⟩,⟨(R u96 Z1647 96),(R (R Z6294 u13 13) u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2403 48),(R Z6983 u6 6),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,Z7343,Z3501,Z3501⟩⟩,⟨⟨Z1037,Z5333,Z1037,Z1037⟩,⟨Z1864,Z6660,Z1864,Z1864⟩,⟨(R u115 Z2663 115),(R (R (R Z7068 u7 7) u13 13) u77 77),(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3761,(R (R Z7459 u13 13) u77 77),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z159,Z4789,Z7596,Z159⟩,⟨Z1348,Z5660,Z1348,Z1348⟩,⟨(R (R Z2134 u97 97) u121 121),Z6807,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3080,(R (R Z7180 u37 37) u74 74),Z3080,Z3080⟩⟩,⟨⟨Z475,Z4985,Z7752,Z475⟩,⟨(R u32 Z1522 32),Z5871,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),(R (R Z6914 u6 6) u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3322,(R (R Z7266 u37 37) u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5153,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6326 u13 13) u77 77),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R Z7003 u6 6),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3578,Z7380,Z3578,Z3578⟩⟩,⟨⟨(R u21 Z1100 21),Z5372,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u118 Z1953 118),(R Z6722 u6 6),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7087 u7 7) u37 37),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z3826,(R (R Z7478 u13 13) u77 77),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z187,Z4862,Z7615,Z187⟩,⟨Z1380,Z5703,Z1380,Z1380⟩,⟨Z2165,Z6842,Z2165,Z2165⟩,⟨(R Z3130 u57 57),(R (R (R Z7199 u13 13) u74 74) u77 77),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z544,Z5029,Z7776,Z544⟩,⟨Z1572,(R (R (R Z6042 u6 6) u13 13) u77 77),Z1572,Z1572⟩,⟨Z2307,(R (R (R Z6935 u6 6) u13 13) u77 77),Z2307,Z2307⟩,⟨Z3397,(R Z7290 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5192,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u115 Z1799 115),Z6409,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u112 Z2480 112),(R Z7026 u6 6),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3644,(R (R Z7412 u13 13) u77 77),Z3644,Z3644⟩⟩,⟨⟨Z1191,Z5405,Z1191,Z1191⟩,⟨Z1994,(R Z6741 u7 7),Z1994,Z1994⟩,⟨(R u115 Z2830 115),(R Z7106 u7 7),(R u115 Z2830 115),(R u115 Z2830 115)⟩,⟨Z3856,Z7512,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4910,Z7696,(R Z298 u69 69)⟩,⟨Z1409,Z5764,Z1409,Z1409⟩,⟨Z2201,Z6867,Z2201,Z2201⟩,⟨(R u118 Z3193 118),(R Z7218 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z591,Z5061,(R Z7801 u37 37),Z591⟩,⟨(R u96 Z1604 96),(R (R (R Z6173 u13 13) u74 74) u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),(R Z6953 u6 6),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3452,Z7309,Z3452,Z3452⟩⟩,⟨⟨Z1005,Z5256,Z1005,Z1005⟩,⟨Z1837,Z6536,Z1837,Z1837⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z7050 u7 7) u74 74),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3706,(R (R Z7441 u13 13) u77 77),Z3706,Z3706⟩⟩,⟨⟨(R u96 Z1235 96),Z5531,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2028,(R Z6762 u74 74),Z2028,Z2028⟩,⟨Z2959,(R Z7135 u7 7),Z2959,Z2959⟩,⟨Z3876,Z7533,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4747,(R Z7580 u37 37),(R u65 Z116 65)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5576,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2083,(R (R Z6786 u13 13) u77 77),Z2083,Z2083⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7161 u7 7),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z385,Z4946,Z7729,Z385⟩,⟨(R u96 Z1458 96),Z5840,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2238,(R (R Z6900 u6 6) u7 7),Z2238,Z2238⟩,⟨Z3262,(R Z7253 u74 74),Z3262,Z3262⟩⟩,⟨⟨Z767,Z5117,Z7851,Z767⟩,⟨(R u96 Z1651 96),(R (R Z6306 u13 13) u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),(R Z6989 u6 6),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3510,Z7359,Z3510,Z3510⟩⟩,⟨⟨Z1041,Z5352,Z1041,Z1041⟩,⟨Z1868,Z6692,Z1868,Z1868⟩,⟨Z2673,(R (R (R Z7073 u7 7) u13 13) u77 77),Z2673,Z2673⟩,⟨Z3765,(R (R (R Z7464 u13 13) u37 37) u77 77),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4795,Z7601,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1356 u74 74),Z5671,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2140,Z6811,Z2140,Z2140⟩,⟨Z3094,(R Z7185 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4996,Z7758,(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1534 32),(R (R Z5970 u13 13) u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),(R Z6918 u6 6),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3331,(R Z7272 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z883,Z5166,Z883,Z883⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6343 u13 13) u77 77),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2462 48),(R Z7008 u6 6),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3614,Z7395,Z3614,Z3614⟩⟩,⟨⟨Z1138,Z5380,Z1138,Z1138⟩,⟨Z1957,(R Z6727 u6 6),Z1957,Z1957⟩,⟨Z2795,(R Z7092 u7 7),Z2795,Z2795⟩,⟨Z3830,(R (R Z7487 u13 13) u77 77),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z191,Z4876,Z7622,Z191⟩,⟨Z1389,Z5713,Z1389,Z1389⟩,⟨Z2176,(R Z6848 u37 37),Z2176,Z2176⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7204 u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z557,Z5035,Z7783,Z557⟩,⟨(R u32 Z1576 32),(R Z6051 u6 6),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,(R (R (R Z6939 u6 6) u13 13) u77 77),Z2327,Z2327⟩,⟨Z3417,(R (R Z7294 u13 13) u77 77),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5200,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,(R Z6417 u37 37),Z1818,Z1818⟩,⟨(R u112 Z2484 112),(R Z7034 u6 6),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3651,(R (R Z7416 u13 13) u77 77),Z3651,Z3651⟩⟩,⟨⟨(R Z1198 u85 85),Z5414,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2006,(R Z6746 u7 7),Z2006,Z2006⟩,⟨(R Z2864 u54 54),(R Z7121 u7 7),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3861,Z7516,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z334,Z4915,Z7701,Z334⟩,⟨(R u32 Z1418 32),Z5772,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2207,Z6878,Z2207,Z2207⟩,⟨Z3211,(R Z7223 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R Z612 u74 74),Z5069,(R Z7813 u37 37),(R Z612 u74 74)⟩,⟨(R u96 Z1608 96),(R Z6200 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),(R Z6958 u6 6),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3458,Z7313,Z3458,Z3458⟩⟩,⟨⟨Z1017,Z5275,Z1017,Z1017⟩,⟨Z1845,Z6565,Z1845,Z1845⟩,⟨Z2645,(R Z7054 u7 7),Z2645,Z2645⟩,⟨Z3712,(R (R (R Z7445 u13 13) u37 37) u77 77),Z3712,Z3712⟩⟩,⟨⟨(R u96 Z1242 96),Z5538,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z6766,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7141 u7 7),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3880,(R Z7539 u37 37),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z7546,(R u65 Z21 65)⟩,⟨Z1255,Z5547,Z1255,Z1255⟩,⟨(R u48 Z2050 48),Z6773,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7146 u7 7) u37 37),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z348 u69 69),Z4923,(R Z7706 u37 37),(R Z348 u69 69)⟩,⟨(R u32 Z1431 32),Z5785,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2219,(R (R (R (R Z6886 u6 6) u7 7) u13 13) u77 77),Z2219,Z2219⟩,⟨Z3235,(R Z7239 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z671,Z5080,Z7820,Z671⟩,⟨(R u32 Z1639 32),Z6250,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2385 112),(R Z6964 u6 6),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3488,Z7322,Z3488,Z3488⟩⟩,⟨⟨Z1027,Z5302,Z1027,Z1027⟩,⟨Z1853,Z6592,Z1853,Z1853⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7060 u7 7) u37 37),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3735,(R (R Z7451 u13 13) u77 77),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4762,Z7588,(R u65 Z127 65)⟩,⟨Z1317,Z5591,Z1317,Z1317⟩,⟨Z2110,(R (R Z6792 u13 13) u77 77),Z2110,Z2110⟩,⟨Z3044,(R Z7171 u7 7),Z3044,Z3044⟩⟩,⟨⟨Z405,Z4971,Z7738,Z405⟩,⟨Z1505,Z5852,Z1505,Z1505⟩,⟨(R u48 Z2243 48),(R (R Z6906 u6 6) u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7258 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z773 u77 77),Z5134,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1656 96),(R (R Z6316 u13 13) u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),(R Z6995 u6 6),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3553,Z7367,Z3553,Z3553⟩⟩,⟨⟨(R u21 (R u5 Z1052 5) 21),Z5360,(R u21 (R u5 Z1052 5) 21),(R u21 (R u5 Z1052 5) 21)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6712,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u118 Z2774 118),(R (R (R Z7079 u7 7) u13 13) u77 77),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3774,(R (R Z7470 u13 13) u77 77),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z178,Z4824,(R Z7606 u37 37),Z178⟩,⟨Z1363,Z5687,Z1363,Z1363⟩,⟨Z2146,Z6830,Z2146,Z2146⟩,⟨Z3105,(R (R (R Z7191 u13 13) u74 74) u77 77),Z3105,Z3105⟩⟩,⟨⟨Z522,Z5013,Z7768,Z522⟩,⟨(R u96 Z1549 96),Z5989,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),(R Z6926 u6 6),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3341,(R Z7279 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5174,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z6380,Z1770,Z1770⟩,⟨(R u112 Z2472 112),(R Z7018 u6 6),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3620,(R (R (R Z7403 u13 13) u37 37) u77 77),Z3620,Z3620⟩⟩,⟨⟨Z1148,Z5395,Z1148,Z1148⟩,⟨(R u118 Z1966 118),(R (R (R Z6733 u7 7) u13 13) u77 77),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2809 u51 51),(R Z7098 u7 7),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3847,(R Z7493 u37 37),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z289,Z4888,Z7688,Z289⟩,⟨Z1399,Z5742,Z1399,Z1399⟩,⟨(R Z2186 u74 74),Z6855,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3179 u54 54),(R Z7209 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z563,Z5043,Z7792,Z563⟩,⟨(R u32 Z1581 32),(R (R (R Z6110 u7 7) u13 13) u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,(R (R (R Z6945 u6 6) u13 13) u77 77),Z2338,Z2338⟩,⟨Z3428,(R (R Z7300 u13 13) u77 77),Z3428,Z3428⟩⟩,⟨⟨(R u115 Z971 115),Z5220,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1824,Z6444,Z1824,Z1824⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R Z7042 u7 7) u74 74),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3680,(R (R Z7422 u13 13) u77 77),Z3680,Z3680⟩⟩,⟨⟨(R u32 Z1210 32),Z5497,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2017,(R Z6751 u74 74),Z2017,Z2017⟩,⟨(R u118 Z2870 118),(R Z7127 u7 7),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3868,Z7525,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4735,Z7551,(R u65 Z64 65)⟩,⟨Z1281,Z5566,Z1281,Z1281⟩,⟨(R u112 Z2065 112),Z6778,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,(R (R Z7151 u7 7) u37 37),Z2999,Z2999⟩⟩,⟨⟨(R (R Z374 u6 6) u7 7),Z4930,Z7712,(R (R Z374 u6 6) u7 7)⟩,⟨(R u96 Z1445 96),Z5825,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,(R (R Z6892 u6 6) u7 7),Z2228,Z2228⟩,⟨Z3250,(R Z7245 u74 74),Z3250,Z3250⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5087,Z7830,(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1644 96),Z6280,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),(R Z6969 u6 6),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3496,Z7326,Z3496,Z3496⟩⟩,⟨⟨Z1034,Z5328,Z1034,Z1034⟩,⟨Z1859,Z6640,Z1859,Z1859⟩,⟨(R u115 Z2660 115),(R Z7065 u7 7),(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3758,(R (R Z7455 u13 13) u77 77),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z139,Z4774,Z7593,Z139⟩,⟨Z1338,Z5653,Z1338,Z1338⟩,⟨(R (R Z2130 u97 97) u121 121),Z6799,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3075,(R Z7175 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4977,Z7748,(R (R Z455 u74 74) u77 77)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5861,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2253 48),(R (R Z6910 u6 6) u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7263 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5149,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z6320 u13 13) u37 37) u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R Z7000 u6 6),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3561,(R Z7373 u37 37),Z3561,Z3561⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5366,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1924,(R Z6718 u6 6),Z1924,Z1924⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7084 u7 7),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3800,(R (R Z7475 u13 13) u77 77),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z183,Z4848,(R Z7611 u37 37),Z183⟩,⟨Z1375,Z5694,Z1375,Z1375⟩,⟨Z2159,Z6836,Z2159,Z2159⟩,⟨Z3113,(R (R (R Z7195 u13 13) u74 74) u77 77),Z3113,Z3113⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5018,(R Z7773 u37 37),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z6008,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2292,(R Z6931 u6 6),Z2292,Z2292⟩,⟨Z3359,(R Z7287 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5182,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6398,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R Z7023 u6 6),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3639,(R (R Z7408 u13 13) u77 77),Z3639,Z3639⟩⟩,⟨⟨(R Z1173 u7 7),Z5401,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1972,(R Z6738 u7 7),Z1972,Z1972⟩,⟨(R u115 Z2820 115),(R Z7103 u7 7),(R u115 Z2820 115),(R u115 Z2820 115)⟩,⟨Z3852,Z7498,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4904,Z7693,(R Z295 u69 69)⟩,⟨Z1403,Z5749,Z1403,Z1403⟩,⟨Z2191,Z6863,Z2191,Z2191⟩,⟨(R Z3184 u54 54),(R Z7214 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z580,Z5052,Z7796,Z580⟩,⟨(R u96 Z1601 96),(R Z6126 u7 7),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2346 u77 77),(R Z6950 u6 6),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3434,(R (R Z7305 u13 13) u77 77),Z3434,Z3434⟩⟩,⟨⟨Z992,Z5248,Z992,Z992⟩,⟨Z1830,Z6524,Z1830,Z1830⟩,⟨(R u115 (R u113 Z2613 113) 115),(R (R Z7046 u7 7) u74 74),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,⟨Z3699,(R (R Z7437 u13 13) u77 77),Z3699,Z3699⟩⟩,⟨⟨(R u32 Z1221 32),Z5525,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2022,(R Z6757 u74 74),Z2022,Z2022⟩,⟨Z2891,(R Z7131 u7 7),Z2891,Z2891⟩,⟨Z3873,Z7530,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4743,Z7566,(R u65 Z71 65)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5573,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2073 112),(R (R Z6783 u13 13) u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,(R Z7156 u7 7),Z3018,Z3018⟩⟩,⟨⟨(R Z379 u6 6),Z4936,Z7720,(R Z379 u6 6)⟩,⟨(R u96 Z1452 96),Z5834,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2233,(R (R Z6897 u6 6) u7 7),Z2233,Z2233⟩,⟨Z3258,(R (R Z7249 u37 37) u74 74),Z3258,Z3258⟩⟩,⟨⟨(R (R Z745 u7 7) u13 13),Z5111,Z7840,(R (R Z745 u7 7) u13 13)⟩,⟨(R u96 Z1648 96),(R (R Z6296 u13 13) u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),(R (R Z6984 u6 6) u37 37),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3503,(R Z7345 u37 37),Z3503,Z3503⟩⟩,⟨⟨Z1038,Z5334,Z1038,Z1038⟩,⟨Z1865,Z6664,Z1865,Z1865⟩,⟨(R u115 Z2664 115),(R (R (R Z7069 u7 7) u13 13) u77 77),(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3762,(R (R Z7460 u13 13) u77 77),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z160,Z4791,(R Z7597 u37 37),Z160⟩,⟨Z1351,Z5662,Z1351,Z1351⟩,⟨(R (R Z2135 u97 97) u121 121),Z6808,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3081,(R Z7181 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z478,Z4992,Z7753,Z478⟩,⟨(R u32 Z1523 32),(R Z5958 u7 7),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),(R (R Z6915 u6 6) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3324,(R (R Z7269 u37 37) u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5155,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6328 u13 13) u77 77),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z7005 u6 6),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3579,Z7385,Z3579,Z3579⟩⟩,⟨⟨Z1133,Z5374,Z1133,Z1133⟩,⟨Z1954,(R (R Z6723 u6 6) u37 37),Z1954,Z1954⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7088 u7 7),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3827,(R (R Z7483 u13 13) u77 77),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z188,Z4864,Z7616,Z188⟩,⟨Z1381,Z5704,Z1381,Z1381⟩,⟨Z2167,Z6844,Z2167,Z2167⟩,⟨(R Z3131 u57 57),(R (R (R Z7200 u13 13) u74 74) u77 77),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z545,Z5030,Z7778,Z545⟩,⟨(R u32 Z1573 32),(R (R (R Z6043 u6 6) u13 13) u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2318 u13 13),(R (R (R Z6936 u6 6) u13 13) u77 77),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3399,(R Z7291 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z936,Z5194,Z936,Z936⟩,⟨(R u115 Z1808 115),Z6411,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u112 Z2481 112),(R Z7031 u6 6),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3645,(R (R Z7413 u13 13) u77 77),Z3645,Z3645⟩⟩,⟨⟨Z1194,Z5406,Z1194,Z1194⟩,⟨(R (R Z2001 u7 7) u37 37),(R Z6742 u7 7),(R (R Z2001 u7 7) u37 37),(R (R Z2001 u7 7) u37 37)⟩,⟨Z2833,(R Z7118 u7 7),Z2833,Z2833⟩,⟨Z3858,Z7513,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z331,Z4911,(R Z7697 u37 37),Z331⟩,⟨Z1410,Z5766,Z1410,Z1410⟩,⟨Z2203,Z6868,Z2203,Z2203⟩,⟨(R u118 Z3202 118),(R (R Z7219 u37 37) u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z599,Z5063,(R Z7805 u37 37),Z599⟩,⟨(R u96 Z1605 96),(R (R (R Z6174 u13 13) u74 74) u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),(R Z6955 u6 6),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3454,Z7310,Z3454,Z3454⟩⟩,⟨⟨Z1008,Z5257,Z1008,Z1008⟩,⟨Z1838,Z6548,Z1838,Z1838⟩,⟨(R u115 (R u113 Z2617 113) 115),(R (R Z7051 u7 7) u74 74),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,⟨Z3707,(R (R Z7442 u13 13) u77 77),Z3707,Z3707⟩⟩,⟨⟨(R u96 Z1236 96),Z5532,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,(R Z6763 u74 74),Z2030,Z2030⟩,⟨Z2962,(R (R Z7137 u7 7) u37 37),Z2962,Z2962⟩,⟨Z3877,Z7536,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4749,Z7581,(R u65 Z117 65)⟩,⟨Z1307,Z5582,Z1307,Z1307⟩,⟨Z2084,(R (R Z6787 u13 13) u77 77),Z2084,Z2084⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7162 u7 7),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z386,Z4948,(R Z7733 u37 37),Z386⟩,⟨Z1466,Z5841,Z1466,Z1466⟩,⟨Z2239,(R (R Z6901 u6 6) u74 74),Z2239,Z2239⟩,⟨Z3264,(R Z7254 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z768,Z5126,Z768,Z768⟩,⟨(R u96 Z1652 96),(R (R Z6308 u13 13) u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),(R Z6990 u6 6),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3515,Z7360,Z3515,Z3515⟩⟩,⟨⟨(R u21 Z1044 21),Z5353,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1869,Z6696,Z1869,Z1869⟩,⟨(R Z2680 u114 114),(R (R (R (R Z7074 u7 7) u13 13) u37 37) u77 77),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3767,(R (R (R Z7465 u13 13) u37 37) u77 77),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4797,Z7602,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1357 u74 74),Z5680,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2141,Z6812,Z2141,Z2141⟩,⟨Z3100,(R Z7186 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4998,Z7763,(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1535 32),(R (R Z5972 u13 13) u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),(R Z6919 u6 6),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3333,(R Z7274 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z894,Z5168,Z894,Z894⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z6344 u13 13) u77 77),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2465 48),(R (R Z7009 u6 6) u37 37),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3615,(R (R Z7398 u13 13) u77 77),Z3615,Z3615⟩⟩,⟨⟨(R u118 Z1139 118),Z5381,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1958 118),(R Z6729 u6 6),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2796,(R Z7093 u7 7),Z2796,Z2796⟩,⟨Z3831,(R (R Z7488 u13 13) u77 77),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z192,Z4881,Z7627,Z192⟩,⟨Z1390,Z5714,Z1390,Z1390⟩,⟨Z2179,Z6849,Z2179,Z2179⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7205 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z559,Z5036,Z7784,Z559⟩,⟨(R u32 Z1577 32),(R Z6092 u6 6),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2329,(R (R (R Z6940 u6 6) u13 13) u77 77),Z2329,Z2329⟩,⟨Z3418,(R (R Z7296 u13 13) u77 77),Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5201,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1819,(R Z6419 u37 37),Z1819,Z1819⟩,⟨(R u112 Z2485 112),(R Z7035 u6 6),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3656,(R (R Z7417 u13 13) u77 77),Z3656,Z3656⟩⟩,⟨⟨Z1201,Z5416,Z1201,Z1201⟩,⟨Z2007,(R Z6747 u7 7),Z2007,Z2007⟩,⟨Z2865,(R Z7122 u7 7),Z2865,Z2865⟩,⟨Z3863,Z7520,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z335,Z4917,Z7702,Z335⟩,⟨(R u32 Z1419 32),Z5775,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,Z6880,Z2209,Z2209⟩,⟨Z3222,(R Z7224 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R Z613 u74 74),Z5071,(R Z7814 u37 37),(R Z613 u74 74)⟩,⟨(R u32 Z1630 32),(R Z6220 u74 74),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2375 112),(R Z6960 u6 6),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,Z7314,Z3460,Z3460⟩⟩,⟨⟨Z1018,Z5291,Z1018,Z1018⟩,⟨Z1846,Z6567,Z1846,Z1846⟩,⟨Z2646,(R Z7055 u7 7),Z2646,Z2646⟩,⟨Z3713,(R (R Z7446 u13 13) u77 77),Z3713,Z3713⟩⟩,⟨⟨(R u96 Z1244 96),Z5539,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z6768,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7142 u7 7),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3881,(R Z7540 u37 37),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3886,Z7548,(R u65 Z25 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5549,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6775,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7148 u7 7) u37 37),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R Z349 u69 69),Z4924,(R Z7708 u37 37),(R Z349 u69 69)⟩,⟨(R u32 Z1432 32),Z5787,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2224,(R (R Z6887 u6 6) u7 7),Z2224,Z2224⟩,⟨Z3236,(R Z7241 u74 74),Z3236,Z3236⟩⟩,⟨⟨(R Z694 u13 13),Z5081,Z7821,(R Z694 u13 13)⟩,⟨(R u32 Z1640 32),Z6252,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2386 112),(R Z6965 u6 6),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3489,Z7323,Z3489,Z3489⟩⟩,⟨⟨Z1029,Z5308,Z1029,Z1029⟩,⟨Z1856,Z6596,Z1856,Z1856⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7061 u7 7),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3738,(R (R Z7452 u13 13) u77 77),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4764,(R Z7589 u37 37),(R u65 Z128 65)⟩,⟨Z1327,Z5592,Z1327,Z1327⟩,⟨Z2113,Z6796,Z2113,Z2113⟩,⟨(R Z3048 u121 121),(R Z7172 u7 7),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u65 Z446 65),Z4972,Z7739,(R u65 Z446 65)⟩,⟨(R (R Z1513 u77 77) u85 85),Z5857,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u48 Z2247 48),(R (R Z6907 u6 6) u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7259 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z774 u77 77),Z5136,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1657 96),(R (R (R Z6317 u13 13) u37 37) u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),(R Z6997 u6 6),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3555,Z7369,Z3555,Z3555⟩⟩,⟨⟨(R u21 (R u5 Z1056 5) 21),Z5361,(R u21 (R u5 Z1056 5) 21),(R u21 (R u5 Z1056 5) 21)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6713 u6 6) u7 7),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u118 Z2775 118),(R (R (R Z7080 u7 7) u13 13) u77 77),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3793,(R (R Z7471 u13 13) u77 77),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z179,Z4828,(R Z7608 u37 37),Z179⟩,⟨Z1368,Z5689,Z1368,Z1368⟩,⟨Z2151,(R Z6831 u37 37),Z2151,Z2151⟩,⟨Z3107,(R (R (R Z7192 u13 13) u74 74) u77 77),Z3107,Z3107⟩⟩,⟨⟨Z531,Z5014,(R Z7769 u37 37),Z531⟩,⟨(R u96 Z1556 96),Z5991,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),(R Z6928 u6 6),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3351,(R Z7280 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z920,Z5177,Z920,Z920⟩,⟨(R (R Z1787 u3 3) u33 33),Z6388,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2473 112),(R Z7019 u6 6),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3632,(R (R Z7404 u13 13) u77 77),Z3632,Z3632⟩⟩,⟨⟨(R u21 Z1149 21),Z5396,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u118 Z1967 118),(R Z6734 u7 7),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R Z2813 u51 51),(R (R Z7099 u7 7) u37 37),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3848,Z7494,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z291,Z4892,(R Z7689 u37 37),Z291⟩,⟨Z1400,Z5743,Z1400,Z1400⟩,⟨(R Z2187 u74 74),(R Z6856 u37 37),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3180 u54 54),(R Z7211 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z564,Z5045,Z7793,Z564⟩,⟨(R u32 Z1582 32),(R (R (R Z6111 u7 7) u13 13) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2343 u77 77),(R Z6946 u6 6),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3430,(R (R Z7301 u13 13) u77 77),Z3430,Z3430⟩⟩,⟨⟨(R u115 Z980 115),Z5234,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1825,Z6448,Z1825,Z1825⟩,⟨(R u115 (R u113 Z2604 113) 115),(R (R Z7043 u7 7) u74 74),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,⟨Z3684,(R (R Z7434 u13 13) u77 77),Z3684,Z3684⟩⟩,⟨⟨(R u32 Z1215 32),Z5505,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,(R Z6753 u74 74),Z2018,Z2018⟩,⟨(R u118 Z2878 118),(R Z7128 u7 7),(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z3869,Z7527,Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4737,Z7555,(R u65 Z65 65)⟩,⟨Z1283,Z5568,Z1283,Z1283⟩,⟨(R u112 Z2067 112),(R (R Z6779 u13 13) u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,(R Z7152 u7 7),Z3005,Z3005⟩⟩,⟨⟨(R (R Z375 u6 6) u7 7),Z4931,Z7714,(R (R Z375 u6 6) u7 7)⟩,⟨(R u96 Z1446 96),Z5826,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R (R (R Z6893 u6 6) u7 7) u37 37),Z2229,Z2229⟩,⟨Z3251,(R Z7246 u74 74),Z3251,Z3251⟩⟩,⟨⟨(R Z721 u77 77),Z5096,Z7831,(R Z721 u77 77)⟩,⟨(R u96 Z1645 96),Z6284,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2401,(R Z6970 u6 6),Z2401,Z2401⟩,⟨Z3498,Z7328,Z3498,Z3498⟩⟩,⟨⟨Z1035,Z5329,Z1035,Z1035⟩,⟨Z1860,Z6644,Z1860,Z1860⟩,⟨(R u115 Z2661 115),(R Z7066 u7 7),(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3759,(R (R Z7457 u13 13) u77 77),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4777,Z7594,Z141⟩,⟨Z1340,Z5655,Z1340,Z1340⟩,⟨(R Z2131 u97 97),Z6800,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3077,(R Z7178 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z471,Z4979,Z7750,Z471⟩,⟨(R (R Z1517 u77 77) u85 85),Z5862,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u48 Z2254 48),(R (R Z6911 u6 6) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3318,(R Z7264 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5150,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6322 u13 13) u77 77),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2435 112),(R (R Z7001 u6 6) u37 37),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3572,Z7377,Z3572,Z3572⟩⟩,⟨⟨Z1095,Z5369,Z1095,Z1095⟩,⟨(R (R (R Z1948 u6 6) u37 37) u54 54),(R Z6720 u6 6),(R (R (R Z1948 u6 6) u37 37) u54 54),(R (R (R Z1948 u6 6) u37 37) u54 54)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7085 u7 7),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3821,(R (R Z7476 u13 13) u77 77),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z185,Z4860,Z7612,Z185⟩,⟨Z1376,Z5697,Z1376,Z1376⟩,⟨Z2162,Z6839,Z2162,Z2162⟩,⟨Z3121,(R (R (R Z7196 u13 13) u74 74) u77 77),Z3121,Z3121⟩⟩,⟨⟨Z541,Z5019,(R Z7774 u37 37),Z541⟩,⟨(R u96 Z1560 96),Z6024,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,(R (R (R Z6932 u6 6) u13 13) u77 77),Z2295,Z2295⟩,⟨Z3394,(R Z7288 u74 74),Z3394,Z3394⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5188,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1796,Z6400,Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R Z7024 u6 6),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3641,(R (R Z7409 u13 13) u77 77),Z3641,Z3641⟩⟩,⟨⟨Z1180,Z5402,Z1180,Z1180⟩,⟨Z1977,(R Z6739 u7 7),Z1977,Z1977⟩,⟨Z2821,(R Z7104 u7 7),Z2821,Z2821⟩,⟨Z3854,Z7499,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4907,Z7694,(R Z296 u69 69)⟩,⟨Z1407,Z5751,Z1407,Z1407⟩,⟨Z2198,Z6865,Z2198,Z2198⟩,⟨(R u118 Z3189 118),(R Z7216 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z588,Z5053,(R Z7797 u37 37),Z588⟩,⟨(R u96 Z1602 96),(R Z6148 u7 7),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2347 u77 77),(R (R Z6951 u6 6) u37 37),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3439,(R (R Z7306 u13 13) u77 77),Z3439,Z3439⟩⟩,⟨⟨Z993,Z5250,Z993,Z993⟩,⟨Z1832,Z6528,Z1832,Z1832⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R Z7047 u7 7) u74 74),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3703,(R (R Z7438 u13 13) u77 77),Z3703,Z3703⟩⟩,⟨⟨(R u96 Z1229 96),Z5526,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2024,(R Z6758 u74 74),Z2024,Z2024⟩,⟨Z2946,(R Z7133 u7 7),Z2946,Z2946⟩,⟨Z3874,(R Z7531 u37 37),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4744,Z7578,(R Z87 u74 74)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5574,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2074 112),(R (R Z6784 u13 13) u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7159 u7 7),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z380,Z4940,Z7722,Z380⟩,⟨(R u96 Z1456 96),Z5837,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,(R (R Z6898 u6 6) u7 7),Z2236,Z2236⟩,⟨Z3260,(R Z7250 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z5113,Z7842,(R (R Z748 u7 7) u13 13)⟩,⟨(R u96 Z1649 96),(R (R Z6298 u13 13) u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),(R Z6985 u6 6),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3505,Z7353,Z3505,Z3505⟩⟩,⟨⟨Z1039,Z5338,Z1039,Z1039⟩,⟨Z1866,Z6668,Z1866,Z1866⟩,⟨Z2671,(R (R (R Z7071 u7 7) u13 13) u77 77),Z2671,Z2671⟩,⟨Z3763,(R (R (R Z7461 u13 13) u37 37) u77 77),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z161,Z4792,Z7598,Z161⟩,⟨(R Z1354 u74 74),Z5668,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2136,Z6809,Z2136,Z2136⟩,⟨Z3092,(R Z7182 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4994,Z7756,(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),(R Z5960 u7 7),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),(R (R Z6916 u6 6) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3326,(R (R Z7270 u37 37) u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5156,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,(R (R Z6336 u13 13) u77 77),Z1749,Z1749⟩,⟨(R u48 Z2457 48),(R Z7006 u6 6),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3589,Z7386,Z3589,Z3589⟩⟩,⟨⟨(R u118 Z1134 118),Z5376,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1955,(R Z6724 u6 6),Z1955,Z1955⟩,⟨Z2787,(R Z7089 u7 7),Z2787,Z2787⟩,⟨Z3828,(R (R Z7484 u13 13) u77 77),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z189,Z4865,Z7620,Z189⟩,⟨Z1385,Z5706,Z1385,Z1385⟩,⟨Z2168,Z6846,Z2168,Z2168⟩,⟨Z3141,(R (R (R Z7201 u13 13) u74 74) u77 77),Z3141,Z3141⟩⟩,⟨⟨Z550,Z5032,Z7779,Z550⟩,⟨(R u32 Z1574 32),(R (R (R Z6044 u6 6) u13 13) u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2319 u13 13) u37 37),(R (R (R Z6937 u6 6) u13 13) u77 77),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3412,(R Z7292 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z941,Z5196,Z941,Z941⟩,⟨(R u115 Z1811 115),Z6412,(R u115 Z1811 115),(R u115 Z1811 115)⟩,⟨(R u112 Z2482 112),(R Z7032 u6 6),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3647,(R (R Z7414 u13 13) u77 77),Z3647,Z3647⟩⟩,⟨⟨(R Z1195 u85 85),Z5407,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2002 u7 7),(R Z6744 u7 7),(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨(R Z2837 u117 117),(R Z7119 u7 7),(R Z2837 u117 117),(R Z2837 u117 117)⟩,⟨Z3859,(R Z7514 u37 37),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z332,Z4913,Z7698,Z332⟩,⟨Z1411,Z5768,Z1411,Z1411⟩,⟨Z2204,Z6871,Z2204,Z2204⟩,⟨Z3203,(R Z7220 u74 74),Z3203,Z3203⟩⟩,⟨⟨Z600,Z5066,(R Z7806 u37 37),Z600⟩,⟨(R u96 Z1606 96),(R (R (R Z6175 u13 13) u74 74) u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),(R Z6956 u6 6),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3455,Z7311,Z3455,Z3455⟩⟩,⟨⟨Z1014,Z5270,Z1014,Z1014⟩,⟨Z1843,Z6556,Z1843,Z1843⟩,⟨(R u115 Z2626 115),(R (R Z7052 u7 7) u74 74),(R u115 Z2626 115),(R u115 Z2626 115)⟩,⟨Z3708,(R (R Z7443 u13 13) u77 77),Z3708,Z3708⟩⟩,⟨⟨(R u96 Z1238 96),Z5534,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),(R (R Z6764 u13 13) u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7138 u7 7),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3878,Z7537,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4752,Z7582,(R u65 Z118 65)⟩,⟨Z1309,Z5583,Z1309,Z1309⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6789 u13 13) u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u115 Z3030 115),(R Z7168 u7 7),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z401,Z4950,Z7734,Z401⟩,⟨(R u21 Z1484 21),Z5842,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2240,(R (R (R (R Z6902 u6 6) u13 13) u74 74) u77 77),Z2240,Z2240⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7255 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z770,Z5128,Z770,Z770⟩,⟨(R u96 Z1653 96),(R (R Z6310 u13 13) u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),(R Z6992 u6 6),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3521,Z7361,Z3521,Z3521⟩⟩,⟨⟨(R u21 (R u5 Z1045 5) 21),Z5356,(R u21 (R u5 Z1045 5) 21),(R u21 (R u5 Z1045 5) 21)⟩,⟨Z1870,Z6700,Z1870,Z1870⟩,⟨(R u49 Z2692 49),(R (R (R Z7075 u7 7) u13 13) u77 77),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3769,(R (R (R Z7466 u13 13) u37 37) u77 77),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z173,Z4816,Z7603,Z173⟩,⟨(R Z1358 u74 74),Z5681,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2143,Z6814,Z2143,Z2143⟩,⟨Z3101,(R Z7187 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z512,Z5000,Z7765,Z512⟩,⟨(R u96 Z1546 96),Z5977,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),(R Z6922 u6 6),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3335,(R Z7275 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5170,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z6348 u13 13) u77 77),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2468 48),(R (R Z7010 u6 6) u37 37),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3616,(R (R Z7400 u13 13) u77 77),Z3616,Z3616⟩⟩,⟨⟨(R u118 Z1140 118),Z5390,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1959,(R Z6730 u6 6),Z1959,Z1959⟩,⟨Z2797,(R Z7094 u7 7),Z2797,Z2797⟩,⟨Z3832,Z7490,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z193,Z4883,Z7629,Z193⟩,⟨Z1394,Z5716,Z1394,Z1394⟩,⟨Z2183,Z6850,Z2183,Z2183⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7206 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z560,Z5038,Z7785,Z560⟩,⟨(R u32 Z1578 32),(R Z6106 u7 7),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2332,(R (R (R Z6942 u6 6) u13 13) u77 77),Z2332,Z2332⟩,⟨Z3420,(R (R Z7297 u13 13) u77 77),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5202,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1820,Z6428,Z1820,Z1820⟩,⟨(R u112 Z2487 112),(R (R Z7037 u7 7) u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3658,(R (R Z7419 u13 13) u77 77),Z3658,Z3658⟩⟩,⟨⟨(R u32 Z1203 32),Z5417,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,(R Z6748 u74 74),Z2010,Z2010⟩,⟨(R Z2866 u54 54),(R Z7124 u7 7),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3864,Z7522,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z336,Z4919,Z7703,Z336⟩,⟨(R u32 Z1425 32),Z5776,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2212,Z6881,Z2212,Z2212⟩,⟨Z3223,(R Z7225 u74 74),Z3223,Z3223⟩⟩,⟨⟨(R Z614 u74 74),Z5072,(R Z7815 u37 37),(R Z614 u74 74)⟩,⟨(R u32 Z1631 32),(R Z6224 u74 74),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2376 112),(R Z6961 u6 6),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3463,Z7318,Z3463,Z3463⟩⟩,⟨⟨Z1019,Z5292,Z1019,Z1019⟩,⟨Z1847,Z6576,Z1847,Z1847⟩,⟨Z2647,(R Z7057 u7 7),Z2647,Z2647⟩,⟨Z3715,(R (R Z7447 u13 13) u77 77),Z3715,Z3715⟩⟩,⟨⟨(R u96 Z1245 96),Z5540,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z6769,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2985,(R Z7143 u7 7),Z2985,Z2985⟩,⟨Z3882,(R Z7542 u37 37),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4733,Z7549,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5564,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6776,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7149 u7 7) u37 37),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z350 u69 69),Z4927,(R Z7710 u37 37),(R Z350 u69 69)⟩,⟨(R u96 Z1440 96),Z5817,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,(R (R Z6890 u6 6) u7 7),Z2226,Z2226⟩,⟨Z3248,(R Z7242 u74 74),Z3248,Z3248⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z5082,Z7822,(R (R Z695 u6 6) u13 13)⟩,⟨(R u32 Z1642 32),Z6260,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),(R Z6967 u6 6),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3493,(R Z7324 u37 37),Z3493,Z3493⟩⟩,⟨⟨Z1030,Z5309,Z1030,Z1030⟩,⟨Z1857,(R Z6608 u37 37),Z1857,Z1857⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7062 u7 7),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3741,(R (R (R Z7453 u13 13) u37 37) u77 77),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4766,Z7590,(R u65 Z129 65)⟩,⟨Z1335,Z5597,Z1335,Z1335⟩,⟨Z2116,Z6797,Z2116,Z2116⟩,⟨Z3052,(R (R (R Z7173 u13 13) u74 74) u77 77),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z447 65),Z4973,(R Z7742 u37 37),(R u65 Z447 65)⟩,⟨(R Z1514 u85 85),Z5858,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2248 48),(R (R Z6908 u6 6) u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7261 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z775,Z5137,Z775,Z775⟩,⟨(R u96 Z1658 96),(R (R (R Z6318 u13 13) u37 37) u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R Z6998 u6 6),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3559,(R Z7370 u37 37),Z3559,Z3559⟩⟩,⟨⟨(R u21 (R u5 Z1058 5) 21),Z5362,(R u21 (R u5 Z1058 5) 21),(R u21 (R u5 Z1058 5) 21)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6714 u6 6) u74 74),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u118 Z2776 118),(R (R (R Z7081 u7 7) u13 13) u77 77),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3794,(R (R Z7472 u13 13) u77 77),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z180,Z4842,(R Z7609 u37 37),Z180⟩,⟨Z1372,Z5691,Z1372,Z1372⟩,⟨Z2154,Z6832,Z2154,Z2154⟩,⟨Z3108,(R (R (R Z7193 u13 13) u74 74) u77 77),Z3108,Z3108⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5015,(R Z7770 u37 37),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5992,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),(R Z6929 u6 6),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3352,(R Z7281 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z923,Z5179,Z923,Z923⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6392,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R Z7020 u6 6),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3633,(R (R Z7405 u13 13) u77 77),Z3633,Z3633⟩⟩,⟨⟨Z1155,Z5397,Z1155,Z1155⟩,⟨Z1968,(R Z6735 u7 7),Z1968,Z1968⟩,⟨(R u115 Z2818 115),(R Z7100 u7 7),(R u115 Z2818 115),(R u115 Z2818 115)⟩,⟨Z3849,Z7495,Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z293,Z4899,Z7690,Z293⟩,⟨Z1401,Z5747,Z1401,Z1401⟩,⟨(R Z2188 u74 74),(R Z6857 u37 37),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3181,(R Z7212 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z565,Z5046,Z7794,Z565⟩,⟨(R u96 Z1599 96),(R (R (R Z6112 u7 7) u13 13) u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2344 u77 77),(R Z6948 u6 6),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3432,(R (R Z7303 u13 13) u77 77),Z3432,Z3432⟩⟩,⟨⟨(R Z983 u81 81),Z5235,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1826,Z6512,Z1826,Z1826⟩,⟨(R u115 (R u113 Z2605 113) 115),(R (R Z7044 u7 7) u74 74),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3688,(R (R Z7435 u13 13) u77 77),Z3688,Z3688⟩⟩,⟨⟨(R u32 Z1218 32),Z5521,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2019,(R Z6754 u74 74),Z2019,Z2019⟩,⟨(R u118 Z2879 118),(R (R Z7129 u7 7) u37 37),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3870,Z7528,Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4739,Z7556,(R u65 Z67 65)⟩,⟨Z1286,Z5570,Z1286,Z1286⟩,⟨(R u112 Z2070 112),(R (R Z6780 u13 13) u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3006,(R Z7154 u7 7),Z3006,Z3006⟩⟩,⟨⟨(R (R Z377 u6 6) u7 7),Z4933,Z7715,(R (R Z377 u6 6) u7 7)⟩,⟨(R u96 Z1450 96),Z5827,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,(R (R Z6894 u6 6) u7 7),Z2230,Z2230⟩,⟨Z3252,(R Z7247 u74 74),Z3252,Z3252⟩⟩,⟨⟨(R Z723 u74 74),Z5108,Z7837,(R Z723 u74 74)⟩,⟨(R u96 Z1646 96),Z6288,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),(R Z6982 u6 6),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3500,Z7330,Z3500,Z3500⟩⟩,⟨⟨Z1036,Z5330,Z1036,Z1036⟩,⟨Z1863,Z6648,Z1863,Z1863⟩,⟨(R u115 Z2662 115),(R Z7067 u7 7),(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3760,(R (R Z7458 u13 13) u77 77),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z158,Z4788,Z7595,Z158⟩,⟨Z1342,Z5659,Z1342,Z1342⟩,⟨(R (R Z2133 u97 97) u121 121),Z6804,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3078,(R Z7179 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z472,Z4981,Z7751,Z472⟩,⟨(R (R Z1518 u77 77) u85 85),Z5870,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u48 Z2255 48),(R (R Z6913 u6 6) u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3320,(R (R Z7265 u37 37) u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5151,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6324 u13 13) u77 77),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z7002 u6 6),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3575,Z7379,Z3575,Z3575⟩⟩,⟨⟨(R u21 Z1096 21),Z5370,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1951,(R Z6721 u6 6),Z1951,Z1951⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7086 u7 7),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3823,(R (R Z7477 u13 13) u77 77),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z186,Z4861,Z7614,Z186⟩,⟨Z1377,Z5702,Z1377,Z1377⟩,⟨Z2164,Z6841,Z2164,Z2164⟩,⟨(R Z3126 u57 57),(R (R (R Z7198 u13 13) u74 74) u77 77),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z542,Z5020,(R Z7775 u37 37),Z542⟩,⟨(R u96 Z1561 96),(R (R (R Z6041 u6 6) u13 13) u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2301,(R (R (R Z6933 u6 6) u13 13) u77 77),Z2301,Z2301⟩,⟨Z3395,(R Z7289 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5189,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u115 Z1797 115),Z6408,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2479 112),(R Z7025 u6 6),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3642,(R (R Z7410 u13 13) u77 77),Z3642,Z3642⟩⟩,⟨⟨Z1184,Z5404,Z1184,Z1184⟩,⟨Z1983,(R (R Z6740 u7 7) u37 37),Z1983,Z1983⟩,⟨Z2823,(R Z7105 u7 7),Z2823,Z2823⟩,⟨Z3855,Z7500,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4909,Z7695,(R Z297 u69 69)⟩,⟨Z1408,Z5761,Z1408,Z1408⟩,⟨Z2200,Z6866,Z2200,Z2200⟩,⟨(R u118 Z3192 118),(R Z7217 u74 74),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z590,Z5056,(R Z7799 u37 37),Z590⟩,⟨(R u96 Z1603 96),(R Z6156 u7 7),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R Z6952 u6 6),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3451,Z7307,Z3451,Z3451⟩⟩,⟨⟨Z999,Z5251,Z999,Z999⟩,⟨Z1834,Z6532,Z1834,Z1834⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R Z7049 u7 7) u74 74),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,⟨Z3704,(R (R Z7440 u13 13) u77 77),Z3704,Z3704⟩⟩,⟨⟨(R u96 Z1232 96),Z5529,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,(R Z6761 u74 74),Z2025,Z2025⟩,⟨Z2958,(R Z7134 u7 7),Z2958,Z2958⟩,⟨Z3875,Z7532,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4745,Z7579,(R u65 Z115 65)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5575,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2076 112),(R (R (R Z6785 u13 13) u37 37) u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7160 u7 7),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z383,Z4941,Z7728,Z383⟩,⟨(R u96 Z1457 96),Z5839,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,(R (R Z6899 u6 6) u7 7),Z2237,Z2237⟩,⟨Z3261,(R Z7251 u74 74),Z3261,Z3261⟩⟩,⟨⟨(R Z749 u7 7),Z5114,Z7850,(R Z749 u7 7)⟩,⟨(R u96 Z1650 96),(R (R Z6300 u13 13) u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),(R Z6986 u6 6),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3506,Z7355,Z3506,Z3506⟩⟩,⟨⟨Z1040,Z5339,Z1040,Z1040⟩,⟨Z1867,Z6672,Z1867,Z1867⟩,⟨Z2672,(R (R (R Z7072 u7 7) u13 13) u77 77),Z2672,Z2672⟩,⟨Z3764,(R (R (R Z7462 u13 13) u37 37) u77 77),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4793,Z7599,(R (R Z163 u2 2) u3 3)⟩,⟨Z1355,Z5669,Z1355,Z1355⟩,⟨Z2138,(R Z6810 u37 37),Z2138,Z2138⟩,⟨Z3093,(R Z7184 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4995,Z7757,(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),Z5968,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z6917 u6 6) u13 13) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3328,(R (R Z7271 u37 37) u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5165,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1756,(R (R Z6340 u13 13) u77 77),Z1756,Z1756⟩,⟨(R u48 Z2460 48),(R Z7007 u6 6),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3613,Z7394,Z3613,Z3613⟩⟩,⟨⟨(R u118 Z1137 118),Z5378,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1956 118),(R Z6725 u6 6),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2789,(R Z7091 u7 7),Z2789,Z2789⟩,⟨Z3829,(R (R Z7485 u13 13) u77 77),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z190,Z4866,Z7621,Z190⟩,⟨Z1388,Z5707,Z1388,Z1388⟩,⟨Z2170,Z6847,Z2170,Z2170⟩,⟨Z3147,(R Z7202 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z551,Z5034,Z7780,Z551⟩,⟨(R u32 Z1575 32),(R Z6049 u6 6),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2326,(R (R (R (R Z6938 u6 6) u13 13) u37 37) u77 77),Z2326,Z2326⟩,⟨Z3413,(R (R Z7293 u13 13) u77 77),Z3413,Z3413⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5198,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1813 u97 97),Z6416,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2483 112),(R Z7033 u6 6),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3649,(R (R (R Z7415 u13 13) u37 37) u77 77),Z3649,Z3649⟩⟩,⟨⟨(R Z1196 u85 85),Z5413,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2004,(R Z6745 u7 7),Z2004,Z2004⟩,⟨Z2840,(R (R Z7120 u7 7) u37 37),Z2840,Z2840⟩,⟨Z3860,Z7515,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z333,Z4914,Z7699,Z333⟩,⟨Z1412,Z5770,Z1412,Z1412⟩,⟨Z2205,Z6872,Z2205,Z2205⟩,⟨Z3207,(R Z7221 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z601,Z5067,(R Z7807 u37 37),Z601⟩,⟨(R u96 Z1607 96),(R (R (R Z6176 u13 13) u74 74) u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),(R Z6957 u6 6),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3456,(R Z7312 u37 37),Z3456,Z3456⟩⟩,⟨⟨Z1016,Z5273,Z1016,Z1016⟩,⟨Z1844,Z6560,Z1844,Z1844⟩,⟨Z2628,(R (R (R Z7053 u7 7) u13 13) u77 77),Z2628,Z2628⟩,⟨Z3710,(R (R Z7444 u13 13) u77 77),Z3710,Z3710⟩⟩,⟨⟨(R u96 Z1241 96),Z5537,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z6765,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7139 u7 7),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3879,Z7538,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4758,Z7584,(R u65 Z125 65)⟩,⟨Z1315,Z5585,Z1315,Z1315⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6790 u13 13) u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u115 Z3033 115),(R Z7169 u7 7),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z403,Z4951,Z7735,Z403⟩,⟨(R Z1489 u13 13),Z5848,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2241,(R (R Z6903 u6 6) u74 74),Z2241,Z2241⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7256 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z771 u77 77),Z5131,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1654 96),(R (R Z6312 u13 13) u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),(R (R Z6993 u6 6) u37 37),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3525,(R Z7362 u37 37),Z3525,Z3525⟩⟩,⟨⟨(R u21 (R u5 Z1050 5) 21),Z5357,(R u21 (R u5 Z1050 5) 21),(R u21 (R u5 Z1050 5) 21)⟩,⟨Z1899,Z6704,Z1899,Z1899⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R (R Z7076 u7 7) u13 13) u77 77),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3771,(R (R (R Z7467 u13 13) u37 37) u77 77),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z174,Z4819,Z7604,Z174⟩,⟨(R Z1359 u74 74),Z5685,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2144,Z6816,Z2144,Z2144⟩,⟨Z3103,(R (R (R Z7188 u13 13) u74 74) u77 77),Z3103,Z3103⟩⟩,⟨⟨Z518,Z5001,Z7766,Z518⟩,⟨(R u96 Z1547 96),Z5979,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),(R Z6923 u6 6),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3337,(R Z7276 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5172,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6352,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2469 48),(R (R Z7012 u6 6) u37 37),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3617,(R (R Z7401 u13 13) u77 77),Z3617,Z3617⟩⟩,⟨⟨(R u118 Z1141 118),Z5391,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1960 118),(R (R Z6731 u7 7) u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2803,(R Z7096 u7 7),Z2803,Z2803⟩,⟨Z3842,Z7491,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z285,Z4885,Z7630,Z285⟩,⟨Z1397,Z5728,Z1397,Z1397⟩,⟨(R Z2184 u74 74),Z6852,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7207 u37 37) u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z561,Z5040,Z7786,Z561⟩,⟨(R u32 Z1579 32),(R Z6108 u7 7),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,(R (R (R Z6943 u6 6) u13 13) u77 77),Z2333,Z2333⟩,⟨Z3424,(R (R Z7298 u13 13) u77 77),Z3424,Z3424⟩⟩,⟨⟨Z967,Z5204,Z967,Z967⟩,⟨Z1821,Z6436,Z1821,Z1821⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R Z7038 u7 7) u13 13) u74 74) u77 77),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3660,(R (R Z7420 u13 13) u77 77),Z3660,Z3660⟩⟩,⟨⟨(R u32 Z1206 32),Z5452,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2014,(R (R (R Z6749 u13 13) u74 74) u77 77),Z2014,Z2014⟩,⟨(R u118 Z2867 118),(R Z7125 u7 7),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3866,(R Z7523 u37 37),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z346,Z4920,Z7704,Z346⟩,⟨(R u32 Z1426 32),Z5777,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2217,(R (R (R Z6884 u6 6) u7 7) u74 74),Z2217,Z2217⟩,⟨Z3224,(R Z7226 u74 74),Z3224,Z3224⟩⟩,⟨⟨Z616,Z5076,(R Z7817 u37 37),Z616⟩,⟨(R u32 Z1636 32),(R Z6228 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),(R Z6962 u6 6),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3465,Z7319,Z3465,Z3465⟩⟩,⟨⟨Z1021,Z5294,Z1021,Z1021⟩,⟨Z1848,Z6580,Z1848,Z1848⟩,⟨Z2648,(R Z7058 u7 7),Z2648,Z2648⟩,⟨Z3719,(R (R Z7449 u13 13) u77 77),Z3719,Z3719⟩⟩,⟨⟨(R u96 Z1247 96),Z5541,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z6770,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,(R Z7144 u7 7),Z2988,Z2988⟩,⟨Z3883,(R Z7544 u37 37),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31169 ok31169)
