import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s30431 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (node (lf 135802102669491) (lf 9371846809433940754486) (lf 135802102669491) (lf 135802102669491)) (node (lf 52232641470535) (lf 1126030759531855982) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955258445950812216) (lf 6567788577942053109796) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210760) (lf 1135020364117164067) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 8855419053356566134862) (lf 8389107757) (lf 8389107757)) (node (lf 137453719216338) (lf 107762206408726) (lf 137453719216338) (lf 137453719216338)) (node (lf 9445881521099733975230) (lf 8781541999571487998020) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1324087980348203042) (lf 9371729701549977747484) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1459208065542299652) (lf 1319016) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 9445732885817342951584) (lf 135253218738246) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3326245)) (node (node (lf 3288703017) (lf 9371765736944066543656) (lf 3288703017) (lf 3288703017)) (node (lf 7449731143) (lf 1157533967026012198) (lf 7449731143) (lf 7449731143)) (node (lf 1144046262788374734) (lf 9076861016248450646038) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3195219))) (node (node (node (lf 109962438312073) (lf 1143993478645309456) (lf 109962438312073) (lf 109962438312073)) (node (lf 9076626847213796245654) (lf 8043708259921224646714) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 134149546344456) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702429936633724986) (lf 9224173767756588924964) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1286173) (lf 8043483056850111528976) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 9150666044325327929434) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 15838576666) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 9076743949046417866822) (lf 3227907) (lf 3227907))) (node (node (lf 89464347826477860678565896) (lf 8043699236229295472668) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 118211393167559) (lf 801729254424723478) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621357445551554600) (lf 134156391448686) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3408175)) (node (node (lf 8855234388183685070992) (lf 9150512894450206359592) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965263) (lf 1157560356110778418) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011597390000) (lf 801731996492808218) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3473761))) (node (node (node (lf 114359947894920) (lf 1144001175226703902) (lf 114359947894920) (lf 114359947894920)) (node (lf 12416639129) (lf 9372062984415078187066) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 1098953083653931016) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084797) (lf 9076870031144286797860) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 999903581619609750) (lf 7379409281792660979736) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325167) (lf 74769005494280) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 97867675353126) (lf 14967070935) (lf 14967070935)) (node (lf 3326217) (lf 9076861049233799479378) (lf 3326217) (lf 3326217))) (node (node (lf 15772115117) (lf 8043564129339985739806) (lf 15772115117) (lf 15772115117)) (node (lf 110514274869385) (lf 90168610816026) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639378441399271468) (lf 1125982378402201622) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3391803)) (node (node (lf 64324987412517) (lf 9298140892434703007788) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 1157554859894734918) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461493) (lf 1098976173398310938) (lf 139104664461493) (lf 139104664461493)) (lf 3211631))) (node (node (node (lf 47832447049751) (lf 918834384642424867) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107379) (lf 9371900864724097204300) (lf 12685107379) (lf 12685107379)) (node (lf 1794139) (lf 9002902895471056437256) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 8707746006181656166450) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773096719422698307588) (lf 7822131141761518780444) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1548465) (lf 11007172644) (lf 1548465) (lf 1548465)) (node (lf 1056849) (lf 134152364916786) (lf 1056849) (lf 1056849)) (lf 3473689)) (node (node (lf 1062952877965025444) (lf 8043699237328807100446) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 22146662478) (lf 1157516374705487908) (lf 22146662478) (lf 22146662478)) (node (lf 9298226494919463764140) (lf 8707745990788493377558) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342661)) (node (node (lf 12685058213) (lf 9150548926545760272430) (lf 12685058213) (lf 12685058213)) (node (lf 64327403610181) (lf 1157560358258262098) (lf 64327403610181) (lf 64327403610181)) (node (lf 1684415537855774774) (lf 1098993765584617498) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3342711)))) (node (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 105015642841255) (lf 7896134305132256542774) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426780905495) (lf 1157562559697469558) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315284664) (lf 747687705076613156) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14563877015) (lf 1144031961552699427) (lf 14563877015) (lf 14563877015)) (node (lf 12685107357) (lf 9150666037728258162766) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 129752439291926) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 8781596042767016542276) (lf 1056895) (lf 1056895))) (node (node (lf 11678318759) (lf 8043600157037493141532) (lf 11678318759) (lf 11678318759)) (node (lf 125907840344261) (lf 15839010924) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 130855977467986) (lf 16443613413) (lf 16443613413)) (lf 3260711)) (node (node (lf 7583703081) (lf 9150422822457658785832) (lf 7583703081) (lf 7583703081)) (node (lf 7449731143) (lf 1157554857747251238) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696787118) (lf 9224480004834669281302) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3342675))) (node (node (node (lf 5301985297) (lf 981870486713819164) (lf 5301985297) (lf 5301985297)) (node (lf 3825655861) (lf 8043735281518988918842) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 7305586267904576503816) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204578791643) (lf 8781532974780047196196) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 120958896832669) (lf 7895918111459421437968) (lf 120958896832669) (lf 120958896832669)) (node (lf 8523341879) (lf 9372063002007264231514) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 16778215450) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 1126008766681907270) (lf 3293443) (lf 3293443))) (node (node (lf 97318121824393) (lf 8855419025868775440412) (lf 97318121824393) (lf 97318121824393)) (node (lf 14362984647) (lf 88520753217558) (lf 14362984647) (lf 14362984647)) (node (lf 1941739) (lf 137455463252086) (lf 1941739) (lf 1941739)) (lf 3277107)) (node (node (lf 1378133375302656034) (lf 8855419032465845207080) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965257) (lf 141300398358596) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 91266444738586) (lf 66528305913909) (lf 66528305913909)) (lf 3162467))) (node (node (node (lf 12147990681) (lf 927836086473162787) (lf 12147990681) (lf 12147990681)) (node (lf 16711622837) (lf 8855365006862502707272) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 7748371176069194350600) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419772) (lf 7231925408891845099558) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270361) (lf 9371864807339775852568) (lf 270361) (lf 270361)) (node (lf 516145) (lf 945844441561317384) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 11140923430) (lf 14967038159) (lf 14967038159)) (node (lf 3440913) (lf 9076897078030818508882) (lf 3440913) (lf 3440913))) (node (node (lf 1925307) (lf 8043600158137004769310) (lf 1925307) (lf 1925307)) (node (lf 119310502109321) (lf 141299189956634) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639725) (lf 7305649325995941199894) (lf 139104127639725) (lf 139104127639725)) (lf 3375425)) (node (node (lf 11363716797751741530148) (lf 9150404811357684154414) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 185823237144659) (lf 1107994370789785670) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135043461982748852) (lf 1098986069003108378) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3375473))) (node (node (node (lf 1252047979033116695) (lf 981886979388424227) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16845889723) (lf 9298140910026889052236) (lf 16845889723) (lf 16845889723)) (node (lf 6376087579) (lf 8707809033486695284744) (lf 6376087579) (lf 6376087579)) (node (lf 69827243728991) (lf 8707755013380910923826) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 125905692598437) (lf 9150296715071022415900) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515681) (lf 13153894433) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 115461874925636) (lf 1827025) (lf 1827025)) (lf 3244315)) (node (node (lf 11879702695) (lf 8043735266125826129950) (lf 11879702695) (lf 11879702695)) (node (lf 7315628109) (lf 1157554857613033508) (lf 7315628109) (lf 7315628109)) (node (lf 69826572574767) (lf 9224254824853300346902) (lf 69826572574767) (lf 69826572574767)) (lf 3260743)) (node (node (lf 1499191) (lf 9372026949020989390894) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 141303619682408) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310192311) (lf 134148204068890) (lf 140204310192311) (lf 140204310192311)) (lf 3473785)))) (node (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 135801968418983) (lf 9298140897932261146678) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 91268592222216) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 9076545771971115532324) (lf 2056315) (lf 2056315))) (node (node (lf 32437673631771) (lf 1144034160575987747) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 9372026969911710318676) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 137449020801046) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 1098986069003403332) (lf 2105599) (lf 2105599))) (node (node (lf 22542605918217) (lf 7822257242551085383708) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358017413317) (lf 16375881844) (lf 125358017413317) (lf 125358017413317)) (node (lf 16443547813) (lf 15838576744) (lf 16443547813) (lf 16443547813)) (lf 3424553)) (node (node (lf 11879702673) (lf 9150485872852442087464) (lf 11879702673) (lf 11879702673)) (node (lf 1071978771065200838) (lf 1157562554328760358) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 111225898279995991998988336) (lf 891802890870751258) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3359063))) (node (node (node (lf 148439304618014) (lf 819741997224189982) (lf 148439304618014) (lf 148439304618014)) (node (lf 3825639465) (lf 8855419042361449857082) (lf 3825639465) (lf 3825639465)) (node (lf 8191327264458147414166) (lf 747672307484540936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052860663447770) (lf 8781541981979301953572) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 52228882915351) (lf 7600959357463881646096) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325111) (lf 9372081032898448162936) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 108862657576996) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 9224444002425929318470) (lf 3416479) (lf 3416479))) (node (node (lf 828759099802173604) (lf 9372026939125384740892) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 57729259986953) (lf 1071945232067444758) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 882787994900316182) (lf 1941613) (lf 1941613)) (lf 3424565)) (node (node (lf 102266796671155) (lf 9298239969427482083368) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448521) (lf 1157559257807093828) (lf 14027448521) (lf 14027448521)) (node (lf 1675405039931916340) (lf 1107976775717404698) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3309923))) (node (node (node (lf 14228357272) (lf 927837185984806947) (lf 14228357272) (lf 14228357272)) (node (lf 1531963) (lf 9150566955237920948296) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 7305712368694143107080) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245805) (lf 9076689888258703278118) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319065) (lf 6346391615862070296604) (lf 1319065) (lf 1319065)) (node (lf 1056825) (lf 1071945231127920648) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 135251071254566) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 1099009158747635816) (lf 3211543) (lf 3211543))) (node (node (lf 11068532865974057410596) (lf 7896044219945569435678) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 972888033719779464) (lf 17247830042) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057627309) (lf 9076536757075279380502) (lf 132507057627309) (lf 132507057627309)) (lf 3506497)) (node (node (lf 134702591025331) (lf 7600959373956556062766) (lf 134702591025331) (lf 134702591025331)) (node (lf 119861130461395) (lf 141301337882706) (lf 119861130461395) (lf 119861130461395)) (node (lf 2023543) (lf 1062958370958917658) (lf 2023543) (lf 2023543)) (lf 3539313))) (node (node (node (lf 118209782210711) (lf 954875276826345507) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124085) (lf 9298276018015710412876) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 1125974681821446152) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634616894) (lf 8781596032871411892274) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1026919682631073957) (lf 8043537106642709839900) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105505) (lf 13288128545) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 134153572876356) (lf 1810641) (lf 1810641)) (lf 3391773)) (node (node (lf 16040452263) (lf 9298140884738121613342) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472298815684) (lf 1125990074983677985) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1648379043718479918) (lf 9224263832052555104278) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3162443)) (node (node (lf 65424633258023) (lf 8043618184630142189620) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 1071986464491683948) (lf 134704470319301) (lf 134704470319301)) (node (lf 136356019486902) (lf 1099008059235991578) (lf 136356019486902) (lf 136356019486902)) (lf 3219847)))) (node (node (node (node (lf 110512261243017) (lf 927820693310300176) (lf 110512261243017) (lf 110512261243017)) (node (lf 135801968320663) (lf 8043681238323460374586) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 115457848393736) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243499579) (lf 801730900605157412) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1270046982769180699) (lf 1144050653250650147) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9298010295745849426076) (lf 9372026971011221946454) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369885) (lf 13153894426) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 9076897070334237114436) (lf 3162371) (lf 3162371))) (node (node (lf 57727112224777) (lf 9150422815860589019164) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834058006599) (lf 16778535034) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 130857722298476) (lf 66528037642281) (lf 66528037642281)) (lf 3391789)) (node (node (lf 16174686381) (lf 9298077839840896450600) (lf 16174686381) (lf 16174686381)) (node (lf 1071978771065200838) (lf 141299190399026) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1153054011731837136) (lf 1071946878649925658) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3318163))) (node (node (node (lf 44533509398537) (lf 981871586225446942) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639529) (lf 9150666026733141884986) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 945830694041632776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135045110511911098) (lf 8781596025174830497828) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 104464343359638) (lf 5829873772398985314328) (lf 104464343359638) (lf 104464343359638)) (node (lf 12819292335) (lf 9127075848) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 130852890460196) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 1071972167417921618) (lf 3547567) (lf 3547567))) (node (node (lf 828759099802157192) (lf 8043555122140730982430) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 57729796874249) (lf 1157560354231730198) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 1062931982679490582) (lf 68726792233005) (lf 68726792233005)) (lf 3424567)) (node (node (lf 1482805) (lf 9372080988917983051816) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 1157540566243360838) (lf 16174948557) (lf 16174948557)) (node (lf 136905641205973) (lf 945853783786012698) (lf 136905641205973) (lf 136905641205973)) (lf 3309929))) (node (node (node (lf 1237015) (lf 1135002771930857507) (lf 1237015) (lf 1237015)) (node (lf 67624193450011) (lf 9372062992111659581512) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 7748515291257270468616) (lf 14564368537) (lf 14564368537)) (node (lf 139105067049149) (lf 8781713119864653971494) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 417827) (lf 6862900449926877265948) (lf 417827) (lf 417827)) (node (lf 1564849) (lf 17248206870) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 115460666966066) (lf 761945) (lf 761945)) (node (lf 3326231) (lf 9224471046013926146158) (lf 3326231) (lf 3326231))) (node (node (lf 12684992677) (lf 9297996769550045495326) (lf 12684992677) (lf 12684992677)) (node (lf 181425459019852) (lf 141303753916442) (lf 181425459019852) (lf 181425459019852)) (node (lf 9298240007368016167116) (lf 8781451902290172985366) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3195205)) (node (node (lf 12148170917) (lf 8855364992568851546158) (lf 12148170917) (lf 12148170917)) (node (lf 1744981) (lf 1157555960211685458) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 1126008766681628698) (lf 69826975031351) (lf 69826975031351)) (lf 3211639))) (node (node (node (lf 117659959230615) (lf 1144026463994478627) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094074925) (lf 8855401038958056620110) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967399051474) (lf 10066542614) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578889919) (lf 8781713126461723738162) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1368103) (lf 9297933718055750565916) (lf 1368103) (lf 1368103)) (node (lf 42336097181701) (lf 14094180434) (lf 42336097181701) (lf 42336097181701)) (node (lf 2105561) (lf 13288407110) (lf 2105561) (lf 2105561)) (lf 3178789)) (node (node (lf 1450033) (lf 9150359772062875484200) (lf 1450033) (lf 1450033)) (node (lf 129757137707204) (lf 801731996492808225) (lf 129757137707204) (lf 129757137707204)) (node (lf 132507191861423) (lf 9224317875248083648534) (lf 132507191861423) (lf 132507191861423)) (lf 3293515)) (node (node (lf 93696104730989123407855654) (lf 9372026952319524274228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832804037) (lf 1126029660020228204) (lf 14832804037) (lf 14832804037)) (node (lf 66528440393817) (lf 1126030756914511898) (lf 66528440393817) (lf 66528440393817)) (lf 3375485))))) (node (node (node (node (node (lf 17314365444) (lf 3539325) (lf 17314365444) (lf 17314365444)) (node (lf 101717107859607) (lf 7896125297933001785398) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 1157562559160598638) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445145505848) (lf 7231871364596804927524) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330573028833030774792) (lf 1144027563506122787) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107741) (lf 9150566958536455831630) (lf 8389107741) (lf 8389107741)) (node (lf 137453853434066) (lf 108861718052886) (lf 137453853434066) (lf 137453853434066)) (node (lf 9445881521099197104318) (lf 9002902928456405270596) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 100617059377319) (lf 6862999529118679597084) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463588810756) (lf 1056872) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2900002) (lf 137452242026566) (lf 2900002) (lf 2900002)) (lf 3162407)) (node (node (lf 3288702993) (lf 7379535391378320605224) (lf 3288702993) (lf 3288702993)) (node (lf 647239) (lf 945847192018108454) (lf 647239) (lf 647239)) (node (lf 1144046262788374702) (lf 9003083047152732979222) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3227987))) (node (node (node (lf 900812294652559497) (lf 981868287690563608) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 9076653869361651826838) (lf 8855364999165921312826) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 135249057988616) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204713140459) (lf 7305793448880598712356) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10478164998020239958042) (lf 6198817656675055681552) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341883) (lf 9298239996915272777818) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 15972810778) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 9224317901636362715206) (lf 3252619) (lf 3252619))) (node (node (lf 97318121824421) (lf 8043708243428550230044) (lf 97318121824421) (lf 97318121824421)) (node (lf 117661570236615) (lf 1157522970835828758) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621361843598065704) (lf 135255903092846) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3440943)) (node (node (lf 1466419) (lf 9150539916047970631720) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 1157562555134066738) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 882796790993436698) (lf 2007157) (lf 2007157)) (lf 3490145))) (node (node (node (lf 114361021759633) (lf 981877083783626787) (lf 114361021759633) (lf 114361021759633)) (node (lf 16711622839) (lf 8855355999663247949896) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 1107960283042889736) (lf 5973385241) (lf 5973385241)) (node (lf 68727732019261) (lf 9224443983734231646244) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1318945) (lf 7895918115857467949080) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 74775447945224) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 107763280150566) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 9003083080138081812562) (lf 3211535) (lf 3211535))) (node (node (lf 1925293) (lf 6862999530218191224862) (lf 1925293) (lf 1925293)) (node (lf 114912455614601) (lf 141298384551962) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873101) (lf 6125057705276382412822) (lf 132507057873101) (lf 132507057873101)) (lf 3473723)) (node (node (lf 64325524299813) (lf 9372026947921477763116) (lf 64325524299813) (lf 64325524299813)) (node (lf 8855378520966094717072) (lf 1071965573770756166) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664330421) (lf 1107983372787269658) (lf 139104664330421) (lf 139104664330421)) (lf 3244399))) (node (node (node (lf 1252030385236410391) (lf 981884780365135907) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16845873339) (lf 8855401037858544992332) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978075) (lf 9076689871766028861448) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872510601273245884) (lf 8781532982476628590642) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10773132748219717271556) (lf 7895918118056491204636) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1548449) (lf 17248321572) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 135251876560946) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490073)) (node (node (lf 1433647) (lf 8043708244528061857822) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1157522971775352868) (lf 1679437) (lf 1679437)) (node (lf 9298240007367613317292) (lf 8781532967083465801750) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162439)) (node (node (lf 16443220149) (lf 9371909855430677545006) (lf 16443220149) (lf 16443220149)) (node (lf 12544200349672429731908) (lf 1157562557281550418) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204444672215) (lf 1108000964973576218) (lf 140204444672215) (lf 140204444672215)) (lf 3408249)))) (node (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 105015642841239) (lf 8855364996966898057270) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151126) (lf 82472499068936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 8707610890496253411364) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416393353) (lf 1080983764853276707) (lf 12416393353) (lf 12416393353)) (node (lf 16980091067) (lf 9298239990318203011150) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 130851950936086) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 9076743947946906239044) (lf 1056893) (lf 1056893))) (node (node (lf 12215189671) (lf 7379535384781250838556) (lf 12215189671) (lf 12215189671)) (node (lf 125908377215173) (lf 17248911468) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 134154512400466) (lf 15906676933) (lf 15906676933)) (lf 3309863)) (node (node (lf 7583703057) (lf 9297996775047603634216) (lf 7583703057) (lf 7583703057)) (node (lf 7449862223) (lf 1157555957258895398) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 747687700647411738) (lf 1974385) (lf 1974385)) (lf 3391829))) (node (node (node (lf 5301985311) (lf 774706000279396382) (lf 5301985311) (lf 5301985311)) (node (lf 3825655849) (lf 8043744288718243676218) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068439) (lf 8781325793804024987656) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204578791611) (lf 9002893903664964468772) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1302559) (lf 8043492064049366286352) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9298276037806919712880) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 91270471270436) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 9076861042636729712710) (lf 3318163) (lf 3318163))) (node (node (lf 101716168335497) (lf 9150566931048665137180) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 141297311350806) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 738672804676976662) (lf 16846282987) (lf 16846282987)) (lf 3309875)) (node (node (lf 1378133375436873762) (lf 9150566937645734903848) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436416017) (lf 1062957275004371012) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 1062940778772611098) (lf 68727329169461) (lf 68727329169461)) (lf 3195235))) (node (node (node (lf 14295670937) (lf 981879282806915107) (lf 14295670937) (lf 14295670937)) (node (lf 12416524441) (lf 9150512912042392404040) (lf 12416524441) (lf 12416524441)) (node (lf 103972048106303450790821912) (lf 7748380183268449107976) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 114852675792889672658288700) (lf 7305712385186817523750) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 9372026936926361485336) (lf 270353) (lf 270353)) (node (lf 1056831) (lf 88519813693448) (lf 1056831) (lf 1056831)) (node (lf 17114587351) (lf 129753513033766) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 9224471030620763357266) (lf 3457297) (lf 3457297))) (node (node (lf 128655344124076) (lf 7527109338470707314718) (lf 128655344124076) (lf 128655344124076)) (node (lf 972891882211819716) (lf 141300532297754) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507057823917) (lf 7748371183765775745046) (lf 132507057823917) (lf 132507057823917)) (lf 3408193)) (node (node (lf 11363716799950966136868) (lf 8043618181331607306286) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 185823505580115) (lf 1157560357452955718) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982617780) (lf 1126007667169984538) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3457393))) (node (node (node (lf 100615985504407) (lf 981894675969933347) (lf 100615985504407) (lf 100615985504407)) (node (lf 16845856947) (lf 9150666036628746534988) (lf 16845856947) (lf 16845856947)) (node (lf 67626341195803) (lf 8781596009781667708936) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243728959) (lf 8781541989675883348018) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 125906229469349) (lf 9297870667660967264284) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105529) (lf 13154656324) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 13154189380) (lf 2105567) (lf 2105567)) (lf 3277083)) (node (node (lf 16040468655) (lf 8043744273325080887326) (lf 16040468655) (lf 16040468655)) (node (lf 12249124504285802504260) (lf 1157555957124677668) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129856700463) (lf 8707754997987748134934) (lf 62129856700463) (lf 62129856700463)) (lf 3293511)) (node (node (lf 31339772796967) (lf 9372062977818008420398) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368595) (lf 141303753916520) (lf 14564368595) (lf 14564368595)) (node (lf 139654621749462) (lf 135247849914394) (lf 139654621749462) (lf 139654621749462)) (lf 3506553)))) (node (node (node (node (lf 9740205152083657170948) (lf 711647908310794256) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 135801968418967) (lf 9372026953419035902006) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 97865662087176) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979483) (lf 9224119724561060380708) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50029859676187) (lf 1135039055815114787) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 9150566962934502342742) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 11006148634) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 1107993268392362052) (lf 2105597) (lf 2105597))) (node (node (lf 57727112241189) (lf 7896044218846057807900) (lf 57727112241189) (lf 57727112241189)) (node (lf 125358554284229) (lf 17248977012) (lf 125358554284229) (lf 125358554284229)) (node (lf 15369543845) (lf 15972810856) (lf 15369543845) (lf 15369543845)) (lf 3457321)) (node (node (lf 16174686383) (lf 9371846801737359360040) (lf 16174686383) (lf 16174686383)) (node (lf 122059751022790) (lf 1157533967831318578) (lf 122059751022790) (lf 122059751022790)) (node (lf 111225898279995991730552880) (lf 945846087204503578) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3424599))) (node (node (node (lf 1187857) (lf 837756396002107422) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 9150566947541339553850) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 801715503818293256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144052860663447738) (lf 9076689887159191650340) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 4228112411) (lf 9371864802941729341456) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 1319041) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 115459727441956) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 9224471024023693590598) (lf 3449251) (lf 3449251))) (node (node (lf 792726454291169416) (lf 6862945487022662680606) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729796874309) (lf 1157555956185153558) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930637) (lf 891795194289274902) (lf 68727060930637) (lf 68727060930637)) (lf 3506485)) (node (node (lf 12215287987) (lf 9372026945722454507560) (lf 12215287987) (lf 12215287987)) (node (lf 16174948559) (lf 1157560357318737988) (lf 16174948559) (lf 16174948559)) (node (lf 1675407238955171892) (lf 1125991174495322138) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3342691))) (node (node (node (lf 14228553880) (lf 963865983540641827) (lf 14228553880) (lf 14228553880)) (node (lf 33539064487963) (lf 9298239987019668127816) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384921) (lf 8781451894593591590920) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245789) (lf 8781596026274342125606) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319057) (lf 6420178592157042720796) (lf 1319057) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 1157559253780561928) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 137450094542886) (lf 17114587295) (lf 17114587295)) (node (lf 3227927) (lf 1126030756914511976) (lf 3227927) (lf 3227927))) (node (node (lf 1351139265865973805) (lf 8043618172535514284062) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 972891882211819656) (lf 141303082745882) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104127590605) (lf 9224110709665224228886) (lf 139104127590605) (lf 139104127590605)) (lf 3522881)) (node (node (lf 103915996995749) (lf 8855337970971087274030) (lf 103915996995749) (lf 103915996995749)) (node (lf 14363033811) (lf 1062964971585765458) (lf 14363033811) (lf 14363033811)) (node (lf 69827109511255) (lf 1071965570347876378) (lf 69827109511255) (lf 69827109511255)) (lf 3178869))) (node (node (node (lf 100066162573463) (lf 981896874993221667) (lf 100066162573463) (lf 100066162573463)) (node (lf 4094124077) (lf 9372062994310682837068) (lf 4094124077) (lf 4094124077)) (node (lf 8255135771) (lf 9076870015751124008968) (lf 8255135771) (lf 8255135771)) (node (lf 115457138711704186097745982) (lf 1071954575231877170) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 125355869667493) (lf 9150341751067296202780) (lf 125355869667493) (lf 125355869667493)) (node (lf 9445588753034933305504) (lf 13288874054) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 135253084520516) (lf 2105565) (lf 2105565)) (lf 3440925)) (node (node (lf 16040583343) (lf 9371927861033094037534) (lf 16040583343) (lf 16040583343)) (node (lf 120960239378628) (lf 1125990077601628196) (lf 120960239378628) (lf 120960239378628)) (node (lf 1648386740299874350) (lf 8707809041183276679190) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3195211)) (node (node (lf 65424633258007) (lf 8855355988668131672116) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295916741) (lf 1157555961956515948) (lf 14295916741) (lf 14295916741)) (node (lf 139654554370230) (lf 1126029657402867738) (lf 139654554370230) (lf 139654554370230)) (lf 3244411)))) (node (node (node (node (lf 92369178460297) (lf 981863889644052496) (lf 92369178460297) (lf 92369178460297)) (node (lf 7010591510958326464662) (lf 8855337977568157040698) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631495) (lf 9127657480) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936701104218) (lf 8781451909986754379812) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1270064574955225115) (lf 1144052852273938467) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564735) (lf 9298276023513268551766) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 13288128538) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 945864780378947654) (lf 3187075) (lf 3187075))) (node (node (lf 89462576903014139050622984) (lf 9297996768450533867548) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 179225630408775) (lf 17249026170) (lf 179225630408775) (lf 179225630408775)) (node (lf 62129453998121) (lf 134156257230956) (lf 62129453998121) (lf 62129453998121)) (lf 3506477)) (node (node (lf 11879653521) (lf 9371864816135868874792) (lf 11879653521) (lf 11879653521)) (node (lf 130856783569094) (lf 1157554858552557618) (lf 130856783569094) (lf 130856783569094)) (node (lf 1153054011731837104) (lf 1098968476816801818) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3375457))) (node (node (node (lf 10035389090458612408328) (lf 1080950779503992862) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8120639513) (lf 9298239979323086733370) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 74773770223624) (lf 5973401685) (lf 5973401685)) (node (lf 1144052309766652090) (lf 9076743930354720194596) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 122056529404054) (lf 6862891440528599253016) (lf 122056529404054) (lf 122056529404054)) (node (lf 12819292319) (lf 10805641224) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 134151425392676) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 1108000964973756498) (lf 3178761) (lf 3178761))) (node (node (lf 12550791341) (lf 6862972508620426952734) (lf 12550791341) (lf 12550791341)) (node (lf 99135754527527676485877768) (lf 1125988427595989014) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1639378441600868428) (lf 1071939182068449302) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3473719)) (node (node (lf 64325255864371) (lf 8043618180232095678508) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432081) (lf 108862456528966) (lf 14027432081) (lf 14027432081)) (node (lf 136905641205941) (lf 97863514603546) (lf 136905641205941) (lf 136905641205941)) (lf 3342697))) (node (node (node (lf 30238650343447) (lf 1144009971319816227) (lf 30238650343447) (lf 30238650343447)) (node (lf 67623924949019) (lf 9372081006510169096264) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885001) (lf 9076680864566774104072) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527069) (lf 7305793456577180106802) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351717) (lf 7379409283991684235292) (lf 1351717) (lf 1351717)) (node (lf 1564833) (lf 270362) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 11946229810) (lf 761937) (lf 761937)) (node (lf 3375385) (lf 9224480053213180903534) (lf 3375385) (lf 3375385))) (node (node (lf 15906218149) (lf 9371783745845017919518) (lf 15906218149) (lf 15906218149)) (node (lf 181425459019852) (lf 141304022384666) (lf 181425459019852) (lf 181425459019852)) (node (lf 9298240007368016167084) (lf 7305793441184017317910) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3227973)) (node (node (lf 134702322573477) (lf 9150512897748741242926) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610195) (lf 1098993768604794962) (lf 64327403610195) (lf 64327403610195)) (node (lf 1684415537923154006) (lf 115455700910106) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3252619))) (node (node (node (lf 117659959279767) (lf 963883575726948387) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094074909) (lf 9150548944137946316878) (lf 4094074909) (lf 4094074909)) (node (lf 122060556427474) (lf 90170020102166) (lf 122060556427474) (lf 122060556427474)) (node (lf 140204310388959) (lf 9003083062545895768114) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 30239724216359) (lf 6862972507520915324956) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734143692805) (lf 14093918290) (lf 46734143692805) (lf 46734143692805)) (node (lf 1777825) (lf 129755660517446) (lf 1777825) (lf 1777825)) (lf 3195173)) (node (node (lf 3288719405) (lf 7379508369780556333096) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 801732001794506790) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 1062931982680129558) (lf 140203773485263) (lf 140203773485263)) (lf 3342667)) (node (node (lf 93696104730989123407855638) (lf 9372080995515052818484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416773) (lf 1157562559026380908) (lf 16443416773) (lf 16443416773)) (node (lf 66528440295513) (lf 1108019656671526938) (lf 66528440295513) (lf 66528440295513)) (lf 3391869))))) (node (node (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 135802102669479) (lf 9298077847537477845046) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 1157560360539963508) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955257345633878072) (lf 7305658340891777351716) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10268893321) (lf 981902372551442467) (lf 10268893321) (lf 10268893321)) (node (lf 12685107381) (lf 9298140911126400680014) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 115458787917846) (lf 1810525) (lf 1810525)) (node (lf 9445881518900173848766) (lf 945863680867319876) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 100067236446375) (lf 8043591149838238384156) (lf 100067236446375) (lf 100067236446375)) (node (lf 1459212463857246212) (lf 2105448) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1925349) (lf 14093713490) (lf 1925349) (lf 1925349)) (lf 3211559)) (node (node (lf 7583703085) (lf 8043618178033072422952) (lf 7583703085) (lf 7583703085)) (node (lf 778319) (lf 1157540564095877158) (lf 778319) (lf 778319)) (node (lf 1080995317913600174) (lf 9224443976037650251798) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3277139))) (node (node (node (lf 3154370577) (lf 711654505380560924) (lf 3154370577) (lf 3154370577)) (node (lf 9076653868811560468630) (lf 9298086856935755857978) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 137448081276936) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204713140411) (lf 7748515306650433257508) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1279072875734892573) (lf 6862900443329807499280) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 4228309039) (lf 9372026973210245202010) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 16375513114) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 1062958370959196230) (lf 3260675) (lf 3260675))) (node (node (lf 101716168335525) (lf 8043735265026314502172) (lf 101716168335525) (lf 101716168335525)) (node (lf 13826064583) (lf 1157533965952270358) (lf 13826064583) (lf 13826064583)) (node (lf 16040960235) (lf 137454926381166) (lf 16040960235) (lf 16040960235)) (lf 3162419)) (node (node (lf 32439284441139) (lf 8043744278822639026216) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 891820489163980868) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 891803990382395418) (lf 68727597867093) (lf 68727597867093)) (lf 3514795))) (node (node (node (lf 936845490254913672) (lf 1134999473395925027) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416622761) (lf 9371864833728054919240) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 1125974681820807176) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366109) (lf 9224471005331995918372) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270367) (lf 8043492068447412797464) (lf 270367) (lf 270367)) (node (lf 516157) (lf 882794046778015752) (lf 516157) (lf 516157)) (node (lf 17114587355) (lf 108862791794726) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 9076870056433054236754) (lf 3244303) (lf 3244303))) (node (node (lf 1532079) (lf 8043591150937750011934) (lf 1532079) (lf 1532079)) (node (lf 119310502125705) (lf 97859890585626) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057873069) (lf 6567779563046216957974) (lf 132507057873069) (lf 132507057873069)) (lf 3522875)) (node (node (lf 11363464596172608782372) (lf 9372080991117006307372) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1728595) (lf 1157555959406379078) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 1125997771565187098) (lf 134705544077493) (lf 134705544077493)) (lf 3285391))) (node (node (node (lf 1252047977422454807) (lf 1135007169977434147) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325107) (lf 9298122895628379537484) (lf 12819325107) (lf 12819325107)) (node (lf 6376087635) (lf 9224263824355973709832) (lf 6376087635) (lf 6376087635)) (node (lf 2089087) (lf 9224254840246463135794) (lf 2089087) (lf 2089087))) (node (node (lf 10773132750418740527108) (lf 8043492070646436053020) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 2105533) (lf 11141390374) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 137450899849266) (lf 1827037) (lf 1827037)) (lf 3522841)) (node (node (lf 7449468967) (lf 8855364983772758523934) (lf 7449468967) (lf 7449468967)) (node (lf 7315529805) (lf 1157532867380150308) (lf 7315529805) (lf 7315529805)) (node (lf 1957999) (lf 9002893895968383074326) (lf 1957999) (lf 1957999)) (lf 3211591)) (node (node (lf 16443154597) (lf 8855419035764380090414) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230546) (lf 141303082745960) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204444672183) (lf 1126015363751493658) (lf 140204444672183) (lf 140204444672183)) (lf 3424633)))) (node (node (node (node (lf 13745036271621) (lf 3473791) (lf 13745036271621) (lf 13745036271621)) (node (lf 135802505322675) (lf 9150512902146787754038) (lf 135802505322675) (lf 135802505322675)) (node (lf 103367511432038939215052822) (lf 9127018504) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315055288) (lf 8781397866791225835556) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14563877001) (lf 1117012562409111587) (lf 14563877001) (lf 14563877001)) (node (lf 12685058221) (lf 9372062995410194464846) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 134150485868566) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 9224317900536851087428) (lf 1056889) (lf 1056889))) (node (node (lf 12215238823) (lf 7527109337371195686940) (lf 12215238823) (lf 12215238823)) (node (lf 1026937276964864197) (lf 15973228654) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676901) (lf 135254024044626) (lf 15906676901) (lf 15906676901)) (lf 3326247)) (node (node (lf 11879702701) (lf 9371783751342576058408) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967751) (lf 1157559255793827878) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946281) (lf 801730896981164058) (lf 62129856946281) (lf 62129856946281)) (lf 3424597))) (node (node (node (lf 148437157003280) (lf 783713199668355102) (lf 148437157003280) (lf 148437157003280)) (node (lf 3825655833) (lf 9298122885732774887482) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 9224047651573859532808) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578660539) (lf 9076680879959936892964) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 2080595991) (lf 7379481334988652527632) (lf 2080595991) (lf 2080595991)) (node (lf 8523341871) (lf 9372063014101892137072) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 97867541135396) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 9003083073541012045894) (lf 3326211) (lf 3326211))) (node (node (lf 97318121808009) (lf 9298140883638609985564) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259987013) (lf 1062938032812687382) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958123) (lf 747680004065935382) (lf 1958123) (lf 1958123)) (lf 3326259)) (node (node (lf 102816619602099) (lf 9298140890235679752232) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 1071964474259128388) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768852) (lf 1071947978161569818) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3228003))) (node (node (node (lf 14295670941) (lf 1080958476085461027) (lf 14295670941) (lf 14295670941)) (node (lf 16711622825) (lf 9371873840927309676616) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 9076545756577952743432) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672121417788) (lf 8707664934791293583398) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319071) (lf 9372080980121890029592) (lf 1319071) (lf 1319071)) (node (lf 499769) (lf 141296371826696) (lf 499769) (lf 499769)) (node (lf 14967038111) (lf 130853024677926) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 9224480037820018114642) (lf 3490065) (lf 3490065))) (node (node (lf 1417261) (lf 7600896314765679738910) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 115454224113690) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104396091597) (lf 738672809240461334) (lf 139104396091597) (lf 139104396091597)) (lf 3440961)) (node (node (lf 101716973740197) (lf 8855274920576303972398) (lf 101716973740197) (lf 101716973740197)) (node (lf 185823505596499) (lf 1157562556476244038) (lf 185823505596499) (lf 185823505596499)) (node (lf 1117027413064843444) (lf 945864778902454298) (lf 1117027413064843444) (lf 1117027413064843444)) (lf 3482023))) (node (node (node (lf 118208171548823) (lf 1135017065582231587) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126004373065261234) (lf 9298239989218691383372) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8255135827) (lf 1071931485487693832) (lf 8255135827) (lf 8255135827)) (node (lf 69826975227967) (lf 9224263847445717893170) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 125906229502117) (lf 9371657643955939688476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1450145) (lf 13154394180) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 129755526299716) (lf 1826977) (lf 1826977)) (lf 3293467)) (node (node (lf 131403519221927) (lf 8855419026968287068190) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323589) (lf 1157559255659610148) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438094895) (lf 8781541974282720559126) (lf 69826438094895) (lf 69826438094895)) (lf 3342663)) (node (node (lf 31339772698647) (lf 9372080992216517935150) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330785989) (lf 137449758998632) (lf 121510330785989) (lf 121510330785989)) (node (lf 139654621749430) (lf 137447141605402) (lf 139654621749430) (lf 139654621749430)) (lf 3539321)))) (node (node (node (node (lf 110511187435657) (lf 774698303698001936) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015642742935) (lf 9372062982216054931510) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 107761266884616) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979451) (lf 7231925407792333471780) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50031738724379) (lf 1144046255204073507) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 9298140915524447191126) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 11140382746) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 9003083072441500418116) (lf 2105593) (lf 2105593))) (node (node (lf 57727649128487) (lf 8043618171436002656284) (lf 57727649128487) (lf 57727649128487)) (node (lf 125358554316997) (lf 16510099574) (lf 125358554316997) (lf 125358554316997)) (node (lf 1099008066820014244) (lf 16375513192) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506473)) (node (node (lf 11879686313) (lf 8855355982071061905448) (lf 11879686313) (lf 11879686313)) (node (lf 130855844044998) (lf 1157540564901183538) (lf 130855844044998) (lf 130855844044998)) (node (lf 111225898279994892218925104) (lf 90166933094426) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539287))) (node (node (node (lf 3288473609) (lf 927828389891694622) (lf 3288473609) (lf 3288473609)) (node (lf 8120639541) (lf 9298140900131284402234) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 882780298318921736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144052860663316666) (lf 945846088681275428) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 6375596059) (lf 9372026932528314974224) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 17247830049) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 11006705700) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 9224480031222948347974) (lf 3482023) (lf 3482023))) (node (node (lf 828755251310133384) (lf 8043537107742221467678) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745221) (lf 1098966829831716886) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 945838390623027222) (lf 68727060930605) (lf 68727060930605)) (lf 3359031)) (node (node (lf 12483723443) (lf 9298275998224501112872) (lf 12483723443) (lf 12483723443)) (node (lf 14027448465) (lf 1157562556342026308) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 882803388063301658) (lf 139104933028053) (lf 139104933028053)) (lf 3178857))) (node (node (node (lf 14228553884) (lf 981880382318559267) (lf 14228553884) (lf 14228553884)) (node (lf 67624059232307) (lf 9372026963314640552008) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 9002812823478508863496) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245757) (lf 9076743931454231822374) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 303139) (lf 6641539521041959993372) (lf 303139) (lf 303139)) (node (lf 1564861) (lf 1157560353292206088) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 107764085456946) (lf 778333) (lf 778333)) (node (lf 3277079) (lf 1126034055449444456) (lf 3277079) (lf 3277079))) (node (node (lf 11879686309) (lf 8855274911780210950174) (lf 11879686309) (lf 11879686309)) (node (lf 972891882211803272) (lf 141303216979994) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139104127590573) (lf 7748380190965030502422) (lf 139104127590573) (lf 139104127590573)) (lf 3547567)) (node (node (lf 12685058227) (lf 7896134300734210031662) (lf 12685058227) (lf 12685058227)) (node (lf 14631469267) (lf 1157554860700041298) (lf 14631469267) (lf 14631469267)) (node (lf 69827109511223) (lf 1098987168514752538) (lf 69827109511223) (lf 69827109511223)) (lf 3277173))) (node (node (node (lf 117658348617879) (lf 1080976068271767587) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094124061) (lf 9372081008709192351820) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 9224443968341068857352) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711701987074490430) (lf 1098976173398753330) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 125356406538405) (lf 6862963500321660567580) (lf 125356406538405) (lf 125356406538405)) (node (lf 1613893) (lf 13288611910) (lf 1613893) (lf 1613893)) (node (lf 1810593) (lf 137452107808836) (lf 1810593) (lf 1810593)) (lf 3473693)) (node (node (lf 131404458746023) (lf 9372026940224896368670) (lf 131404458746023) (lf 131404458746023)) (node (lf 129756332400836) (lf 1125990075454144548) (lf 129756332400836) (lf 129756332400836)) (node (lf 140203907735759) (lf 8781596017478249103382) (lf 140203907735759) (lf 140203907735759)) (lf 3244363)) (node (node (lf 65424633159703) (lf 9371864822732938641460) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416787) (lf 1157559260491448428) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 1099009158747635738) (lf 2039929) (lf 2039929)) (lf 3277179)))) (node (node (node (node (lf 109961364504713) (lf 1080943082922598416) (lf 109961364504713) (lf 109961364504713)) (node (lf 9076653869361651925158) (lf 8043699252721969889338) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068499) (lf 129751499767816) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702429936701104186) (lf 9002812838871671652388) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1270064576834273307) (lf 5829873768000938803216) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341815) (lf 9372062999808240975958) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 14093533210) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 8707809067571555745862) (lf 3195139) (lf 3195139))) (node (node (lf 89464347826477860678582308) (lf 9371783744745506291740) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 179226167279687) (lf 738672810918182934) (lf 179226167279687) (lf 179226167279687)) (node (lf 66527500509225) (lf 135255768875116) (lf 66527500509225) (lf 66527500509225)) (lf 3522861)) (node (node (lf 16174686377) (lf 7896134297435675148328) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 1157555958064201778) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 1107975676205760538) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3408225))) (node (node (node (lf 114910844559497) (lf 1116979577059827742) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639157) (lf 9372026955618059157562) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 1062924286098096136) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 9224317882944665042980) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619609750) (lf 8043483061248158040088) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325175) (lf 9127862280) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 135250937036836) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 1126015363751673938) (lf 3211529) (lf 3211529))) (node (node (lf 1433773) (lf 7379481342685233922078) (lf 1433773) (lf 1433773)) (node (lf 114912455614661) (lf 1157562553255018518) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639378441600868396) (lf 1098960780235325462) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3522871)) (node (node (lf 33538661834789) (lf 8043699245025388494892) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948553) (lf 141300532576326) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 1062947375842476058) (lf 136905641074869) (lf 136905641074869)) (lf 3178861))) (node (node (node (lf 47830836387863) (lf 918833285130780707) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834534455804051482) (lf 8855365009061525962828) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564270233) (lf 891787499989942280) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345131196) (lf 7748515314347014651954) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29139809902597) (lf 7526983236581629083676) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105535) (lf 1318938) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 129754318340146) (lf 1056857) (lf 1056857)) (lf 3408153)) (node (node (lf 130304007577765) (lf 7600959365160463040542) (lf 130304007577765) (lf 130304007577765)) (node (lf 22146564172) (lf 747687700647411745) (lf 22146564172) (lf 22146564172)) (node (lf 8855504637150434525356) (lf 7748515298953851863062) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3260741)) (node (node (lf 16443154611) (lf 9298086850338686091310) (lf 16443154611) (lf 16443154611)) (node (lf 64327672045651) (lf 1157559258746617938) (lf 64327672045651) (lf 64327672045651)) (node (lf 1684415537923153974) (lf 1062964968028782618) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3277175))) (node (node (node (lf 1253401) (lf 981897974504865827) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 9298122896727891165262) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967399051474) (lf 91269531746326) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881521099734106334) (lf 9224443991430813040690) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1324083581899038754) (lf 8043564128240474112028) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 46734412128261) (lf 17248698450) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105553) (lf 130855172161606) (lf 2105553) (lf 2105553)) (lf 3260709)) (node (node (lf 3288719377) (lf 9150395800859894513704) (lf 3288719377) (lf 3288719377)) (node (lf 7449747535) (lf 1157522971909570598) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 1098960780235964438) (lf 140203773485231) (lf 140203773485231)) (lf 3457357)) (node (node (lf 101717107957927) (lf 8043618185729653817398) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 1157559260625666158) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440295481) (lf 1126034055449444378) (lf 66528440295481) (lf 66528440295481)) (lf 3416479))))) (node (node (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669463) (lf 9371864823832450269238) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 1157562559563251828) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315284696) (lf 7748380198661611896868) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12416393367) (lf 1135024762163740707) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 9371927887421373104206) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 10067181590) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 8707809066472044118084) (lf 2105473) (lf 2105473))) (node (node (lf 100067236446375) (lf 6863008536317934354460) (lf 100067236446375) (lf 100067236446375)) (node (lf 117111747322053) (lf 15838576673) (lf 117111747322053) (lf 117111747322053)) (node (lf 1917156) (lf 129756465823826) (lf 1917156) (lf 1917156)) (lf 3227943)) (node (node (lf 3288670225) (lf 8855274917277769089064) (lf 3288670225) (lf 3288670225)) (node (lf 909391) (lf 141298385092646) (lf 909391) (lf 909391)) (node (lf 1144046262788145326) (lf 9224470997635414523926) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3293523))) (node (node (node (lf 5301854225) (lf 918820090991108124) (lf 5301854225) (lf 5301854225)) (node (lf 1515577) (lf 9371873833230728282170) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 675614712641273864) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067032763) (lf 882795693897973796) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14832607389) (lf 7379409277394614468624) (lf 14832607389) (lf 14832607389)) (node (lf 4228309023) (lf 9298276025712291807322) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 16509747226) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 1071965570348154950) (lf 3285391) (lf 3285391))) (node (node (lf 92919941079177) (lf 8043744272225569259548) (lf 92919941079177) (lf 92919941079177)) (node (lf 14362935495) (lf 1157540563022135318) (lf 14362935495) (lf 14362935495)) (node (lf 16846266603) (lf 135256305746036) (lf 16846266603) (lf 16846266603)) (lf 3195187)) (node (node (lf 1378131176279400482) (lf 9371909852132142661672) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436448785) (lf 107762944901188) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 945847186716147738) (lf 68727597867061) (lf 68727597867061)) (lf 3539297))) (node (node (node (lf 936845490254913672) (lf 918828887084204067) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416622745) (lf 8043708267617806041160) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 6567779555349635563528) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419804) (lf 9224480012531250675748) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270365) (lf 8043618169236979400728) (lf 270365) (lf 270365)) (node (lf 516153) (lf 891801246032773128) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 115459861659686) (lf 14967070879) (lf 14967070879)) (node (lf 3293455) (lf 9224444009022999085138) (lf 3293455) (lf 3293455))) (node (node (lf 15772115119) (lf 6863008537417445982238) (lf 15772115119) (lf 15772115119)) (node (lf 114912455598217) (lf 97865192325146) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 7231862349700968775702) (lf 139104127639757) (lf 139104127639757)) (lf 3350935)) (node (node (lf 11363716799950966136882) (lf 7896026214343152943150) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 50033618231379) (lf 1157559257941311558) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748884) (lf 945863679390810138) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3309935))) (node (node (node (lf 1252047979033067543) (lf 918836583665713187) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 138001528610995) (lf 8855419052257054507084) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626341195859) (lf 945830695518486536) (lf 67626341195859) (lf 67626341195859)) (node (lf 69827243729007) (lf 891810589734125618) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 99517413531813) (lf 8855148809891132719132) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515697) (lf 11946696754) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 108864805060676) (lf 1827033) (lf 1827033)) (lf 3195163)) (node (node (lf 11142328850567662002214) (lf 9371873817837565493278) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7315497029) (lf 141298250874916) (lf 7315497029) (lf 7315497029)) (node (lf 69826572574799) (lf 9076680872263355498518) (lf 69826572574799) (lf 69826572574799)) (lf 3227975)) (node (node (lf 9002857885867424759972) (lf 9371927869829187059758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711230532) (lf 141303216980072) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775308983) (lf 130849266532378) (lf 136905775308983) (lf 136905775308983)) (lf 3449251)))) (node (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617327796375) (lf 9298122883533751631926) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 90169080578056) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410180837560) (lf 9002758795676143108132) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7969822190145161576584) (lf 1135026961187029027) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685058205) (lf 9372081009808703979598) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 135249997512726) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 1071964470836527172) (lf 1056881) (lf 1056881))) (node (node (lf 1384489) (lf 7600896313666168111132) (lf 1384489) (lf 1384489)) (node (lf 116561924391109) (lf 17248927854) (lf 116561924391109) (lf 116561924391109)) (node (lf 16443547845) (lf 137453047332946) (lf 16443547845) (lf 16443547845)) (lf 3375401)) (node (node (lf 11879702697) (lf 7600959370658021179432) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491847) (lf 1157560355305472038) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129722695761) (lf 882795691481792538) (lf 62129722695761) (lf 62129722695761)) (lf 3539285))) (node (node (node (lf 148439304486928) (lf 810734797835231262) (lf 148439304486928) (lf 148439304486928)) (node (lf 8120639543) (lf 9371909862027747311674) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 738665108095582216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138004481663163) (lf 7748524313849688014884) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 34636696870935) (lf 8043618164838932889616) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341855) (lf 9372081028500401651824) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 107763145932836) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 9076870049835984470086) (lf 3350935) (lf 3350935))) (node (node (lf 101716168319113) (lf 9371927859933582409756) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 1157554856673509398) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056427) (lf 801723200399687702) (lf 2056427) (lf 2056427)) (lf 3391797)) (node (node (lf 102266796671155) (lf 9371927866530652176424) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448525) (lf 1157555959272161348) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768820) (lf 1098969576328445978) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3260771))) (node (node (node (lf 12080873624) (lf 1135001672419213347) (lf 12080873624) (lf 12080873624)) (node (lf 16711622809) (lf 8855419050058031251528) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 7231925392399170682888) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792886373586534460) (lf 7748515307749944885286) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319069) (lf 6198817663272125448220) (lf 1319069) (lf 1319069)) (node (lf 499761) (lf 1062938031873163272) (lf 499761) (lf 499761)) (node (lf 17114587343) (lf 134151559610406) (lf 17114587343) (lf 17114587343)) (node (lf 3522833) (lf 1108015258624950376) (lf 3522833) (lf 3522833))) (node (node (lf 1351112876781576228) (lf 7822257243650597011486) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 936859236700815496) (lf 141301337702426) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104396091565) (lf 8781388851895389683734) (lf 139104396091565) (lf 139104396091565)) (lf 3473729)) (node (node (lf 12416622771) (lf 9371783754641110941742) (lf 12416622771) (lf 12416622771)) (node (lf 120410953392339) (lf 115459526295634) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041811574325428) (lf 108858631045146) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 3506545))) (node (node (node (lf 118209782161559) (lf 927853678659469347) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 9372026965513663807564) (lf 1548349) (lf 1548349)) (node (lf 6107586587) (lf 1107960283043528712) (lf 6107586587) (lf 6107586587)) (node (lf 115457138711704186634747966) (lf 8707809056576439468082) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 98967590600869) (lf 6862945485923151052828) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105521) (lf 17248583748) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 130855037943876) (lf 1810649) (lf 1810649)) (lf 3326235)) (node (node (lf 12819226791) (lf 9150566932148176764958) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629957) (lf 1157560355171254308) (lf 130306960629957) (lf 130306960629957)) (node (lf 1648386740367253582) (lf 9002902903167637831702) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3490121)) (node (node (lf 30239992635415) (lf 9371765743541136310324) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804051) (lf 141304022384744) (lf 14832804051) (lf 14832804051)) (node (lf 1144050661371592886) (lf 1071986461069115418) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3187075)))) (node (node (node (node (lf 110512261177481) (lf 783705503086960656) (lf 110512261177481) (lf 110512261177481)) (node (lf 135802505322663) (lf 9372080996614564446262) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 108860778528776) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727731871803) (lf 7748434241857140441124) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738740763) (lf 1135043453861691427) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 9371927891819419615318) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 11945787418) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 9076870048736472842308) (lf 2105585) (lf 2105585))) (node (node (lf 57727112241161) (lf 8855274910680699322396) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 17248993398) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 16509747304) (lf 66528037642313) (lf 66528037642313)) (lf 3522857)) (node (node (lf 11879686289) (lf 9150503887250951602216) (lf 11879686289) (lf 11879686289)) (node (lf 130856783577295) (lf 97867340251186) (lf 130856783577295) (lf 130856783577295)) (node (lf 132507192107185) (lf 1062939679260966938) (lf 132507192107185) (lf 132507192107185)) (lf 3342681))) (node (node (node (lf 5435957257) (lf 963857187447529502) (lf 5435957257) (lf 5435957257)) (node (lf 3825541145) (lf 9371927876426256826426) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061472918) (lf 891787497707880456) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034554964132026) (lf 8707809048879858073636) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52231030431771) (lf 9372080975723843518480) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325179) (lf 141303619682337) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 129753378816036) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 1062964968028962898) (lf 3514795) (lf 3514795))) (node (node (lf 828759099802173576) (lf 6862963501421172195358) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 57729259970569) (lf 1157559254720086038) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 82470351618070) (lf 62129722466349) (lf 62129722466349)) (lf 3408183)) (node (node (lf 12483739827) (lf 9372062974519473537064) (lf 12483739827) (lf 12483739827)) (node (lf 14027432137) (lf 945864784204152902) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 891810587452260378) (lf 139104933028021) (lf 139104933028021)) (lf 3211625))) (node (node (node (lf 116560313417880) (lf 1080959575597105187) (lf 116560313417880) (lf 116560313417880)) (node (lf 67624059232283) (lf 9298276015816687157320) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885013) (lf 9224173752363426136072) (lf 16711885013) (lf 16711885013)) (node (lf 139105067180221) (lf 9224317884044176670758) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 319523) (lf 6715326497336932417564) (lf 319523) (lf 319523)) (node (lf 1564857) (lf 10805755926) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 108863597101106) (lf 778329) (lf 778329)) (node (lf 3293463) (lf 1126035154961088616) (lf 3293463) (lf 3293463))) (node (node (lf 15906250925) (lf 9150422816960100646942) (lf 15906250925) (lf 15906250925)) (node (lf 6107553869) (lf 141303619682330) (lf 6107553869) (lf 6107553869)) (node (lf 139104127393965) (lf 7748434234160559046678) (lf 139104127393965) (lf 139104127393965)) (lf 3178821)) (node (node (lf 134702859460787) (lf 8043708253324154880046) (lf 134702859460787) (lf 134702859460787)) (node (lf 14631485651) (lf 1071972170840522834) (lf 14631485651) (lf 14631485651)) (node (lf 66528440148023) (lf 1107994367903711258) (lf 66528440148023) (lf 66528440148023)) (lf 3342709))) (node (node (node (lf 963870386419859607) (lf 1135019264605519907) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107771) (lf 8043744299713359953998) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 9224479997138087886856) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889967) (lf 1125997771565629490) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 125356406571173) (lf 8043555121041219354652) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412161093) (lf 14093533217) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 115462009143366) (lf 1777873) (lf 1777873)) (lf 3490077)) (node (node (lf 1071961176731410598) (lf 9372080983420424912926) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 129757137731789) (lf 1157562554194542628) (lf 129757137731789) (lf 129757137731789)) (node (lf 140203907735727) (lf 9076743922658138800150) (lf 140203907735727) (lf 140203907735727)) (lf 3260747)) (node (node (lf 93694038668630720082395158) (lf 8855364995867386429492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368581) (lf 1157560360003092588) (lf 14564368581) (lf 14564368581)) (node (lf 66528440393833) (lf 1108016358136594458) (lf 66528440393833) (lf 66528440393833)) (lf 3309947)))) (node (node (node (node (lf 109962438246537) (lf 1134986279256350736) (lf 109962438246537) (lf 109962438246537)) (node (lf 9076653869361651925142) (lf 7896134307331279798330) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 130851011411976) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702428837122097210) (lf 9076599815166644076580) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1270064576834289691) (lf 6862891436130552741904) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341807) (lf 9372081014206750490710) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 851994) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 8781596043866528170054) (lf 3219847) (lf 3219847))) (node (node (lf 89464347826477860678582280) (lf 8043681221830785957916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 179226167328839) (lf 1157516373765963798) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621361844068098088) (lf 137454792163436) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359023)) (node (node (lf 16174686353) (lf 8855364989270316662824) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 1157559256599134258) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731607728) (lf 1125990074983677978) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3440993))) (node (node (node (lf 96767761850504) (lf 1134993975837745182) (lf 96767761850504) (lf 96767761850504)) (node (lf 12416639145) (lf 9298276008120105762874) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 1071931485487054856) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084845) (lf 1125990074984235044) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 122058542678175) (lf 6862900447727854010392) (lf 122058542678175) (lf 122058542678175)) (node (lf 12819226783) (lf 17248092168) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 137449960325156) (lf 8523603999) (lf 8523603999)) (node (lf 3293449) (lf 8781713144053909782610) (lf 3293449) (lf 3293449))) (node (node (lf 1532077) (lf 7600842271570151194654) (lf 1532077) (lf 1532077)) (node (lf 119310502125765) (lf 90162369667098) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639371844329504812) (lf 1107967979624284182) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3359035)) (node (node (lf 64325524299827) (lf 9371864818334892130348) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027399313) (lf 1062958374515998790) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461525) (lf 1071954575231434778) (lf 139104664461525) (lf 139104664461525)) (lf 3244397))) (node (node (node (lf 47832447000599) (lf 981883680853491747) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751533025091634) (lf 8855392030659290234956) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711884953) (lf 8781541966586139164680) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345000124) (lf 882803390479368242) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773132750418941878306) (lf 7600770212876601507868) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1548473) (lf 2105370) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 130853829984306) (lf 729121) (lf 729121)) (lf 3424537)) (node (node (lf 130304812884133) (lf 8043681222930297585694) (lf 130304812884133) (lf 130304812884133)) (node (lf 22146662476) (lf 747687706754334756) (lf 22146662476) (lf 22146662476)) (node (lf 9298240007368015970476) (lf 882787997316579350) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3293509)) (node (node (lf 12416622757) (lf 8043744282121173909550) (lf 12416622757) (lf 12416622757)) (node (lf 64327135158341) (lf 1108000967859552338) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684412239320891446) (lf 1071972167417741338) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3309943))) (node (node (node (lf 10330573028833030774806) (lf 1080977167783411747) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094009373) (lf 9371909873022863589454) (lf 4094009373) (lf 4094009373)) (node (lf 137453853442267) (lf 97866601611286) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445881521099734106302) (lf 891820485338775620) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1324087979945549858) (lf 8855220867485170778140) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1459212463857270853) (lf 852001) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1712289) (lf 134153707094086) (lf 1712289) (lf 1712289)) (lf 3309861)) (node (node (lf 7583703087) (lf 7379517376979811090472) (lf 7583703087) (lf 7583703087)) (node (lf 663631) (lf 882796797234806822) (lf 663631) (lf 663631)) (node (lf 140203773255855) (lf 1125982378402840598) (lf 140203773255855) (lf 140203773255855)) (lf 3162451)) (node (node (lf 101717107957911) (lf 9297996782744185028662) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1157560360137310318) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 1126035154961088538) (lf 66528306077785) (lf 66528306077785)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p30431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c0b049ef9e0e1d8a4c0c6910d2a28543498a170d2e13f427982eb05ca14a44c090210a1614342848be90b4e27bc0f381b7027e0dcc2af502983160eb42ca502784fa193a812c7e320471ff43fd50218a52141a072c2ff00121d8438080e4a03f1bfc80ec7990ebd405e23083ff07ad26062948981140314242834981a02e1a4434a8a150d261a5c509851913020bac2948a010ab63f143488695142a1a4c50b89ef2037169c5894a01a02e1a4434b8a130d2a285428b8a010a32260427e84f909e60bc417582e50a1614341aa81e7003202a402750178d221a5c5098695142a14644c0852905de0bac0db90170a1a04c480cc1450219405e34b8693027e156a80ac10d028a06da372c6b90dc9404e0f285c8a023025430b8b5aa01f0c043abc5030eae1fbc3d4500d85ca0b7434d826ca0172f341c08c029e33144478c478580061e143e286a48d771fbc35d4f3f9eb60402386c70d1e7e0c72804c4230651156634b86930a521562803c4a10151401615a80be91f3401413b827311f1401647a82811235400e3f2874c9fdb3fb4052500185ba13ac05f4fe589c63f941f34fff819e0a2415882f29ffb0f4c23d4ffb8a2603d22d0c697077a1682577caeb15de0bca7fcc30709460dca7fbc6970b413fd629685829fe71d2c169495d8b1a15c249ec95d0052009c49e495d92ba00944e84fe19fc20b4a7f8c0e702713fbe35c87a68fcb1acc3f24fed89c61bc43fe879c87c7121c1f14feb8ffa1c621f1c4af07c53f5e14e8fd69fd3189c23f4fe7819e12ac05443e388760f1c27183e31fcb1e743c5c7fd0f151e8e35b87a309c53f8e27383929fc31d24402c80710093f7e37386d18fe21b427eec46f1c793f5e1388229034a0b4c7eb81c49fb71ff43974fd985a63f5e39787fd0e953f5615882b302193f4e04f87830dd31f6c3744fd187f6079a7e7c267041206da7e6c51301ed2b8e5718ae105e52dce5b98b7705e53f2e0688faf09f20bca7e4c0a503961bcc3f387309f8f14bc2834fc581ce3f0e14681e69f830a340ca82f29f7f143428983708173033405c4fbd860e0d527ddc5270a0d3ee60ef812501e93ede0ec81b49f6b11647d74fb383b2013a7d8c0d108ba023a7d7c0d1011d3eb606682b501711b0e36187f10ee53eae3ba87829f531e643fb4fa78a5a141a7d2c0310e0e3e8e3ed86c49f4319dc2f9473f900e1cfa33ac689097a19d27cfc6890ce93e76345849905a602943a58f9b8ffa1bc27ccc68f0b263e5e16987cb0f9a1d3a7cac3f307a91a9e04f86eb0d4e1ddc1b04f938f063e463ed87f29f1f14442834f8d900e1e423dec7ef0f793e2e0f280f69f133d6c07e469f8d3e3e1e3d585029f0b1c2436ac7c50da92d2634b86930d222a3c2b48a8a930f13f417882ef0085260e34b86951312260c28b89868d371a4c348869b0a563da45a44f799ef20c6a7c1c7990ed53c8e79183608d431a840014f8186f63c5a355c0030d531aac35446af8d5e1c327bfc70d1e870c7c79fc6af0ed92d2634d852b01f21a4c34884f309d62d243188f4508f52d2634d852b01f21a5c349869109e613ac17882eb05ba08742c085830c6218cc1bd816308c2094405f8f431e7e2d2423d8f7d16463d56056809f00621b9c3f886c29e870b7407c82eb043a2e8434d852b0d261a4431982510d2e160c0b18f431eaa13ac16e82f1017e1a6c29586930d2218c434b858109e611ec7bec4fd09d60e4c211807a9ef70e0c78b4f4381ae3d0c0804f3f81ae07c479f8f389ef31dac3cc870a9eef14ac2834f7589e613ac23d4f7388063dc618f8f6f879a3c463b287f10f011dd63ed87748d371a4c348852f1e2218c234cc7570d361a640014f6d8012039279cc0d71e713dae27583968e031abc3804f6984d618ca7b3cf070efd3d7634b86931eb93bee0018efb01c93c4627984eb1e2211ea7b2c56d0ad2282a7a5c0d71e951e1e3cc87868f5f1ebc2814f638b563d8628183cb0f5f1ebc7afc7c50f093d760ad855a9eb7140c38287f10f553d661e681ab1eaf1e1c3cc872a9e9705940804f1188c214bc07c80d70d261a44319825104d63d147a58f111e063c9c7aac1f11e753d4e08980fe9e233c441b08f4f1ea32ffc1c08bca9e9f035c0f88f278a063c9c0d54f4b973a035c7a54f4d86f60ca27a5c4611e933c3c7a3c38706c13d1634a869105d60b742f585ed084a086a7a1c7050d3e1c9c0d54f41827e03da79fc1011e7b3ba439341a7834e1c9c34f870501fd3cee0f78b389e7307c40d54f378f5e140a79ac7ef0df13cce7988f270a053cc60e081a89e5f0fcc02a4f2d9dd61dd2795c6950d260fd42e34f2983523c9e3d787298f8a1ca2792c35f1e47000c3ba8f218fb61a8278fc3f3062927ae2ec89ea9e3b176478dc5d715193c6634a869303b6172278bcf0f06c13c563cc87789e273c3c1af4f1181ae3c3e35187749e1b0d8418f8f0b9dea1dca784c7711e0f1fbc3ab4f058d2a1a4421085ea9e0713f42758423072e0ca2780c1dd0b913bfe0718efd80063bee37c87ef0d313be6281831f1def1eac77ac7f10ec91a8e3518ef38f5a140a778ca870ad22a02777c5eb042610c2776c42307ad3bae3ed87ac9dd31fc43824ee78d2e1a440b885829dcb035c0804ee381b2069a770c3a90312146c2c94edf85de0bac08181309dbb13f427c83210695) (ReplayFast.packedGroup 6 0xa0c24c83e50b4a2a443178ff914aa00440e543e5962613f4279837306ee142c29886910d2a1a5c55682ef05ba0b94175803500b2028c7e588cb047611243498aaf0506126434384f909d6168c829864f0ff61ac43f186010ba210cc54c840715f9028e34986910d2e2abc14184990d2a2ab400583e5152218bc05188cb089221e20e5c0c70e95028e31786930d221a5c55782830932031c34a8aad0d0e13f427982ef05ca1cf402589f901461bcc37b86b30d6e1cc440081cb0c9e036c2988161087918be01a80590d2e1a4427984eb05e20b7405e89750122024c51e8aa508fe11ec31786f111961cf47958b1287cb00d402c86930d221a5c557828309321a54556868709e613ac17882dd0b4a11043c680bd12ea024c552847f08f618441e2864b0ffe1acc1f2478d8d221a5434b8aad08821a4c55785a50506126406384fd09e6028c37986b30f1a0f9c17a83730ab22c4a43cc0c704761d2e041902f01451cbe0d6826c87cb1e341f246f18d221a5c16e84eb006a016417880bd12ea1a4c5578695155a1a1c27c84f3089208ec02e805b153226041e7843308fa174430885070de2168c2d383fd13f2144c0d6872e8de30a0c24c864b204a180201ac6910d2e1a4c55780350d621bc411746dd8a260c4a21ec377138a03920e5c5a7046a072a117c283093200de06380a4806b1a4434b80c70d2a2ab436e80351196112411d807e806b1a4434b803513f21a5434980370e7a012c59b8559209a143c2e340378d221a5c27e82f105de00dc45a8085008d00de34886950d2e2ab443c8a99087a1e743498aaf0932031c343874b045e2604035808512ea12ec2718037157d1d2e3f186910d2e00d44fc8695155a21e454c843d13861d2c3498aaf0506031c34382d30e7a18042eb898100d625d415582a113d2051451e49c38d2e1a440c381831366270c042904090f31a4434b803513f21d2c3498aaf0506031c34a8aad0d0e13f417882ef00da01bc4ba8981045e0a9c1698085008e22d40c38183136641044e140358d221a5c27e82f105de010c45a86910d2e1a545568879088a295421e8a990dba416446582350e961a4c5578283018e1a1c56c806d00de25d44c082a705a6061c01a89b300322afa43cc6910d2a1a5c55682350d262abc2d386870fc6181436e905911961a4434a8697155a08d43498aaf0b4e0a0c24c82ef05d62b6443c808501b62afc09c81191365416611a80c7089201fa82bc6950d2208442f650558dc21c4e3e68712a07b032481e50538d2a1a4c1f885c68e331ac438c814ea0a30b4c040874d0dbf1f9c36f504f8e9a0b4a7fac6970d223fd2801d00305a51b2606486c89e5713f427985591e56142428783708e7b1a4c3488697155e1a5455685a50b4e2a4402589f88d731ae439e4735900e1cd2826c4fd09e60dca825c7a50dc541265de838117cd411e0378faea08b0a0c05250278b4e409a821c5290ab53cee35b80c90dc6020a4c9c6970d22264c28b8f3a93271a5c348899314a9410617782eb1fe1232628c88c8a07f138c365c6df0fce1e7a35ac6b50d9540f6041902f014940b639387d98fe21f62815c2f1200201d22acc55901ca2c2c4e2902b205940ee12d8f2696c7035406c8b62a0731d5c181503589fa0bc4177804300391a963528002a0672cbc5cd82eb05ba087c5fb81f3130140ae34a86932055069e06b81a6a063021403c4eff81aa002477f502b83ca404e28885c894272f045ea840317ed271634b86930d22284c4e28aae9e031a543498f009fa3035477f4fc997362fdc17582dd20253cee28e89b29def144407a4a7586ce2eca4c9c519132529ce21885ea94df1a5434986911562175c54f49c58a6e2712509c6970d22284a522cba11e762e3a509c5330a72270a4fac3fb142526fe10c85ee8e5f0bac1728fd081cb1cbc07286910d2629d434b8a6f05de0b940b0902a8d9f1ae4367499b82222e1a464c00f159922ce77b850290f3031c7e4472f81b61a543488a730d2e29bc43c85170a3229144cd9031116640cc06589bf01ce03a44fa86950d2229cc11a869314ea09f434b8a6f0a32266c28b8a4501ca072c39786b10dba40d40058019119240de2248082a06b13f427c82ef05d60d5409b831507f62fd42c68bfd1dcf14b477349bfa0661a4434b8a6f01ca1a4c53a89bf0a6a2fd47c5c5111f1540ce348869514e61a5c53788790a32266c072869314ea169c4fa80e7205740ac4df503189fa0bc41778017008d406e0f8869b1811404e5c4821d1e5307c44c0487981ca1a543488a730d2629d434b8a6f17ca14d44df88790a2203b45f485a713e921e607286910d2629d45f288790d2a29cc8098be90b4e18fc5f7852f0d261a44319825104d6140c7948b98a0271a4c34a90129e5b1ea42814a618a063cb41ae40e581ca1566284855881cb406c0dc86930d2e157c0a6869110f21a545398a7514de13f427c84f31626169453090310ab2142c1fe8b050bee145c522834b1e0a2ecc0728b6ea0631a4c34b815b0abd406e34986910d2a29cc53a89f520361a5434985090b9140be37887fd0db9158e35a87ca8abf158c282855ea05b0bbc1728160a05714d45854a138a1e0c52503c30706e12606348902b140e1a4434b8a130d26285c2998981161540ae4c084fd09e60dda364c03b0d921acc36f8082942b)) (q (ReplayFast.packedGroup 6 0x18640e5491d96aa11cc601490181ae3e22476c02700522502466c6970d22259c4b28569127d232e34986190c262d24512814513b9232634b86930d222a045428a870ad218544eb8145144122de28b8a82916329a453385351379226e4e88a4d0ad229223f4c93d11611b16056803100063c8436247c7818e08dc04147a98022060c36445bf8b7e141a3d2c19700851e462b8835d1e2a1f1a3afc4c50d090d464e489eb13c1082e10581b7056a01ca022c3c1033e01121a7c34f09ee0d423a5c3b7093a14022c9c68f0b251c561df80428df305fc2c846e38b86129432f46cb8d2609242db860a8bf30a0c32644458a160c421d4c4e509d20dda19dc44f09920ec428042f78a4a16220c4c2f7074a0daa052c0cb092e029208fc0c704fe0292047c3f507a901b611d844909c61b2c03f405d8e1a03fa00bc30f0626142c1bb4015938600543f486930d221a54558803505e213ac17782eb05ba017428c89b90272005c00c88b7119a01b40608977004a009c4f68a8f1dbe0c843a5406d802a0bbc17581390fd21a443498017116e006417884eb05ba1e4476f891d064240aa02ec9c3002a1a4c34882f109f20bbc1758b6700ba23344808acd011e04e4036899b1371017634986910d2a2ac4224805c80db0054036843d17d21a4c348869515620bbc1759057041e2fac08585f902720174476406d887a2fa45b386930d220bac17281e7173207044fd405d80da002c465805c80db005434986910d2a2ac401a82f109fa0bbc17580450272232202ec6930d221a54558823b002a2d9c55a832b0fd2226c01a8687159a020c0c483410dc62ea43d280090e2a1f3c2ca85930aca0ea428180f90f621ea408f87990fde1d7c37c83010a6e038200ac6930d221a54558803513660174349869105de005434a8ab1006a0bac09b833a80bb0bc43f484eb05ba01b419080bf0d261a4402e84fd05de0bc400a8045116e1a54558803512ee01ec01289ed02060cee4dc8519160901b63f4833b00ba1a4434984fd05de0bc400a8045116e2a3c194806d004e25da19dc6930d22017419d84fd05de0bc400a8045116e1fa427582dd119a00440078a5b137211148158321123a040c3c8c0bf00e51116348869309fa0bbc1788015008a22dc19d800f13720bac09b405d86761a4434984fd05de0bc400a8045116e032c3f4831709f213ac17582dd011e030446689770022296c02e8321004e2a3a02ec6930d221a545588449047610f454f805d09762cdc03f86db100e1e4420685f716550cee00a87e90d261a4434a8ab105e213e41758445011e2334224823b06751f2e7ad80fe8f671ecc2814445887a2b4c34986910d2a2ac401a82ef05d62b3428c85f713722b5409b842d137d0cee01a86910d2613f417782f1002a011445b83ad03161b22090c5290e2d005606d86930d221a54558803500160cec0c48445002e00544dc88cd0a3208e409080c90892415404144458676232c0c4800b0d261a4434a8ab1006a22dc222851913720064466823b0edf112436447178a1a3d72222c6910d2622dc065833b1196062400580db0d2a2ac401a8687088a15942c987cb0fa21f343aa86e10e2e04844dc8019119a08ec81b412184720482222c6930d220bc427582dd0752049c00d808512610ea65f386930d220bbc16e892f170d0cee00587e9062e1a4c3488695156200d434382ef05ba296c1d48517088a0cec3b787a50f9e261c45b801f0316049c2c98b870aca24be0b2892e8fd313f43f484f906a6270a4e2c52d072616024e1c6910d261a5455880351367296c28b8b048fd31a4c3488695156200d400587e90a2e146452d89b90312006400b88cd116e08ec224898d875a1b22465c6930d2200d417884fd05de26323f4c8cb031200d434986910d0e0bc427e82ef177a270c3f48593131b0eb402188b68fd3002c34986910f961f343f488cd120302144c647e98dc21fa455a8bbd0d261a4434a8ab10d0e13e4275823b0892180c04085d1081201644804189806a1a4c3488189031626e400b88b691971a4c348898d1366232a4e1c6930d2213f4275856507120e6454749b380fa40d24c6c6930d2213ac16e82f1126303044bb8b2b015a2d42497c17713d924763498691151e00a44f646cd8f4a1b32480c437153d232645b88c9137123b600c88cc9197021446648b587f60c4a3a5ca170bde1d2a3c6c499208a1e343274879884601d23fdc34106211f8e28790528e971a4c3488a6f0e962a7a3c6c8010def1e9437b474b80be2ce235bc6b7125e247404b88ec8d6f1adc4ad8093146d1566349869109e613ac23f85270c6510f621e84fd09e61d2c1bb85588e971a5c349850920851cf67cb85948e630d0400f46f1806a1a543488a410a32263235bc095012225ca21ec143087a1ace28785068d63096c7ac462f806a1a442c6856b16a62fec2398a86887b13f427983730ab10f9634889010d261a444f689e72022273a0e5c09516b5028e5c38beb03e22e6201ac6970d2213cc17882e5006a02a449840478682007201ac6930d221a5c5578695155a13f417882ef05d60b9416e803500b2028c0238fcb116a232c0e580e5157e003c4d985591626169c4fc90410abe271458541cb8d221a5434b8aad05de0b7417282eb006a01640518fcb119608ec22484fd05e2011c45a8693155e) (ReplayFast.packedGroup 6 0x11fc27e839109f21a5434885eb0bda084c21880f90d260bbc17589870b921f8c78c81ad069604c43178b51209211cc4b2462f8c5e264c2b38982930f0e045a7862f16922f9431f8be88c5f13cc275847f0d2e2d3c5a4862f0ad2184c540435182921a5434885eb09d617b428384f30a5e11fc4e283ff03d2035c5e28be7123a0d44542869f01ae1d94382831d0a3603fa4b2c6930d22266a1a8c52917e61a5c34a8693028206b42e48bfd0c7e3c4c4e085371545052607c89c50d2e13f427984eb05d60b7434d8149043a40342838529072211fc0518c03174630245f78bfb201607c42c68a0a814713f4275839101f20b74175821d1372028c1a889bd0b1a00d454286671ea2291a49fc0f9138a1a6c4f182dd05d6087427e84eb072224fc5d18c0917de301c80581f10bee283456c493f938a03e416e80d705de140c3d587f10eca05dc4e280f905ba0bac10e900d09e61a6c275847f13720d4427e839113c6275c5548a4a86a32e740f88bfe82931a6c1a889c50d2e13f427c84f309d6141c294839108fe0f5c21b8149036e07a4038893f16b6300c5f78bfb201616345118a81012e259249fc52901ae27fc279869b09d611fc27e89c50722277c06b8a0f13ae199c49f89dd1366261a507c91d1ef505260a4850693af13cc34d84eb08fe13f41c88b591552059423989d686a32714283852f0a52277c27984eb08f213e421780f905d60b745298351142208748068a0f13722a14051858d1379277e5e28bcb177a2f3456f89c38cce00d21a8c4f309d6141c29784790a5213e421789c514a628441a887f3150a2b34557858d14250d4628389c501f214bc5298a1109fa13ac1c884f308f214a427c842f01ae1a543498251028e270c1a881ad0b92277c2018a130f5a2f724efcab513be23fc53f43519e0213ac279847d09f210bc4e2869509fa0e445298a1113860d4455f904911fe2a545fe85f71525271634b869109fa13ac4e24be181b22f82512ca2503553bc67d28ee49ddf09447ac4be18382037a5a7c6950d2217b42f581e907fe29da363c7990d8d2ce6204831e966f0bbc17580eb02612c9e27e84f906160d2a592ceef0bd9295e34986911ed1283634a8691141a3c6c4c04a0d8ba617645064a518d2a1a4c52b861314a12b7e5e2858d17812a2656f8a7694971a543488f1d063d29262fb85de931f1a5c4c78a4b0a3a14645244a4b8d2e1a54544851b14952b7e2e98a0c95b30c7c2ef87690fbb1f143ee4ad581aa3db23fac7c50fe929fe34a869317fe2e2c5f38bfd17e617dc54d863f0d36300a53ec47b0c61287e34b86950d261a4450f8a7914fe29ec53e899d0a3218545f749fb93f629fa566ca9517fd2afe27584f308fa13e421786970d2a1a440b18ab5153e28445418a81150e174c2b48bfe956b271c5528c02931f1a5c34a898e953f2f3454f8c0895432a845c74ab1a0362e8a557cbbd17d6100c5e84aad81b22e62554c38707062f12552c4f309d611f45174aa19702100c5c24a9f88062f8a54cc4eb09fa0e646018bc5152a0e0c5174a95978a100c5ec4a9181b206aa547c7f10eca0c6a508c46d08e62d3a4d7c6950d2200d45548519135d26e64dc89b30d2626044dc861514212a1634b8693006a2a8c30a8a30948f1a5c34980350c262a2a45bc99316962f345e2869509fa13cc275847f072211cc5138567116e291a3d6c63f0a06187c7c887ac94ef3dfc7724a2f8d261a4453e8a7f0c2629da516cf791dc91fce34986910fe626cc5178613145929be5ec84051665296e3ed87c293871a5c3488bff17c20e0423689c294a7402c6048be316b6293e2378f72948b2d44520c47306c1270e77889d68fe71a4c34889c314551a8e31086a30fe528f65c98bcd20762d2a51cc0d91e4d289e34b8695149e2a8428e89a8944b3d0c39646a980061aa43854a1b81b240ea507c2dd05d608743498c0317162ffc5ce8bd901ae07c42018981141e18543098f5893c70b74175821d178a2f345e58b8113c62e4a4fcc6670fb61f0c2b949ed8a06000c35487b0936f26dc4fc8bca936f27b44db4a1781ae1eba504c5691511271e34b8691138e27524ffc1631e7d27ee50485d514f527e65dc8407164927b62018409164d27ae107807a93d317547ac499f933e2c7c52281f316f9260e4c986970d2a26c430a89831472147450d49b18d2e1a5434989b0936f2f842028b3893271a543488035132626dc28d8a5893cf18847c983cc93c7199c79449a78d2a1a4401a8a9d0a32269a4f0c5d51e4d277647f86970d22288c2b48a2693b70ffc77c49d9863e268600187650fe21a723d7c7af0799267e52281f103ea2c8a4c7c99f1342145c4c749b78d2a1a444c989b693a3199c2b943518d2a1a441a849cf8d2e1a544ed89d90a2e27424e6c4eb09f210dc34b8691180630245e6900b167a10244e3ca7f0ad229e21a8c351139a17542e989c6939b1a4434a83511302175c4f147c18fe21f024e4cc0517c21f8c5d949c3952a185454b49bf87fe0c7a4d8caab1362147452949bd97122fdc0f88b9a93731a4c4c089fd0c2627fa4d9c6190c2e00524cdc977150e1854542498791fe1a445a48615150d25de34986911442289c3098a24927f1a4400a89e70c2e273a498c56713c924be56f84731635072e0e588ff8ada15ac01a41cb8d2e0f942b389cd11fe))) (q (q (ReplayFast.packedGroup 6 0x13ac27e89c507320e0418f87650fe21eac38b898192ee2e8a38bc31f0eca1fc43d5871712ef03642814717863e1d943f887730f560d84523858d17361c5c5b18502919b040406086950d2217b40f489c50d3f300c5ce82f181b22aa47938f0f13660d82060c14902021a5434885eb084a028c4e282f109fa13ac17782dd20ae2e2c58f839902ee03041c488cd015a2d0a0a4c10101461a54349869109f213ac0a4869f0a5e26e431885ed0bd6094423081e907fe10c410c8b7d170a1ac606c8f588d3f040434a869109f213ac34f86b1086208642f6491d81b222261c48ef88d63040434f86b1138a1a4434a85ef043213ac27e8399029213cc23c8381111209444b28be3167a10144bb89c68d631a7c4e281010292300c5ec86b107fe2aa445bc46d1ee11ac65ce8bd901b2300c34a86910bde07a410c86b114de26cc3d7469f938a04040a480a305ca0b745c5869f172122260f4888917c62e8c59e80d9080a2892444c1e914721a4c3488b95164610147b8831f0eca1fc43d58503110e184c44446b194722e720a4c6950d2213e42758b248203040405189c50d261a4427e84f909d60e4445b891d02921ac41c089870a5e141c318863308c209444c0898f086e0f3c80c806f05e20b948038050931f1dac0f483d3164e263c51c8b98931f1dac34b8695131e172408189c7139e174c504498797460364787836108c2276c1eb49819742036478b46b1820213f44e284eb0722028c45b891d07021ac4348852f0d2613cc53e46b189f213ac21786970d2a30245f78a9f0ed629ec4e38a790a32040c4ce41498146040445b84fd138a13ac1c884f9127e3024358900b029206dc1078437167a273420489d512ef040c50f46b182021ac449fc52f14ad247608089c50d261a44601852f14ae2e7406c863108c23dea45bc9c50d261a445c58b91070214bc52b8b7d01b21fce31884611e2d1dae50686950d2227ea2e4c6950d2200d45468517149904063b58611138a13f427984eb072204041c0847f12c9040608085c88e0b18847d487788203028c080876b09fa271427583910fe6184427c84f30e091fce34a869109fa13e45c38b8f0cce0e0401a8a8d0bee145c5c68a4d0fc60d2a3b5c76b138a2e7406c8bff0c221a5434884f309d60b9416e847f04da2d5448e825b146e2784519476b820227140518b8b0c2213e427984eb0e0b05240db820f086e1daa0a4c4f909e613ac23f83d7086e083c80c4101829204044c3469f84da25da0a4c10109f213ac21789c5173a2ffc56680d917b2184434a869109e613ac23c87f308da094454989e9152d0406080814909f213ac21789c505e213f41c8869f136e083c800807a8d3f13cc275861108f20e04517414989f213ac21780a305de0bac5c38b8f1542199c0a489a70bee04c478c8b8c820313e4275842f138a04045ff41498c221a54349869109e613ac54d8a9d0c2611f45494101938a184427984eb08f22a62051c0a31336052406b80a30d361a5434885ed03d217ac1ff89c518061a7c0804149814603e44e282eb05ba052410e869b18122ac44c08c030d2e1a5427e84eb07223d948058a8882931c1405181490a0a295c4e280d72016276c0a4850514ae13ac279876b88fe0f5a382c0a30292141452b86b1938a294a080c0d70eca1c1418f88ff02011a8e33386a286a3002418140a38c22035c34a869101460d442f681e9147a26f427c81490d2a1a4405183510bd613ac2f68213086227145de86110a0a03e406b84f305de0bac128847f16960f542398b27116e04c478c8717178e1eb45e04351977a27145e286110292141407c84fd09f20bbc1758bcb13be199c38b850b02620d2c4c940a38c2203e406b89c50d2a1a4405185ed0bd607a41ff83511e8a40344bb8bd9173a24743588b5486a313e40a486950d22028c2f584eb0bda084c21883ff138a13f41c8861109e611fc1ea8b270ed5028e3088149138a13cc275835108fe403449f8509014526f627e89c509d60e4430884f308fe2aa44b2435189fa271427583910c220524279847f06a20f541eb8b2707fe1dae55480f901ae0c7c3b2876b0fe21e643b9870b148a263c0878b3701fe18be0f481b286a32714279861109d611fc5088aa909f213ac21784fd138a0e443088aa5159a26f455741498292271434a86910c5e0d4429785ed0bd62f3460181e907fe402c4e0c16514ed266e34d8bcc86a318bc27e89c509d60e440a480f906a23d14279899b13722f8c23c8c0317de2d6c237900b137b1a5c34a8691150e2a0c54085190ad224024dcc6930d2218ca4cdc351201918be0a480f906a23d1406b89c50d2a1a4427984eb0c2211e43178bbd17722e4c236899b0a5217b42f58adf03d20ffc7778a84933718bc0a480f906a23d145dc846d177a27145e284f309d6184423c84fd07220bbc175899b12ca2a1456f85670e2e04c44d7499b86a21722317c351029203e47a2862f130f17244bbc4f309d6184423c84fd138a0e441c0896592ee26cc4b2462f82920d4407c8f45138a2f6423684f309d6184423c84fd0722172455489648b93184417282dd04d90d460a480d7138a1a5434885eb07fe141c2978351179a402c77c435189fa271427581490a0e0e44294852f0d2e13cc23f83510b922ef45a58adf08e62a0454288ff028e27922e4c4f309d6) (ReplayFast.packedGroup 6 0xd9c6614b8f837203d253ec1f101fe043c53e4b8b8fba1c2253eca7d01e92e1604280529703043c5acc1e901fd2d56201831c969f0ecc1924b4b9fc219ca5a4c77506bd2cde12281369667076c0d94b27939a1f32592c3c916470cac1ff832695bf0d9c1824acd8d42403c3ba87fc957f0f541e9840f15292ad61c68a4c95633bf40704aaf8c7218cc15e875e955318ec318828b0cc52a962528aa38522198a550c2430c152a661ea83d3061e11dc54c47ef87061fba112c363061d088611282d704411fbe3f7831a953f025c0184a9d822e03fa54dc3ef07a91ff619587fc9533113c21b4a97877a11541a54a9588ea11dc2804a938c72198c16a8684951b1ef47964a8987e20f4a541c3c90f061dfc3ba8f0706ba267417f4a7f87063e0c18f4a7d83723b8a186c32b061929ee7d583ca94f33e0c18e4a778cca1782539c52b0d6529be2c68520938b11bc4e24a5783e6287a529c3410625293619e832494970e0418f4a47800a1aaa522c1f51dc922ce459831c947b0d8c51bc3d9062928be1b38a60944b3d7c3e64a23810a008250fc1c11dc5284e2ef851d01fd283e196831c941b0cc418e4a0b824e03ba504c5f70b611fc63f8850293ff0c744fdcf11079127a600386aa93cb08fc10f49e388be014a4f0c1e101ed277e0b6812302112776195831c93b7100c2038d4893af0ecc4eb47fd8ffa0c924ebc19d1fed275608c800501c1273e0f4810c939b0ffc7a649c788de0c94193837b07fe27161b089bd9f561f324dcc17f209d26de2308638934f0f247ab8ee2933b0cac1bd83249337083c0db498f9f0e261e3ec85de930314ac7c7497787be0f2248ec08500a122de3d1880e900f07cc52447fd86f60d723f8c78707911fbe1ae832b06c60c423f3c69d1dea0c723edc5ab03511f561ae8f0905fd1f4e548872d0ef51d163a284e28f9b11bc1e647c787060c7a3e2c5910ac61e6a3dfc5e1079a1994230863a8f6f035477d41cb88c2072a3d4c0c71fd90eae1d587a880db0324036478d818e1e323dac0c71f39030630880c08f33110c3e346f98d1e1be20c4c48f031117e634585f88eab1a348134747848a3f02302c68d0c09180e34686028ce31a2433846738d1219ca337c6890cdd180634686008c931a2c32440e181aa0382071c0d501c5037e06a80de8077032c01d45958d1e1652041c0c9010501fe064807e81030324040464b8d16192a327c68b0c9d191e34586468c9b1a2c32645918d1e16423a2c7550e891c763aa871c80071d1c001472d8e8e1cb2377c7470ddd1b663a386d88d831d1c36046ed8f321bb236bc7990dad1afe3cc86be8efb1f343be47938fce1e4a39cc7e70e711d063fe87408f631f143ea46eb8f8a1baa3d3c7db0f7d1e863f887b68d7b1fc435e479f8fde1f4a3cec7ef0f69140e3d8850289c71e9c271479b8f42138a3cbc79f09c51d463ce84e28e9f1e6c271444b8f2e112a169c75105a51ab63a782d280071ab4001469d8d3a000a3e1c0d91e6106a606c81a881ff035c07f40fd81ae03f23afc6910ebd1b8e34986e28f4b034c3d2471581a61c523d5c68f20511de606790068ed703348024765848a3f12020c0d3008100fe069803e8087034c02140a9819e02a205ec0cd0179167e34b859e8b3b1a5c2ce459b8d2e166a2ccc6970b311d4e3478ee08cc71a4c331460f8d2a183a342c6910d09183634a860c8c171a5430546098d2a1822303c6950c0d02ee06680ba817f033405f46838d221a0a340c6910d0119fe348867e8cfb1a4433e46618d26198232fc6930cbd1976349865c808b034c022474d85263f9a388c2d30e9a1f9c38847498c7a18e238fc2d309c63fbc3a947178e920b4a34fc2d30eaa1d4a31bc0d71ea5172620188b68737140c77587c2872b0e6c2748394818313cc27582e505ba11fc060439186ce3c4a178c3f307a506ae403871e82931a4c348863080bb035c02e410181b207a40d540c184da2592051c0c102021a44297869314ae2e4c319825101b2028c5c08f2703d24062080c9c501822f340518b810d2a1a440809057172617b40f482f08203030427584fd138a0e645e28bcd02022f2c3338aa9177a1a5434884fd09f22a342e485f706961f8c5e3410181822ef44e2869709fa13cc2758399020214bc2948bcd15be11e45548a471501040605180c117021a5434884f909d604040a485ec82030e4406084eb09fa27141cc8101172613e45e5842f01b21a4c3488aa90ed6140c0f487b11e4e1e6412887790c6e11841b04391818227145dc8101172603645e685030f621e643bc8aa908da0d820a4c21914e5040606089c5178a028c5c084fd09d624fc82b8bcd1796199c1cc8bcd17721a4427984eb08f22aa42368a868183028c4e286950d2213f427581010bda17ac0f483ff018214bc294839102921a7c1c0831f0eca1fc439387730f561c5c5f78b9901b20d844d981aa8e2f26044bb8b9b06c21634523469f8202271405180c10a5e14a427e84eb0722052434a86910bda07a434f41498d2e13cc275905717162e1c5c88b890b1a0e04523847f150103060a481010d2a1a442f5842507fe271434980c1137218c412884610e2e23361c08f0c8e2f2ccc5aa8aa9015a0c7c04f87650fe21b9a060c1010d2a1a442f583ff0182233438b891d17311c5e08080c1119a1a5434885eb07fe)) (q (ReplayFast.packedGroup 6 0x1fca180c69710ea0d6201ac03509fa13cc09088ff06e2226405186a304722c3c34b86950a3a3d4418086670c262dbc53a80d506b1147601a84fd09e604841b8869709d63c1423c851d17522fbc1b3861314cd147627984eb1e0a11e434886950bd600d427e812106e21a5c4cc861306032ed44c48b77001229ac4ca87570a3a0c024ccc69715020c8451348ff91fe00d42878899014608e4587899916da03544d78c070fe71a4434985050fe526be34a86910cce184c30a8c050bd617b478283ff03d22f747ac8a1693332c3c11c86a31132143c47f89990c7e26bc5bb80d51de6296c4ae8163021205945c849af8d221a4c282863108c224fc5b18f1693331a5c17582e516ce2fa431f8bef127e2e640f3869b03822e1c79489f691ff143c44c86a304722c3c28286930d2216342998b6717d2035431f8bef0c6211841accf0f06b122661c38b0e90e30024180475790ea1d5a351c6a301450e6e1cd89d08d47048411c8b6901aa23fc5fb86a317f63cdc779872910e11a8e0908b0f04722da447f8bf709e613ac30886671332290c3518479135e2f92351c12116d223fc5fb80d514861a8c128866707a6297c0db81b503d217145fa889917c9297e09090331f923ca48044a438242290a4ccc12104722da406a8b0f11fe2664521c47316a526660908bf71e6e1f7433383ff0bc207a47af86a304a20f345ea8423036e40ca47fc0d502421a5434885eb1e0a0ffc5ea88ff1eca2fea4b2c3df060523fe2828aa690e31dd409085050d261a4427984eb0c6218cc2308251127e2e6c23d8bc7165e2f141b046879e6e19b63948ee2847308e41bec121161508e627e84f31f7e14442898b0f0a0a1a5c34a86930d2208e45f48ba906ce0394051837d17d6199c5f78631097a29b45358b9f0ba6259453144bd8d221a4c282863108c2159c1ac87751de624fc556437d8d221a542f583ff09fa13cc7df85131752144427c8f0507fa2f4447f88710fe108e611c82eb05de0b741b3851305ca2bba11cc58d006a13f42798fbf0a22144c34b86950d221a1c27c899914d6265443a82390a3a290c1a58bb3156e3b7c52f8441092219b460286010bd61fac76e8a5d097a0df43d1466d8472199c336853f050206047774edf97620f643ab82fe97671a5c43a869514d613e427985f7173e16941fe8f2d1e0a3c1c17f8bb2973f1a5c34a8a6b0b4a297a4ccc6970d2a1a4c53689990a3229c250bc6910d2a17ac1ff8b9f20ae285c5c64783a0ae1e0a5ffca17170d1e0e34886950bd60ffc1e687831ebe1e9c2a086950d2217b40f485eb07fe18fc30a86b1173e14445b18f3697b302b404f8fdf00d12e3e06b8f5b1e95279e33389e68f5f101c3d74b6192a2251c02f88be92b7184c4ad4a8f87ea0f4a546cbff1e0a2f624d9c383151d263e0f9898e93630bac16e8f050846087a4c9c127004126261b38bb493073e9c5fe49318656028c7d389308a3724c405141cb92022e220a4ca8d0a81048605189b306f604845c78ee702920d8c76f8f5d16c105260a48b0502420bbc1758b8f1dce04c44d8832b132614940e586970d2a1a4c2af8f9d02762c6c4c186150a36145c4c44edf81aa29825c7c4fd01463dac4d94b17822603f24d8c32b0d2a1a4c4d8851b0a2e26d24d9c14906560c924d6c12701e5052658281cb0d2a1a444d9852902422c4c0a489ad0bda3b7c3788b1a9627028c7828f74954f13cc275847b02912a1635787ba936726cc58d86910d26149c31884611f2e3e7449f836316c63c4a528c1e9147f06e40d94a3b821e2e3a4c5c5250a0d1bc64c586f0936729440e58529027a28ea378c6f1136626ba51dc6970d2613f4279855f0ab60c241b949ad828a072a4c5c6970d2a1a4c4d689b30c2628ec51f8519131526b63498a85154e14644d6861513092a9e34a8693154e18545194a5981b23bca528cb130c221a5434884f309d62c5c2fb8a5908fe29427e5c50b20412c4e58985092041203640685909f8b27ec18f4fc18bee176a5adc0ad00612cf659e86c516b53ea65878667162d3e760e586970d261a442af813b0c653cae3fa862092cb13e427983cf07f915660b280fc83973cac58786970d2614a4283850b09fa13cc1b9855f1e561a4427582e5027e02a43198559072e072c4b28b1a9f2f14342834f93a0461d427c4cb230a453db623683cc9ecb11b43d748998d2a1a442fb86670bba22643ee8f369ebb035c5304f5381ae3bca498c4fd09d60e5c19248ff97a20f7c5f443e583de28e20e5c69711fe072c49883e49ea32fbc3338bea9e9b1bec77480fe9e8b1e842914f438d5203fa547c35d151e1dca360c6c10ed920362b1880c9e7f049c0844f3b8dbe020a798cf3b05a53cae34b86910a4a160a794c4fd09d63b9c1cb4f278afe1a12790c2430c193c76054828f00a53c6e27784e708b2114c7fe4f09894e0a240544f01893611fa77ec2bf017d14fe2c68a8d0a7d3bee2fb851e9df317d42ef49cf82c6273a595c2b9043d2ca65958b2905e53bbe3258eeba0463fca770c40707910c161b3830506be0f6423083d4981307a40854c0383e203fa5f1c1f501fd2f361ec83d29797134405f4bc783e62a425e2c37b20112f0631e8b9c977b18ec319849f15452bf657e8af905e52ee62e1863897470f7c2d94ba183e23b8a5cec5f70b5d2e561b38cd49727) (ReplayFast.packedGroup 6 0x674084471181aa035c00782370e22046a4e1c52d0b1126c61e089af833e010a25ec44f0979267e1b08fab079926661218a010c1d265611f82869313035406c8cac80e30aec03884cd0179260e26380be927f0aec2688395072e02f41d88071064d24e61c386c386c21b0c01849378a5e18ea498c52d02e224c441f82bb017d24c626884d30b1124be1c38030850f065414382f29243049408448ff8a0a03da468c3210725232e06980d11195147606680d10a39232e093801a91930ba417182ed05b6035457180d915ce22c606780d11f6522667c583fc912f10147b84887819e034402844a98ab6157414884a90cbd21b61d985790326167a432cf830f7121662b0855b108b0ee42cf483f82e204323f9c50b07e60c5418983d307aa0d2426084bc8fc7133405d47cb80d20c7c36c876c8f0719dc2f5476b8b0616244eb81088eb73ba477a831d0bae03fa3abc2430c1d1d2e228860c8e8f11341e784328de30a3414382df05aa06d410f44df89b2137426f861505463bba351c42507a51a6e126860e8d2f0a741148ff28d2b3fac0a94693846a169c300469189960af42f486808a37045c2918a8501fd1406216832889fb13343b5445f88be183a27cc08d06920072279c49d09460f5200ac015157d13ae00a8a94897b00543a5433b802a0cea21ec0150e8d0dc600a8ffe8613005428042f3802a0bca177c0c112e10bae049891a85cb0024181901f01c50b7608780f484730abc33941cb9f0e1e845374121924225840488a1c802b072c00a8b1a81cb234449c8095126d028e1e7847a806b035c3e5401582422c2c05182391e0a0b94090803512620f1434b86950d2613f42798309002a272460282f506ce171c283837107b214b417f8a8d203a163443a8502802b0b9407282ef002903962c689c2802b00541848239024200d449886950d2613f42798bfd0fc6171c1b88baf07b20d9c17f80e50eb6184c5a440158612028c11c8f0505ca00d449886970d2a1a4c27582eb05ba0054333843d112621b444b85d30baa14644438865108a108c19082231102040c05e8859005620fa21ec0a3006a3e1c774843d06c60d9c25e8fa7175d12f601a87e30ff62ff45698ee71fea2e340b18479822e03f221ec503203a00d421e87e3130510f600a8121006a24c405186950d2613f4279837114e2174c2ea8fa714ca28145fe8baf136221c478c8b6a861318fc00a80a304723c147d482ef806a3e9a172c0a304723c1401a812117ca2fac1728be90c7e00543338fa717cd0b9605182391e0a2fac0908be5006a13f427987e306e22ea428383670a5a03943338be6847313cc30884eb08f204843488a1105ca08e41778bf30612035c06c889117122e6c333905717ed0c2609084fd09e60ddc01a8f131ec228dc18442ef82421a5c3488ee70a5a2e242c080d71f0108e609084fd09e60ddc34b869304720c241778f61111e14cc44542ef806a28da172c2ef05d60b9416e8afc86fb07bc7714359a03a0c0a0e5c0351f8d030651a8091125900d606084f30d221a4c282863109d611ec34d863304a2118434b80350b06058c2c0837b05d60b74773893f16262d0c05f821d1eaa3df458f40c1824213f4279837709d611fc0e580c116a62fec239823990e63c4a060c1cb09e613ac23f812109fa0ddc1ac837d018208e21bec1cb0879030609084fd09e60ddc0e580e50d22141434b80350b020dec349861301810d661be85110a26072c27984eb08fe048427e83770a0a1a5c34880350b0603a409d843d0de20d6221ec0351dce1a4428286970b020dec7ae8b9086fb072c27984eb08fe0b9409084fd06ee0bbc0b0837d125e08e634b86931161072e34885050d2e00d42c0837b125e0c241b0851305ba0b9417582ef15c6035478740c190ee298201ac43d0a3608e401a80c109f213f42898355161e13cc275847f024e03ac288810f1636072c1acc1210d262f945f48ba916a218fc1b3847314d1072e090869703962fd45d88b570b1a0d9c2398a668397072c184c37d06ce0c220e5c12101ca0d642c68569039510f601a851b018213e427e851306aa049c1a585050d261a4427984eb0c6218cc49f8b1304a2403423d8f0316fa267c51c40c18a3600d417582ef0272048427e84f309d6028c1a08515087a0e5c060893f08fe2c3c1c38b1b11962322060c0a3097a13f4275851b006a0bbc175813102720d041cb900906521414349869105ca0b745b189b1021a058c0a28633161e0e1c0608bb516e6002459e44bd8a360bac01a82ef0272006409884bd20ae028c27e84f909d60b741cb80bf065210cc28ec20f00e512f628d82eb006a0bbc09c80a3097a006409885050d2a1a4c34884fd09f213cc27582e505ba0e5c23d80bf065218c4136814b020617b40398432897b0b94177812102c10d6634b86950d2629b453585a713e50c2617782eb05ca0b74577430188de0f2a01ac6a3006a2c3c2c68b048473048427e84f306120dc201ac03511321a5c34984fd09d60e5c545403589fa13cc09088ff06e21a8c58780350b1a14cc0728239097a3d4211ccb0f0d4600d42c685350a6613f4279812111fe0dc407280a30a0a1a5434986910bd63c1458983ff17a218c45f786130f062ffa01ac0350d221a4c282863108c213f4279812111fe0dc444c86a304720c041b38b6501aa)))) (q (q (q (ReplayFast.packedGroup 6 0x22bc27d82e9075a1c7c224860d146522de0668953097e0abc06888c701a622bc34484fb05d2030c116823b046627f451989f1178a28c41d6860d170e17442f38a291f3e28ac21d88b6978b13fc1768ff6976b13d417186110cc2033406786b717622ebc27684ff05da15942ce8a310ace2ece1cb8a209763033406786190c2a0bba5d7c0cd019e184c175c2eb12b12ea627684ff072d2e6e10881b3042214ac33b85ed04922e6c5cfc5bb0a0d2e6e1088a658cee17b45328fa0973308f4111470584b611cc52086670e092e4613081b490df2df44374b8d898210c2459c32d11652e262968584888311042d28600970f09242de860e8d870e1c0b286c296fb0c9c1d8832880c702b40314b7b8a4e18ea5bccb1308e23f4a5bbc5270ca218e25b9c7a10df52dbe2898f1e96db0d041934b6b870e3c8a4cac2b101ee265477b4b698702292c7858a4096cf3bcc52d895c96cb19dc2c04b6384a206a25abc1710b092d4e5648331179d2d46195801c90f303340688878829318fc0a44b4f80fe1b7c8274b438506192a59ec3d900ad18ae3158682965f0cdc1968ac6963f04ac1dc8022912b0ed444a4b1b848a08f408546dd866e17dc18186dd0a45028e24d84c101452c4e23883cc8f4b006c01083bf0f492c3e1c189d89617008400d844f077e0c22582c389065a0c6a21cc18b075a164a21ac43909ce10d2577c23f031e040c09b4ad38476180255fc4d3017901c603881b7056b3eb415a80bf083e2afa038c2bb00e202fc55fc4c707ad2ade22a844d064d2ab6240847f0986106c1944aa78be617b420a860e82bf1394278839682bb057c0ae82f2952b0f247b38302951b0af426585e90d092a2e14886e28dbb40743dc41c99fb2072219dc32106760c4425186dc8b4316845a78ff693270c94194844f06a926261de859f0782007a428c1e105e5213e2288606842b08540864817880a0f223b8c8170773090408541418282262406c83b902b633721dcc3b9131203cc0a089890a1a1dc240bc01b0e2a264a0a0c84f028205a4464816f13120ee40b885310b36205c179813d10a1248632e866309ca127c342863a90eb3ee4179486f86aa0c9a40bc1590a6203cc077851305220dd442643b9909e05040b7816913122324092810307720bca40ac387070639aa0d0c2c309a602fa0a0c84f131205040d0810901d2141a1bcc3d900a506860a18140828f127c33041419312213c79f814101b2052c28285290a5e14b407980f7021a048c2cd803f028e3374426881506f20ea40d080bf10e9068615d8874828f26241488f8b0cb905064278989034214140a080f3024626240d085050282213c0a3886f108e0a14464881690df06840a0850501ee26220d0c84f131223240d0816902de04ec42882f307720a1408180ee90a3262442781251033077c07741a19312213c490884f131206840848123024e00fa0d0c13f109e262446481a10a1a03cc07b8123050a205e17982b10219068642788c90342205c4eb82f30b360adc3b54817909e0b847fb859b076624c440941a1827e213c4c488c901b2205c15881a105e621bc66e41a18246068240bc10d109d204e40b883510ea204a40bc851102e00ac40c4851804a21d44284a859e12013a540c16f05e515760ad850d0ab922560c8804290ff185430c888e90af225454088570ada21fa540c5690ace214253ac4c50c5a1a0244ac883112a15ac42d4a7191062104013882094df116c22b86dc94db0b0452f4a6b899e29a615e868091ff0adc34048938b1222060c98ff686770cec26486dd089a0c2225ec4c1097915860ad850d0ac121de2668efc90eb00a4013882c90bb3e4c325484f81ae0364660484781ee0914079482783be04bc07a481f889a10da40ec63f0c390ee64c481590772278240ac815103e14d440e43bd877a167a34bc12710b914e622d860e87732624289850d07720b8406c8159108e20fc086810b0b3603ac0a2837510ee213c13788270d2e14e443a4877870e39e2423c0d901ae26242868e4d02b2144c28283b906f609bc170837507062e547258847064a1684437884d109e21d40a282910d2d219e3b1879d14dd2186251830890bb03cc14680f490b310b403c45418a1a14a40ac82e101ee0a4442c43b993120ee4286815910ee03da1dcc0d901ae26242a0883f1c9a2de45bd83b902b20354440884d05160a4429c8875108e2184433885d030a3f5a440c98902b20dd428989e090df05640a58285051603dc426851306e90ee64c4815905c2036443b80f70a263fdc1dc83b310de33541b38cdc90ef07844c4454185c2166c4c480d901ae15040868e4d02b20de4145829111fe052a3b8c0d919b915060a2898902b2036443b835d0ee21ef466e826f06f218f414b82910a8214ec07b851306ea1a5a43bc98902b2036466e85399312036429c8b9505223f321bcc84d07520de4424c3af072d0de6424887f0a6a22021bac37909e20dd2413c0d9172a211a34bc68f01aa14dc0c2882710c2219c42e80c70e321a5a427c297109a12ac1bc484d8a7221d4423853510ed14e629c85370a66213a29cc84d0a72224a533c5ed0be62996228860e94c7133c3414a5f899e3c9a521c24b00e5289e2fb8a1790ca148a4cfc46d133d284620e83d6940b0cb418149f7804a20e24f9c3d31e020f5a4ebc1691393) (ReplayFast.packedGroup 6 0x231401c80c3019e0b8c27a860305960b1c116823b046625244b78945178a25b41d684950d6e15f42e885e712d612e4338880f0f462ed42f2c5b70cc515f627d82e90c19125627d82e90bca1832165c2530122033401c80cf05960a7c14e82a31282252435b85c312da12544b886450afa19bc27682db0c721a02337c8c90cee2fe42998f128c8b13b416d8644892b040c17482e309ea0bb433086630c461252322c1fb0d05170e27f82ed0aee1672165c2530122034c06688ab059616960c585a48597094c0488603019a09d401c84fb01861a7c40182cb128a170c4b7869b0b4616dc5da86438c9625c22e1c253012203341658945118a034c45580c30c0609d482786df05a618145e2896d0dee1c5c39f869f0f1e200c46482e309ea190c33185a30b8625a424983e68597030c12980910c0609d482786df118a0b2c04143e7810602941f3800d201d190e1298275012200e406680cf176a25c42fc864b0b4e14d42d1894501ca1d940d1825e8c0b00440414603819a1a3c2d2cbc512d90b2e0668253012213fc17682cb0d1e3fdc4b642cb84a6033404888c501a622ac008895f037209d406180cf09fe13d416986f7014a04841658a0712d10b2e06780d11679094e06782e309ea0344165892d0cc6094c25dc5b70b6a015a235c00f030e3cc2129c4f505c6033c165892d0cc6033447282a1118a13fc176892b1fee24a423584bb04e609c412988f7120a16944788519172e076c0b045a585c60bb450a44bb819e034c450818b089208ec34685a3019a239406182db0d3e1fb456985d1004a009c47e8a5f124512567c7813088d7033c165892d09ea0b8c220c9370cc10b2e06680cf11ca0a844628277059624ac31e823b0892110431a868b019e034c45084ed018613fc17682db1fee24a40c583ad0d3e0b4c3f6904b08d6180c7cc85d10aca1a12235c803019e0bb427f8ff7125200e406684f50a2e247c23586490c9a169424a8925140e0482235c0cf05da13fc7fb89290a2e247c06988a1075a112411d868b019a23940618533024211ac2718491816201fa235c0cf09fe13d42488a071249110634580cf01a6228406688e5007213b406184ff05da0b6c5fc84410d021adc25f846b1fee24a40c5858d169511ae06680cf11ca12fc34580d31142030c235892903160eb434f871f0fda1914302446b819a033c47284bf0d16034c45080c309fe0bb42ce85650ce6202c40788110fca1a7c302817d0c8a23f43d185790746248a220c5d100722fe434580cf01a6228427d80cd018613fc27a82ed1fee2fb4494858d0316145c28c85330a6a1a7c48f88f1024223dc40887ed0cde180422086930d6e168c49289050eca0c1c1fe8463836e17a41eb42cb84ee1a2c31e80cd019e239415080d31142231401c84fb05d2030c27f82ed059618d435b8bf91fee18343078bed125217442d1858d031619bc404881120461a7c3258233092224142de89248817034c068801c859718f427682db05961a14340852b0c710b2e31e80cd019e2394462803901a217942f1890900ee016c59d81fb8a5e18e20d8c7170e6a07ea01cc4ed019a033c17184f505b603443088661116e1a0434182cb0bca178c03b80390816096c462846301220304493890900c206c2231c0cd01a201dc27a82e30c2219844b8894912d6017c0d8cb2d164218fc0d8852d173e2cd2205c0cd01a213d417186110cc2034c06180cf09fe0bb44a988af146a24544638a2b13fa1a2c24c8283087e12ec11682a71fee28c40c583ad0e3d00e630884ed05b61a042e8868309ea0b8c33080cd01860344231847108d6190445d82eb0d1600e404988bf16c2254421f87970f26102a01cc68b019a034403b80d30186033c46c889f120e244c02d822d054e10fc2058b2d0f2a3e3432186e50e2e1d3c01c80808c8303340678640859722dc27a82e30c22198406680cf17aa0b2c320c097012a185c47542cb8c2213b416d86810ba21a0c06980cf12320b2c32088bf0126227c1d683a3122e15d448746419176112411d84f505c6184433082eb0d1611ac23180d30186033c27f82ed0f461fac7fb86010c821c7c5ee8093113e062c48b4bdd81a60334452818b12a90b2e27a82e30c22198417588bb09da0b6c34185650d0217445ee82ca92330334067895701262462175c0cd019e0baa5eec0d3019e22fc04982ab113e23ec1d68577122d22fe06980cd114a0eb41d189550aea253245dc0cd019e034445d8093117d0b2e16482c7059611ac23180cd0186033c27f82ed08921e8c3f587cf1fee180431f859112aa024c48b4bd58c2213b416d88b70d06159434085d109ea0b8c33080d3019a030c27f82ed01a23fdc5f28bdd12a622bc51a88c7146628c43458283047611240c583ad17aa1b9434f80af00fd2f7606980cd0186095c12c88c5012225bc4b888ab17ba25b25f2c0d30186033c0688915125a24ac45088bd1252095c12c8bdd8d1608ec224818b075a1a7c5eac7ed0fa2180431f8590978f24ac048896e976b024424c8970918b033406780d1118a024445e48b789ea0b8c308866101a6033406784ff05da1adc5d88baf115e2ed445b818b17a122de067891509ea0b8c3088661146a126414180cd12a612fc1578689018613fc17688b70d3e20447cf85d1178e2f467fb8a30978f030c06888c701a6)) (q (ReplayFast.packedGroup 6 0x28ca177cadd019a033c17746359e7a03fa311c15b0295185e06680cf178d178656e80cd019e27f44a38093120d16f629385530a0d14d62bf864489bf142c7e344bf88420f5a257c18b0b2112460c583ad0f89111e33385e0888307740da4439836a1b8c1ea43e78afe2ea2129c171021108e629786b2816f02dc30b861512e502de4ad895280732b7427d82e901a6033406180cf05c613d40688039016e094c04b8095117222745e288e70d1e0eb425783e70aca08e435b84bf0546198433988eb10122014245827720461d3c32584490b46183c474423987ce159425780cf016e094c04b80d3019a025444e8bc511ce0eb434780c305c613d4220823908721f3c3d1848b090e23ac47086610cc6188c2df4239816e094c04b809508820f9c25780cf01a6033444e8bc511ce0eb40c5868f01a222e401c84fb05d2030c17184f505da08e42e886770cc22fe4475848b04ee14d43a887970f46039481187e50c96168c30788e90476146434982d3119e235414e80e70eca235c10881308473033c06680d1117213ec27682e905c613d416d86810c1a14ac474823b088e1244245848711d608e447044918882033c06980cd113a0eb434780d11172030c79d8796888f033c06980cd113a034400688b887cf12bc06780b704a6025c06980cd012a22745e288e7075a062c34780d1117200e417184ff09ea0f9c33188eb091609dc24886b70c6a0a8c5fc853311ba137c221844711c2281c46d44df819a034406788b909f6030c3a7871f100a08b411d867111ae23a42e88aa0892313d417186630c89110606780cd01a222e421f844911c6170c47443e7895e033c05b8253012e034c0668095113a2f1447383ad03161a3c06888b90072030c2d183e711d6122c13b864b10021e8c221843f0892238447188e90b7a170c46a86b70466137a1f3c2e309ea19841f385c11f8d0f9e27a82e30cc224dc06784f505c6198406886230b7e015a129c0d3019a13fc1768253114a12441f3400d801a23244f643e7888202dc45d83e71232112406680cf04a6236424680c3095e138c11d80d3114a23242f28605801a27b22f2c6e5010512be23480b687cf11040668253016e033c2f2860507ce12bc25989510b861ada220c0cd04a613fc176868f088118160668253019e236405b88bb09f60ba4221843f129e25442e186b7178a2f74306860f170e179c2da8943128e0bac13e823305521ed22f2c0cd01a6229427f82ed09230eb422043e7816e0334067825311b2123406187a30ea2138c4008f9b0f161b941f344419fee25521f3c0b7019a033c12988d9091a22ec01c84fb05d20f9c2d1860e87cf033406988a5019e236446482e309ea2d0c4ac86630b6a16dc4a78943046609ec30283e684a7094c27a82e30882124406780b701262f1448b8253007218d45fc8c010b1a2fb2248c0d3019e02dc049889f178a245c1d680cd04a61adc34480b3096a22ec01c84fb05d2030c17184f50aca19cc40784bf0cc20bac24587a308922464248860e897f14ac31d44918b462024811880f0186033c245864b0f4609f422189030b7a2442129c0cf016e024c27f82ed04a63fdc48b4253816e024c067825311f6034c012889e84a702dc04984ed019e0b6c24886850d06174425f89190bca122c48d862304a5179605b88bb089208ec06980cf0126227c1d6868f096a030c17184f50f461fac30085a30cc607ea25fc2db019e024c45d82e9019a0b8c17680d1092a170c483807700b62cb4598858d1651124606980cf0126227c2bf8027121d094e06782e309ea122c243891b122208e62df8662816f094c27f82ed016e2f42060c4bf047102de0688253118e0304519844904761244067891501a622bc066895305d2030c176818b075a02dc058827b04fe27c44dd86c90b4b002c0078ff1130902de06680b312a502c60c582d3209602b403f406d8316112411d828300da02dc0588b4e8597412c03f406d850612641d6818b089208ec38f80af00d90306248825301a2231c06780d3115e03344a9803909f617941658237045a08cc4c289fd13e22f1424a8a310d6e0eb425f869b01a2231c0678915019a254c06185a30b7a16dc51480c10926110c42e449184a613fc176868f17a10b2e129873f0bca0b2c06888c7019e245406988af019a254c01c84fb05d2030c1698ff32096408c2488985001e1e6451485a50c1d1246129873f0bca0b2c06988af00722f1424883ad14611cfe0668953019e0abc15386b7092a27f22f2c0cf04a62454066895305c613d413d828313e21794060449181a2231c0678915019a254c27d80c305a63fcc82590230d36169451484930886124438f466fa096111c30245a58b4616d406084990c950b2e06988af03162f1451842538072034c06680c3019e2314129809104ea22ac16584d709ba1364221843f089225a44b5896f08d6170c35b85e30c86169434f464389f6033411b8233126a25142de869a8bc713ec17480cd1022200c33885d10c16168c2da86428b8713ec17485e30c1911ae06680cf053a0a8c4a484950d6d0b2e06682530122034c45588c5019e0b2c49a800f030e08dc23586b70b8626344b645c381a6033445584ff05da16742ba85c30c0723b44b1446b918a08dc06980cd012222ac13a80c30d120a8c23542cb819a094c04880d31156) (ReplayFast.packedGroup 6 0x239406888bd01a6228448a8add016202b4012802711fa248c1f3800d059a09c4482827b0c2e112403f8039019e01b405880cd11ca034c450802511fa009c49183e7122a0034138890504f6185c56e827311ee153c3c586b704ae02d409082a10a621b6c37088050ac60b3c2ca85190ec9003606680cf15ba01b405888e501a6228401288fd004e248c1f386b70d12095c05a80ad122a0a8406888bd09f60ba4061800d05a2185c0608717209e201436f867101021744221860b0b6a2492168c44904764142006c0cf00da034c45080d1001a22f2167c0cf05da0b6c33886730baa1594484810302ed095e06780d300da228406688e515ba02b405889150542034445e80391192030c17184f50c22095c32f85090c8e1adc344878f0c2e112411d904f0dbe0966302808081830344067806d117a08b41198909120a125413d40b1819a033c03688e501a6228427684ff004e248c1cb806d019e033447280d31142009c491802511fa2b7412c86b70162048448a80390a6215942bc80c1101a1e2a12cc0cf019a01b447280d31142096449180250a6a23f212cc0cf00da033447280d3004e2282058c0cd019e01b447280d3114202c401389228163184427682db019a033c56e82ef00da245430a86b70d0217443418565007213ec17480b10af628043078be48243033c0368915019a239415080d1117a034c4508add007214c427d80c309c2136c1d383ad074604843c589230aa2150c2a682ef11f202c432688030d3e08b411d89091332185a058cadd09da033406782db0c221854052c6b70aea1a0a036cadd007214c4066806d118a02440528ab301620b1c12c846b0c2e112416782ef176a17e43ff86df01062b740368091019a034c45588c5014a2acc058829f12820a741688948859f2b7403688c50122029455980b108d6185c22480cd019e0a8c35b829f12820a744a480d3115609d401c853109da030c27f82cf0f160eb416980e50aae15544b08497087e1f3c3d1838512c615fc1cb443f81a6033445583ad09da0b6c257838b8aca3f1c34142d3875a054c38d86cd00760b46005800f15de24d2167c4ff05da0eaa052c0d3019a2b740368091115600e427680cf05b6060c0be818b01ca25043c585450a9e029405bc5770c721a0a052c0d3019a2b7403680911156062c3c58039019e060c072855112c2153c5da82ef04ea14c405b85f910021bdc05240b1819a2b74036809104ea231406180cf05c613d405884d709b210fc221844912d625a430b85c30c861adc34f85e30c222ec42da865e8163033456e806d0122231401c8531019e02c4116823b0466252430b8945092a1adc13d82ef176a2ec42fc87f9100a0b3c25c896b0bce15f2167c6710ba215f213dc03905c613d42db811f96f6197a058c0d3019a2b740368091115609d446284fb0186033c27f86ad0d3e3fcc169856310063e6c825866f12be02c408f871f092e124c09080830b4a25a208fcadd00da024406680d3115609d401c853109fe0bb426a827b0b221e2c2cf811f05de193405b85750aee180a08fc0cd15ba01b40488039019e153c08f80e484f7033456e806d012213b427f856507160e5c4b140b181a6033456e806d012222ac13a80390a62033c1d383ad02421e2c2a8869501c901b656e803901a6033406180cf09fe0bb40688953118e22bc13d82cf05a2185c346844900da14245bb86470d6e0abc058869314610eae2bb859e80db01b458842d189f60ba43078add0e7e0b3c036827b01a622bc06888c7019a254c01c85310186033c2848b770c8e1adc34482d11462062c058869f09b2110c4018a290c9e16d451a42d18072142437142cf80da09ec06888c7007214c4168823b0466185c4f882cf0b6e1e3417742cf81a2231c11d8617045a178427d875680db034446384fb0b4601b4116823b0bc21d5c30b406d81a622bc03689bb030609ec06888c715ba030c16784dd09b2112408f86170dee1cfc16942cf81a622bc03689bb030603444638add09f6033406784ff0756286416784db092e124c3648121145216960058fbc859f034c45780d1118e01b44dd81830b4609ec066895315ba13ec061811f207a1bcc37b800f0dbe261403f869b015e185c34682d280db168c16782ef01a622bc066895309da13fc0368a31004a009c4e58a210af20e5a036c68b01a622bc06888c7019a254c56e84fb05d2030c036860f0c2d0b3e13d80390a9e155c5188a1d092e0b3c37a8036859f034c45783ad031600e429884ed09fe158c2c883870aca2eca13dc039059a0b3c13f827b050626ec4f88a350a9e28c42d280d3115e0eb406888c709f61b24221844914522e1c30b45a5937627c406988af01a2231c17482ed0b4919260c583ad0e79191e27682db13161a0a25dcadd0c9200e45bb85a30a62033406780d10c961adc25d80cd019e236415784b509f60ba41758baf09161e5c323464980722ddc2d18add0a6213ec17480cd019e025404b864b0d6e186425982a30f2623ac13b86490f2f1fe440287958ce21744306479381a2033c25d478f819a033c56e803916ee192c35b88e5054223142d180c304ae2ec412d85b7120a08cc7f98fdb038d1e2e06680cf125202444b64765819a033c478809112691b8e27f82ed0d27262c2cf464b89da0b6c34186458a4a280230bcadd0c2e))) (q (q (ReplayFast.packedGroup 6 0x13d430886410c96197a036c0cd019e2b7401d86b700da0034008809501a2025c45c844901a6227434680390a6213b406182db01020b1414f88d30126020c475864d10021e8c1d383ad11ba239c2a180b6810700e4036868d15ba00340088095012e033406880cf1172112404082c500761adc04980830e3a0b24069889d0a6213b406182db02a603942a7855511ce0e2c2484093819a033c17184f50916122424388eb11ba23842a385bd0b7e197a040c0cd019e2b7401d86b700da0034008809501a2025c45c844901a6227434680390a6213b416d80810fa2024c07282730306020c26d848b091223ac46e854d11ce16442b285bd0d05020e4018531019a030c06784e30c9a020c4754093819e034c066889d0186024c27183a7075a23742a888e68127033406780a4810301b456e800d0022025406680d1019e025c45c823b01a6227434680390186024c0728081014b122c24488eb0aae2372040cadd019e03340068011012e030c036868d012a034c44e80d1117208ec04980e50072020447585490aaa141a049c27303061a7a040c06d15ba00340088095019a03440678097117208ec22480d3113a1a3401c8531018609dc326869f1002062c0c187a311ce03941d3855111b900ee0368add001a004404a80cd01a2033c04b88b904761124069889d0d1a00e429880c30c3212cc151803b11d6122c13b864d1002200c3d1869f074e0eb40c188dd11ce1544072403b80220a8c00684b30c3201b456e8095019a03440678097117208ec069889d0d1a00e429884fb018613fc01d8489090e2374470854d0aae239c072818b04e6192434f85171022236c3398671060e159c2e9834b11be0c84471403b80722b740068011012a025c04182a309661864332806d019a034406788b904761124069889d0d1a232417480c305c60b6c3a784e3100a1b9433885d10baa174c46b88e30126181404080590075024e06680d1019e22e4069889d119213ec276843300b20962041c0cf01a6033444e83a7075a23742a688e68077087c5bd84388023003456e803900222ddc2398b188023033c0068add023e024c45d80a50912121c488801115ba003408f8093019e034c44f8083122e0eb40c5806d117608ec22480ad01021b8435a803a8023033c48680d3019e227c27d84ff001600447de890a814b034c067800d15ba047c049889f0106245c1d6806d117608ec224868d1192030c30280b08107034c067800d15ba047c049889f096a01b445d823b08921a3401c853109da033406182db058e029447780af09c61e6c3d186cf0dca1df4400808311ea060c090890d0a9a030417588f90c22184c38f86b705561a0c2bb88fa81070b1c06788bb0476112429882e905da153c17587551206039c041800b0271048606980cf113e13ec27f818300760dac005801105ea0d5448540c1858e14c406785510a9a23e432682ea815f003456e811f0126033c069889f00da22ec11d868d007203341d383a3121a243c2a888f50182060c35b82af04ae0482052c03915ba003404982c701a6033c44f806d117608ec224868d09da033406182db04f60e9c1d1890d121e153417580af0c22184c05240af8126033c069889f018622ec163827b074e24342a682eb0aa223e400781870a62048432680af0ffe1b7c04042c7819e122c24482eb0a9a243213dc00f0161048606980cf113e14c406184db074e24342a8854d11f20bac34f88030c99047e0368add001a22ec11d84490072034c06680cf114a236424681211266003c13d811f074e0eb44a589550aa2039413f903c84f70334090893301a62294036800d15ba00e427682db04f60e9c1d688bf1296255434185430a9a18e213dc8bb019a034c452800f019e2364246823b08921a3429880c30bca1f4427184b1129a09ec060895484f714643d54121819a034c4528add0072033c27f82ed02422f740c1817d01ca24ec2a8894b074e0eac08f4121801a033406788d9091a034c452806d15ba22ec11d868d007214c406181210d6e095c08f83a7075a0e8c4a58955129a15442a6886d01ca0bac49d827f0c9a0ab4775411f95ba003406680cf0d6e095c25988d9091a01b445d84490d1a00e429880c305c613d43d188010bf2047c175425785c613d4308865f175d048600680cd019e2364246806d15ba22ec11d84490d1a00e409080cd01a6229427f82ed04ae25542cf80c10aee2534014893a84af14c427682e901860bb416d83ad0922138c2b285e50d06002c2938f970271048656e84690019030627f82ed0aea167a036c00d15ba13ec17480cd00da024c04a89570c1e003456e806d0126033404a8957091a00e429880cf09fe0bb42d1850916ee191c3c986b705d612cc5d782830c9e1fe440280c105922f7433985650b3d03062d1806d15ba003404a8093019a255c3c982eb0506123401c85310c9e1fe440280cf0a122ddc32386b7175e12cc27d82e901820b1c3ca40c18b4601b456e800d012a024c06689570f260bac141848d007214c43278803019e14245bb86470d6e1a24061869f01820aa42f040c189f614a44cc406d801a2b7427d82e900da12ec30740b5885a0c9a036c0cd019e246404b88e8801b00e4036800d15ba033c48a80d31142062c3c5818311ee152c2a28506816302b405a903f0101003606680cf00da) (ReplayFast.packedGroup 6 0x217642e8632924f06742d046cd8a5e1b32492c6910ed5248e2848fc6923f03644f648d38e5a234a48dcfaf09de02a248cc46f0001245e0dc8054922b100c48749138d5e29f216ec40305b924461ef89fe921f002454a400180023d8417e8f128b4b40b42ef42dd8b4a0f243c087891dd21cb45d081b9034a0b722b7c6190add169620185a51e7124362948e0a9217100c1e449099f061e1c30282fb102d22be39487f5035222bc30f490787021722482c407095d240e06b80d51b1523f6237836091f7132c33e48f988de1e243bd8b2706c1069e0dc810f034d23de11f821c85870b0c34248f5804200740cd8130888f07cc20384468d531aa47a5487591aa21d23ffc1f11e95111e23684470ffe0f32478c15b1f1523be38289cd13cd23a628187870f9a11bc47448ed815a027a475c1ef11b51fae1ef87ea881b3e3420648e987fe3e0419448e787be3d8221fc2db09ea0b8c136843e91cb12a407b48e39e9a0382300d0030c012386265868291bf07c476248b783e622da46ec1ef03e6395246dc1c1074d2366210842d1af11a9605688d90d49200e05688030d491f463e885ea91b31b5403448d79e6e1f7422348d582b2278234bc8cb0d2d234e12d8a90919f0dec28048c788e60d7a34bc6971e7e049c4d6810b01ea063415c8b1b05e50b7616e80fe917b03647ad88bc918b02b435348bf856e1a1245ec1ef074e28ec07f48bb8b9e171c45cc2490e9522de69f81ef1b6122be31e88ae916b3be42e648af8372173a455c7250f3e2822433c0d50226219a452c42d0be122862688396913f080c2a2489d82ca00c2449c3ff00d121c60b2895c90db342c2848d068ffb0d9c3fe48678d5215623fed01d1e2a1ff4438485d893e11ea358c6b1152121462138819871e0ca22a4c16902de1522407c1fd05e5203638580fe9017170431947d586ce1f523c8c3870f212016237839090071bac04f47d595060ffc193832906560dec3ea47ff8f0e1f7a20ac415068a0c9a3fcc5f7080e0e8a3f6c7890ec21fae59283028fcb07bc7a547d18be20af453147cf833e067400f47c582262ac23dac3831e19020e2c680828f5b0ffc3e347ab8a0a2aa23d1c3830d891e6e1c189c48f330f7c3f84797934218123cac3df06011e4e3c9850d0a2633b23c9ccaf0a1632da3c7c5110a1e363a3c6cd0b0a2232ca3c5cca50a1e32623c2c50f0a1233b23b8c5091a291d961bd89be8eab19dc31d4749995a144c66a47479b36144c6e4473f871232e239ecc990a26324a38ec3df102d1c6e3028f11102d1c460038c1a8dfb02b403446f3880a0f7c4fd86048dcb066c06146e38276282a238c0d908e2096c3d646e180361c5401046dd8a22142465b46db82e23cfa367cc810a163222366c67702e21daa364c3df14091ade0b880808d6b0df479e866c8d63027c376872a8d5b10240f987ca8cdf19bc4288a0a8d3f07bc34dc1110d333d3407146938bea148a343c4610e9216ca336c1130cd919c6086823f021119be09788188cdb07bc07f464f83d201f4033464d8372038a325c4051ede1812324c109021a08fc09c464790ce0c6a321c2190be119060f4883e8c630864085462387ee0d2418743e788de0f9a2b8c40508de3dc2041c57101062c5a30ec19105e50b1e282867711260b1a30bc405063d185634c80e48c270c0c4f78605880a0c72301c4e509de10c22fcc4c31e01179610980788bc7079c14780508bc3092430740a1866e0464172409d814202722e1c63f0c3d16fe15c81b68b7b08f40db45b5839e0bca2d2cf570791165616085ec8b270d0c00e457d8bee0e8a2bcc4f102be264a2bbc40f156e0f4a2abc1f3074d1546042808700de042c086818f0271153e08c83aa8a9b080c521810a8a930bcc10285448a8f19dc31845458256042a2a1c0d1019e013a29ac0e30cda1bf227ec2c10d05138e332861c89bb1bfc39584dd01c513862f885ed08a6132c21844dd821e302477144db842206ca26cc2190cee3e8408585ed08321a6a26bc20f036513560c88176897703543d98009000512d620187f08967064c0bb44b1822612be0fa80ff1716292224cc07d0dae019a24bc1c11741125620983eb07a5124e13581b48923126c184448d8bea1e0a245c42107a512262378f2486fb07041be448794f60d7a241c6650c41120613082f288fb0cb481c446b88da3d82234c1e90cca17ca22fc37b02c61622221c25b08e21ac221fc47d00190c8e7d78fb108a60c8a21cc04f1f6a01521f3c78507950eae00386dc874f036434343a381b2263a1c5c0af02950cee06a8f32860f032c38840e78a1a039a177c0d900050bae093877085a714444ca42d18a260cea167c0d5148d00e60bf8038859b14a431141358a1e22d2099c13505ce04ca164c52d16ad0b1e2958b64858b13043a342af82e2270a14fc4990bf1004615b801084f7115c5c3427785862afa12cc45b0d35095e127845e82a70adc53a41218a260c4208fc75b0a45039e0ad80f681cb001c19b83028193042c086812502462a02061c3b5008503061c489c0816f120c2728480816305b408640af810a40c427e8072814b102418e409382ca3d2c2b9808394b61c1a040c219021901b610981b2807703241198ff2807315ac2c940118c5a1314341400d819a033c56e803b0d6e00340088039010211a4036408185c6)) (q (ReplayFast.packedGroup 6 0x73c0d7403b801e016c0a088c9012200ec297814b036a10f406a80d7021232aa01dc1410122260c0db805b119206d411e803b02960a3417981970332032c06cc4c31025032e05b89f301b21a442c1403b816e035406b85290a5a050c01d847f09e2127c24e815f0196204c0cd89af0212213448640cb88fe13c402180d8807713a426184c107a62a2c01d84c309d2204c0cd89af0212032a06cc47f02be204a048c05b0282035406b81b7041232aa02dc141036e024415d805a812305040da81cd03a60b3446480d705e605540a585050a5e14b40798147033a048c065868308fe12740af80908197035c1d484c3098a024202dc141036e0b3406582d902820af402d80d908fe13a4261803a81b306d40ed8bbc80b71394278805b01b20e4c2d0858281b33fdc2c340cb85b20b54166814101ae14bc2968143036e051c15e820901b211fc278849d02be032a06cc0d709d20ea426180cb8b3a024642688571cb1016e278815f0077010c4094039824624ea007c141001e00e4048800f0282076401c80f1029e23240a0826505e6003c01c81cd0366050201cc00f0072053c0a088c90572054417981cd047e00ec434813b01dd00ee0a78039057223240a0800f02a20bcc121888d0d1a07fc08d8839039a0904411885f0196036413882a10076016c3a0825c82a3074c08ec145036903c60d78140812309840e981ae80b720e406280390572003c065814f028223241798227039a090c11f885f111a016c447809104d604ec07880e70a221972048c83910d202440b3882882370ae405c40b3848e06ca02dc0d501b209f42d381c8801f054401c8163029e050446480d5016605c400781fd041e0844179826110d2016c14881fb0cfe224443f8e431aa624e40568d9e80b705040a78151119202cc00781fd05e600e408188430422083c0b880cb10be08c405c814104c221a413780d501b220e406282a100b63fcc3a0818d04be20a430882970cfe21fc448405b968202b458e400f816605440658039029e050446480d501b2218c0c18839054e0f04130813b05e6212c11381f70e761cdc3898fdb001e217c13c81c4801f089c15380d501ae091c124824510462234421805b0d1a046c08e800f0016146440d80451115060e0a8814f028223240c181af030a07541794185839e05020c1c14102a2218c01c8171029e232406a82611f5a21dc77e81a105e6221427484d1112201e42cf887d0bb2093c44585ef0ace3902059c1510072053c46481770aca02cc41c818310c605f417988771dfa068444284d1112221f415485d9055619d435c881082fb05040ea817c8307054401c814f02ee00e40a080b91dfa084c268894882fb2e440a040b382a2053c0a088c901aa035c48180ad0166350c0be81ff05e609844348091035620a20bec14101aa035c5af8b5d02a2032c01c814f1192218c1e0826104d604ec179884b044e07dc39a871704f20a0413f885f111e20a40e884ad0cbd054601c814104ca16fa065c0cb1036060c425813d0071032e01c83bb1116061409e884a8073215401c817f02fa222c1dd881a807321540a880391036032c4fb41f7844e050406c80d703ee07e4030805b0ba22214411824f111a175444884cb128106ae14781b482cf12b405440cb90aa054401c881b0196053c11b80d7034222440d581670aca15a42b6888b10fa0ecc45041ab8342224434488690282232406c87230e4206ac39c874105560f0415d80b9017e0bcc035821309ce09bc411871704be08ec119887f111a1b2c42f43c1836e0502155c14101b2035c16b8227017201640ff894c846f0504132823682a30ab41558891034220e201cc15110aa035c01c81668777053c4a14151829e054442a429582822324297826b0c76052c31c81b5036e0a5411e82bd05e500e642a814f028206ac3e480c300861c5443e839d09ee0eec1e0886b10e6222c2b580390b221d4c28b85330a6e210c446888f1096093430785b7027e06d20a8c1511286222a0c6c09104ea09720a7c0d702f20b840c688550e1e206c0cf819712a2254c41c81a111220ab40a7495390aa035c155814f829e059a4a8c70f1036067c445818d10aa05462b285690ad6224443e83b5099e0e5a0a7c84b01aa1c847f58151105209fc0a741519096035405484ab095a223c426828102a11c3e0c68855004a1c3c41c494f841e0412387c18d10aa0b6411bc0bf09a200a443e41879c22384c3338e0c801f050406a80d901ae003c11b8187023609e4139870f10be21a439a81ad129b07dc431418d831e06340b4814101aa035c65581d901dd252e0428074929321f427380d709a624c42668891110a25241c183291ca125262e885d30bb222347908862928f14b44a281a10b11203e0a0826504c223244eb880f107d25164d8881292870f04021494184ca09ac340493b82d20422169c2d30369116e22d86068b8f173c2e3845b0492183223ec00901aa11f2430c7830eae3e822a3c52b0a8d12f625e83128c3711b430d44bd862a12f41ea4535821e14d23c7c1e920611d1e1898311089a2182354c0d70d510c1e0f28ef6830f061c18343a18f1e1d1a175c2e705d500e61d0803886f301f41bc4571870615c2337c8cb1e7e05bc0b4813d0cdd24ce0ad850d034f03dc0d380f2925b058c166492b9232247a494c16b05e5) (ReplayFast.packedGroup 6 0x7640d94227898a0f5a100c21103ed07fe32e866308ea12941ea41f98c1a1d2c22b83d283ef042c0c7810c83a71a143af84cb07ad0746229845907a507361a1801e830b17b40c281c988a217820e2c44d094a0c2205dc2bb00f202ea0d5c2910cbd067e0cc8ea308e637320ccc46f08da37620cbc50d01e5064e15c861c82fb0ac4111417988de026a0b9c155025a03ca0b5c1db05a5055e15d88f6817b090405e41418fb23ba477a840303e2284c5aa413b8402073c0d9411b82ea0852082c6bf203a004c1bc830281af02143d240d5809e014c25380a8817b114c823409989361314184405b82e624a2012c025009b11bc2398e8c804b372c2368dc6801f00940a08493017a01340a08025001e118413581fb0a5e016c14a814b0132055c1ea8bb91549016e05e805b009a05f4012852f001e11840a0826b0c76232416082f302d602640db819308c61a12065c26b1f6d02f60a0802504d6046a04cc0d501ae240c2378e0680b70504012826b0b7a124a026c17d0282009413588c9009a05bc0b4805a80db0a445c8404d8282003c23080250a5e09ac14a814b032a0422012c06d004a04340a08025036e099413081b300da23240b485b4804b050406a800f0196061c23083d70d2201b4108820f041207f44648197004a14b404a82f304c21bc40a5402581aa032c0268d9f032e0504007818708c20f5c348806d042202f4082813b070e210442d8883004a13241cb83b51041025629689d70b0501360078473032e050406a800f0196061c23083d70d2201b4108820f041207f40f483ff017a23245b88b751c8e354c0568069108220b436986d7055a1ba43ef85df021201341288261035a0a1c04c82f3105e20ac13f8179046a1c647f9404d8282003c23080d50196061c1ea80bd036a20cc04a804d1049065e0368141041207f4464816905e6063613081d50369061e0c18d9f08da364a0c1c4731fb902f60368141017a082410780b8817b050403680bd099a060c0b78169017201e40a088c909ae06dc12384808307050403680bd09d224c40c380d5001e032c08281a110ae060c05c894f033a167a0c1c2d90b3d02f605f80bd0305061e49f84d11dfa043205ec209041e02f2082ce4308e63662078c9db080a38ca065c10505be03c406580a9028207340d98241009d03c60a081cd01e2049409f80ee820b05044648187020a098413282f300720634330865f03b6039a0c6c00f08c2035c2528196820b050408281d3036904160c3818d001e118406b865f094a04140cbc3d50075064e1eb841f083a088a0c6c14103b606d20c3c8c9030e05540ac82f3028209940a181b501da141a0c3c141030e09840e981ab0531061e082806c830709940db41058282232401c82f304120322036c00f01ae01b466940cb801e118406b8a9b007501b606b8473192900ee01d8e5708e6369a01dc46d08de36ca013c5290ac1003e0a0803b04c2003c3bc806d004e09ac0a081d91e020152048c2410ef2013a03bc50d0ab501b60138141007609ac132800f01aa035c0828903017e01dc05b80cb002238340c3809100da350c0568835030615b4259882c830f21044418a710056135442d40cb8282003c01d826b004e01dc05b8265017e041406a80d71c26240c1308251119214b40c38153031a064c0b582f303fe032a0c9c9470b0d063606b80d51c22350c0568841031a07a41118243032d06360a081b3106217642ea8837117220f20c3c1411192035406b806d1a8602b404f86ed0fee188433285810b12064c1798201030e06ca03bc1410076009c082826b04a20634007406d8d461094109806d009601da0c6c37b01aa035c4818f01016e11fc1e984f106c20e4c3bb84230dd623b46a14187849217b2082c027028200ec13280bf020a050401d800f0022054c0bbc17104220432082c03b028a0412065c0cb0365041601d81050a5a203c2c14105804e050401d826b04ca098400788c9021a07f423f810905e6057c0c340d989de11fa013c141007609ac1328261001e232406a84e50986131426384c1031a03640d98027155a0abc4f5818503fa0bcc0b48177020a251442b41059a9e39042048e30804f00ec00784c3098a131c260818d09ce13a40a0826b04ca098412888c9120604140cc82f302d6009a0ccc03b001e130c26284c7031a050448180d9036607a412880d501ae07fc10082431a8638440cbcbd9015a21042e9883c820b065c4d7881281b3050401d81ad039e00ec00784c3098a131c260818d09ce0504135826504c2094446482f301b204140b58169004e240a082c105032e067c409419781aa035c2c388571c190366263818f033603620c6c14103b205041328261119206cc09f80ef047e0bcc0c781878336204a0c2c2110be505de41b887b0056214a013c0d501ae38340a0816302ee0b9c0c98191030a350c0c180271106024403682130bde0774307402781aa035c7068389004e381441085010121060e4208183106906160568f551082060e2b3883a82a306dc5cc81b4823b1dcc3e089d0807700ec08e80d501ae32ac0a0803b02de05a4464815100b70bcc0fe805a82a305440ea814082a306d40a0414f9b2e18fc6cd413b9b3a199c6cc40f1828207340fe80f0823b050408e81d90281046e7db8140819707fc12380728123035406b818680b7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3467838450819b0e0c1ae4047854e185a011c381148100362b680231162003428986c50e31008e0068753004613ec27682e901a6033417182ed05b603442da800516022aec362804708162bf42188af30656101430287630ed21e7436a8543115201a4461822d0e6e062e2908523075a062c3b745438a861d4a2dac2e905c60bb416d8ae289eb0fd40ee85ce801b2bac0068009000e1dcc5708abb09ea2b9a2a1c0ad15b913d63a988cb15ca07bc2a183cf83720e9a006cadd079e1d4c390800d00060aa43bd876108de2be434e875e801b1c841e7875305d20b8c17682db15c60aa41d4846108de1cac0068af904d62b9c3e1808f16210f3e3908251079e13d429784ad1dd20ba417182ed05b62b8c57285b502c6052c0a685b7160116d658b8b0089eb1d4c056800d095a3ba400187610ef613b427a847b08c213ec1748ae50d862c343cc8163148a16d458a8af3084219dc4c0860f0bd51e66166875e879f094400680030ec21dec27684f508f611841e78567161a14943afc30516110f3e128800d00061dec230836106f60e1c1e78b0c8c9b1c0432647218ebe1c845758add0ea62c6423982a90ee700243b9479788e60aa23bbc407019d1dce4588ae08e430944390800c8ebf13b417184f505b609b423f800c8ea7008c56b473b870e135239cc70108c51cde087801a8e47000c3b0419782b6065a386cee90775140e1b385028a3b09ac0db40df8226037a011c0230e1a22c428e80cd01a201cc0f48ae515c2003e0888005001d1c5e1d481e910191c363868abb0046147417480d305da0344098801a8e1b22c401146eb87fe1642352c70d1dc9008e0118ae68a973ba425644ff8ed21f7452443939ebe1162153cef50775040600480e2819f1bc41e64023819e0404465802310f213b427a82a7001a11fc006846109da13fc1c983cf0d4a14ca1e7c52f05c60bb40b882c91f8e052c2a58160854f008c43c80d1019a01d4212807303d2040427684ff04a22a443958f15054e11840a98393055e1a941b042a7819e008c43c81a309f613fc20587170695033e067802310f20334068810100e6086403a83ff03d22b1c1538bc9079e13b427f8251001a11841c986eb05de0abc3f08a76879f1c4c54842a7800e1b145d241018046068c17480cd05b603441538074819f040401180cd019e03441e7472189da13d423f42ad8a5e05140b88aae8203008c390887909f6034c27f80d10696007401188790e420ab400683d707fe094418e87690e520334068810100e51c8636280228e2f003417182db04da3f1c18583d48d8b033c06883f300a117163e38f0b06b510fe1f986a2854f01cc212821c8047068c17482e30b8a008c15387210e462e0c2a1871703ce1b145648b8305d20bb421f8f7717ae2f3c5a98137022e03cc0e5815b17a51b1606980cd01a201cc03a801b03d20ffc3624735800a04447e8471785d20b8c2a187170a26079a391c0cd01a2086403940238046068c39142a78b8a0c5c39a40238b8a0c5c39a84ff09f6171418b834b09da0ba406980cd09ea0bb4068807300ea08642f487390a0a144428481311fee008c156847b001a05141c98585054e1cda39cc1a30e311cde5d38ac5175a2dfc5d5811703951cd627d84ed019a034421780748e4708e421f45c58b8a1c8606780d100a2150c1ec81b9019a0344039807503d20ffc4d346f180061e222e2c0cd01a22edc2e281e900e517160d180cf01a21bc438b80510a86171438ccfc7087d1c5e27d84f507fa221a378c6f117be033406780d10a8601d402881b907fe0fec7718bdb0e4e1f645248bce8e270ea4395443f89da10fa387c10f06560172378c0cd01a210b403a46cb8eea1202156c6cb055a2e92375c56717851b2e1568ba706622b12362c2e901a60bb4068810f026e2d4402e46b994921aae3ee84588d4b0e0c1c38bc28d430c6c001876c8a4b14947cb469d8a4e3e5a33fc38306350f3e03a83cf00a119d61d486fe801f003c7a14391801e0e4225ac00f0969198600788888cbb003c3cc4621801e235a30ec00f11d111ae007846a8c2b003c402460d801e239a2e9c00f0f5d16fe00786a48b7b003c7a445b7801e1f122dac00f0f45169e00787968b3b003c30a4489801e12221f3c00f07cd164600787e68b03003c4594149801e05222b6c00f13d915a60078b0e8acf003c5b54561801e3d8229fc00f16cd14ce0078f168397003c0e54519801e1fc21cdc00f0735145e007853e8a07003c56644d5801e2982259c00f145d12b6007869c8903003c3504463801e1eca22cc00f1e6d11460078f2c87ef003c77943c1801e140a1ddc00f1f0d0ea600786aa8007003c0014399801e1b121bcc00f13b10d360078f7a85a7003c7b142ab801e27a2154c00f10050a9e15482ad05da13fc7fb82f509f60d3415382ab11360e245dd42ad965e2b2c1978bba855713fc17a84fb069a2cbc2c6889b13a615b452a42a989fe13b41cc82f509f60d3406980cd17862b44197893d055222b401588a68553034c06687e8854f13fc276839905ea13ec1a68acf177e2fc4197838911350a861fb83f906110a560078f12851b0934140c195026d096653782590bc23fea13ec125021509be2648432849f115c4f1423b87f6143c2e642378662148c432831c846b021409c423383ee043415f82f28463) (ReplayFast.packedGroup 6 0x21322aec5290ab902560b480948477077411d46278516189a269c49d10b5115622a87ae8587134c161459d800e1672265c5f1099617b2360c331022e1b0450647c58f8a0482453cdbb03de36a2450c139026608fc08642bf857e0ae403944918992132c2c44041808200721d9c3b30b1101061848453008601040cd84909137323c0f78ce2912335dc0f88d568e9f34b40f88d3e881b0f6428c42c1881a1d3a159c2c1056618ca447c4cb117d223631c84c50c650dce27784f706e5222e3ba8f46911329e41e0488783660f4c13d85f081b3130406c84368af7084c069857b0a0d22162378566840b085c10282f28e4305943904883870e2a7c7a3487f8a0a0c5243cc32b03951fae80e87870fd504b609680ee8eab0cc43aa47c58a52065c3e2855c8ca7144c45e46518ca2194c1bb4813810a007227cc34909f2023402181290041203608681308fb706740984167852e059a344c68916951d4e088811318d916be0e085ae8c4f189c0a34643841e4052218c4e909ee10c22e7c1130d3117360b2853e8b770fc41ea428d83ca3e2c183828d0b99164619685908b5f204c2d7458f8be217b415b88e08aaf0f5c1ea841b07da0c222a3c813141114ee28981d9050f0a1c0d945178a1e1d1a276c63d1ebe1ca429586770a8e18cc23082510fb60f2a1c7c58f06ca14ea181c5f10b7606ca008c4db04222e6c0db8011030909be1968303141d05e6193826f0649031e0428072818b031c0628178871b0e3c1c6431196da0c4419244d786f61f9a1d1c3830b710a4e25383fc849f1b44032405f9f421e0c1278756801b001c3b7805f001a21fc60c8c1312563032006c05f001a001c1498c1918460f7c25a429380be001c60b8c190c3a3032119c0ad0287292403486d90fc1017e3b780071836003417a805f182e1d4c4118577184609f4605886f0bee304c1ff83a280bf001c3b7805f0a1a307460d858107fe20341eb405f800e1dbc0a181d9182606e417a82931816017c3a985571845017e003829318161dbc0a181d9182607840dc8fb918360bd41a78c17065a16041d383ff03d2017c03083d30466012c4604293800e1dbc0a181d9182607840dc8fb918360bd424a84d7182e16041d383ff03d208cc03d41438ede3ee40038c1b001a168c17a80f701ea043c0a183eb07de183c149843909ae305c196858110960ffc3218c2289af108c4374293852602a20a1c3d500aa0a4c3bc400d8ede00340a183718a2207941fa808f0b9e015414b8778801b00340a1c007184100360038c190ede001c60d830702463e2c0a6800d03ca144409e8f4109da0b340a18c1d10ea21e41b3851684fb09f40ec84d7036a06cc21c803906e11dbe004876e8ea71084193875310dd21fe0ec84da89af076426b487d88e60e4243dc4c108fd21e6629892b187d21d60ba876b057a0432439c32d0ea921ae10c8fa08c0f093c303482186ce2082434c32d16a9219617e856090c70e1c29f427d83fa09f242fc4f71fc51dee7c18f150fdd080609d84db042208040db877b021918ae21082ec8af70ca42f984cf056e15ec315485b89860ebc1844287856203dc07a823f050d215e03e806290ab101403345c388b21fd42e14853815a10145bc484d8a1e173c0da87f300a9212e2fb8f45077506b60d68aae908711cc14a484191aa03d407b819505e520f60f88a9c90770c9419383af05a120e6029823d0bc512ae3a684ab01ee0a3c0544837864e252c03a808906a920d610c80811dfa01ea360c6c1002520ce2a883d2906302141df45518aa2014c0288b1b10610efe010801b077e0d2a0f3c08507aa0f4c0298051083e0a3c25081e7048a12422f1c5e300a520c614781e6905f0cdc08c810116e6148a416c4250be120ae3518c6286070ffc5e6830290530b8417381e6904b0e043aa4359953a146c38585a906b10b8e21282e30d45208e21182ec90430e0c26a481b82d20bca409c79f08a120461b18294901f0fcc245480d88c20e42405cf1d00a120160b88925107d0bb617683d6900714140d6880a8fef083c08647f38516059a397c28505621cba3f8c6770a56160a3f4c2670c760af40db47e786820c92006c00d16651f2613482f28f8b06741de47b3836a08723d7c4a3076e0c223d1c68f13711e666fb8d3b03ea36b23bdc28505660bca3b9c46d05290a9e1538b548edf001c607475f9e5611621b5c77d06d510be266842e8eab0a9c18d475388aa0f4a1c6c38d061102ee05d80be8e8f0fcc25e4737810a013c14980d48e43291438cc0ad1f491b167c280688d8714bc2968682823b0e1c08e83608c2f04a409582f289f714ac3aa431189920c441d784fa8bf30f4c2fc83d68c0b0b7c12280d48b7311b429945b787063f122dac32d05fd15261c1899e897b12f41e945439efe03f20b5c11707550036006816a897b003425e4193801a064a02dc00d00b513ee00687468543003415041c5801a071204cc00d013108ce006823289db003443a44eb801a1522064c00d01910576006815c8923003458542d1801a0b42243c00d0fe50a1e0068286802b003400a443d801a13aa205c00d08790c26006830885e7003417943ad87be121a176c00d0652130c5be83d30aee1242174c5b908ae095c307820700f10b8e10c810b0be209342dc84570c1d0b6e0f4822d87fe2922069c213036d)) (q (ReplayFast.packedGroup 6 0x42c00d81e900fa021464080631931137628485bf194912be1c186a0893307a40f881ef197a17fc63d432f90460bb43158c7b07fe201c65e430b87fe2444659426f866e3e0c80e80e512ca0f64659826f07a61084658407f80fe15b2149c1c1045b0ea426e407f80fe3074002832e80ff01fc231832f000501fe03f8d110526332c1a285a301b6070428a822d021607a477187270da20e4c1ff84af05e2341a116c07f1a220d142d180db0a2a08b468e830b078108b61a285a503e6295c683872707e60f4c3ec822c86173e0c03f8d110526332c1a285a301b614541858cfb0932341c1f987ad07a512663c386d7078a101424c430b8f0e1b5c1a285a301b6145403f8d110526332c3158b6d1a0e0ffc24c4293868a1ad402f879280ff01fc64483450b46021418582930a290c2e644808500fe227c1a285a303460bd428987931a2220cc2f181c11a0e0f64185857f03d2086477188ab1a3915fe409810d206222541ff83250b6e33ea03fcc89068a168c665807f0f26036c68881130c6a07a40f88d1d0bfe33ec042903100e60ffc212842b1a0e1384195831d0ed2289465044e1810a204c010819b02620b5c05f44af87fe10145b68cfa893304ac09480590b46068c1e483d90bc601f400c825700ce0c3c0f4880d099613842f683250afe21221c9c1090216193c00d434583fe1c5468d432f8ec21e4c02f8ccb196e0034174cf3f024e042c0f484630e5a3b8c0dc813d14150b9e37583d285273cfc093801a849b0f7c31340e98f260bd436e8505037203a47cb8cb1181e31ec10dc08510460646029804f156e0a4a074c1b9196e332c6448c1d024e035c505409180120cac391835080ff344402fc7151a360bd403f8c1d01d233ec196805f1a0e024468e85f719f60e0c18d87630f3a148c087822b191210240fa8ad8812303a467d858100be341c074807f183a03e41ff81910e2a0bd428a83d707a60fac10d85f10bd602442628fb7046318b44f9421b84ae183c12683be8123086c16f823d0121086e10d860f057a17aa0c8c3d305d217ac0d0894a80bf03a467d832d0e2a01fc60e8d1b07be244437983ff0806322468e808508d6209468f8d1900be1e0c17485e109de202a074c0e91a3a01fc60e80f9065e0cac0c88d0704620ffc2038c890e2a346c68e82f50a2a02144a290311296212c15d810f043b087417386e0832301fc60e832f06860d140748d1d0e2a0c5c68d819105da106c0fa83ff061229243ef86d700ce01f41f78a9b09420142197c0e91a3a01fc60e83170e2a346c19383ff0462341c0c881f5095e292408787df09320082118c7151a3617dc1ef89770f021dfc3ec879f0bbe28240f481f103721e12074c3930e2a346c3158d070f2a328203fc7151a36045c003833700fe1c2c3818f83203a1e7407289650a460f6468385f707a609bc68e842119f501fe38a82f50a2a2a740f4807f0462337203fc71505ea145407480ed00fe2a740f48479000e045c0058d1b180607bc68e8c890bfe0cbc67d40e9953a07a408b87150366337460181ef1a3a322407485ff90b2095c45240e98e2a346c54e81e90366337403f8479066e001c08b800b05ea145467d834f12f603a4197c5ff1f064074137832e8bff058c282872b035209440a5407f88f22a7415281e9066e001c08b87151a362c1c0dc83590452337460181ef037e347464481050f72148429187a30bea17fc36f88a50be201fc67d83ff0d811e160d98cdc8e330ffc487471589761b72313c0030fd907e61ea8509036a189c0fc4695843240c20ffc7851a36142c67841919912208c67d401b8042006c0c8871480db01b40ff469183ba1eba2f3c6910bcd19d60b8850504024054402876b0bcf29ac194429d87061722139c1650e321f92115c495106106060c087611a22142c67585e70e5506063b08d110a1633ac004867504861d8450f81c103520a74688850b19d62c0c57f8ad502020604139822b0d2a3fca4a2c08503b2014c54281b492871d8449fcd110a1612ec6754771990e190c66d47618a0a34447cb8cb4865f3074683832f12c9179e00483a88b97040452880fe84871dc468841f987a606cc2e582430bce07e217fc3670782407417f43058012120400187750ec20c12317c1b9178206b216dd01505b60bb2122c23f048a06ca1acc1b90c5e0d6249ec617021102ce12080b29277141410889411273052c20581b49253099409d82f28553352c1548d928d57143c16384f710c117762fb86ab0bb924961fd8052921b0cfc207832691d3042c086810f02c623a2449c89316d9240e0028c1291ef02b449a43b984960ee2474c53f133a072a338c10d0ce2192416c821e8b4b17dc20381f30b4a295a473c341138d235e1ff8b6c8d0f141434383ca8a6b07a429a48d183e218d2465c70d0fc9232623785bc9187216c16786fe89f7141427d48c183e2044c31ac635143d21760b782f289f7214433b885d09f522fe10280c89173144c02581df1f620c4a45bc1170ab120ce321851507e620ca459c1c110b522c62fb8f89149122b621685011296021426880ba8f2305943c8411f8662045c3d0811e8d37001434d48a989922342143c2870369216e08c884d800a038a255c51309551d3e426874e89f313dc27c418584220612078c05901e1213602c88b686230d0418847af87f6) (ReplayFast.packedGroup 6 0x38a050c93f0052028412183ff046e043c08c81130976004441180290a1624fc0ff8c81198602ac16d82458fbe1b5c1c94237927e00a4050824307fe08dc25d86b903fd08de00888230052142c0f49015049e07d411b86ce8487142c25d8cf2846f11442318f350d5e172a118c3210836103c4118309076a007c00e82450262012c16c8223036506160dc8fd0814b24fc25886cf02d6302a03fc07f19850286176801080ff153c608404599e6349c6118009066e0d64050402b842617fa014cca1006233741a2893f002214140148d190b7a2324228846108e6341c3cf84bf1a3e1474249862f1a3900a6650893f01b60d142d1851500623374008850500fe347c33a84731996044c480853302c600ac014837b0b0a1f9c2c4804502660684451407f868a168c0188cdd0a0a09ac0da81b7177a07a433286770bba3472008c07f002202946828185001233e4121818506161bc438e41859a22142c67540a580fe02941188185046e084468e850b19e508de80a81848463029403f80310e2a08c467082011a4d08c611880a5002201fc018823719b208046864237865a00241ef86c90de61d643d0823719c631fc3188219021e148c2fa87190be108de3218201191d08c6052807f0062335c1008d00814b004403f8031014a33ec66b8cf70a12142c3218cff19ce320c2fb83df080e3b843c087d904610296008807f014a07fc1978185080608da052c01100fe00c438a8009065a0d2c1de8cd90c86029464243bd87be2452052c5f7065a102405287690fba08c611885de86970cb46708d0b0c86169c646430b80621dc2008c4bb00210b9e2cb8582846307a480a4011802201fc0ff81850c861b3c1738cfb19da34742048d110bee08c460e901503d229243ef86d7202a08240f48067072601f430b83f303aa014a173c50b19e6339c6758409046f40540f486b88463046411b401180fe00441008185806233742858cd4802301fc01880110402336c23e8cd680230f641e980090e2a01fc00882310422136c0db8185056e05dc470423187a60ffc0188cdb0b02335a008c3d307fe0f5438a80310022336c2c88cd680ff0c2c03f894300623304665850b0a12333c1188cc7198a332c2858cc300120b9c1ec834a85cf0cb4173434b9996142c23e8cc284633314661800907be1b243ae8f5f0462330c0048cc5065a0f7c3098c7d01b63044099834f02320eac4bf821319a108c6004832d0c2631f404280090c2631f4487890b07fe1794668409987a60fac1eb8099098a04ec01e804b046206d201ec01d004200f4098432f99d2142c683430b928601fc142c70d0c6d01fe49f807f1996142c127c4bb198501fe0f48031022601fc12781810775093e66b8233836606e477f41819dd203f40b187a11dea14141968a0f0636148c29083ff06f617d43ad858b0ad617c42c28d2280ff07a403f81f50302142c67d80310a1633740d981b70a1632841428251006233741358d1f015a214c6838f9507e611843bc83d3013e01441ff86e700fa093a0c0c1ff0b4600c466a8cf30366073c0db8a670cca3264128826b19ea11cc3af40ab983a142c60a407f822600c403f850b19ba32240db81b303723f4400280af183901fe0898cd5190206cc0dc8fd1036e00140578c148063141403f85090a163e5c0c0856d006202ac0028009182a07fc66181130d6a18d464081e903e2021481880c719e610ac27085ff083210941a584f107fa202a055c0310ada01fc0c087930a0a3e5c65585091976142c0558cb1192614242828f971956126465d830b05da18ac41183ff197a08cc63d430b8a0a3e5c4958cb281571dbc1968c93015607a40f881ef197a31ec8188425061502ae18b876f0a0a0e0c516831b02c61da43b686d50e523d7c3578a910f2a03fc1288cb3021e052c11587a510ae31ea018c56d00fe06042828f970a1200c40048cbb192602ac1968383104a0c6c65c87630ece05c43ce8775021229040878cbf0a4614842fb858b0fe232f2055c56d00620024282807f1f2e324c0c080ab03d2142465d8cb1077a32cc19782ed10461f7c1ff8c7b0dae1bf21dec56d00620024282807f1f2e24ac64940e98cca1772055c56d006204340b1807f0a0a3e5c004800701f2060441f8c9319720f041c384631f061b1c78a8b5b0e5a2c1444180e9035100c62b6807f03021e4c0ff83c10a16001460a85051f2e14243638787077a1cb450f81e9021a058c0188c81107e157c4978cee806304340b181a3010a40c42a8807307fe0f6405583c919d200c4411838319cd0ef636b850b000a30540e085051f2e14240d187d70afe0ef42ba8c810aa20f6422a85be8aeb0ffc3f08575100e33ca2bac3ff02561b5c0d184550bc601f4032855f815a326222ac3ff0f0e3e0c1ec83c919d210843e38ce6877b04ac094810f0fae1e1c36b81c10a0a3e5c28585090346189c640862d19e6193c1ec85b30b6218f42fa85f10bd607a450f87251e6a2f840a683bd19ce205c2db8ce8877b0ca419384cf08aa157c2ba83bc8c9f04ac1e985e319d201f412b80190be20c9c0f4885519cd18b60e085a514122f346744627810a40c42f1821907b216fe5048cf28b6f043c3eb81c10a0a0f4c1eb83d907d628243078cf30be217ac0f48103098a287c3928f3517c20534118814a8aff142c0028c150212))) (q (q (ReplayFast.packedGroup 6 0xd04529804b11e907fe20287b483f30d0409a41ed800e302a0e3c25b0d61062e6618c15022e33aa096c055025a01420c2c009196506066578005182905ae08b8520825b091c191412382460494179410590962c8c35c41018d1e1a2c3468aaa81cb141407281b681f7141413381b7036a0af4072c8031779030e20187c6818305840a540af94d225040db40ab8a0a160c5c480a5899e1a02050c06f0186007204cc155025902461fa81f8806340541048031021224f4282805f84c224e2018d01503fa0824018805f0369023667a84731931017e0b4804984c20bca018d01503fa08240ea881a805300443c980310052337465b876100be332c01bc27d1e7e07643718fb68053023402480110f2600a42828f97006e32cc3ca8c92811b00442828f97006e32cc3c9802908c21832024c77f0f3e00443c980290a0a3e5c01b8cb307be00c4656804908d632fa024c50504d606d431c81b90c7a2e8a01bc0110a0a3e5c01b8cab0022012465e8031195a190c63d80290ec2324c056901503d2050c1ff840905da32c2024c0110062080465640378a0a3e5c00887930ec200dc63d882319620cb4022c045078100de07c8031002214147cb8cad00521e4c3b08059006e32f402483d902d6303c0488cb10aee0bb4162808d05da13c41a18231064902460fa840909fe283a046c41b15360c22024c1f5002200a43b082db07a500de01880110a0a3e5c65687930ec218ac658832d006e0f4c1ea83ff08c2283c3b386e90a0a3e5c024825111da324a024c13b07fe14147cb81b5036e07540f4820d0bd21a9406082f302c60b9c65c40378a0a3e5c008862b196200c465683d9006e002c02481b304f617c41ff838300221e4c3b08a0f0ed21b543b38fa30ec61e741968c93015a2d6c3e58065005e03ec0f6818a809314147cb80110092043c0f4862b19620f6401b80f9006232b43c982f507d60efc03e804b036a02441bd873f028a0232048c0110f261d84196831b0ed21b540318c92811b14147cb82f70b0a17a454b8098809307a42828f97002218ac65887930ec20cb407f870b008b3e0c33f4037805200443c98761181e1dbc08b80e504de1d643858b59030100a600886dd0a0a346c7cb8cba802300c449f80290a1200dc00881ff19c214241008ccf0226002438b85090402333c0898232802300a40088045009202bc1974049802218ac01b4045802224fc0148037006201140468009012202842a580488143024408980090df63ba40c28636812308043158cc68093044c31b8a51020101162858cd5008a18ac66c850b19aa01241e483ff01220c9a024c50b19aa0024378404587b20f7c2458cd8806f00c401b80290a1612ec66a40378052142449f8105006e044c02481ff008a349a024c93f006e044c08c810f020a00a40088049184602ac60885f70012190c80a8c0b03d2101c3f587df0bbd01262858049011b0024126404999e6330c2fb8643202a32040f48407048a177a01bc105014200a42858509127e004401b8049014a33cc1ef8009038e1fac37f8101037206cc0da8191056202cc046822302f200640a28108838f02140c881b905ca0cac0c440a5814a02ba0c4c351144502be285861d1931029600487eb0dfe1ee43ef80e314a222c2024c037020a0284014850903fe349c0248045808a333a024c1ff001200a428480a503fe002400880290a16142402481e90d3201fe0dc80850321012605781b6806f04140148509127e00c401b81ff1a4e3084004833700fe333c02485fd0bf6062402c81c7030b07a40c281b2838f0cdc0048a9d11c61a6438582790d7e071c00982cb0e6506260148509199e07fc00480a5991a152c5f1407f8a12349c022c0090c86405464681e9080e137201bc1050052142c49f804519e602ac01b8c81080e12c4661901503d2292416787de806f24fc014850b008a33cc2fb80ab020a0284284801101b6190c0998cc300fe01241958327109e105c01b4049800a146c29181e90f7619340d940378052142c1ee83db00222bb4574893f064a264419c803711e601240dc85ab068901263218cc30d3625f40f4804900e6082c5e54037806e1bd437b8f9b0efa20043a88189132e154c26989b51356119c14f4037845e00dc4da827f0aaa25e203fc5f7014a213c20b89a307fa121427884a3094e12941aa899711e626d44c8822f074a0dac37a4045820a0284014850b0a1224fc00880db07be01fc3218133008a17dc1d58abd014a213c20b89a307fa1214278849b094e12941aa89ab11e626d44c8828306660cd423287a8814b0c9c437845b156e268a022c04519a101fe08283df127e01fc2ce8c2280ff0f7c014850b127e00441d58c0b080e0f24052878100fe1e843ec901503d222c2082c0a10052142c284893f00220cbc4368d0d001217dc11b8c19066e04644178523037204143dc4237801234341858237064e0ffc1a58351190a05e42588453198e093c80a86fb03d21f645244351864a1b94409434b864e0c94264834b144610ca1a5c32708a6008211bcd0d0bee0024195845b0a461ee43dd901d0e020d4412780e307b200640dc85ab046e0d164da87f303690c2e0878113198e04240b1901503d2190c642800906160ca41bd839919390c2e68682db87fe1ae2127c0e3048706e40c842378012148c3dd8701122e) (ReplayFast.packedGroup 6 0x31021d5cc33075634ba08fc4630e5a1194089838d08b23d7c1dd8ee9023e20f46e0884b065614521c6cdc5092e37f2119c38d04660fec23681350656113c089846308a21164357879d1ebe03fc29185d71ed9113e09a832b1876373c147864b1a6d0fee6e28dd91bda05041dd438d8a1e0c441198c3b08aa30ca119c38d0a1e0fec119438d800a371426e8dec85b70cac09a40e38afe09741e280b7029e11e434882db01c60e34231846d07761abc3ec83af0962118c3578be307761f64228879d078a00d448081e902c610bc69b8d3d1a663bec2fb85c90806241c2c585db06f61e643328586885f031c818819b089e10ba258c4591ebe044c28d8dce875f04cc61b8c4109a230ec201811309fe3f021c6cc451bfa37646f6840302260ebc258832b1a82066e0cd84cc81c7002c08880050266038c1c643a584a206ba1c6cdfd1bb20e946f642db829e11e42bf825d05b61a441c684591ebe3034252c3410a290e3e4d581b90c0d0e366228dfd1bda2db41a083ff072612c46a042db8aae053a071c46308da003c38081e90a12038a13fc773147a11aa12ec14f08f20e3c12e82db04fe047c1dd8ee9071a18dc231872d1b76287c6f4438d83d207c42528dbb1b8230cc089884b071a031c195841f09c1047e00781f1077636ec08f8db684ff09fc252800f002e30ec6198c410d6a309a13fc12d084609fc804425d829e11e42bf838f0826376c6f084630226212c3578be3065634d412e8dcd01fe0cc40f48c39099b031c81884cd09c109761c9825c8827115c1a9c3f31f2a0f4c06c8413083e11fc27884f309420c3c48e835288af04b41f98f9509e60f4c20d847e871f11e42bf814f071e115c233c51708f10e3e1c782791bb6373408983bb006a047c0fa8c39051e34d21c7c50f06ae0c4412e42db9bc2119c6dc425d8aae30e20a7c57f08f20bd46cf85911b2a053c6c681f104ba30bc1388d9106222db416d83a084e3100c0a087811ed909760f88552829f36543488d9b08b21ec40d1846d1ea63e443d385f716822cfc7e58d97029e170c5ce838f0c3616b413886690cd60f6c1ee874504b916462bf84791b2636542c88d8d03e216546cd86b907fe0bc22cac5171b2516466ca8d9f04f2366c2fb84590f623f2c0a78b9d0b5a06e41ec81b307a607a416d43f18a16262a13cc3f1151216ec13c887a8aff15fc6534585822608be11780348aff324c23c82390b0a327c089857f11a2325a2c2c51d03d20a1464f457f9bd211546e045758aae30ea2b5c34d1ba9157e0e087348aaf118c3808111000a003c52880e281d314bc0744553822e00d21abc357151111e623c8c988a9f0eec77a853b869a11843d683d68a37100c7b6451589a60c9a284c1b9035e09443af84ff8baa17644d5884f134913762a5883c89a70ffc7b644d18c6e30ea267c1b900f1131e12884c3829a052a252c1f103ea34ba251c9f90e0d1266089848b83d200d223ec22101f73f1c13580fb02a111e625d8c9288cf07040f883a688cb36ec24b8de888b70ffc81844579bb636e422ac1f1050911161ef87d488671ff41e044198a1605c418885e7021202544504079810a1cdc02780531e12052a039c07310ee01e220bc501085a01ec2688834824320ec09043fd800a15b2102c20505e6165408643eb83ca04d400c89248293052431f8363146e16ca1e8c10f032d0f2628983fb05190efe29d8fb6851f143c04283fb062a2474029828f1fcd0ef60888463006a1c040f48a3f10b50d2e0e0834a875f289c5aa43ab86820e4a1d2c4030662289c5064399871205942a1419b9026066c51143939026288c1c9819b833608fc0984393a062031c21484e085c71a8c10c82e307ae17cc28384c50c523c021c6c08520620fcc41c421d9296021481882bb04390db6263894a86d702142f141e787e6079a1acc1b70a1e0fc410083d51176130424f8fe8856f141c0db85ed056e1b0a1abc4210836103c28783f104f2099c184428783b20a1a1a5c0050d3d00860d981b50562088c11f824100410a9e19f83ff080a34ac153831b206230ba18dc3bb1dea0cc433f42a79a560eec77485a303d2081c10c82131b1603fc54e810f185e021451185e306560f64153846b1b3d0a9e1a58d8f07763bd4412831b054e0c746cc837b1b3a0ffc7bb83518a161aaa1a5c3c1203a11647af83df079616d41ab887286930c241c6834306490d161c384b2848f0d24123433f94fe0f0219ec3ff07aa11843da4339822e0ffc21284211a5636440f7833100b90cde33b878308ae0b9a19ac9cd019d0cce1c383831d4d06f634681c1037a1802197c4c906110c8e7bf80fe861711b42398db880eb02ec03a42f786623de423c42e78bd61d5c2f942e5876a0a82165cc4b18ce044c624407b885a01ea141c25b035104b61f982f1061e0d0414183f30836108c187833d0642155c0968308853f0cfc55b830e85070fa419f830e84ff09f41f9849d09863ff213ec3f307a109ee2c68cf8802f0fcc00b412d894204b213cc50f1176127c2dd40178682093c18784f3002d09be7fb88811391099e19e8312849f0cf418783af14990936554888f1525027604e8054848f0d1c184424588ea2a6a11bc36d068e1112074c26b036e06d45de81e901d108ce18a83630ee508c62898746845f07a428e420d861210f420f83d68417)) (q (ReplayFast.packedGroup 6 0x3d7c69b84a510b202d461d807d065604440028012837b024c007847901c606f464f822f0472044c1dd8c9b04cf3ba477a86770a5603fc07e81e902c63e843b285888473137c1dd8ee90472326c26e8ca28473044c2ac8dee837b11e4071809300c2003c1e28239037a3ddc17a84590e5213ec1288c970f861e2a0dec0e308f2024c030800f09be06f411c826716da0d041ff8427064a0e5c206824e84cf114479a83bb1dd2044c133866d04e209dc61f88b31be909de43c80b518f109c66f888b31879099e6df88b7186508e626f81bd1b1a0eec774816b185e09dc54e820704e106f66ca8de91b7607041d381e9114e17fc69b400f80c2024c23c80e30a1e003c11c8fa71f96099c1538113192e0b4c14781bc85a7143c08984591ebe114479a83bb0f423ba4169846d08d63db41ec83ff115e03fc0f481a50be2216c2fa8c3d187e163428f42d387fa3112153c3c51b22367c0c38d9908d60a5441283d906c60c32133cdcf1bda379c109c3810b71003e23c80e30a1e141c0308093078a0c44099852f1f4e3f2c05b821304ee044c1dd8ee90f420ebc007846b08da0f64133859913520a9c3368d3b0b1a34e2153cdbd0b1a36fa13bcd8d185e36646cb811710f200d405a827183de34aa109cd95187637b46f3800502ff11b42b34061812611e4071806102fe084c05f8c791952326c11bc46d03fd08be6c882a71b35084e17a8fc70a3a07a464f82851b220a9c1d041bd8776116401a87a11ebe07a40de846b1eda0f641ff8313089e17c20decdd91a82125c6fc417f88f20184049816b96da0d041ff832506f6135428c836307b20c3a030c0e3012611e4099806102d615d4348858507763ba41de8c4509a211b40f4813b036e084c533416b9b2a364415386911b3501861e2816b0aea05fc05b8691077611647748f5f0056044c09d83bd188a309c268846d03d20f34553806104ee24d20bfc5850ae905ae1e28d95185e045c11781871b3e1a447a980351f2207a409d81b7154e0944241409381c61744049823704e2364c5a68ddb1b9a36e408983bb08a2240401a8ef50d7a1e8479a82a503d207bc0f58d3502d630e481883ff13ba066a0b5c113000a0cc442d801302d6148c224817f037909c611b809308f2038c233827109c20b4c27982db1b9d0b4e351842507da0fa41eb857b08fd09766db8dd504ba30da138c47904e20fcc7ca846108ee11d41238811061d09c623c80e308ce08dc04984df04e210fc16982db07e60f4c1ff83bb08b23bd43948a0d071d0b6e6db8dd50d6a34ca138cd951b1a36446cb8c2f067213741e983371b3108de049847901c608dc1388ddb1b720b6c6f086b5038234d42168b6d0e6a30e216dc50f06220ff461c42b7884224345be843d097d08de4078d92812711e407184ff0a120b6c11b8ddb1bc2373408980931bca3f2c22c80351bba1fd40f4863f027606dc533825109c5024e26f8092846f038c23c82f505e2146c29c8113046e0c7c22c80350fea07a444381b3036e10740e48251056e17b4332878b103a32a218fcdd107060eec01a8ef503d20eac18f44bd82ca240211bc50b046e12f41f683e906121074508857b898a0b9a29ccdcf09e70eec77a83f31f2a0f4c1ff841d063a11fc19584f3061d146e2ba83bd18190bc607182f108f1145619b83d285e3137c297851d029e17a417842db8a1e145c6ed8fcb1bba0b6c7d38dde85b7373408982db0702191a284c0e30c56327227fcd930c5613866c8833d87e60cf41e944dd87021732266c6cb06c112c61a68d90892f0e0402344658b1e06da1d7c0b5075e113e1958692885702ec41b43fb8a020dec2dc421384a219943af40d38222213205fc0d3042609940639031085602fa007cdc5188a35040f7800e875f140421687d087570ffc443438f984e31041be8c32860710b410983030af5081e21680b50bfe1e0c1038538871b17d42d640d187be034456f42d39b7637a469b834b1875024e297851d04d607a40da8bbd0cca19dc1c180931bbd09c631580e2829f01b47b440e388f2038c6d8814f1b4e09c46d980b70076118c22c87011ebe0b4c1c784a507190e3e6d48db11b5e17dc6c58c31026604641c7885a871b146c6d242d38a1e09f62b083d910220c52138c0e31b62053c6d382711b4a09e61dd8ef5018509c60718479029e09c46188341064a0dec1c9817909aa0d8c14f427181c611e46d882391b5e36a46c584df08c61c0407488b31b41097639c88b2829f038c23c84131b6236a46c584df029e369411c8daf0bee1164394852f01d236842d787c30c7a09444db834c829f137c6d88d8b06ae208c6d78d2d08b21ca452b80fb1b41047e1ff846104f9038e23c857f01c637fc6ce811f1b8637ac1dd84591dd23d7c3368d3f029e378c23685611eda0f641ff83fd188602141478233907240c20a7cd9d1bd6370c231870107763ba43368d3f04f237ec45981e71885047e2bf80e31bfe367423c86911bf637ac1dd84591dd23d7c2098de308da047c62184a51bae18dc0f4842f1a7e10147b6411f88c61c047a98f9110b6003c0dc81e9035e0944169861e81c715fc23c814f04ba0f1405b80e30466118c396838d023e0eec77484630e5a11940898be308da11647af87d907560ebc1fd849704e237521fdcdc11a5e212c195819a87570eac24b8f6d11ae) (ReplayFast.packedGroup 6 0x4c1458146802713d40478a8f0cb621ea007c00f08f2004c083811900c20654095817702e202040b4883f03d20bd47d383a703821e2a0b4cdc51a5e36dc6dc830b03fd04ae0078479020e065403081190026080409581c9033205a465483830b7232720ccc3c11e2a3e0c28781988393142c1e08f831e2a06663f7819f1e8e374a0cac0610232004c0c384b080c3041c0098479001e080403081710a5a094c41f821702d62284170819504da052a0b5c31116da142c0de4061802604640078479020e0804095819903920acc005831106822db42878ca5193e0c941ff81c1055a0dec4cf816b00c237e20e4c50b06220aca0ccc01302320a92095cdbf1b8a0c2c2de4119820e004c23c800f1f9604642968171037a1dac33d89f2823311e408380130c563f2c08c812b0a2e0f047c1853b02d30eec3e08dd91b9e37546e88dd30b7a0cec2c683870add04ae6c8822f1b31046600784790026041c08c862b056d046610884db110e0d640e48464820f004c23c800f02320c7c0b48249046e068c0cc81710a5a041c084812b107e087c7e58874849305a4009831f023211e400782e304920acc1a08b6d064a05e426484f7072d09266cf8d9d1b2634ac2238d9882d30c7c08c801308f2003c15381691bae37fc1d18de282d30924169816902e214b441f81e9099e0e9a0b4c30d08a21e7c1478ca503823f2c5ce81690c7e32a2186cded1b9e0a746ed42d38492025415942a7863e04640098479001e0a9c0d1830d0622143c169430d85c60ace1e082cf188a30e412a8c3e854f003c23c8013063e0b8c152c1870b7a3662083c1710ce1029609c8106812b05c408d864913ae025405282c8846b0a9c0e141f7870e0e6a0b4cdf31bde37744838dd08233325c08c8013001e05a40fb8235046f375c6ff8d3f046e378a11ac1f7049208d40cc805f907e082402f4199861a34cc0cc8dcc846b0a9415941f7841e043408581f700e60ee411a4169802604641a9847880bf05c4296825300be24f208cc01308f2003c08c8d8d1b8a05a4171830b0b7a36fa0b4c3c1002e0b3c6194119801e11e4009831f05c604641a08b6d0c860c940bc84c910920a7a08cc00f08f2004c18f82e302d2324c08c833485c7070c20c883e82331a4464e82e3194a0eec80a87a10fb207a445886b90232101c61343359bfe37dc12a8de282d31fdc107816900e6042c1dc8138863f11e40098412854b0eec77a8383054a1f1a186c3bb1dea0c346fc8ddf046e34ea186c381054a292a159cdd71bb2067c61b8dcd000a1ddc699820f107e04346e9816302390a9659c84031a6909266cf8d9d1b220a746c940e9881215a2061c60b154209240d94013801e004c23c82291f9614bc1528c930d66325c36684590e52329450f81e9021a058c64f8c9b194632841c1853e80db0cc42574013854a004c65383bb1dea32740618c9a8027003c23c8c93054a14bc03686b3193e004c074833d1bad03a60e0852f0bee0cec1d385af04a207a431e883f021a0acc319888d0d09004e009856a80db01b40748db71b8609e46dc406d8a5e1acc7e5806d056f0cf46db42a5992611e400782a504023f2c29786cd056e1acc64f8c97055a32940e088c302d6018465142ad9bbe37741868de0854b003c23c8c93063e0a92153c1710a160c4433842a58a5e1acc19a82a5054e327c65281c1055a230c621834109f205e2156c7f918f10a9e6f18de1054e34d2152c52f0d660cd417683ff055a070464f88c3054a15f400b8c26855b005c1564335992e03a629786b31f96329464f80e9194d0c7e00784790a5e1acc649864307820b3c1698c0c861b0704030c06111d105ae0b58c3c85e30fcc1e98f9507fe118446642e594e613620ccc1990ba50b8e6f68c3b1a6e11b4002877685b7101c7b642d386820c945b68085003a154421482e4855b0f041678c40854f07cc46d42a5802e310a13bc263127909c619a84cc84bb16e41e0837b0f0e134c1944255870e16e211cc219082d08be1c18661202e14ca116c379202e1332114c2110a3907ae21282e2838714b4129883f02e2249c2f38582837b14b4402409183ba02420d8c535107d05ee293826b092614747e78b1b02f604240d6c40b029505ee0b482ad0cae0bca071c1c1001208b2069c987077501b67e3852f00da09ac28e8fcf0126053c156888d1276094a049c52f00da124c0d6851c80c307a41d3401388c23e52007cc95012611e407185d100c2003c0de801301a608bc06981130776114422c8ee91e6a3d7c0bd81b10cda32a42358f6d07b20ffc0e1833b17c209440a689010ee6058c1b1887f0295070e69e878f01fd06c66e283a31b6d05ee06984591ebe114479a83bb1dd2044c12e80ff01fa0a940d8827103d611ac7b6843b08020ff45618ac118820cec5f083dd04aa05ec38f8773073e16e20d8c2a5168e2d146e28dc1186611b442d89d5066208a40e1817b0c9606c2069cd951bd237b46dd81c108da11441d384591e6a07a44538f5f1a6e0f341ff903101a630ea009c093037a003c030847901c608e400983bb08b23ba47af8277094a2db46e2842d0cda350213bc3fd181909c66fe88b3188908e607184790126018400781bd002636346cf83bb08b23ba47af84a5185e2a740f783fb1a55004e6ca8de91bda36ec0e08451074e116435d81e9114e)))) (q (q (q (ReplayFast.packedGroup 6 0xd1e1c3889c8573353c15c8d52837f06fc0b28d62867b0e1c0b284a30ffd0ae61c381650735076e23985bc83af1ae46c186211b0d05b6179816d12790306249851d04d6076c0eb815105b20ae406043399c060d5c70743378a26005c4868fb907e604b47d784ab00a10c8e086810903d2043c08243138382151a181c16310c50aae15583c0836306c412942cb848a0b2a160c251125909b65be883682f7036c1364091845205ea009c09100250ad613089288567092c30241bb89ca06ea151c3c907d60c1a146c511192500ae181802a83031dbc0c04273876222a2127c0db0021091e288828c847b18ac11a409590320c9c1298095003201d211bc83f0bce0aba116c1e903ef096c3e98a40838b11cc26641bf9ace358c0fb8d688377127c0e283d4822b07c41d38a390d72177401a81bf03760a8c25c81150d1108960088cb284173ddc73141f988de003a0eec1ef0491066e20184051acd05a61ff832b14462e0481840118022003a0a7c46f01cb0e0429940dd98d63a240fc8ec2818f0e0447e40a9870e0d72051c2d90669004600880c7067a028c054856c818f15b400280a30022031c05483f30e8e143c06e8c5d18c2314408986b511a220ac61440dd8e8e143c41182d31205031e12280a907e60f4c28e80bd101502a60048180814700440548245018e002406e8383014603940b483f31f2a0f4c230847707fe053c2e24169870605a405681ef01761f2c1ff83d3151e066c19b8e8f0d6a3a520cdce930d6a3a620b4c383048a357c6b3811302d20ffc20e84110732150c1848d6302c614ac33b83b30fe105a61e983d7151e0cdc23085bd1ac503961c183170ba20acc64083f31f2a0f4c54c846107fe039206ec0110152031c004824501ba066c0b483f31f2a0f4c230847707fe091c00b830f06c6320c05681ef00d22d243694169848a077405680bb02d20b2c3158e9682d307bc0d181691cfe2a3c33683ff0d8907766ad862b1acd066e12285d103360fcc7ca848707a611dc1238017061e10dc27b83768337002412282ad0596320405d8cee81bb091407c830d092a08340cd834719cd031e48f80a881770e1c13940a98022037405480bb0012031a072c3630b89031e19e8cd48177004407280dc814709142978085092a031c405820d03420ad4274863b014602ea072c383045902a606e801101f201c4249851d03d209140c681dd0152093c00480e507060654063811319020c8c11b80ad07fe33cc778851502ca33ba072c51d04d6124c1f98747090e0f4c48e80e508fa19dc546414f848e0892063c0f91296031c0cd841f048d031e18b80f91296031c11583ff033607a438740fb87fe252a06ec0110416002407d80dd002e335206ec52f01f201c4135851d0c560c2c0a882d505b20ae415e87e9029618cc23a81610aaa0b2c3a38cef1902037467940fb81f2335c297851d19ce145c1f98487048a0f4c405814f010a2a3433b80fa802b0fcc00a420b80220c4c105852f095a0ea477486ff048a336c0898867162e03847e88163029a06e40a5826301aa07441608cde841714bc00880f900e2124c135851d037208f40f4830b0c56054416a82d905721fa415e814b08ea18cc0a681610596155410585cf07521aa437f8ad51d1d0cd609886e0863f0b8441480d48627335c127c4930a3a09ac29784ad1dd2093a186ceed08460214185847701750c2e211894a859715dc160c2ed08360d220e4c0e5036903761c38720802315b400280dd1832004429780dd0ada020c0e480f91a0a0b04642819b06560112160c6b50d66342a159c0ad0d590a961ff8232839303e467b834103f20e4c6828d0b0d6a3212041c00919d1004606e856d000a30642b680dd001233a41528cf700223364297826b0a3a06340da81e9047a34140dc863700b61c0c0a58f350391004666c83830a3a07a46828d090c6e0594041870b00221dea152c0f906823364682851d0726044c0f48c8501fe02b438586d71125037606e828f88de0d32119c52b1eee1acc430885f06a103762b6828f054a08cc06e8a730566239c16082cb040e0b4e0028c1b18161ad461042cb800a308a160c0051836230461042b391ce240a06ec46f0a56002466a80dd19e619dc00482c119d50376002800901ba0f341ff8407182a2df440c8c81010a10aa119c46f054a14ac147856d055a08cc2e886770d663f2c1658af119f233ec57a8cff0d6a0aca165ce670583044c1604233855a11bc66b82cb1a02001406e83cd07960ffc20383d9046631744608c608467320c042823285973404287846f01ba0f2c1ec831506260edc32885c6858314cc22f890081bb1e2439687811dd2300c06e8ba0856f18cc24f8662856711bc14a84590ac214cc1cf83691ebe0f6c1c282c107990ab60048ce6854f1f3c2d042a5851e15b400280090a5e232467782a519fa1acc60f8341016a322c66f8d130d6a3482152c8c919be348c22a8d12851f18742c28cf885170e343c1424f83d206e47728163049d09b607c81110595093e26187b684930e9c06e8034846f07d42048322842f1234291409d87b20f1c04e41c9829a037a0ccc1e9085d06560048cea82d339fc72d8e830d6a356a0a3c0050222152c2ac412b807616f208ec165023904663bd83c0820f0cc4412406183e22e3a00ac24f0029004e27a808f0882) (ReplayFast.packedGroup 6 0xce491801119d200cc01ec4331a0d00ce71c83451c6d00be5c98cca805b045c480402186ce231a00fc1a101720aec2f9401584b6005200cc8fb044e19f200bcfc7012209ac0e440158e263ce2009c6ff0e5603842638a908023004422b80150023005c008862b006e0ac2008c0170ada0604315801105960bb4207841b06922a6c1f784a100a2015404581d50a5a016c05785830b1226c4190801f0f9e0bcc40682090fb5004600880170ada06043158071001e0c2c00c80bb00260f5c1e984610286008412888ed0dd20fda010c1b502a2073c05140138ada003c00b81810c56004400980710616006405d80ad07fe103c20d80c300420c2424281bb15360fbc250846100a201f404580650da61ba404f8251036e05440f482d9026226240218101003e0cac5ec80ad00c61b4c36c86e90eea026c7a3836104ea0dfc1c287a91a4633bc6908d1307c217ec22540218c5613c41a1847f00420f540e7804b0079006600b82ed202a103c20d820903fa00b41cb8309064a2a6c1f784a100a2015400c81d510360422016d015041213c41a18aad064a0f541da801d003e012c5c886168023005c2b681810c56068c308818d048a0234038800f061a14bc249851d0126073c0f482230a620a6c16c87e9057a0cd4098898908c211dc03e8f1b02860c241e9839d06860ffc00f8033005a31f40088c7a805b2f6405680630da63e8c3748775005a00bc04d8f47070a09d412f87430e82158c40486f90ce625d20a1c08b009606cc0be81b4817731f40df800905723542046c2ed202a3f3c207841b03fa24f430b830903260732030c35d19a9005e3158017002a023400b82cb02ae208c124806118fe338c66081f5171e337a030c08d02ae208c1248017059602ec63e8c8f00c2322a05dc017011a055c411824906e20b2c0a18ca705d602ec691414383e60d5c64a8ccf199a33240568143202e16f20abc0170ada055c0b081c31c2a00447244161811a005c165824502c1055e0468017059609140ab816185da208c207841b06120d0c19283b5003e2c7c094852f02c205bc0a28a6d0c2e24dc3198297058a195c32a8aa300a905867e3852f021a087c54682d504d218cc0a5855502c1055e04680170596055c2b68351001e330c1278e29017631ea1a8c00918f632ac4658cb8811b208c0468cd5011a15b40ee823d193207cc05682ed07fe01a436c8462811b023400b856d000e208c60980070c22077411e8c0d046a2ae405d8c1f1302308408a8c1a867333c42be8cea802f18ac00b433783e2087601a8a3b074d07b611a8cc282af108c185903102ae087200bc823002d02360c0856c802f005c63f808d03da005c1248c7d191e32447a7825b18f107b600b808d0ada077428981ed18fa2dbc19c8363034e07c43a788431b110b4e0f881a683db15b419b81dd83da320200bc2d303ba02341248cc1002e338c6728cd508c61abc1a88cdd10fa325a169c1dd19ca0b4c0ee808d0ada336c671835d19aa07d41b48b6f06c6210c6194369953a1c2c5b78f1506c6231c64b435d800e304a169c1dd011a15b411a8cd5066e33020eec08d03ba0b4c1abc1ef05da00d422c83a707fe043c36a81b900ce03bc03e87a485a70774046856d05a607bc1918513034e0ce61f98b6f0e9a3cbc45c8050864730940038cf485a70774046856d03de0654329812d825a303211ec23d184507760ee808d05a60cdc66942d3811a077419b8cd103e6065464a41dd811a0774169824919a50b4e2b68cf5046b001c11a41dd811a077416982eb84923342169c1f3032a3254124c12705d63cfc595810a83bb15b40ee824918b6003462642498ada08f60038cf283bb07cc0ca81dd0ada30d411ac00d182107762b6812d800e3262046c56d011a04b20e3c1f1049104b663d8009000a320400b8c0a820b0024640408d8ada0414046812d038e386c7108e1f070e05942518a44838f04b408f8339025b077416988cb1c850236082856d011a04b40e38e011c36388470f838706ae38641cd8e1d02c60c8a0e3c56d011a0ce4096ccad023f002466a408d820a15b4046812d046a390c72383571c7e39142de811f0af904b62b6808d025a15b4002823c825b15b4002812d038d02360468cbf046b32f4096c1f306b902360048cf303e60232082c56d020a0d5c09682350672387c70c8e1d03ea1ae401a83ff022e2db4623423586ae159411a82d316e2391c72281151c7d0b4e0f7835c846b0d5c00b82d2825b15b4082812d067208d47004339802e240a096c56d025a041211ec0171849071e00b8c22825b0d5c17a823d038e0ce47098e111c1207cc52c85dd14721dd430c835f06c604b20e3c005038e005c62641c783e6236c6674105820a0da466a81ef011b33d4007808d015a071a1b4c1050ada002465681ef001232fc1aec00f032b02b412d8368820b15b40ca81c3020a39220e1c009195906562b6835d1986041641f8253038607a4087864519e6065471381051c5506560ca810519e10d762b6835d0c8a070c1ac436988e61ac21aec00906b2094c0878cbb196a32f40f9810486b30024655435583722e72060c10f0069024e29780c101250a0607a828101ed01de294815b0f8a065c03b819d10890ac60ec8fb7104606cc158822305be02cc0ec80d486a701d422e819700320d521a8c3d117c5)) (q (ReplayFast.packedGroup 6 0x32e202dc01300b632fa03fc03d107e07a40a1800e802701fc0098cd6811f020410c8072802701fc02d8013012a003c68181db011e0ab467e80af107e320c0f48194811f003c68181db04b61e5c19d80fb1d5a35b41fa808f010a247440580a70ef103ee2968171036206e407d80791add03ee54786450379025603f816c802701fc67b809500fe004c007825519fa24c441f81e9032a110c07d8c82812b016c03f8d028027016c03f8d0302c2067c0098161012a159c74f409582c205fc67e407f80fe004404a8cd880ff02540b5800b120601fa0b5c05b012a3392009c52d002501be53986770a560b9411985070c0610c43d582c710be2e3202dc06f19ae01bc02d41319192003a02dc05100b501be0378cb100220144098406f812a05f40b5806f0a5e058414986b319fd01be2978cf919ee003c46486b319fa33fc0b8806f02ae320c2d28d0082fb02540bc407589ca0ffc03a406f82e224c42a6852f023601bc49e80790296078c7e1416b82fa05ac7ca84df08c2004436681838b7a33f20bec01102d60fcc7ca851707a611842a88811153105e625d8ce682db05842b6416b9f8e004467383050051058e0728d2482c3001460b415f800a30620abc3f10a5619dc3b540d3880612d41d385a901a5054620187be80433a240108ebe8287234c47c413d880610146474131807a385a095c21318e504a622c872904b62a44234875e81c73a1474380e318b1049e63d82391979038665c822f01c104560c3853281c3038465c40c7818e003a080c2251c0d038e19881ca81c332cc0a7800e81bb0f5440f83d6818724241e040bb884a0f5a057c51703cd02a628581188147183c53384e709f902861c4816505ed027e12d88ee812b00f4028c61d001d00f6000803c809b12f4635400187fa068c00080111831002e000800b192d01061a0818900290006000804d013d00561a0801116da01041924001802a025400580510ada32a4236800080a300440058c9c802b00540058c9e802b002c028809f08b21ca4231824f0022005463c8085115a0284653401595b60eec774824f0c2207bc45e87e512660a346518015194a045465340a180862e841468242813f002c007409580163262020c4c902f213dc020405180a2002c64a407f88da09c2028c05100161a5c007405180a2002c03f800f1b4614442868daf088a36aa03fc00b05d2003a028c00b001e00446d380511bb61b6c79f83031bbd0146007850d1bb9010622984ef0081007604e83cc802b1414008841509f619dc0a2858905ce160c19082a68017002c47380148017004466c801500160c442878341064a2ad419382d106f6004400e8cc7044a01fc008853300a211cc04f407f844a14cc028847303e23b3200ec3110a1614141a08ab5064e05ac41f825310ea09bc366823f003a087a005c05b00160054026c5130621002e00a804d05ea002c008807f012a38e4763825b0676037204ac015009a01fc026834100220fdc3ba80950e760d8c14f8b6d0ff61f9c287837b031201445208179013f07bc46c40978eea02a204ac03b1e8d01fe0088cb3049e331a026c34100220c4419383250a1e142c1bd84c902be0e5c23d84f7076a164c0c48731163e095c0bc8129040a0b540268683154e07a4028c4590a661ca42398183143e3b2a026c7ab0cca17a4086816307820fdc3638a5b0ae62d6c6ba40158c3a005402d40438e5a244a00ac61d002900ce2c68790802b0054021803300fe10540268851069213c402880e703721a7404a850d117a027c05a842d06a502560088e570076096c141872b0dda3c544768a41119e3552028c04d00a2004420a8851069213c404a809703de22b404fc0111909025e51c825b1a1d02560088f7713020b1c10384fb06f609442598a3903de35ca026c09f0d3a039c0dc8011012a0f0422c86c71e2a1ca402681a902ca220a04ac12b1ca501fe00a8033012e00442b2807f00a20874049c1f11a1901fe00884590e5214440498a39035201fc04a409381b6096c0288093002234343c68af70229025e01980150146039c0dc8011078211641d386c71e2a1ca405081a91e8e025c1a38cc68147010c04fc011013e0132050c8df1ca5027e1c384b31a0d00ce00a8f3f006613ac09e81e11415024e0088d04809b004468440338492049c08581e9079e1a5c288821a802b005430e805a802b013401980931256004425d8e071c7a02bc6a58015115a38ea00ac011030a005204ac8dd11223552049c033009a24ac00884bb030e38f412d8093047206141544093802238f471d80930136352c71c889f023605b41708237107e028c0508094802720fc0b8825303d2043c1d48012809b00cc026861d00223a347128e5d1c9e027c74580af115a3572057c1ef0329027e0e38014809b00cc008804d0c3a027a051c23704e6025204fc0111d1a397412d809f0472357405681950d4e07a41c3883f1d11027e0088e8d1d16026c744853306f608da04dc3870e09024e0f9819480df3f540b88276803b20fc12982c900de1b94139801c80671874019408d87820a5443283a880cb0cd415986e0806700cc02dc01119b100ce019803d802232ca019c0430066093c01e80518022331a01ec0e30022342a019c0110066248c71b81850a0500ce0198645002200f2025c83f13ca094a021c01119d1) (ReplayFast.packedGroup 6 0x2c60218ed6815f39f473b838710e1027e00980af0122144c08c809e805b315473a8e7b02ca00b2057c013015e02541df8cd90ca60f0478a8c850a020dec5208c9c815f343c289827d08de32a2056c0350b8607a41d240a58a26116425e87b1021e03d407981b9029a052204fccf7012b144c13f40918a260464751819f04f900be17a802e80ff057c659401586b2330a009c013002a32ca032c50b00c901c628781f904f901be29686b2802b00540288cb080d3223423d81fa803f1f8c00f406586de0fe418a405f83e2050443487270f021da404f8f3880b70f047c1831d05f6146202cc4590a321ec427683ff0515005600a80130012006408040318012021418f806480330f0478a8383002f23f4007401580260e0c08a40138a9e0162004c0130012017c10080188027005c048805b002a002402f8e2f1c4a00c400982371b26061471e837b0389017e00b801500b300446584017802a03840488009002e0054070809100b60164004405b8012080400a8cbd078a00c400a800900b6033463d405b802a003c03881870062101c05683cd0f021b443208068803300c400a800900de006471780599c76016c0668d4b030e10243da4019802a01bc00c8e33006200241c1805b019a025200cc0310032017c004401980120054018806f0032016c02c820f0162042c0868139049601ca02ccd49053a354a00cc0310012017c038806f00b210d400a80f1006200240078187016e02b44b580b905ae0b64104801880e303ec018406f820a00c600a80e100de00c400a800900fe38e47128d93030a01c203fc015026218746cc4071870e07140098e3c80df38bc6c888c91c6100c600a80e11962003c018800906520dec00a8013022900c61ff8009002a004c037901503d207f4018874b047500c60188d4d03ae3542018c0ad196601a436c88f8802f016c00b401982ea029200bc643002205c4296801901b2005c1e9401980220f5c24880dc802f17e40184015802a153c0048015002e00642b64031893611fc26282ae80330014008852d0a0e00c460b4017802a003c00b8009003200443218d7108e601fa00cc0150012005c00c8011001e01c41008eae80e300441c38071015e09440db82111a0101c600882011d69006600a8017001200441ca8071001e02b42e88019002233f4008838712ce199c6814017801200541148fcf03a6005a009c2010a3a09ac02d852f1f8e06d455785c1002501fe2de8d6c802b12ec004801500fe04ac0938177010603a40668d5c81d303a47454127802a01fc095831700120e541008e8b0286053c0938d5c829f0e0c7448e8b1d1a199c6e38025016e2da454383ff058627aa0a1ce8b010603a46ae820f0a3904ae048807f0256005401283831ee633ca095c01500fe0024135899b001e066c3cd407f802a15b403f80090062046203fc15f00120804004812b019a01fa095c143000a09e40958c7682870024135899b00ff01fc007412788120cfa00ac56d002a0ab40048201024d04f662f825518c9049e67b80050012049c02d80cd033e04f4018827c827b318c2e98c28824f003c2378182802b00542b68051010500562b6805100120804037801502bd047e639825518ed0416004820105c603ee02d800881cb0b6c75540cd841e20fa048c201001101be321800880b73f3c295817104d6094c0d6849280270244135852f0a3a2abc1048921052206d2004c0130a9e002402d8e170026002402d80e1001e0e0c2378f731c3e1adc0ff8d4480b7016c009800901c220fc0f4800f197e0e0c0fb405b80b601bc0098009001e0334072892b1c690396009800900de003c066856d030a004c196800f070611bc33f87670ed21dd47af835b05fa0c02066c0e11c4a0e0c23781ff1ee23dcc6a383ff10d638b2057c473118901be009854f00dd025672380951aa101be009800901c232cc0378cbf0a920a742028cbd0d6e31ea037c01300120384037850b1eed01be00980090706038418b806f015e32f2004c56d0012047c02d80130706002466c85b919ca003c1c1831708de23247b98f7119be0a9467140098012016e2a7801280130024009805b070602a668780a90a65016e02d800900260e0c066883f0d6e003c0f4846f03ee225c64840cd870620fc00781e908de07dc7b98d2880b70024009805b1a12343c07280a988e6003a02dc383001e11bc2dc81628013004c02d856d0152020c004853100523eea057c1f91ee50026004827919e602bc3668cee815f002413c8cf30cc2125c1ff8695020902a600980a90ada016c2978013062e003c057850700de1acc01484630e5a0a3c6848d051a16218c4e78a1e815f14bc00486b308c61cb41fb8775015e07043e18a1f04a207a407d8afb15ee34146838d0d067e0d34066831306ca0f8a07dc3c10f0e11443cf81190d0e15141ec87cd06d604f2057c3831a16293c693409f8fba09440a84095880a267a02dc05b120615b202dc56d0302004c2b68095001e001404f805b183e30941c1822d107d027e002815f183e11bc1c1883f02e23dcc0f48c2303ee055c6124095801e0604178814f02bd01fe002815f0ae2302a02dc24507e6145c1e9880b0aa20ee40e88fae807b0e0c5204013807a004c658403d802632b402d807f00b6004c01e800f11f21bbc007825b007a11b44768127013e))) (q (q (ReplayFast.packedGroup 6 0xeea020c4510b1a1e743de804080870c1c7c5851101f2015c1ec815501f2087428c81e907fe40c4021405783ca2e141234043856604da011c1a3000203e40118043086a088402b805f03de1014499837500b2280c2b6832d05fa1c6a02fc1a300be24cc0f8889a80bf14bc02c805f005a360202bc19b00ae0ce467940579ace357c6b281f10d71010e01180430a1a065c499810f03de3e9c25e8c8a8087008c02b804280b30164061856c80b335ec6be83df0cba0bfc18c84b280af0e0c2598d11065a32243798d1a80870004021404784ce358a021c3830086011c6b08d6509ba0d3419f8d63078e0162021c0471abd008e297800101f2008c021850d02b6065c499884701ee07a40f881b900ae04dc00f818f0e562d8c1664043804614bc037804300be3474016c32d005a1602021c06f00e2118c033804280e33b3c30a8dea80df00040378279070600043aa806518b501be7498e9103e2034a011c52f000203e4011850d02b6065c49980f703d206e402b8b37033a063c2ae855b059a0dcc31282510bc206a42f7872707fe3bd43e34057810a01cc1c5402380ae019c46a802300ba01b62b68821000e3072033c383096600a202bc0550002015c60a806587763ba41e08f83067e05a433f4057822e015c13383ba80bb23540b9882705e5008e29782690cf2008a02bc0a119dd01560008cea809b07bc07f870b0e121b5c3c38729080a019c40b83cd152201f41ec846104a2015c0b38638808314f428f863d0bea404a018c32d0cee00c40f48fa10bda0ffc2fa8a17141d00c607f805d0e060ffc3ce8216802f144400b402d85fe0f1c1c8402b87be0162011c2b70c75007e11e83a8802f07c416e840300860f643f088b48003000412780170025006681882bb1295005e00085131f8d001606b80f280030004118800107e60f541e984c107fe1d1c28584610022004c23f84a1093a015418781b9065622241dd8451052a33e43d08f350226037c290853719f5000607c80010546000406d802d0a26005c0028eb7077604647748e9d077e002c7378c69117a20f454e8d731d8207a405a842d00f609640d085ee802f144c46a80650cbe149403b40058002036c016851304fe347a000c013000a006403889f506c6000404b8f52800327d41b1813506561a447388001013d00160098019000a005c00f80311ea61dd402080230056044c74d4041801e135c520403180320014684401f9d8e12f40898ebc802f01fc002c01700260064002801f0016010422c83f70eea11b47a3804d0061010669283bb1dd2059458b806e803f007c020846d017101363948f5f1eda1014756837d1cd50106020846d07760f0477480b10cda0b3c62940419ab230ac2af8d82803f007c1dd8ee90082051c3f28c568083051c616401f9db239f463a834b1b09005e00b80050032004c00f846d01720102011c023001d010612e846d08b23d7c01882db1eda1014757813b04fa142c0624031874635b200fc0191a4a3d4c3ba8051003e067c7a3401f9ea61dd40634017800a004c00c801707fa0954615846d01f211647af82db0266047c3a980b7003e23dc0074017806231d47a983870eea005a018c0af001d001600c8013000a010401883fd18d605ec25e40418032001400980f9008202fc04883bb078210bc0078ee91e2a07a46878a410c6e0cca020c0410226155c026404198ce044425e8eb8805712f474f40058032004c015804100620012020c02b002603e402080bf0122033a020c02b00260064002c00507fa01441d1813c800b044c00284bd18e90016002806d00a20102015c019002600ac01880a908da02c60588c6d0173222c7a940b1822212f4768855f1ce500ae00c801300560c5c19980b1017e003c2378f731a2d02c618b83330b7202a2015c019002600ac04883330b723aa2015c0a908da00ac1fe8c6d023a31ba015c02b1b9e3a9c0b0888481533b4c0a38c7080833ac40a38c64803302a400c804107ee1dd4056c03d193902a600c8d0e80df39dc76a88eb1afd006600c804180de02b40208cf706820c941bd80a8815b010403fc07f0ad9010605880410016340c05683c10f0e00c47b68d01080e320a056c0b10082002c681800b07821e1c7b683ff08da003c0948cd680830fc40588013017203340208cff19f2044c1e0878708a21e7c06c80ad01ca35aa056c46d015a18fc1aa8d0081b333e407c80cf893210ba066c13b018b003c473846d05ea210c23583c108c611642998363091e0e7c37687870d5e1fd431180c51626183c1ff843b096e17c42f581e90cca186c3458fe50c7e18dc75240b98162004c07c80b900823aa475a8eb30226241414281991ae102e60078d0308de0d045b6832507fe109c55a837b05420c3c1b189bd06b502c60588c2507821e1c2dc8f6d139a305a058c3fd002502be23780050e6a0f9c24080cf03721ba40da82510139027e4d98e9e81230d040c4402d8026027c01680af012202c4289811904fe0cdc75040b18a26046466b40af8a2607647fd810f0566210413280a5891606ba016c09f00260efc005851301f20efc1e48fa7015e00b428983bb04fe3ba405880a5107a0cf463540a59d92029476240b19d720cf475d402d81f20f241df802d014a337a057c3bb08c63ba43e080af016202e441e87ff18e902e663b88b71db5) (ReplayFast.packedGroup 6 0x2a02fc05b198e144c04a8fc719a5016e008854f198901067428e89020e316201dc66f001100be02d8fae805b0104004401581461822003c0030026001c00a813f1f6d00560ad800b192a08d40178488800f004c00a80071f16333c1ef83e71929005600a801101963e2c143803b199e00b41d6401580163042001c05f1b46005400880031c9d017e00580111c9e07b40018da280bb00e445f405b9f62114c193405980b23382001c00311f1005600a81ed00930764024405999c6212c66d40578af2264c1cb84e7065e21ba02ac50d02b614a4472401f8a1a3ee40ae801e80a7211c026404f801201340928196809b00e401980478072011c166854110b9011e0b882cc808b0484004404385be021c06a404193be046c17982030081007e00f80f28083046c091810a803f143400f403d9a060044687403384c61f2200fc12302ba278200ec005049e004a00dc0050025006666f8c13020e336a00bc0471421001602280050032004466b8017000a0f0478a8ce5007a325a002c01d0032004400b800101f200cc002801b190607bc64d8a1b1a05001600e8033000a006400888bd1905001600b80190022001400f810f08c61abc6018d00803714140088085003608ac027805300f204bc784801f057e1ecc039401f81761a8c212836d1e01007600f801900220074286801701b6010c3a4401f803e077c16f800108c61b6406a807d010e000c0ee812d03de018a00fc01d003e036c3a4801f002e007400c850d0099007e00e801700321444000856d064604b412d8f4f147208f40f481ef03ba1254307882c803b007c07c801700320dc400e801100020a0402080551cb6313c18d8e5e80ab005c00c801d009b0044021c06d1b6e39b443e8e68803b007400080190022339c019c54f0031008e2cd83950785007600c80110a9e118c01982ee8033005c00080f9003a010c011801903b206d40d98099009a099415a82228033000400b80190086007401180551cba3a346ae83e504b6371a02ac01d0016000400b801900aa01647324055808600740058001002e006428880230a1a015c01283c10f0e0f342028ce68087007402e805503b2010a02ac001003233a400e8019002e000402a8e650016016202ac019003a005c000800b004a0f0402a85610f0e02141ec83cd00ea202a02ac017000222f46ad83a31ad1007600e804583b2011200ec019000233a400e80170002006406d8749004a118c1e080550ada1584377878703720c8c09683cd04b6027202cc3a31cb5015e6b08d651a6211c46b4401d800200646748001006a000400c8017004a005c0008463078215b410e80550ac21bbc3c3812d0372069400e405588c615b43968323050604b2015c383070e3a0200cc017000203e400c81d9005602640268055036a06cc13282b50046088a02ac0190056076402e804381ea099408780a48033006400b802b00160f0478a8d0f015a33da015c02b0033000400c804303b20154024c099009a06d4132804880ab07640da81b304c2035412080bd006201ac1364043803200040058042808b06d40d9826504c207a406a80b305e6055406080ee806300c406a401f83be0acc07a40198032005c00080450046007c0cf802d0529007e1e0856d1212007a00cc045002e00640cf808c803301741e0856d1212016c00f83ff0031013616f808b01a9008e28280850036014c0118079089a139c77e894a8037021428280eb01da006c1c5872f0295009e2cf884509e206ac013401f803e320a023c4e7098215ea022c001008715b448c812c808314a40ad81970952067459b4033800e305a018c91b0871005e7e38031002e1444286824500020eec1e087d91e2a0104016801106be11841eb87ab07fe199467f8cfb19f23f040198d010cee33f2020c01119cd00c62a78017819600c400b8cd88063032c00b80310782002c0008061075100d6030856c806300c400b801f19ad00c60008017006a143401840359b6a11bc2de820a8063396c1c18e61172a135200fc3830ada135417c8044802f007c00b8001006200d40d1800b005500d674581f10346002c62c85531d0900c600b852f1f1e00040d1800b003e00ac62c8e85022e00d40f481ef0bfe3572015c56d000e306200fc0170056068c0058001006214340ad80f70372065c08782d3003e1c2c39580fd058206a2018c0310346002c00080410ada307430a812c80830aac018402b806214bc7c78fc70346002c015402d86ce00a2015c56d000e1c440148c2106ce00ac019802c806315b401881a30016000411e81f1182a154c67540318a5e00047c781a3001630540d1800b01f2062c67584bd0aa633bc0f78207190100b60038c1e8047021439b8053009e129c44c4017802e33dc00b800119ce24ac64d40178002005c0168511060e043c011804300620102021c8bd1ab9008e01688f1002e010c011402d802e00b4020832d104a010c286815b032e0acc0d381e903e234245328d0c8087005c4108d0680630cb44128d090062024c01a4041802e3412016c017000233a2011c0011d0a008c08b806518b1008e00083bb1dd2300c01a8e8b03d2099c744866108b6038a00bc52f004623c418381e5021e010c0268017190e00b464440178a5e0794183810f009a005c7c5814d11e2000402a8d671ac2144402088bd008e)) (q (ReplayFast.packedGroup 4 0x35200ac0170006001c0078009087200c40b3828905aa056446a80a7008e3e2c7e680ef0a0a052c0b8810300d2005401a8019004200bc0c8402187823c542b6800d025a08f4191802b11fa026c010401989961a0c2f6400f8012003c00180070072077c0f082f303b20794003800300ba05bc0dc8f3f019204240f4810f01d63f1c01383a7003201141958058803320542998019033d009e1d38034801f000c003803903be07841798525001d00260038003006e002200bc0070cde000a004c54f0011003e001852d10e9002600380030072002400b815b0a1a23c429280e7001e211c0268026802f00440038003002e00e41188495005a0914106803b00470dd401f834f004500b600880490079005e001800703d614b40b8876b005a05640a5826302a606f41eb4009800e000c00485250a5a05c441f876b10ea3e3c02586cd002e17a44f94009800e000c01c804f0012166a027c007001e00441188395009e002e0058cfb04f633f2027c01100930e1c67e403d87ee1dd400883c51936290401e400f800e000c0ad850d11e2014c02a400b86ea297467d836719cd00260018007007223c402780e7004e0152003c0090007001c64a846f069a000c00780070c3a3312003c05b198d000e662805f00b6000c06d800700160aac625400b8092) (q (ReplayFast.packedGroup 3 0x32c2006c003000a05e4711400989760022005c56d00120044003854f0559002600d8002800f0004001c009000e00dc00140098006001c007800900720054021800d05aa056446a801f1f16282c7e6800b0d6e08e40408219011e008c0a2808904ae132c00c83090cb2029c14c400b8a0a001c06d8017001615e402b84e916fa11ec12680210c3a04b40148ca501a21cf2010cd0f1a12336464e809b1a19005e2828003000e00e40b8876b029600cc47f80ab09d23fda006c007001e000c01c801500860bcc0b7821480170f0400180070072166c1ca8f1507520034096802b11fa010400540158006003c00a82df0772) (ReplayFast.packedGroup 1 0x2001c001800500a1001e00580070006001400980830ad9000600080070016000c00e8009004a0d32000c0030002003400180050976)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30431 : (runProg 6 (evenMask 217) (s30431,get4 s30431 0) p30431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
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
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h6 h7 h9 h37 h50 h51 h53 h57 h69 h74 h85 h115 h116 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s30431 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1390,Z5671,Z1390,Z1390⟩,⟨Z2200,Z6698,Z2200,Z2200⟩,⟨Z3075,Z7490,Z3075,Z3075⟩⟩,⟨⟨Z590,Z4641,Z590,Z590⟩,⟨(R u32 Z1534 32),Z5828,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z6922 u6 6) u70 70),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3260,Z7737,Z3260,Z3260⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5114,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R (R Z6078 u6 6) u70 70) u116 116),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R (R Z7007 u6 6) u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3496⟩,⟨⟨(R u32 Z1212 32),Z5362,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u37 Z1989 37),Z6416,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R Z2834 u115 115),Z7390,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3699⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4045,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1410,Z5727,Z1410,Z1410⟩,⟨Z2229,(R (R Z6728 u6 6) u70 70),Z2229,Z2229⟩,⟨(R (R Z3131 u53 53) u57 57),Z7521,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z671,Z4763,Z671,Z671⟩,⟨(R u32 Z1575 32),Z5863,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z6941 u6 6) u70 70) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,Z7780,Z3321,Z3321⟩⟩,⟨⟨Z1015,Z5160,Z1015,Z1015⟩,⟨Z1796,Z6250,Z1796,Z1796⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7031 u6 6) u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3538⟩,⟨⟨Z1250,Z5394,Z1250,Z1250⟩,⟨(R u48 Z2038 48),Z6528,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2892 u116 116),(R Z7412 u77 77),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z4249,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u96 Z1445 96),Z5751,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R Z6790 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3165,Z7562,Z3165,Z3165⟩⟩,⟨⟨(R Z775 u71 71),Z4927,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1607 96),(R Z5969 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),(R (R Z6960 u6 6) u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3359,Z7825,Z3359,Z3359⟩⟩,⟨⟨(R u85 Z1077 85),Z5230,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1848,(R Z6295 u77 77),Z1848,Z1848⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7306 u77 77),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3591⟩,⟨⟨Z1316,Z5501,Z1316,Z1316⟩,⟨(R u112 Z2076 112),Z6584,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2990,(R Z7441 u77 77),Z2990,Z2990⟩,Z3820⟩⟩,⟨⟨⟨Z531,Z4477,Z531,Z531⟩,⟨(R u85 Z1497 85),Z5801,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2295,Z6853,Z2295,Z2295⟩,⟨Z3208,Z7692,Z3208,Z3208⟩⟩,⟨⟨(R Z906 u50 50),Z5066,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1649 96),(R (R Z6046 u6 6) u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2468 48),(R (R Z6989 u6 6) u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3436⟩,⟨⟨(R Z1147 u70 70),Z5280,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z6352,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨Z2785,Z7357,Z2785,Z2785⟩,Z3641⟩,⟨⟨(R u74 Z1350 74),Z5574,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2150,Z6648,Z2150,Z2150⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7471 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1397,Z5681,Z1397,Z1397⟩,⟨Z2209,Z6712,Z2209,Z2209⟩,⟨(R Z3100 u116 116),(R Z7495 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z595 74),Z4689,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1548 96),Z5832,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),(R (R Z6927 u6 6) u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7750,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5133,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1750,(R (R Z6082 u6 6) u70 70),Z1750,Z1750⟩,⟨(R u113 Z2553 113),(R (R Z7018 u6 6) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3503⟩,⟨⟨(R u32 Z1219 32),Z5370,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u7 Z1996 7),Z6432,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2839 u115 115),Z7397,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3706⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4169,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u32 Z1414 32),Z5733,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2233,Z6770,Z2233,Z2233⟩,⟨Z3145,Z7527,Z3145,Z3145⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4778,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1579 32),Z5867,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z6945 u6 6) u70 70) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R Z7786 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z1021,Z5183,Z1021,Z1021⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6270 u116 116),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 (R u85 Z2714 85) 113),(R (R Z7036 u6 6) u70 70),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3559⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5408,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2047 48),(R Z6548 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,(R (R Z7417 u77 77) u116 116),Z2962,Z2962⟩,Z3765⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4337,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1452 96),Z5764,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6799,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3180,Z7578,Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5028,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),Z6002,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z6965 u6 6) u70 70) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3394,Z7830,Z3394,Z3394⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z5253,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨Z1859,(R Z6308 u77 77),Z1859,Z1859⟩,⟨Z2769,Z7311,Z2769,Z2769⟩,Z3614⟩,⟨⟨(R Z1331 u10 10),Z5529,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6594,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2994 u121 121),(R Z7450 u77 77),(R Z2994 u121 121),(R Z2994 u121 121)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z4533,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1507 85),Z5809,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u37 Z2310 37),Z6864,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3223,Z7700,Z3223,Z3223⟩⟩,⟨⟨Z922,Z5070,Z922,Z922⟩,⟨(R u96 Z1653 96),(R (R Z6061 u6 6) u70 70),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R (R Z6994 u6 6) u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3445⟩,⟨⟨(R u85 Z1175 85),Z5293,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1932 37),Z6384,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2796,Z7361,Z2796,Z2796⟩,Z3647⟩,⟨⟨Z1360,Z5583,Z1360,Z1360⟩,⟨Z2164,(R Z6664 u116 116),Z2164,Z2164⟩,⟨Z3044,(R (R Z7476 u77 77) u116 116),Z3044,Z3044⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨Z159,Z3886,Z159,Z159⟩,⟨Z1401,Z5700,Z1401,Z1401⟩,⟨Z2218,(R (R Z6718 u6 6) u70 70),Z2218,Z2218⟩,⟨Z3105,Z7499,Z3105,Z3105⟩⟩,⟨⟨Z621,Z4705,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5849,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R (R Z6931 u6 6) u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7756 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z992,Z5141,Z992,Z992⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6090 u6 6) u70 70),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2557 113),(R (R (R Z7022 u6 6) u70 70) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3510⟩,⟨⟨(R u96 Z1235 96),Z5379,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2024 u101 101),Z6448,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2864,(R Z7402 u77 77),Z2864,Z2864⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R (R Z326 u3 3) u5 5) 7),Z4205,(R u7 (R (R Z326 u3 3) u5 5) 7),(R u7 (R (R Z326 u3 3) u5 5) 7)⟩,⟨(R u32 Z1424 32),Z5743,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2237,(R Z6780 u77 77),Z2237,Z2237⟩,⟨(R Z3152 u121 121),Z7535,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z737,Z4860,Z737,Z737⟩,⟨(R u96 Z1599 96),Z5872,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R (R Z6950 u6 6) u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,Z7793,Z3331,Z3331⟩⟩,⟨⟨(R Z1037 u116 116),Z5189,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1828,Z6278,Z1828,Z1828⟩,⟨Z2734,(R Z7297 u77 77),Z2734,Z2734⟩,Z3566⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z5413,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2061 112),Z6560,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7421 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3773⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4389,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1466,Z5780,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z6830,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3189,Z7603,Z3189,Z3189⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5058,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1638 32),Z6014,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),(R (R Z6969 u6 6) u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,(R Z7837 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z1117 u21 21),Z5262,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z1868 u116 116),(R (R Z6328 u77 77) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2776,Z7318,Z2776,Z2776⟩,Z3618⟩,⟨⟨Z1337,Z5543,Z1337,Z1337⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6632 u116 116),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2999,(R Z7456 u77 77),Z2999,Z2999⟩,Z3832⟩⟩,⟨⟨⟨Z557,Z4593,Z557,Z557⟩,⟨(R u32 Z1520 32),Z5814,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,(R Z6873 u116 116),Z2314,Z2314⟩,⟨Z3234,Z7714,Z3234,Z3234⟩⟩,⟨⟨(R Z931 u81 81),Z5083,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1657 96),(R (R Z6065 u6 6) u70 70),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R (R Z6998 u6 6) u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3452⟩,⟨⟨(R u85 Z1187 85),Z5305,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z1971 u101 101),Z6397,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7369,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3661⟩,⟨⟨Z1375,Z5603,Z1375,Z1375⟩,⟨Z2170,Z6674,Z2170,Z2170⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7480 u77 77),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨Z187,Z4017,Z187,Z187⟩,⟨Z1406,Z5712,Z1406,Z1406⟩,⟨Z2225,(R (R Z6724 u6 6) u70 70),Z2225,Z2225⟩,⟨Z3121,(R Z7516 u116 116),Z3121,Z3121⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4725,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1570,Z5859,Z1570,Z1570⟩,⟨(R u48 Z2364 48),(R (R (R Z6936 u6 6) u70 70) u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,Z7766,Z3317,Z3317⟩⟩,⟨⟨Z1005,Z5145,Z1005,Z1005⟩,⟨Z1770,(R (R Z6098 u6 6) u70 70),Z1770,Z1770⟩,⟨Z2646,(R (R Z7027 u6 6) u70 70),Z2646,Z2646⟩,Z3528⟩,⟨⟨(R u96 Z1242 96),Z5388,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2028 u71 71),(R Z6512 u116 116),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R Z2887 u116 116),(R Z7407 u77 77),(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨Z372,Z4233,Z372,Z372⟩,⟨(R u32 Z1431 32),Z5747,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2241,(R Z6786 u77 77),Z2241,Z2241⟩,⟨(R Z3156 u121 121),Z7548,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4904,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1603 96),(R (R Z5953 u6 6) u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),(R (R Z6955 u6 6) u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,(R Z7819 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z1041 u116 116),Z5217,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1837,Z6288,Z1837,Z1837⟩,⟨Z2754,(R Z7302 u77 77),Z2754,Z2754⟩,Z3575⟩,⟨⟨Z1307,Z5417,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z6576,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2986,(R Z7437 u77 77),Z2986,Z2986⟩,Z3799⟩⟩,⟨⟨⟨Z512,Z4413,Z512,Z512⟩,⟨Z1482,Z5787,Z1482,Z1482⟩,⟨(R u112 Z2281 112),Z6841,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3194,Z7623,Z3194,Z3194⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5062,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1645 96),(R (R Z6040 u6 6) u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),(R (R Z6985 u6 6) u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3430,Z7850,Z3430,Z3430⟩⟩,⟨⟨(R u85 Z1126 85),Z5266,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R Z6344 u77 77),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2781,Z7349,Z2781,Z2781⟩,Z3633⟩,⟨⟨(R u74 Z1341 74),Z5562,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2136,Z6640,Z2136,Z2136⟩,⟨Z3018,(R Z7460 u77 77),Z3018,Z3018⟩,Z3852⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z4617,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1530 32),Z5824,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2342 u101 101),(R (R (R Z6917 u6 6) u70 70) u77 77),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3250,Z7723,Z3250,Z3250⟩⟩,⟨⟨Z936,Z5100,Z936,Z936⟩,⟨Z1725,(R (R Z6074 u6 6) u70 70),Z1725,Z1725⟩,⟨(R u112 Z2482 112),(R (R (R Z7003 u6 6) u70 70) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3488⟩,⟨⟨Z1201,Z5324,Z1201,Z1201⟩,⟨(R (R Z1975 u70 70) u101 101),Z6405,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2823,Z7382,Z2823,Z2823⟩,Z3668⟩,⟨⟨Z1382,Z5649,Z1382,Z1382⟩,⟨(R u74 Z2180 74),Z6686,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3055,(R Z7485 u77 77),Z3055,Z3055⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3879,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z1394,Z5674,Z1394,Z1394⟩,⟨Z2203,Z6700,Z2203,Z2203⟩,⟨Z3077,Z7491,Z3077,Z3077⟩⟩,⟨⟨(R Z591 u10 10),Z4645,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1535 32),Z5829,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z6923 u6 6) u70 70),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3261,Z7738,Z3261,Z3261⟩⟩,⟨⟨Z967,Z5116,Z967,Z967⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z6079 u6 6) u70 70) u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z7008 u6 6) u70 70),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3498⟩,⟨⟨(R u32 Z1215 32),Z5363,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u37 (R u7 Z1990 7) 37),Z6422,(R u37 (R u7 Z1990 7) 37),(R u37 (R u7 Z1990 7) 37)⟩,⟨(R Z2835 u115 115),Z7392,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3701⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4101,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1411,Z5728,Z1411,Z1411⟩,⟨Z2230,(R (R Z6729 u6 6) u70 70),Z2230,Z2230⟩,⟨Z3133,Z7522,Z3133,Z3133⟩⟩,⟨⟨(R Z694 u10 10),Z4768,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1576 32),Z5864,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),(R (R (R Z6942 u6 6) u70 70) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,Z7781,Z3322,Z3322⟩⟩,⟨⟨Z1016,Z5167,Z1016,Z1016⟩,⟨(R (R Z1812 u97 97) u115 115),Z6252,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7032 u6 6) u70 70),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3539⟩,⟨⟨Z1254,Z5400,Z1254,Z1254⟩,⟨(R u48 Z2039 48),Z6532,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,(R Z7413 u77 77),Z2946,Z2946⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z4293,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u96 Z1446 96),Z5757,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),(R Z6791 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3167,Z7563,Z3167,Z3167⟩⟩,⟨⟨Z777,Z4931,Z777,Z777⟩,⟨(R u96 Z1608 96),(R Z5971 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),(R (R Z6961 u6 6) u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3384,Z7827,Z3384,Z3384⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z5236,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨Z1851,(R Z6300 u77 77),Z1851,Z1851⟩,⟨Z2763,Z7307,Z2763,Z2763⟩,Z3594⟩,⟨⟨Z1325,Z5505,Z1325,Z1325⟩,⟨Z2079,Z6586,Z2079,Z2079⟩,⟨Z2991,(R Z7442 u77 77),Z2991,Z2991⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z4493,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u85 Z1501 85),Z5803,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2305,Z6854,Z2305,Z2305⟩,⟨Z3210,Z7693,Z3210,Z3210⟩⟩,⟨⟨(R Z907 u50 50),Z5067,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1650 96),(R (R Z6048 u6 6) u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R (R Z6990 u6 6) u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3437⟩,⟨⟨Z1148,Z5287,Z1148,Z1148⟩,⟨Z1924,Z6360,Z1924,Z1924⟩,⟨Z2786,Z7358,Z2786,Z2786⟩,Z3642⟩,⟨⟨(R u74 Z1352 74),Z5576,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2158 u10 10),Z6652,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3031,(R Z7472 u77 77),Z3031,Z3031⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z1398,Z5683,Z1398,Z1398⟩,⟨Z2212,(R (R Z6715 u6 6) u70 70),Z2212,Z2212⟩,⟨Z3101,Z7496,Z3101,Z3101⟩⟩,⟨⟨(R u74 Z605 74),Z4693,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1549 96),Z5833,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R (R Z6928 u6 6) u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7752,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5138,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1752,(R (R Z6084 u6 6) u70 70),Z1752,Z1752⟩,⟨(R u113 Z2554 113),(R (R Z7019 u6 6) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3505⟩,⟨⟨(R u32 Z1221 32),Z5371,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u7 Z1997 7),Z6436,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2840,(R Z7398 u77 77),Z2840,Z2840⟩,Z3708⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4193,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨(R u32 Z1418 32),Z5738,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2234,Z6775,Z2234,Z2234⟩,⟨Z3146,Z7528,Z3146,Z3146⟩⟩,⟨⟨Z724,Z4779,Z724,Z724⟩,⟨(R u32 Z1580 32),Z5869,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R (R Z6946 u6 6) u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,Z7789,Z3326,Z3326⟩⟩,⟨⟨Z1023,Z5184,Z1023,Z1023⟩,⟨Z1818,(R Z6272 u116 116),Z1818,Z1818⟩,⟨(R u113 Z2718 113),(R Z7293 u77 77),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3560⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5409,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2048 48),Z6550,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R Z7418 u77 77),Z2965,Z2965⟩,Z3767⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4349,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1456 96),Z5765,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2266,Z6811,Z2266,Z2266⟩,⟨Z3181,Z7579,Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5053,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1631 32),(R Z6006 u116 116),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2433 112),(R (R Z6966 u6 6) u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3395,Z7831,Z3395,Z3395⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5259,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R Z1865 u116 116),(R Z6316 u77 77),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2773,Z7313,Z2773,Z2773⟩,Z3615⟩,⟨⟨(R Z1333 u10 10),Z5537,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6596,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2995 u121 121),(R Z7452 u77 77),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z3829⟩⟩,⟨⟨⟨Z544,Z4569,Z544,Z544⟩,⟨(R u85 Z1510 85),Z5811,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2311,Z6865,Z2311,Z2311⟩,⟨Z3224,Z7701,Z3224,Z3224⟩⟩,⟨⟨Z924,Z5071,Z924,Z924⟩,⟨(R u96 Z1654 96),(R (R Z6062 u6 6) u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z6995 u6 6) u70 70) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3446⟩,⟨⟨(R u85 Z1178 85),Z5298,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z1950 u6 6),Z6388,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2797,Z7365,Z2797,Z2797⟩,Z3649⟩,⟨⟨Z1362,Z5585,Z1362,Z1362⟩,⟨(R u74 Z2166 74),(R Z6668 u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7477 u77 77) u116 116),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),Z3981,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1402,Z5704,Z1402,Z1402⟩,⟨Z2219,(R (R Z6720 u6 6) u70 70),Z2219,Z2219⟩,⟨Z3108,Z7500,Z3108,Z3108⟩⟩,⟨⟨Z622,Z4713,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5854,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z6932 u6 6) u70 70) u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7757 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z993,Z5142,Z993,Z993⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6092 u6 6) u70 70),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2558 113),(R (R (R Z7023 u6 6) u70 70) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3512⟩,⟨⟨(R u96 Z1236 96),Z5381,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2025 u71 71) u101 101),Z6500,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2865,(R Z7404 u77 77),Z2865,Z2865⟩,Z3719⟩⟩,⟨⟨⟨Z353,Z4209,Z353,Z353⟩,⟨(R u32 Z1425 32),Z5744,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2238,(R Z6782 u77 77),Z2238,Z2238⟩,⟨(R Z3153 u121 121),Z7537,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u7 Z738 7),Z4875,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u96 Z1600 96),(R (R Z5879 u6 6) u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R (R Z6952 u6 6) u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,Z7795,Z3333,Z3333⟩⟩,⟨⟨(R Z1038 u116 116),Z5197,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1830,Z6280,Z1830,Z1830⟩,⟨Z2748,(R Z7298 u77 77),Z2748,Z2748⟩,Z3569⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5414,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2064 112),Z6564,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7422 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3774⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4397,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1472,Z5784,Z1472,Z1472⟩,⟨(R u112 Z2275 112),Z6835,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3190,Z7614,Z3190,Z3190⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5059,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),Z6020,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),(R (R Z6970 u6 6) u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3425,(R Z7839 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z1119 u6 6) u21 21),Z5263,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨(R Z1869 u116 116),(R Z6332 u77 77),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2777,Z7319,Z2777,Z2777⟩,Z3619⟩,⟨⟨Z1338,Z5547,Z1338,Z1338⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6634,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3005,(R Z7457 u77 77),Z3005,Z3005⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z4601,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1521 32),Z5815,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u37 Z2315 37),Z6879,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3235,(R Z7719 u116 116),Z3235,Z3235⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5085,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),(R (R Z6066 u6 6) u70 70),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R (R Z6999 u6 6) u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3454⟩,⟨⟨(R u85 Z1189 85),Z5306,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z1972 u70 70) u101 101),Z6398,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7378,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3663⟩,⟨⟨Z1376,Z5621,Z1376,Z1376⟩,⟨(R u74 Z2171 74),Z6676,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7482 u77 77),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4029,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1407,Z5713,Z1407,Z1407⟩,⟨Z2226,(R (R (R Z6725 u6 6) u70 70) u116 116),Z2226,Z2226⟩,⟨(R (R Z3126 u53 53) u57 57),Z7518,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4729,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1572,Z5860,Z1572,Z1572⟩,⟨(R u112 Z2375 112),(R (R (R Z6937 u6 6) u70 70) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R Z7776 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z1010,Z5146,Z1010,Z1010⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6100 u6 6) u70 70),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2647,(R (R Z7028 u6 6) u70 70),Z2647,Z2647⟩,Z3533⟩,⟨⟨(R u96 Z1244 96),Z5389,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2029 u71 71) u101 101),Z6516,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨(R Z2888 u116 116),(R Z7408 u77 77),(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R Z379 u6 6),Z4237,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1432 32),Z5748,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),(R (R Z6787 u77 77) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3157 u121 121),Z7550,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4910,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1604 96),(R (R Z5954 u6 6) u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),(R (R Z6956 u6 6) u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3351,(R Z7821 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u85 Z1070 85),Z5224,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1843,Z6290,Z1843,Z1843⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7303 u77 77),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3577⟩,⟨⟨Z1311,Z5459,Z1311,Z1311⟩,⟨(R u112 Z2071 112),(R Z6578 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2987,(R (R Z7438 u77 77) u116 116),Z2987,Z2987⟩,Z3800⟩⟩,⟨⟨⟨Z518,Z4417,Z518,Z518⟩,⟨Z1485,Z5788,Z1485,Z1485⟩,⟨(R u112 Z2285 112),Z6846,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3201,Z7688,Z3201,Z3201⟩⟩,⟨⟨Z883,Z5063,Z883,Z883⟩,⟨(R u96 Z1646 96),(R (R (R Z6041 u6 6) u70 70) u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z6986 u6 6) u70 70) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3432,Z7851,Z3432,Z3432⟩⟩,⟨⟨(R u85 Z1128 85),Z5267,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),(R Z6348 u77 77),(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z2782,Z7353,Z2782,Z2782⟩,Z3635⟩,⟨⟨Z1342,Z5563,Z1342,Z1342⟩,⟨Z2139,Z6642,Z2139,Z2139⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7468 u77 77) u116 116),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z4625,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),Z5825,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z6918 u6 6) u70 70),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3254,Z7727,Z3254,Z3254⟩⟩,⟨⟨Z941,Z5104,Z941,Z941⟩,⟨Z1727,(R (R Z6075 u6 6) u70 70),Z1727,Z1727⟩,⟨(R u112 Z2483 112),(R (R Z7004 u6 6) u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3489⟩,⟨⟨(R u32 Z1203 32),Z5342,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,Z6407,Z1977,Z1977⟩,⟨Z2827,(R Z7383 u116 116),Z2827,Z2827⟩,Z3670⟩,⟨⟨Z1383,Z5652,Z1383,Z1383⟩,⟨(R u74 Z2182 74),Z6688,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3060,(R Z7486 u77 77),Z3060,Z3060⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1395,Z5678,Z1395,Z1395⟩,⟨Z2204,Z6704,Z2204,Z2204⟩,⟨Z3078,Z7492,Z3078,Z3078⟩⟩,⟨⟨(R u74 Z593 74),Z4673,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1546 96),Z5830,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,(R (R Z6925 u6 6) u70 70),Z2348,Z2348⟩,⟨Z3262,(R Z7748 u116 116),Z3262,Z3262⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5122,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R (R Z6080 u6 6) u70 70) u116 116),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2507 113),(R (R (R Z7016 u6 6) u70 70) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3500⟩,⟨⟨(R u32 Z1216 32),Z5368,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u37 (R u7 Z1992 7) 37),Z6424,(R u37 (R u7 Z1992 7) 37),(R u37 (R u7 Z1992 7) 37)⟩,⟨(R Z2836 u115 115),Z7394,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3703⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4121,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1412,Z5730,Z1412,Z1412⟩,⟨Z2231,(R (R Z6730 u6 6) u70 70),Z2231,Z2231⟩,⟨Z3135,Z7524,Z3135,Z3135⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4773,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1577 32),Z5865,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z6943 u6 6) u70 70) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,(R Z7782 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z1017,Z5173,Z1017,Z1017⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6260,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2708 113),(R (R Z7033 u6 6) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3553⟩,⟨⟨Z1255,Z5403,Z1255,Z1255⟩,⟨(R u48 Z2041 48),Z6534,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2958,(R Z7414 u77 77),Z2958,Z2958⟩,Z3763⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4305,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u96 Z1450 96),Z5760,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),(R Z6792 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3175,Z7565,Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4932,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1627 32),Z5990,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2430 112),(R (R Z6962 u6 6) u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3385,Z7828,Z3385,Z3385⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5242,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1853,(R Z6305 u77 77),Z1853,Z1853⟩,⟨Z2764,Z7309,Z2764,Z2764⟩,Z3596⟩,⟨⟨(R Z1328 u10 10),Z5508,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2083,Z6588,Z2083,Z2083⟩,⟨Z2992,(R Z7443 u77 77),Z2992,Z2992⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z4505,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1503 85),Z5805,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u37 Z2306 37),Z6855,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3211,Z7696,Z3211,Z3211⟩⟩,⟨⟨(R Z908 u50 50),Z5068,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1651 96),(R (R Z6050 u6 6) u70 70),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),(R (R Z6991 u6 6) u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3439⟩,⟨⟨(R u7 Z1167 7),Z5288,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u37 Z1927 37),Z6364,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2787,Z7359,Z2787,Z2787⟩,Z3644⟩,⟨⟨(R u74 Z1353 74),Z5577,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2159 u10 10),(R Z6656 u116 116),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3032,(R Z7473 u77 77),Z3032,Z3032⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨Z152,Z3884,Z152,Z152⟩,⟨Z1399,Z5684,Z1399,Z1399⟩,⟨Z2214,(R (R (R Z6716 u6 6) u70 70) u77 77),Z2214,Z2214⟩,⟨(R Z3103 u116 116),Z7497,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u74 Z606 74),Z4697,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1556 96),Z5836,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),(R (R Z6929 u6 6) u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7753,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5139,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1759 u97 97),(R (R Z6086 u6 6) u70 70),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2555 113),(R (R Z7020 u6 6) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3506⟩,⟨⟨(R u96 Z1229 96),Z5372,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2009,Z6440,Z2009,Z2009⟩,⟨Z2841,(R Z7400 u77 77),Z2841,Z2841⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R (R Z321 u3 3) u5 5) 7),Z4197,(R u7 (R (R Z321 u3 3) u5 5) 7),(R u7 (R (R Z321 u3 3) u5 5) 7)⟩,⟨(R u32 Z1419 32),Z5741,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,Z6778,Z2235,Z2235⟩,⟨Z3147,Z7529,Z3147,Z3147⟩⟩,⟨⟨(R u7 Z735 7),Z4816,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u32 Z1581 32),Z5870,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),(R (R Z6948 u6 6) u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,Z7791,Z3327,Z3327⟩⟩,⟨⟨Z1027,Z5185,Z1027,Z1027⟩,⟨Z1821,Z6274,Z1821,Z1821⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7294 u77 77),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3561⟩,⟨⟨Z1281,Z5410,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z6554,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7419 u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3769⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4353,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1457 96),Z5767,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z6816,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3182,Z7583,Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5056,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1632 32),(R Z6008 u116 116),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2434 112),(R (R Z6967 u6 6) u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3397,Z7832,Z3397,Z3397⟩⟩,⟨⟨Z1095,Z5260,Z1095,Z1095⟩,⟨Z1866,(R Z6321 u77 77),Z1866,Z1866⟩,⟨Z2774,(R Z7314 u116 116),Z2774,Z2774⟩,Z3616⟩,⟨⟨Z1335,Z5538,Z1335,Z1335⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6600,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2996 u121 121),(R Z7454 u77 77),(R Z2996 u121 121),(R Z2996 u121 121)⟩,Z3830⟩⟩,⟨⟨⟨Z545,Z4581,Z545,Z545⟩,⟨(R Z1515 u77 77),Z5812,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u37 Z2312 37),(R Z6870 u116 116),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3229,Z7704,Z3229,Z3229⟩⟩,⟨⟨Z927,Z5072,Z927,Z927⟩,⟨(R u96 Z1655 96),(R (R Z6063 u6 6) u70 70),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),(R (R Z6996 u6 6) u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3447⟩,⟨⟨Z1181,Z5303,Z1181,Z1181⟩,⟨Z1962,Z6392,Z1962,Z1962⟩,⟨Z2807,Z7366,Z2807,Z2807⟩,Z3651⟩,⟨⟨Z1368,Z5586,Z1368,Z1368⟩,⟨Z2167,(R Z6670 u116 116),Z2167,Z2167⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7478 u77 77) u116 116),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨Z185,Z3989,Z185,Z185⟩,⟨Z1403,Z5706,Z1403,Z1403⟩,⟨Z2223,(R (R Z6721 u6 6) u70 70),Z2223,Z2223⟩,⟨Z3109,Z7512,Z3109,Z3109⟩⟩,⟨⟨Z628,Z4717,Z628,Z628⟩,⟨(R u96 Z1560 96),Z5855,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z6933 u6 6) u70 70) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7763,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z996,Z5143,Z996,Z996⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6094 u6 6) u70 70),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2574 u116 116),(R (R (R Z7024 u6 6) u70 70) u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3514⟩,⟨⟨(R u96 Z1238 96),Z5386,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2026 u71 71) u101 101),Z6508,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2866,(R (R Z7405 u77 77) u116 116),Z2866,Z2866⟩,Z3724⟩⟩,⟨⟨⟨(R u7 Z359 7),Z4221,(R u7 Z359 7),(R u7 Z359 7)⟩,⟨(R u32 Z1426 32),Z5745,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2239,(R Z6783 u77 77),Z2239,Z2239⟩,⟨(R Z3154 u121 121),(R Z7546 u116 116),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u7 Z739 7),Z4900,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u96 Z1601 96),(R Z5930 u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z6953 u6 6) u70 70) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,Z7796,Z3335,Z3335⟩⟩,⟨⟨(R Z1039 u116 116),Z5203,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1832,Z6282,Z1832,Z1832⟩,⟨Z2749,(R Z7300 u77 77),Z2749,Z2749⟩,Z3572⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5415,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2065 112),Z6568,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,(R Z7434 u77 77),Z2984,Z2984⟩,Z3793⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4401,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1473,Z5785,Z1473,Z1473⟩,⟨(R u112 Z2279 112),Z6836,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3191,Z7616,Z3191,Z3191⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5060,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1643 96),Z6024,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2456 48),(R (R Z6982 u6 6) u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3427,(R Z7841 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u85 Z1122 85),Z5264,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1870 u116 116),(R Z6336 u77 77),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2778,Z7325,Z2778,Z2778⟩,Z3620⟩,⟨⟨(R u74 Z1339 74),Z5560,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6636,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3006,(R Z7458 u77 77),Z3006,Z3006⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z4605,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1522 32),Z5816,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,Z6880,Z2327,Z2327⟩,⟨Z3236,(R Z7720 u116 116),Z3236,Z3236⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5091,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1712,(R (R Z6067 u6 6) u70 70),Z1712,Z1712⟩,⟨(R u112 Z2480 112),(R (R Z7000 u6 6) u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3455⟩,⟨⟨Z1192,Z5309,Z1192,Z1192⟩,⟨(R (R Z1973 u70 70) u101 101),Z6399,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2821,Z7379,Z2821,Z2821⟩,Z3665⟩,⟨⟨Z1380,Z5624,Z1380,Z1380⟩,⟨(R u74 Z2172 74),Z6680,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3052,(R Z7483 u77 77),Z3052,Z3052⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4033,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1408,Z5720,Z1408,Z1408⟩,⟨Z2227,(R (R Z6726 u6 6) u70 70),Z2227,Z2227⟩,⟨(R (R Z3127 u53 53) u57 57),Z7519,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4751,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z5861,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z6939 u6 6) u70 70) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,Z7777,Z3319,Z3319⟩⟩,⟨⟨Z1011,Z5147,Z1011,Z1011⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6239,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2648,(R (R Z7029 u6 6) u70 70),Z2648,Z2648⟩,Z3534⟩,⟨⟨(R u96 Z1245 96),Z5391,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,Z6520,Z2030,Z2030⟩,⟨Z2890,(R Z7409 u77 77),Z2890,Z2890⟩,Z3759⟩⟩,⟨⟨⟨Z398,Z4241,Z398,Z398⟩,⟨(R u96 Z1440 96),Z5749,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),(R Z6788 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,Z7551,Z3158,Z3158⟩⟩,⟨⟨(R Z773 u77 77),Z4916,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1605 96),(R (R Z5955 u6 6) u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R (R Z6957 u6 6) u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,(R Z7822 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5225,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1845,Z6292,Z1845,Z1845⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7304 u77 77),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3579⟩,⟨⟨Z1312,Z5476,Z1312,Z1312⟩,⟨(R u112 Z2073 112),(R Z6580 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,(R Z7439 u77 77),Z2988,Z2988⟩,Z3810⟩⟩,⟨⟨⟨Z519,Z4433,Z519,Z519⟩,⟨(R Z1487 u21 21),Z5792,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2286 112),(R Z6850 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3206,Z7690,Z3206,Z3206⟩⟩,⟨⟨Z897,Z5064,Z897,Z897⟩,⟨(R u96 Z1647 96),(R (R (R Z6042 u6 6) u70 70) u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),(R (R Z6987 u6 6) u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3433⟩,⟨⟨Z1134,Z5269,Z1134,Z1134⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z6349,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨Z2783,Z7355,Z2783,Z2783⟩,Z3637⟩,⟨⟨(R u74 Z1343 74),Z5564,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2142,Z6644,Z2142,Z2142⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7469 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3855⟩⟩,⟨⟨⟨Z565,Z4629,Z565,Z565⟩,⟨(R u32 Z1532 32),Z5826,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2344 u77 77),(R (R Z6919 u6 6) u70 70),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3258,Z7729,Z3258,Z3258⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5110,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1730,(R (R Z6076 u6 6) u70 70),Z1730,Z1730⟩,⟨(R u112 Z2484 112),(R (R Z7005 u6 6) u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3493⟩,⟨⟨(R u32 Z1209 32),Z5349,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u37 Z1980 37),Z6408,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨Z2828,(R Z7385 u116 116),Z2828,Z2828⟩,Z3675⟩,⟨⟨Z1388,Z5658,Z1388,Z1388⟩,⟨Z2183,Z6692,Z2183,Z2183⟩,⟨Z3061,(R Z7487 u77 77),Z3061,Z3061⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1396,Z5679,Z1396,Z1396⟩,⟨Z2205,Z6708,Z2205,Z2205⟩,⟨(R Z3099 u116 116),Z7494,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u74 Z594 74),Z4685,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1547 96),Z5831,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6926 u6 6) u70 70) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,Z7749,Z3264,Z3264⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5127,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1749,(R (R Z6081 u6 6) u70 70),Z1749,Z1749⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R Z7017 u6 6) u70 70),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩,Z3501⟩,⟨⟨(R u32 Z1218 32),Z5369,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u37 (R u7 Z1993 7) 37),(R Z6428 u116 116),(R u37 (R u7 Z1993 7) 37),(R u37 (R u7 Z1993 7) 37)⟩,⟨(R Z2838 u115 115),Z7396,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3704⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4153,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1413,Z5731,Z1413,Z1413⟩,⟨Z2232,(R Z6764 u77 77),Z2232,Z2232⟩,⟨Z3141,(R Z7525 u116 116),Z3141,Z3141⟩⟩,⟨⟨(R u74 Z716 74),Z4774,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1578 32),Z5866,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z6944 u6 6) u70 70) u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,(R Z7783 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z1018,Z5178,Z1018,Z1018⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6268,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2712 113),(R (R Z7034 u6 6) u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3555⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5407,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2045 48),(R Z6546 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,(R Z7416 u77 77),Z2959,Z2959⟩,Z3764⟩⟩,⟨⟨⟨(R Z405 u70 70),Z4333,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1451 96),Z5763,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6795,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3179,Z7566,Z3179,Z3179⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5007,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),Z5994,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R (R Z6964 u6 6) u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3388,Z7829,Z3388,Z3388⟩⟩,⟨⟨(R u85 Z1083 85),Z5247,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1857,(R Z6307 u77 77),Z1857,Z1857⟩,⟨Z2768,Z7310,Z2768,Z2768⟩,Z3613⟩,⟨⟨(R Z1330 u10 10),Z5526,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2084,Z6592,Z2084,Z2084⟩,⟨(R Z2993 u121 121),(R Z7446 u77 77),(R Z2993 u121 121),(R Z2993 u121 121)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z4517,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1505,Z5807,Z1505,Z1505⟩,⟨Z2307,(R Z6863 u116 116),Z2307,Z2307⟩,⟨Z3222,(R Z7699 u116 116),Z3222,Z3222⟩⟩,⟨⟨Z920,Z5069,Z920,Z920⟩,⟨(R u96 Z1652 96),(R (R Z6058 u6 6) u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R (R Z6992 u6 6) u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3443⟩,⟨⟨(R Z1170 u21 21),Z5291,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1930 37),(R Z6380 u116 116),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2795,Z7360,Z2795,Z2795⟩,Z3645⟩,⟨⟨Z1355,Z5580,Z1355,Z1355⟩,⟨(R Z2162 u10 10),(R Z6660 u116 116),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3035,(R (R Z7475 u77 77) u116 116),Z3035,Z3035⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨Z158,Z3885,Z158,Z158⟩,⟨Z1400,Z5696,Z1400,Z1400⟩,⟨Z2217,(R (R Z6717 u6 6) u70 70),Z2217,Z2217⟩,⟨(R Z3104 u116 116),Z7498,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z616,Z4701,Z616,Z616⟩,⟨(R u96 Z1557 96),Z5837,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),(R (R Z6930 u6 6) u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7755 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z989,Z5140,Z989,Z989⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6088 u6 6) u70 70),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2556 113),(R (R Z7021 u6 6) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3508⟩,⟨⟨(R u96 Z1232 96),Z5374,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2020,Z6444,Z2020,Z2020⟩,⟨Z2852,(R Z7401 u77 77),Z2852,Z2852⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R (R Z322 u3 3) u5 5) 7),Z4201,(R u7 (R (R Z322 u3 3) u5 5) 7),(R u7 (R (R Z322 u3 3) u5 5) 7)⟩,⟨(R u32 Z1420 32),Z5742,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,(R Z6779 u77 77),Z2236,Z2236⟩,⟨Z3151,Z7532,Z3151,Z3151⟩⟩,⟨⟨Z736,Z4854,Z736,Z736⟩,⟨(R u32 Z1582 32),Z5871,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R (R Z6949 u6 6) u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3328,Z7792,Z3328,Z3328⟩⟩,⟨⟨Z1029,Z5186,Z1029,Z1029⟩,⟨Z1822,Z6276,Z1822,Z1822⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7296 u77 77),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3564⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5411,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2058 112),Z6556,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7420 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3771⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4361,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5779,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z6829,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3184,Z7590,Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5057,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1633 32),Z6010,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2435 112),(R (R Z6968 u6 6) u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3399,(R Z7835 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1116 u6 6) u21 21),Z5261,(R (R Z1116 u6 6) u21 21),(R (R Z1116 u6 6) u21 21)⟩,⟨(R Z1867 u116 116),(R Z6324 u77 77),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2775,Z7316,Z2775,Z2775⟩,Z3617⟩,⟨⟨(R u74 Z1336 74),Z5541,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2110,(R Z6630 u116 116),Z2110,Z2110⟩,⟨(R Z2997 u121 121),(R (R Z7455 u77 77) u116 116),(R Z2997 u121 121),(R Z2997 u121 121)⟩,Z3831⟩⟩,⟨⟨⟨Z548,Z4589,Z548,Z548⟩,⟨Z1519,Z5813,Z1519,Z1519⟩,⟨(R u37 Z2313 37),(R Z6872 u116 116),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3233,Z7713,Z3233,Z3233⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5077,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1656 96),(R (R Z6064 u6 6) u70 70),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R (R Z6997 u6 6) u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3449⟩,⟨⟨(R u85 Z1185 85),Z5304,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1967,Z6396,Z1967,Z1967⟩,⟨(R (R Z2808 u51 51) u53 53),Z7367,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3658⟩,⟨⟨Z1374,Z5597,Z1374,Z1374⟩,⟨(R u74 Z2169 74),(R Z6672 u116 116),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3048 u121 121),(R Z7479 u77 77),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨Z186,Z3993,Z186,Z186⟩,⟨Z1404,Z5707,Z1404,Z1404⟩,⟨Z2224,(R (R Z6722 u6 6) u70 70),Z2224,Z2224⟩,⟨Z3115,Z7515,Z3115,Z3115⟩⟩,⟨⟨Z634,Z4721,Z634,Z634⟩,⟨(R u96 Z1561 96),Z5856,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6935 u6 6) u70 70) u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7764,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z999,Z5144,Z999,Z999⟩,⟨Z1765,(R (R Z6096 u6 6) u70 70),Z1765,Z1765⟩,⟨Z2645,(R (R (R Z7025 u6 6) u70 70) u116 116),Z2645,Z2645⟩,Z3515⟩,⟨⟨(R u96 Z1241 96),Z5387,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2027 u71 71) u101 101),(R Z6510 u116 116),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2870,(R Z7406 u77 77),Z2870,Z2870⟩,Z3732⟩⟩,⟨⟨⟨(R u7 Z360 7),Z4229,(R u7 Z360 7),(R u7 Z360 7)⟩,⟨(R u32 Z1430 32),Z5746,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2240,(R Z6784 u77 77),Z2240,Z2240⟩,⟨Z3155,Z7547,Z3155,Z3155⟩⟩,⟨⟨Z740,Z4903,Z740,Z740⟩,⟨(R u96 Z1602 96),Z5942,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),(R (R Z6954 u6 6) u70 70),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3337,(R Z7818 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z1040 u116 116),Z5211,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1834,Z6284,Z1834,Z1834⟩,⟨Z2750,(R (R Z7301 u77 77) u116 116),Z2750,Z2750⟩,Z3574⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5416,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2067 112),Z6574,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,(R Z7435 u77 77),Z2985,Z2985⟩,Z3794⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),Z4405,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1476,Z5786,Z1476,Z1476⟩,⟨(R u112 Z2280 112),Z6838,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3193,Z7617,Z3193,Z3193⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5061,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1644 96),(R (R Z6038 u6 6) u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),(R (R Z6983 u6 6) u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3428,(R Z7842 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u85 Z1125 85),Z5265,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1873 37),(R Z6340 u77 77),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2780,Z7346,Z2780,Z2780⟩,Z3632⟩,⟨⟨Z1340,Z5561,Z1340,Z1340⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6638,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3009,(R Z7459 u77 77),Z3009,Z3009⟩,Z3849⟩⟩,⟨⟨⟨(R Z561 u73 73),Z4613,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1523 32),Z5823,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,Z6883,Z2333,Z2333⟩,⟨Z3248,(R Z7722 u116 116),Z3248,Z3248⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5097,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1723,(R (R Z6073 u6 6) u70 70),Z1723,Z1723⟩,⟨(R u112 Z2481 112),(R (R Z7002 u6 6) u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3456⟩,⟨⟨(R Z1199 u71 71),Z5312,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R Z1974 u70 70) u101 101),Z6400,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2822,Z7381,Z2822,Z2822⟩,Z3666⟩,⟨⟨Z1381,Z5628,Z1381,Z1381⟩,⟨(R u74 Z2177 74),Z6684,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3054,(R Z7484 u77 77),Z3054,Z3054⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4041,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1409,Z5726,Z1409,Z1409⟩,⟨Z2228,(R (R Z6727 u6 6) u70 70),Z2228,Z2228⟩,⟨(R (R Z3130 u53 53) u57 57),Z7520,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4757,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5862,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),(R (R (R (R Z6940 u6 6) u70 70) u77 77) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,Z7778,Z3320,Z3320⟩⟩,⟨⟨Z1014,Z5152,Z1014,Z1014⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6244,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7030 u6 6) u70 70),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3536⟩,⟨⟨(R u96 Z1247 96),Z5393,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z6524,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2891 u116 116),(R Z7410 u77 77),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z4245,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u96 Z1444 96),Z5750,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),(R Z6789 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3163,(R Z7556 u116 116),Z3163,Z3163⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4926,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1606 96),(R (R Z5956 u6 6) u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),(R (R Z6958 u6 6) u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3357,Z7823,Z3357,Z3357⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5227,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1846,(R Z6293 u77 77),Z1846,Z1846⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7305 u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3589⟩,⟨⟨Z1314,Z5480,Z1314,Z1314⟩,⟨(R u112 Z2074 112),Z6582,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2989,(R Z7440 u77 77),Z2989,Z2989⟩,Z3813⟩⟩,⟨⟨⟨Z522,Z4449,Z522,Z522⟩,⟨(R Z1488 u21 21),Z5798,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2287 112),Z6852,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3207,(R Z7691 u116 116),Z3207,Z3207⟩⟩,⟨⟨(R Z905 u50 50),Z5065,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1648 96),(R (R (R Z6044 u6 6) u70 70) u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),(R (R Z6988 u6 6) u70 70),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3434⟩,⟨⟨Z1139,Z5272,Z1139,Z1139⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z6351,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨Z2784,(R Z7356 u116 116),Z2784,Z2784⟩,Z3639⟩,⟨⟨(R u74 Z1347 74),Z5572,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2144,Z6646,Z2144,Z2144⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7470 u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3856⟩⟩,⟨⟨⟨(R Z588 u10 10),Z4633,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1533 32),Z5827,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z6921 u6 6) u70 70),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3259,(R Z7735 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5111,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z6077 u6 6) u70 70) u116 116),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2485 112),(R (R Z7006 u6 6) u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3495⟩,⟨⟨(R u32 Z1210 32),Z5353,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 (R u7 Z1981 7) 37),Z6410,(R u37 (R u7 Z1981 7) 37),(R u37 (R u7 Z1981 7) 37)⟩,⟨Z2833,(R Z7387 u116 116),Z2833,Z2833⟩,Z3697⟩,⟨⟨Z1389,Z5661,Z1389,Z1389⟩,⟨Z2189,Z6696,Z2189,Z2189⟩,⟨Z3066,(R Z7488 u77 77),Z3066,Z3066⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30431 ok30431)
