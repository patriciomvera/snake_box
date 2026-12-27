import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s18372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1107963581578412046) (lf 57349) (lf 57349)) (node (lf 30239992635415) (lf 129749620686898) (lf 30239992635415) (lf 30239992635415)) (lf 16846250187) (lf 837761900606865448)) (node (node (lf 42333143965709) (lf 111055640756250) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819292335) (lf 9224435001823744327762) (lf 12819292335) (lf 12819292335)) (lf 69827377979451) (lf 8855247886883911794712)) (node (node (lf 963870386017198226) (lf 115454224154660) (lf 963870386017198226) (lf 963870386017198226)) (lf 8634058124478159274122) (lf 3522841) (lf 74773770420232)) (node (node (lf 163830319906826) (lf 7382384678) (lf 163830319906826) (lf 163830319906826)) (lf 135804116066455) (lf 3285391) (lf 8707773006888699510796))) (node (node (node (lf 2483134469) (lf 909809593067274262) (lf 2483134469) (lf 2483134469)) (node (lf 12416639157) (lf 8707773037675025088580) (lf 12416639157) (lf 12416639157)) (lf 9298240007367613317292) (lf 810743601377476654)) (node (node (lf 81604190059559036492267526) (lf 134148203528218) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1728707) (lf 16980599021) (lf 8043618178033072422952)) (node (node (lf 10404369013426366930954) (lf 137447141163044) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 13758931085) (lf 3522857) (lf 675616913275142156)) (node (node (lf 4228243495) (lf 1098987168514752550) (lf 4228243495) (lf 4228243495)) (lf 138003407855819) (lf 3391869) (lf 78067741704206))) (node (node (node (lf 4764917767) (lf 882787994900512790) (lf 4764917767) (lf 4764917767)) (node (lf 67623924949019) (lf 909835983359918150) (lf 67623924949019) (lf 67623924949019)) (lf 16846315731) (lf 954863187500105782)) (node (node (lf 96766755176584) (lf 107759522054170) (lf 96766755176584) (lf 96766755176584)) (lf 1630279) (lf 3227907) (lf 134148203626529)) (node (node (lf 270367) (lf 111057654333476) (lf 270367) (lf 270367)) (lf 50033618231379) (lf 3440961) (lf 76968364376076)) (node (node (lf 7583703081) (lf 134148204068902) (lf 7583703081) (lf 7583703081)) (lf 8523603999) (lf 810737553325326360) (lf 882783596853903374))) (node (node (node (lf 1006739467) (lf 9002920917566147346454) (lf 1006739467) (lf 1006739467)) (node (lf 12685107373) (lf 1062960569982451786) (lf 12685107373) (lf 12685107373)) (lf 69826975031351) (lf 1080980469741125716)) (node (node (lf 30238247673863) (lf 1098993765584617498) (lf 30238247673863) (lf 30238247673863)) (lf 110514274869385) (lf 3326221) (lf 891787497707880456)) (node (node (lf 3691307015) (lf 137447141605412) (lf 3691307015) (lf 3691307015)) (lf 7852433491) (lf 3342667) (lf 1098955282677284876)) (node (node (lf 1482805) (lf 1098986069003108402) (lf 1482805) (lf 1482805)) (lf 860231) (lf 954852741669879836) (lf 1107963581577969678)))) (node (node (node (node (lf 1204357) (lf 82466727739414) (lf 1204357) (lf 1204357)) (node (lf 65424633159703) (lf 137447141605426) (lf 65424633159703) (lf 65424633159703)) (lf 68727060930605) (lf 1134999476013858856)) (node (node (lf 81000834017453136196747268) (lf 7382269978) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 17114325151) (lf 129749754937448) (lf 17114325151) (lf 17114325151)) (lf 1702429936633724986) (lf 9372026936926361485336)) (node (node (lf 84628054252200188107210760) (lf 134148203528228) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 42336231399437) (lf 3326235) (lf 1107960283043086344)) (node (node (lf 3288703013) (lf 909834881834975270) (lf 3288703013) (lf 3288703013)) (lf 8120901705) (lf 3178869) (lf 1062926485121990668))) (node (node (node (lf 4630814725) (lf 82470754353174) (lf 4630814725) (lf 4630814725)) (node (lf 12416622761) (lf 945863680867319876) (lf 12416622761) (lf 12416622761)) (lf 62129722695729) (lf 981880387217866798)) (node (node (lf 113811198713999) (lf 111055640870938) (lf 113811198713999) (lf 113811198713999)) (lf 11953868503918762827780) (lf 69827243729007) (lf 8043618184630142189620)) (node (node (lf 4093878299) (lf 1062957271447273508) (lf 4093878299) (lf 4093878299)) (lf 61028197556239) (lf 3260715) (lf 9002686724887965515788)) (node (node (lf 61026049777679) (lf 1062960569982205990) (lf 61026049777679) (lf 61026049777679)) (lf 2072795) (lf 3506557) (lf 1125977980355690510))) (node (node (node (lf 40133852209159) (lf 82470754467862) (lf 40133852209159) (lf 40133852209159)) (node (lf 16778756283) (lf 945864780378947654) (lf 16778756283) (lf 16778756283)) (lf 68727329169461) (lf 954865386523361338)) (node (node (lf 3557007385) (lf 108858631045146) (lf 3557007385) (lf 3557007385)) (lf 4899528711) (lf 3318163) (lf 1098993765584617505)) (node (node (lf 29140078370853) (lf 1107996566926999588) (lf 29140078370853) (lf 29140078370853)) (lf 185823505596499) (lf 3547567) (lf 909804095509135372)) (node (node (lf 11879702673) (lf 1099008059235991590) (lf 11879702673) (lf 11879702673)) (lf 1876163) (lf 954852741401444376) (lf 78072305205262))) (node (node (node (lf 1812062219) (lf 1062931982680129558) (lf 1812062219) (lf 1812062219)) (node (lf 16980091061) (lf 1126010965705162826) (lf 16980091061) (lf 16980091061)) (lf 1144050661371822294) (lf 1135024764781297750)) (node (node (lf 47832447049751) (lf 134148204068890) (lf 47832447049751) (lf 47832447049751)) (lf 50033081294923) (lf 3408145) (lf 74774172958728)) (node (node (lf 22542605918217) (lf 1126029657402867748) (lf 22542605918217) (lf 22542605918217)) (lf 16443416787) (lf 3227987) (lf 909804095509250060)) (node (node (lf 3557187621) (lf 945866977925742642) (lf 3557187621) (lf 3557187621)) (lf 909351) (lf 1116982328255512604) (lf 8707745986390446866446)))) (node (node (node (node (lf 1335443) (lf 1062931982679490582) (lf 1335443) (lf 1335443)) (node (lf 135252279746710) (lf 1126029657402867762) (lf 135252279746710) (lf 135252279746710)) (lf 1639371844329504812) (lf 918828892922937388)) (node (node (lf 7526974222789667537028) (lf 3355754522) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1564849) (lf 135247849963624) (lf 1564849) (lf 1564849)) (lf 9298289549712696230074) (lf 8043591149838238384156)) (node (node (lf 32437673631771) (lf 108856349179940) (lf 32437673631771) (lf 32437673631771)) (lf 12249124497688531337228) (lf 3490077) (lf 1062924286098735112)) (node (node (lf 7315234829) (lf 107759522054182) (lf 7315234829) (lf 7315234829)) (lf 67626341195859) (lf 3408249) (lf 9224434963340837355532))) (node (node (node (lf 1006706695) (lf 882787994900414486) (lf 1006706695) (lf 1006706695)) (node (lf 16711622825) (lf 9224317900536851087428) (lf 16711622825) (lf 16711622825)) (lf 1974508) (lf 918833290969448500)) (node (node (lf 927837191354310794) (lf 7382384666) (lf 927837191354310794) (lf 927837191354310794)) (lf 117111747322053) (lf 17114808510) (lf 8657354778)) (node (node (lf 17044242358287) (lf 1126007667169984548) (lf 17044242358287) (lf 17044242358287)) (lf 13893157006) (lf 3162419) (lf 882782497342177292)) (node (node (lf 11812593806) (lf 1126010965704917030) (lf 11812593806) (lf 11812593806)) (lf 1745053) (lf 734172510832263184) (lf 945833992576598030))) (node (node (node (lf 92919001391241) (lf 882787997316579350) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094124077) (lf 108859033976902) (lf 4094124077) (lf 4094124077)) (lf 136905641074869) (lf 1144016570873266234)) (node (node (lf 5704491013) (lf 111057654333466) (lf 5704491013) (lf 5704491013)) (lf 113263121064130) (lf 3482023) (lf 639585916293333000)) (node (node (lf 30239724216359) (lf 115456103563300) (lf 30239724216359) (lf 30239724216359)) (lf 8043744303020015894674) (lf 3293509) (lf 1098955282677268492)) (node (node (lf 16174686381) (lf 137447141654566) (lf 16174686381) (lf 16174686381)) (lf 1990819) (lf 756694358065217564) (lf 1107963581577871374))) (node (node (node (lf 5033385995) (lf 1062931982814380054) (lf 5033385995) (lf 5033385995)) (node (lf 4228341815) (lf 9224471026222716846154) (lf 4228341815) (lf 4228341815)) (lf 113643749955258445950812216) (lf 1135039058432458864)) (node (node (lf 10256777044238889312262) (lf 1126029657402867738) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1486237360290619402) (lf 3293461) (lf 882780298319020040)) (node (node (lf 57727649128457) (lf 1126034055449444388) (lf 57727649128457) (lf 57727649128457)) (lf 1761367) (lf 3359063) (lf 1125976880844259340)) (node (node (lf 4094074917) (lf 1098989367538040882) (lf 4094074917) (lf 4094074917)) (lf 7584161865) (lf 810737553727979550) (lf 891790798927478798)))) (node (node (node (node (lf 73733) (lf 1125982378402201622) (lf 73733) (lf 73733)) (node (lf 3825639465) (lf 1126034055449444402) (lf 3825639465) (lf 3825639465)) (lf 9298240007368016167084) (lf 981879287706239020)) (node (node (lf 25840603766799) (lf 115454224154650) (lf 25840603766799) (lf 25840603766799)) (node (lf 104466222612656) (lf 1126034055449444462) (lf 104466222612656) (lf 104466222612656)) (lf 14020102025499227553852) (lf 6862999530218191224862)) (node (node (lf 50031738724379) (lf 129749620244516) (lf 50031738724379) (lf 50031738724379)) (lf 15906480331) (lf 3227941) (lf 639588115316588556)) (node (node (lf 103365905588364) (lf 945864778902454310) (lf 103365905588364) (lf 103365905588364)) (lf 67626072629275) (lf 3219847) (lf 7231799294908138962958))) (node (node (node (lf 1543626759) (lf 82470754369558) (lf 1543626759) (lf 1543626759)) (node (lf 4228341787) (lf 1126007667170279492) (lf 4228341787) (lf 4228341787)) (lf 16846332147) (lf 1080962877555081268)) (node (node (lf 79724190736521) (lf 909834881834975258) (lf 79724190736521) (lf 79724190736521)) (lf 7822338331541218279556) (lf 1056889) (lf 134148203511841)) (node (node (lf 86441664369572614550765582) (lf 1062958370958917668) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7583965257) (lf 3326259) (lf 76972793479180)) (node (node (lf 3288719401) (lf 1098993765584617510) (lf 3288719401) (lf 3288719401)) (lf 1135026967093543068) (lf 954852740864573456) (lf 1098956382188896270))) (node (node (node (lf 756688309946753156) (lf 891795196973989910) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 4094009373) (lf 1126008766681956422) (lf 4094009373) (lf 4094009373)) (lf 2023543) (lf 1117004868713644108)) (node (node (lf 1243039680132481028) (lf 1126010965704917018) (lf 1243039680132481028) (lf 1243039680132481028)) (lf 57729259987013) (lf 3211529) (lf 675614714251886600)) (node (node (lf 3691323431) (lf 129749620686884) (lf 3691323431) (lf 3691323431)) (lf 1744981) (lf 3162443) (lf 891789696731234316)) (node (node (lf 1378133375436881971) (lf 945863679390810162) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 16443547845) (lf 819744752848519196) (lf 78072305303566))) (node (node (node (lf 13624270987) (lf 2550431770) (lf 13624270987) (lf 13624270987)) (node (lf 8523341855) (lf 1108000964973756498) (lf 8523341855) (lf 8523341855)) (lf 16712122552) (lf 7600770210677578252312)) (node (node (lf 118209782161559) (lf 1126035154961088538) (lf 118209782161559) (lf 118209782161559)) (lf 8634058124478226456770) (lf 3375385) (lf 1098953083654029320)) (node (node (lf 11812544648) (lf 111055640870950) (lf 11812544648) (lf 11812544648)) (lf 103367511432038939215052822) (lf 3514795) (lf 882782500161093644)) (node (node (lf 16376103093) (lf 1062964968028782642) (lf 16376103093) (lf 16376103093)) (lf 62129453998121) (lf 981874339568369694) (lf 9224317870850037137422))))) (node (node (node (node (node (lf 90117) (lf 1125977980356329486) (lf 90117) (lf 90117)) (node (lf 65424633258023) (lf 7382827058) (lf 65424633258023) (lf 65424633258023)) (lf 137454793089226) (lf 918826693899681832)) (node (node (lf 42333143932933) (lf 115454224138266) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819292319) (lf 1108000964973805650) (lf 12819292319) (lf 12819292319)) (lf 68727731871803) (lf 9297969744653746339864)) (node (node (lf 963870386419851410) (lf 6979633188) (lf 963870386419851410) (lf 963870386419851410)) (lf 1679437) (lf 3244315) (lf 1062924286098292744)) (node (node (lf 163831125213194) (lf 134148203626534) (lf 163831125213194) (lf 163831125213194)) (lf 135254360342678) (lf 3457393) (lf 945832894541742092))) (node (node (node (lf 4630618117) (lf 945838390623109142) (lf 4630618117) (lf 4630618117)) (node (lf 12416639145) (lf 909834884250943556) (lf 12416639145) (lf 12416639145)) (lf 62129856700463) (lf 837765199141748782)) (node (node (lf 81605370723245044522893318) (lf 135247849373722) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1613893) (lf 16980549869) (lf 8043618181331607306286)) (node (node (lf 10404369013426501148682) (lf 909834881834975268) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 130305886822541) (lf 3162411) (lf 7231799293808627335180)) (node (node (lf 3154436111) (lf 1107994367903711270) (lf 3154436111) (lf 3154436111)) (lf 137453652033738) (lf 3416479) (lf 78068681228302))) (node (node (node (lf 4765048839) (lf 909809593067388950) (lf 4765048839) (lf 4765048839)) (node (lf 8254873627) (lf 8707773038774536716358) (lf 8254873627) (lf 8254873627)) (lf 2007157) (lf 981884785264377910)) (node (node (lf 14161207443) (lf 1098986069003108378) (lf 14161207443) (lf 14161207443)) (lf 5302198343) (lf 3260675) (lf 137447141163041)) (node (node (lf 270365) (lf 1062960569982205988) (lf 270365) (lf 270365)) (lf 1522266157846528083) (lf 3473729) (lf 76969169682444)) (node (node (lf 7583703057) (lf 135247849914406) (lf 7583703057) (lf 7583703057)) (lf 12987084340326780502048) (lf 837759151089598488) (lf 891790796242862094))) (node (node (node (lf 1812045835) (lf 9076707893861119770646) (lf 1812045835) (lf 1812045835)) (node (lf 16980091067) (lf 111058057232458) (lf 16980091067) (lf 16980091067)) (lf 7986667575) (lf 1117009266760155220)) (node (node (lf 47832447000599) (lf 1126015363751493658) (lf 47832447000599) (lf 47832447000599)) (lf 13490503876) (lf 3211535) (lf 74769341120520)) (node (node (lf 1384489) (lf 129749754937380) (lf 1384489) (lf 1384489)) (lf 7852466261) (lf 3391821) (lf 1107962482066243596)) (node (node (lf 31339638579237) (lf 1126007667169984562) (lf 31339638579237) (lf 31339638579237)) (lf 860199) (lf 963859940924637212) (lf 7453367389375915655182)))) (node (node (node (node (lf 1335429) (lf 882787994900316182) (lf 1335429) (lf 1335429)) (node (lf 93694038668630720082395158) (lf 129749754937394) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 62129722466349) (lf 783720904101576748)) (node (node (lf 95118293082253) (lf 134148203511834) (lf 95118293082253) (lf 95118293082253)) (node (lf 96718788214909369626001440) (lf 1099008059235991656) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 140204578791611) (lf 6641539521041959993372)) (node (node (lf 10268885128) (lf 135247849373732) (lf 10268885128) (lf 10268885128)) (lf 59928551710733) (lf 3375389) (lf 9076680864566774104072)) (node (node (lf 7315267629) (lf 945863679390810150) (lf 7315267629) (lf 7315267629)) (lf 5973286937) (lf 3277173) (lf 76973196771340))) (node (node (node (lf 9463472261) (lf 1098960780235407382) (lf 9463472261) (lf 9463472261)) (node (lf 12416622745) (lf 8707809066472044118084) (lf 12416622745) (lf 12416622745)) (lf 111225898279995991998988336) (lf 819754099167117364)) (node (node (lf 783713206245908618) (lf 115454224252954) (lf 783713206245908618) (lf 783713206245908618)) (lf 1459208065542299652) (lf 115457138711704186634616894) (lf 8855392017465150701620)) (node (node (lf 10478020867438799962124) (lf 107759522054180) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 113813078204559) (lf 3309867) (lf 76968230076428)) (node (node (lf 91277957943850287122137102) (lf 111058056986662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1794205) (lf 3539325) (lf 78068681310222))) (node (node (node (lf 79791760533807327459983364) (lf 1098960780235522070) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16778772667) (lf 8707809067571555745862) (lf 16778772667) (lf 16778772667)) (lf 1675405039931916340) (lf 963872585778118714)) (node (node (lf 5704491033) (lf 108859033698330) (lf 5704491033) (lf 5704491033)) (lf 5839052807) (lf 3326211) (lf 630578717978099720)) (node (node (lf 1315075283132653572) (lf 1126010965704917028) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 118211795902611) (lf 3178821) (lf 945832893064970252)) (node (node (lf 16174686383) (lf 1126029657402867750) (lf 16174686383) (lf 16174686383)) (lf 1876131) (lf 981874339165716504) (lf 1062927584633077774))) (node (node (node (lf 122891) (lf 82470754910230) (lf 122891) (lf 122891)) (node (lf 12684992669) (lf 1062960570116702282) (lf 12684992669) (lf 12684992669)) (lf 1117028513516011702) (lf 1117012565295038554)) (node (node (lf 47832446984199) (lf 137447141605402) (lf 47832446984199) (lf 47832446984199)) (lf 50032947060747) (lf 3457297) (lf 1098953083654012936)) (node (node (lf 57727112241189) (lf 134148204118052) (lf 57727112241189) (lf 57727112241189)) (lf 134704470319301) (lf 3277139) (lf 945832893065084940)) (node (node (lf 64324987412517) (lf 111057654333490) (lf 64324987412517) (lf 64324987412517)) (lf 974919) (lf 1134996726765027356) (lf 882783599672721422)))) (node (node (node (node (lf 1597587) (lf 82470754271254) (lf 1597587) (lf 1597587)) (node (lf 135252682399894) (lf 134148204118066) (lf 135252682399894) (lf 135252682399894)) (lf 139104396091565) (lf 927836092177694764)) (node (node (lf 7527046280383705464964) (lf 107756703236122) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1548473) (lf 137447141654632) (lf 1548473) (lf 1548473)) (lf 68727732084845) (lf 6715398556030482104350)) (node (node (lf 50029859676187) (lf 111055640870948) (lf 50029859676187) (lf 50029859676187)) (lf 13758980293) (lf 3359007) (lf 74774173515784)) (node (node (lf 59926403915789) (lf 1098986069003108390) (lf 59926403915789) (lf 59926403915789)) (lf 67626072694859) (lf 3424633) (lf 1107962482066833420))) (node (node (node (lf 1543577607) (lf 909809593067290646) (lf 1543577607) (lf 1543577607)) (node (lf 16711622809) (lf 1062957271447568452) (lf 16711622809) (lf 16711622809)) (lf 1974448) (lf 954862087988478004)) (node (node (lf 1187857) (lf 134148203626522) (lf 1187857) (lf 1187857)) (lf 125907840344261) (lf 17114775742) (lf 8657453082)) (node (node (lf 52228882915351) (lf 909835981346619428) (lf 52228882915351) (lf 52228882915351)) (lf 5436448841) (lf 3227955) (lf 891789696731136012)) (node (node (lf 104465417232526) (lf 115455700910118) (lf 104465417232526) (lf 104465417232526)) (lf 2072781) (lf 774708755769425936) (lf 78072305188878))) (node (node (node (lf 110511187435657) (lf 882787997719232534) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094124061) (lf 1098987168515031110) (lf 4094124061) (lf 4094124061)) (lf 9298276040563618513108) (lf 954875282128011340)) (node (node (lf 5704687645) (lf 1062960569982205978) (lf 5704687645) (lf 5704687645)) (lf 117661167575234) (lf 3514795) (lf 639585916427550728)) (node (node (lf 25841275035655) (lf 1098993765584617508) (lf 25841275035655) (lf 25841275035655)) (lf 8929188018558074372242) (lf 3342661) (lf 1107962482066227212)) (node (node (lf 11879653521) (lf 1108019656671526950) (lf 11879653521) (lf 11879653521)) (lf 1089999767986520226) (lf 774708756574732316) (lf 1125977980355788814))) (node (node (node (lf 614411) (lf 9003074039953478221846) (lf 614411) (lf 614411)) (node (lf 4228341807) (lf 1062964968028962898) (lf 4228341807) (lf 4228341807)) (lf 113643749955258445145505848) (lf 1135043456478969976)) (node (node (lf 10256777044239291965446) (lf 135247849963546) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 113813212455051) (lf 3326229) (lf 74773770321928)) (node (node (lf 89464347826477860678582280) (lf 1126035154961088548) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 65426781003799) (lf 3318163) (lf 7453367388276404027404)) (node (node (lf 7852171301) (lf 1107996566926999602) (lf 7852171301) (lf 7852171301)) (lf 8121032777) (lf 837759151492251678) (lf 909805197034340366)))) (node (node (node (node (lf 2483101701) (lf 82465922514966) (lf 2483101701) (lf 2483101701)) (node (lf 8120639541) (lf 891820485338775620) (lf 8120639541) (lf 8120639541)) (lf 8855504637150434525356) (lf 1080958479508570156)) (node (node (lf 43432789811215) (lf 6979633178) (lf 43432789811215) (lf 43432789811215)) (node (lf 1614019) (lf 1126035154961088622) (lf 1614019) (lf 1614019)) (lf 14020102025498824900668) (lf 7600869293167915466782)) (node (node (lf 50031738740763) (lf 7382384676) (lf 50031738740763) (lf 50031738740763)) (lf 13758980237) (lf 3260709) (lf 639588116256112652)) (node (node (lf 129754989985965) (lf 108858631045158) (lf 129754989985965) (lf 129754989985965)) (lf 14698569931) (lf 3244411) (lf 7748308128972945932302))) (node (node (node (lf 2617368583) (lf 1098960780235423766) (lf 2617368583) (lf 2617368583)) (node (lf 8254906427) (lf 1062957271581818948) (lf 8254906427) (lf 8254906427)) (lf 16443662547) (lf 1116991674574110772)) (node (node (lf 79724123619464) (lf 945863679390810138) (lf 79724123619464) (lf 79724123619464)) (lf 8412634141899923931268) (lf 1056881) (lf 134149076582436)) (node (node (lf 10671538318) (lf 108859033698340) (lf 10671538318) (lf 10671538318)) (lf 5436416017) (lf 3359031) (lf 1062926485121351692)) (node (node (lf 7583703087) (lf 1126015363751493670) (lf 7583703087) (lf 7583703087)) (lf 6376087639) (lf 981874338628845584) (lf 1107963581577854990))) (node (node (node (lf 900803498022609028) (lf 909809595080851478) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8389107757) (lf 945866979402203210) (lf 8389107757) (lf 8389107757)) (lf 69827109511223) (lf 1135019267223158860)) (node (node (lf 1243039680132513796) (lf 115455700910106) (lf 1243039680132513796) (lf 1243039680132513796)) (lf 40136939708425) (lf 3326217) (lf 675614717875765256)) (node (node (lf 2751782919) (lf 7382827044) (lf 2751782919) (lf 2751782919)) (lf 48933972369477) (lf 3244363) (lf 76972793577484)) (node (node (lf 168228903354419) (lf 107759119401010) (lf 168228903354419) (lf 168228903354419)) (lf 134156258156740) (lf 837759151358033948) (lf 1062927584633176078))) (node (node (node (lf 111060205011083) (lf 3355738138) (lf 111060205011083) (lf 111060205011083)) (node (lf 12819325111) (lf 1126015363751673938) (lf 12819325111) (lf 12819325111)) (lf 16712106168) (lf 8855148807692109463576)) (node (node (lf 118208171532435) (lf 3355754532) (lf 118208171532435) (lf 118208171532435)) (lf 8043708269824413548682) (lf 3408153) (lf 882780298319118344)) (node (node (lf 12349415560) (lf 115454224252966) (lf 12349415560) (lf 12349415560)) (lf 135804116164807) (lf 3178861) (lf 9002893890470824935436)) (node (node (lf 1499191) (lf 115456103563314) (lf 1499191) (lf 1499191)) (lf 66527500509225) (lf 1134996726899245086) (lf 1062927584633618446))))) (node (node (node (node (node (lf 141837671120900) (lf 1107963581578461198) (lf 141837671120900) (lf 141837671120900)) (node (lf 65424633258007) (lf 134148204068914) (lf 65424633258007) (lf 65424633258007)) (lf 1941613) (lf 954855490918711336)) (node (node (lf 42334217805837) (lf 6979616794) (lf 42334217805837) (lf 42334217805837)) (node (lf 17114325175) (lf 1126015363751723090) (lf 17114325175) (lf 17114325175)) (lf 69827243499579) (lf 8855355973274968883224)) (node (node (lf 1253401) (lf 129749620146212) (lf 1253401) (lf 1253401)) (lf 44535388921925) (lf 3277083) (lf 74774173073416)) (node (node (lf 163831125229578) (lf 135247849472038) (lf 163831125229578) (lf 163831125229578)) (lf 5973401685) (lf 3482023) (lf 8707809035685718540300))) (node (node (node (lf 303109) (lf 82470351699990) (lf 303109) (lf 303109)) (node (lf 12416639129) (lf 9002920942854914785348) (lf 12416639129) (lf 12416639129)) (lf 1974385) (lf 918829992434565166)) (node (node (lf 96217938927759) (lf 137447141064730) (lf 96217938927759) (lf 96217938927759)) (lf 46734412161093) (lf 16980484285) (lf 7822239241346715402292)) (node (node (lf 1286173) (lf 945863679390810148) (lf 1286173) (lf 1286173)) (lf 15906480269) (lf 3195179) (lf 675616916899020812)) (node (node (lf 7449468967) (lf 945866977925742630) (lf 7449468967) (lf 7449468967)) (lf 1794261) (lf 3441021) (lf 1062927584632979470))) (node (node (node (lf 1122313) (lf 82470351814678) (lf 1122313) (lf 1122313)) (node (lf 12752224443) (lf 9002920943954426413126) (lf 12752224443) (lf 12752224443)) (lf 68727597867093) (lf 1135007172595253302)) (node (node (lf 14094090387) (lf 1126007667169984538) (lf 14094090387) (lf 14094090387)) (lf 43435608825863) (lf 3285391) (lf 945863679390810145)) (node (node (lf 270361) (lf 111058056986660) (lf 270361) (lf 270361)) (lf 185823237144659) (lf 3506497) (lf 882782497342259212)) (node (node (lf 11879702701) (lf 137447141605414) (lf 11879702701) (lf 11879702701)) (lf 1925349) (lf 878304192119652376) (lf 909805195020779534))) (node (node (node (lf 106507) (lf 945838392099880982) (lf 106507) (lf 106507)) (node (lf 12685058221) (lf 1098989367538286666) (lf 12685058221) (lf 12685058221)) (lf 140204444672215) (lf 1135023665269669972)) (node (node (lf 30238650327047) (lf 129749620686874) (lf 30238650327047) (lf 30238650327047)) (lf 13490487432) (lf 3244303) (lf 74770146426888)) (node (node (lf 26940786663461) (lf 1099008059235991588) (lf 26940786663461) (lf 26940786663461)) (lf 7852433477) (lf 3457357) (lf 882782497342373900)) (node (node (lf 3825639475) (lf 108858631045170) (lf 3825639475) (lf 3825639475)) (lf 974959) (lf 981874339434151964) (lf 7748515294555805351950)))) (node (node (node (node (lf 1204363) (lf 909809593067192342) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407757334) (lf 1099008059235991602) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 68726792233005) (lf 810742501865848876)) (node (node (lf 112711552868493) (lf 135247849357338) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564861) (lf 1126029657402867816) (lf 1564861) (lf 1564861)) (lf 9372081034555501134042) (lf 8855211860285916020764)) (node (node (lf 12349284502) (lf 137447141064740) (lf 12349284502) (lf 12349284502)) (lf 59928551661581) (lf 3391773) (lf 891787499989942280)) (node (node (lf 3020201997) (lf 107759119400998) (lf 3020201997) (lf 3020201997)) (lf 8120901657) (lf 3309941) (lf 1098955282677825548))) (node (node (node (lf 13221568645) (lf 1107967979624366102) (lf 13221568645) (lf 13221568645)) (node (lf 16711622837) (lf 945863681269973060) (lf 16711622837) (lf 16711622837)) (lf 111225898279995991730552880) (lf 837768497676632116)) (node (node (lf 927828394321764490) (lf 6979731482) (lf 927828394321764490) (lf 927828394321764490)) (lf 1459212463588810756) (lf 115457138711704186097745982) (lf 8855419042361449857082)) (node (node (lf 12684861581) (lf 1098986069003108388) (lf 12684861581) (lf 12684861581)) (lf 13893189830) (lf 3326251) (lf 76968364294156)) (node (node (lf 104465417232526) (lf 1098989367538040870) (lf 104465417232526) (lf 104465417232526)) (lf 1745101) (lf 3359103) (lf 882783596853886990))) (node (node (node (lf 79791760605864921497911300) (lf 1107967979624480790) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1548349) (lf 9002956972751445442630) (lf 1548349) (lf 1548349)) (lf 1675407238955171892) (lf 981886984287633466)) (node (node (lf 5704687641) (lf 1107994367903711258) (lf 5704687641) (lf 5704687641)) (lf 12027664488512367419398) (lf 3350935) (lf 630578721601978376)) (node (node (lf 1315079681179164676) (lf 115455700910116) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 120410953375891) (lf 3227973) (lf 76972793561100)) (node (node (lf 11879686313) (lf 134148204118054) (lf 11879686313) (lf 11879686313)) (lf 1990891) (lf 1134996726496591896) (lf 78072707858446))) (node (node (node (lf 5033287691) (lf 1098960780235964438) (lf 5033287691) (lf 5033287691)) (node (lf 16980091053) (lf 1107996566927294538) (lf 16980091053) (lf 16980091053)) (lf 1144050661371592886) (lf 1135026963804553306)) (node (node (lf 10256632915856673923078) (lf 129749754937370) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 1486230763086635018) (lf 3178773) (lf 1107960283042971656)) (node (node (lf 57728185999397) (lf 135247849963556) (lf 57728185999397) (lf 57728185999397)) (lf 16443416773) (lf 3293523) (lf 1062926485121548300)) (node (node (lf 7852171315) (lf 1062960569982206002) (lf 7852171315) (lf 7852171315)) (lf 974887) (lf 1144003926019784732) (lf 9076680867865308987406)))) (node (node (node (node (lf 873787397950750852) (lf 1098960780235325462) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1515577) (lf 135247849963570) (lf 1515577) (lf 1515577)) (lf 132507057627309) (lf 954857689941966892)) (node (node (lf 7527046286980775231620) (lf 108856349081626) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1548465) (lf 1126035154961088616) (lf 1548465) (lf 1548465)) (lf 14020102025499227619436) (lf 9150368773764572102686)) (node (node (lf 32437539397643) (lf 115454224252964) (lf 32437539397643) (lf 32437539397643)) (lf 130305886871749) (lf 3178789) (lf 1098953083654569992)) (node (node (lf 130304007577741) (lf 1126007667169984550) (lf 130304007577741) (lf 130304007577741)) (lf 50033349713947) (lf 3449251) (lf 675618011847245838))) (node (node (node (lf 2617319431) (lf 82470351716374) (lf 2617319431) (lf 2617319431)) (node (lf 1531963) (lf 107759522349124) (lf 1531963) (lf 1531963)) (lf 16175169712) (lf 963869287243235380)) (node (node (lf 82209907429036952849072140) (lf 135247849472026) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 125908377215173) (lf 1056895) (lf 3355738145)) (node (node (lf 52228882915343) (lf 945864778902454308) (lf 52228882915343) (lf 52228882915343)) (lf 7583965261) (lf 3277107) (lf 909804095509053452)) (node (node (lf 12752117902) (lf 1062964968028782630) (lf 12752117902) (lf 12752117902)) (lf 1679517) (lf 810737552788455440) (lf 1062927584633061390))) (node (node (node (lf 110512261177481) (lf 7453376400973216923670) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094074909) (lf 1126008766681907270) (lf 4094074909) (lf 4094074909)) (lf 9298276040563618513076) (lf 981896879892283468)) (node (node (lf 5704687621) (lf 111058056986650) (lf 5704687621) (lf 5704687621)) (lf 117661570228418) (lf 3547567) (lf 639585921259388936)) (node (node (lf 3154452519) (lf 1108000964973576228) (lf 3154452519) (lf 3154452519)) (lf 8929206032956583854226) (lf 3342663) (lf 1125976880844144652)) (node (node (lf 16174686377) (lf 1126035154961088550) (lf 16174686377) (lf 16174686377)) (lf 16443613413) (lf 783715955829489692) (lf 882783596854001678))) (node (node (node (lf 9597722763) (lf 1107967979624972310) (lf 9597722763) (lf 9597722763)) (node (lf 4228341791) (lf 115456103743570) (lf 4228341791) (lf 4228341791)) (lf 113643749955257345633878072) (lf 1144052854756982908)) (node (node (lf 100615985504407) (lf 137447141654554) (lf 100615985504407) (lf 100615985504407)) (lf 129207314800843) (lf 3211543) (lf 1062924286098194440)) (node (node (lf 101166882300040) (lf 107756703334438) (lf 101166882300040) (lf 101166882300040)) (lf 103366625961301253300994070) (lf 3375457) (lf 882782499758440460)) (node (node (lf 12617973941) (lf 1126010965704917042) (lf 12617973941) (lf 12617973941)) (lf 7047028777) (lf 878304192522305566) (lf 8707809036785230168078)))) (node (node (node (node (lf 4630585349) (lf 82466727821334) (lf 4630585349) (lf 4630585349)) (node (lf 3825541145) (lf 7748542345840383574084) (lf 3825541145) (lf 3825541145)) (lf 9298240007368015970476) (lf 1116987276527599660)) (node (node (lf 43433863553039) (lf 129749620146202) (lf 43433863553039) (lf 43433863553039)) (lf 1630403) (lf 139105067245805) (lf 7822230222052832739358)) (node (node (lf 10404224882845128286218) (lf 134148203626532) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 130305886871693) (lf 3309861) (lf 8707502790911056789516)) (node (node (lf 129754184654988) (lf 1062958370958917670) (lf 129754184654988) (lf 129754184654988)) (lf 16846119123) (lf 3342715) (lf 8707538820807587446798))) (node (node (node (lf 4764852231) (lf 1107967979624382486) (lf 4764852231) (lf 4764852231)) (node (lf 3959840795) (lf 1107993268392411204) (lf 3959840795) (lf 3959840795)) (lf 16846348531) (lf 1135006073083625524)) (node (node (lf 96766755192972) (lf 107759119400986) (lf 96766755192972) (lf 96766755192972)) (lf 8412670170696942895236) (lf 3162371) (lf 3355754529)) (node (node (lf 12751986838) (lf 1098987168514752548) (lf 12751986838) (lf 12751986838)) (lf 7583965201) (lf 3350935) (lf 1098955282677186572)) (node (node (lf 3288703017) (lf 129749620686886) (lf 3288703017) (lf 3288703017)) (lf 6376087583) (lf 734172511369134104) (lf 1125977980355772430))) (node (node (node (lf 900812294115631236) (lf 8707773012386257649686) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8389107741) (lf 8707809069770579001418) (lf 8389107741) (lf 8389107741)) (lf 8121147447) (lf 1144026466477916236)) (node (node (lf 1237015) (lf 1062964968028782618) (lf 1237015) (lf 1237015)) (lf 57729259970569) (lf 3178765) (lf 9076473698983914684424)) (node (node (lf 30239724199943) (lf 134148204068900) (lf 30239724199943) (lf 30239724199943)) (lf 64327135158341) (lf 3260747) (lf 1062926485121449996)) (node (node (lf 168229171789875) (lf 1062957271447273522) (lf 168229171789875) (lf 168229171789875)) (lf 909417) (lf 900809546141335580) (lf 78072707956750))) (node (node (node (lf 1155085) (lf 107756703219738) (lf 1155085) (lf 1155085)) (node (lf 12819325103) (lf 1062964968163213394) (lf 12819325103) (lf 12819325103)) (lf 2056315) (lf 7600842268271616311320)) (node (node (lf 118209782210711) (lf 107756703236132) (lf 118209782210711) (lf 118209782210711)) (lf 8634004080183119200394) (lf 3424537) (lf 891787497708077064)) (node (node (lf 3959808045) (lf 6979731494) (lf 3959808045) (lf 3959808045)) (lf 118211661586583) (lf 3244397) (lf 891789699013197836)) (node (node (lf 34638307680295) (lf 1098993765584617522) (lf 34638307680295) (lf 34638307680295)) (lf 16846266603) (lf 774711505823563816) (lf 78072708399118))))) (node (node (node (node (node (lf 1138821) (lf 82465922433046) (lf 1138821) (lf 1138821)) (node (lf 65425170161703) (lf 135247849914418) (lf 65425170161703) (lf 65425170161703)) (lf 68727060930637) (lf 981877088682983464)) (node (node (lf 81000834017446539126980612) (lf 129749620129818) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226783) (lf 9224471030620763357266) (lf 12819226783) (lf 12819226783)) (lf 1702428837122097210) (lf 8855392002071987912728)) (node (node (lf 1677910025) (lf 7382286372) (lf 1677910025) (lf 1677910025)) (lf 59928551710789) (lf 3293467) (lf 1098953083654127624)) (node (node (lf 1417261) (lf 137447141163046) (lf 1417261) (lf 1417261)) (lf 8120901717) (lf 3539313) (lf 945832894944395276))) (node (node (node (lf 565253) (lf 1062931982679572502) (lf 565253) (lf 565253)) (node (lf 16711622839) (lf 9224281871739832057924) (lf 16711622839) (lf 16711622839)) (lf 62129856946281) (lf 954858789453594670)) (node (node (lf 113810124972175) (lf 107756703334426) (lf 113810124972175) (lf 113810124972175)) (lf 1459212463857270853) (lf 2089087) (lf 7822257255745224917044)) (node (node (lf 1946378253) (lf 107759119400996) (lf 1946378253) (lf 1946378253)) (lf 1695823) (lf 3244331) (lf 8707538819708075819020)) (node (node (lf 7449468943) (lf 111057654333478) (lf 7449468943) (lf 7449468943)) (lf 1794253) (lf 3473789) (lf 1098956382188814350))) (node (node (node (lf 22541666164743) (lf 1062931982679687190) (lf 22541666164743) (lf 22541666164743)) (node (lf 137451705696443) (lf 9076707920249398837318) (lf 137451705696443) (lf 137451705696443)) (lf 68727597867061) (lf 918836589504331834)) (node (node (lf 1946361861) (lf 909835981346619418) (lf 1946361861) (lf 1946361861)) (lf 5839069255) (lf 3293443) (lf 1098986069003108385)) (node (node (lf 270353) (lf 1098989367538040868) (lf 270353) (lf 270353)) (lf 185823505580115) (lf 3522881) (lf 891789696731217932)) (node (node (lf 11879702697) (lf 129749754937382) (lf 11879702697) (lf 11879702697)) (lf 1990885) (lf 918823944382414872) (lf 945833992576614414))) (node (node (node (lf 5033271307) (lf 945838392502534166) (lf 5033271307) (lf 5033271307)) (node (lf 12685058205) (lf 1107996566927245386) (lf 12685058205) (lf 12685058205)) (lf 140204444672183) (lf 981902377450422358)) (node (node (lf 47830836371463) (lf 7382827034) (lf 47830836371463) (lf 47830836371463)) (lf 1663051) (lf 3293455) (lf 74773770305544)) (node (node (lf 31338833174565) (lf 1108015258624950308) (lf 31338833174565) (lf 31338833174565)) (lf 14295916741) (lf 3162451) (lf 891789696731332620)) (node (node (lf 4094074931) (lf 108859033698354) (lf 4094074931) (lf 4094074931)) (lf 909383) (lf 1080953531236483100) (lf 882783599270068238)))) (node (node (node (node (lf 1335435) (lf 82470351618070) (lf 1335435) (lf 1335435)) (node (lf 135252682408119) (lf 1108015258624950322) (lf 135252682408119) (lf 135252682408119)) (lf 1639378441600868396) (lf 837764099630121004)) (node (node (lf 6346382602072256233604) (lf 137447141048346) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1564857) (lf 134148204118120) (lf 1564857) (lf 1564857)) (lf 9372081034555501134010) (lf 6862999529118679597084)) (node (node (lf 12349284488) (lf 107756703334436) (lf 12349284488) (lf 12349284488)) (lf 12249124497688531386380) (lf 3473693) (lf 909801898499457032)) (node (node (lf 7315234853) (lf 1062957271447273510) (lf 7315234853) (lf 7315234853)) (lf 1794139) (lf 3252619) (lf 9003074034455920082956))) (node (node (node (lf 13221601413) (lf 82466727837718) (lf 13221601413) (lf 13221601413)) (node (lf 12416524441) (lf 9076743947946906239044) (lf 12416524441) (lf 12416524441)) (lf 111225898279994892218925104) (lf 900818892459933748)) (node (node (lf 927837190414786698) (lf 129749620244506) (lf 927837190414786698) (lf 927837190414786698)) (lf 1459212463857246212) (lf 140204511772862) (lf 1107967980363235350)) (node (node (lf 1302559) (lf 1107993268392067108) (lf 1302559) (lf 1302559)) (lf 13893189774) (lf 3457327) (lf 76969169600524)) (node (node (lf 12752126127) (lf 1107996566926999590) (lf 12752126127) (lf 12752126127)) (lf 2072789) (lf 3383707) (lf 909805195020763150))) (node (node (node (lf 79791760605869319544422404) (lf 7748515298953851863062) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4094124085) (lf 1062958370959196230) (lf 4094124085) (lf 4094124085)) (lf 139104933028021) (lf 1135009371618508858)) (node (node (lf 3557007365) (lf 945866977925742618) (lf 3557007365) (lf 3557007365)) (lf 118211393167559) (lf 3449251) (lf 5534662808028219293704)) (node (node (lf 1315079681447600132) (lf 1062964968028782628) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 8929206034056162730178) (lf 3260741) (lf 1062926485121433612)) (node (node (lf 11879686289) (lf 135247849963558) (lf 11879686289) (lf 11879686289)) (lf 1925283) (lf 734173611149213724) (lf 1098956382188912654))) (node (node (node (lf 221195) (lf 1107967979624923158) (lf 221195) (lf 221195)) (node (lf 1564735) (lf 1126010965705211978) (lf 1564735) (lf 1564735)) (lf 1144050111280234678) (lf 1144034163059310682)) (node (node (lf 10256777031044749778950) (lf 1099008059235991578) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 1486237360156401674) (lf 3277077) (lf 74770146443272)) (node (node (lf 57727112224777) (lf 137447141654564) (lf 57727112224777) (lf 57727112224777)) (lf 134154714497220) (lf 3342675) (lf 1098955282677383180)) (node (node (lf 3825639461) (lf 111058056986674) (lf 3825639461) (lf 3825639461)) (lf 581671) (lf 774708756708950046) (lf 9224254820455253835790)))) (node (node (node (node (lf 1089541) (lf 1107967979624284182) (lf 1089541) (lf 1089541)) (node (lf 3825655833) (lf 137447141654578) (lf 3825655833) (lf 3825655833)) (lf 9298240007368016167116) (lf 963864889196724268)) (node (node (lf 1171471) (lf 111055640772634) (lf 1171471) (lf 1171471)) (node (lf 1515697) (lf 1126029657402884204) (lf 1515697) (lf 1515697)) (lf 14020102025499227619388) (lf 6715425577628246376478)) (node (node (lf 50029725442059) (lf 6979731492) (lf 50029725442059) (lf 50029725442059)) (lf 112713566560397) (lf 3195173) (lf 1125974681821446152)) (node (node (lf 130304812884109) (lf 909835981346619430) (lf 130304812884109) (lf 130304812884109)) (lf 67626072694811) (lf 3187075) (lf 675618011981463566))) (node (node (node (lf 4764803079) (lf 1062931982679588886) (lf 4764803079) (lf 4764803079)) (node (lf 4228341811) (lf 1098986069003403332) (lf 4228341811) (lf 4228341811)) (lf 16577896691) (lf 981883685752750132)) (node (node (lf 82209907429036952849055752) (lf 137447141163034) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8412670172896167502018) (lf 1056893) (lf 8657453092)) (node (node (lf 86441664369572614550798358) (lf 108858631045156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5436448785) (lf 3309875) (lf 945832893064888332)) (node (node (lf 1450033) (lf 115456103563302) (lf 1450033) (lf 1450033)) (lf 2072733) (lf 918823943845543952) (lf 78072707842062))) (node (node (node (lf 110512261243017) (lf 891795196571336726) (lf 110512261243017) (lf 110512261243017)) (node (lf 8389107765) (lf 1062958371093446726) (lf 8389107765) (lf 8389107765)) (lf 9298262528114529304756) (lf 1080976071694614604)) (node (node (lf 1243022086335823876) (lf 1098989367538040858) (lf 1243022086335823876) (lf 1243022086335823876)) (lf 1646665) (lf 3178761) (lf 675614713446580232)) (node (node (lf 30239321546759) (lf 1126015363751493668) (lf 30239321546759) (lf 30239321546759)) (lf 8929206034056095482002) (lf 3539273) (lf 76969169698828)) (node (node (lf 16174686353) (lf 909834881834975282) (lf 16174686353) (lf 16174686353)) (lf 15906676933) (lf 810737553593761820) (lf 891790796242960398))) (node (node (node (lf 13624254603) (lf 1125982378402889750) (lf 13624254603) (lf 13624254603)) (node (lf 8523341883) (lf 1098993765584797778) (lf 8523341883) (lf 8523341883)) (lf 136905775554745) (lf 6420178589958019465240)) (node (node (lf 118208171548823) (lf 1126034055449444378) (lf 118208171548823) (lf 118208171548823)) (lf 120410416439435) (lf 3277079) (lf 74774172975112)) (node (node (lf 12349472937) (lf 108856349179942) (lf 12349472937) (lf 12349472937)) (lf 103367511432038939215151126) (lf 3473761) (lf 8707745985290935238668)) (node (node (lf 16376070325) (lf 115455700910130) (lf 16376070325) (lf 16376070325)) (lf 66528037642281) (lf 918823944785068062) (lf 9002956941965119864846)))) (node (node (node (node (lf 106501) (lf 882787994900398102) (lf 106501) (lf 106501)) (node (lf 8120639513) (lf 909834883848290372) (lf 8120639513) (lf 8120639513)) (lf 9298226494919463764140) (lf 1135001675037114412)) (node (node (lf 43432789794823) (lf 7382286362) (lf 43432789794823) (lf 43432789794823)) (lf 1663171) (lf 16980599029) (lf 8043591150937750011934)) (node (node (lf 10404368998033204142090) (lf 135247849472036) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 15906480325) (lf 3326245) (lf 675616911664529420)) (node (node (lf 129754989961356) (lf 108859033698342) (lf 129754989961356) (lf 129754989961356)) (lf 16846119115) (lf 3375485) (lf 9002686725987477143566))) (node (node (node (lf 2617434119) (lf 1125982378402299926) (lf 2617434119) (lf 2617434119)) (node (lf 8254873651) (lf 1126007667170328644) (lf 8254873651) (lf 8254873651)) (lf 16577880275) (lf 837769597188259894)) (node (node (lf 96766755192968) (lf 1062957271447273498) (lf 96766755192968) (lf 96766755192968)) (lf 8412670172895966150788) (lf 3195139) (lf 8657453094)) (node (node (lf 12751986830) (lf 945866977925742628) (lf 12751986830) (lf 12751986830)) (lf 1728595) (lf 3408193) (lf 1125976880844062732)) (node (node (lf 3288670225) (lf 7382827046) (lf 3288670225) (lf 3288670225)) (lf 6376054815) (lf 774708756306296856) (lf 78068681326606))) (node (node (node (lf 900812294652502148) (lf 909809595483504662) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12685107381) (lf 9002956974950468698186) (lf 12685107381) (lf 12685107381)) (lf 66528440148023) (lf 981901277938794580)) (node (node (lf 17044108140551) (lf 115456103563290) (lf 17044108140551) (lf 17044108140551)) (lf 99135754527527676485877768) (lf 3293453) (lf 74769341038600)) (node (node (lf 3154436103) (lf 135247849914404) (lf 3154436103) (lf 3154436103)) (lf 5704933445) (lf 3293515) (lf 76973196230668)) (node (node (lf 168229171806259) (lf 107759522054194) (lf 168229171806259) (lf 168229171806259)) (lf 974953) (lf 918823944650850332) (lf 1098956382189010958))) (node (node (node (lf 24740957921293) (lf 108856349065242) (lf 24740957921293) (lf 24740957921293)) (node (lf 17114325179) (lf 9003074072938827055186) (lf 17114325179) (lf 17114325179)) (lf 69827377979483) (lf 7527082313574408159256)) (node (node (lf 963857191877664914) (lf 111055640772644) (lf 963857191877664914) (lf 963857191877664914)) (lf 8634058123378647646346) (lf 3473689) (lf 945830694041829384)) (node (node (lf 1342104577880981514) (lf 129749620244518) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 135804116164759) (lf 3309933) (lf 8707754992490189996044)) (node (node (lf 65425170161715) (lf 1126015363751493682) (lf 65425170161715) (lf 65425170161715)) (lf 15906726091) (lf 810740302842593320) (lf 1098956382189453326))))))
set_option maxRecDepth 524288 in
private def p18372 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2db60618848961300cc5844b6b847a280a5b4c359069d19e6193867896cf2b7c0c04b6586ba11325afc20303b51d9618583070ec92cc65af854d0ab60bb41938b3105a92d8e0e8843496c3156c1774b5f854e0b5c1698b3186e22cc25aec34516b70b5c1b882d296b3007437146df8dbe08f43774b57860e0aba5aac4c1165e156c2cc454b8a9607725a9c1df16a32afc2614b4f9552052a5a6c23d03bd2d2e10281de96930f7c53a4b478a4e060a5a2c1831687024c0ee421385c20b4a108c213051e08425a0c091038a09ac0cd4b15962a0aba59fc02709952cf629585510abe0aac2ccc59905d92cee59a835496730dac59bc353166b002415f4b3388820d5a598c3450ad2159c2ad8aaf05da16641534b2f962a0aaa596c0330032130a595c2f116532b941a34b2786c20d12592c1e9157e0772591cae505e1139e273852a964313842a94b1f85aa0b4c19382d715620bb258ec02d05c20af2581c16916052c6e0d3818088470bb421184109593006c5644b19840606d2378c02900361bc258bc1eb03b52c5655780049627063c0a74b1183460602078c107003200cc07884f709852c3e263853703b52c360f681da8b2316442d0849696170c8415f4b098032131a582c18f02de2c0e00d814a95fb0dc457dc32705a92ba61ca82d105a60c9c1b882f115ca15ca564c033098d2ae6568851c8b470b4416b82aa8b330b5c19382d08b2f10e424f84908b2b0d6415c458986be16222c7c1db0b172b0c0a7458180e61602297c021029510a614d843915f5062e214818b082106ae0d5852f05151626013834515ae0aba2c2c30b05d916061ca823d05e2077c2bec5390ac115ce1ca8348813712dc2ca4099813602620ddc4bb037514f60168afc896b12dc5844475897211d2095c143025512ae25a84aa895b12d42564471897211c205bc147016d10be25d842e821305140844497896e125a24dc4b70935125625b8494893312dc24c44cb8a7a132a29cc53d0a71142629e850889e714f427944e18a7a138226dc53d09b5141e2b9850689e315cc27844df8ae6137a2b2c5850ac914be2c2852e8ac7168c2b145758b02162a282c5810a0913be2c084ee8a87163c2be44d98b32136225ec5970b110f0e2ba83c28517150c1454005897a0012265c4cb000912fe25f80048a5b0a6c2964137828204da09cc14102712ace14f8b028aaf095c564454985362c1205ac14701690aee14d82ba85fb0a7c17e42b985360ae215fc29b057d0d4e150835286a30a841a8434f85420d3a0e0c4bb03810ade14d82b685a70a7416942d1853a0b421aac2a106a90d5e150835685f30a7c17c4301853e0c0217dc29f05f50bfe14f82fe8a8f077c04981828a6b0a2c2a48546836b077c0c2809395d214d203ac0750172024a0d8c1b1052206d2215c0690855130e261800489cf15cc273450180e20e6417844e580e62aca215c1310072028c0028ab909c90b7e16f85570a0106ee0dd842a9613097424c40f981f22c1e112810c960b0f5c15f4ac9896e112424d411d800a2b2408e4b0380ee0bea216c1a10859155e2a48556816b070c19e80b496030a7401682e1057515e62d485118af2144257fc43707a52bf6170805e95f70f641e94a9d853a030c21d8a9c8b37166c2174af584822b322d7c2430305165612e849715ea11c22a0c28b0212150427ec59509f914ee2d7853a8aef01e400a44eb878602d42bb84d189a213aa289c5af0a252bce57982ac95f30abc2c1caf3029910862688582883b10841e2841c8a4300ac00a44d589aa148257bc07700292bd62c885a18b461682579c51d0aa315cc2a84aa180da0bb22b5c0050ad61604261467d830a149c2b444d78b2e135a33cc37d05a919de0f98aa088e70fd4156409d851611cc26785408137027404d86768b270a6c1d283a7057d026633c80990cf914fe29f828a857b0a6c15e44cf899e164a2d6c5af0b5913d62cc84f49297255c1ca894a8a07163c2814af1867e0312577c3fd083d2bb621e83d28a8b0ff41e944d38a220a2c269854484f709ec1224aeb8a0a2ba62c0852895670bb4559818295cf0f5c1e94ae58ab615a2571c58f09c914362d1850c885b12ec216859b8516160c2c28542881f12dc25d840e898b000c0918505098a157417845718b1e166a2b6c5af0ae10b5614e82d489930d1c2b6844d099216322bdc5970af513de2c084f695772aec17844c189820012570c06b03460612564cab90a0514b603a8ac8899b13342964adf8a56131e00284c9098d138e2cc84e295bb0df4081455b8b1e156a2a5c54b0b2e14c228fc4cd0a3d2b6e14f802f062e0afa56cc5150a452b5e557856695ab049c00f8088954f0014553814e89db165c2764ad380c6049c0904acb83ba2b2c1a34ad18ae615b2567c5810ad52b361a481df159715b42b98536959300bc00a4ac7824e007c06d4ac58406077a561c5310a2b165c28a4ac183d6077226ec59709b92afe2c08534957b0bbc55dc0050ab62ae62c784c0815f01d40574ab780e60bba55ac02902952ac655882aa956714ac2afc5730abd2ac62ac8aaf8b2e152a556c075017202ba555c14d15530014553c5150b2e12f2552c12701112a8e03a8014954300940a74a9f80de14ac0c245278b1e149a54ec37d06ad0fe603781a503090ce61b8834283830ce40e083f90859) (ReplayFast.packedGroup 6 0x2fde1e28bf6989f270c1ee89ce955b2fa41f083e7078a2ab45474927924e0f5c4ac4c4d86ba2f2a625c0e5159931260f680d8988f0c5c1cd8bf28b3b14e42ce431d863a1f0a5e8c4cb17a215bc1a3431d878a0c745fbc0b9001200345fb8bf289a302e400484d094ff0d9453f454187c2214227cc39500e21502268c4d109f201725a0c0b9001200345a08074988b00940f9836501b22eb45be45438a861532516c3e71459310e1f28a7897ef0eac0484b6787ce0fbc4db485980662aa458244db87ba216216ec02902de00cc08382dd17ee136c0274a59807e2d9a52aca5507ba2962056c00d01592d9e0d28b66863b0c5c18e83da955b0d840128bf3071e0d1c2b384ed0a2a15ae004800d03e615aa143c18700e902b605c8aad015a0a1c09e4c41926e24ee1ee893a96c32d842a645998aa2157c2cc8b84987f15445688b5d96ba0ab261ec37d05a530ee01f8c130ac130561f68c1498730c1c5aa4c3784ca066a613c18f00de2a9a57dc041098d1aa60148c268d3f2bec5c3469987362fb2348cb5103b91a3e16d8b2e8587158416182ec8d1708f456c411b8d1e046c34581190d3d046e08d86908d1f1a3c35481130d3130d611e81dc900b08f40cfc19f03b9200640083e507be1ff2400c80107ba20123f0c7d907be1f82619c80107ca1ff23efc1f303d21f7a618c14d17072e0c28d4c2f824a02520cac197032a0a62616c19f158130ae1ca8ae9068e0b5c56b4c2987ba1f72613c515155e12f40a682ad07f6112a612c395047a2b2a611c39505dd11ce0148515155e11cc5c64c1f804e15bc2a98345058e0ab23f8cc1f0f991f0e3f883e907ce1f0a3f8c7cd07de1fc23e4c7c918430fa460fc3e30ff930763e483e90f6d306e1f287d098330e941d682fe8f931f341ee87c8982f304c2b78572982b0f8c4004c1380e2132a5e2c395170d14861e583c90a412e765e28b9c96e7154c5b94c118a72132c0b081da981f0f8c3ff47f38f8a0f8c3f94c0d8a2a14c45604b3d967a057c0c04abd872a01c455e4b7396e60ab2605c15903b52e4e0f58b92981308fc56c4c0780de08f45a88ac095b3063c56c8bba980b08f45604c0386062df2600c241072e2b2a5efc38f17bd2fae17e8301874e0c025efc30305fd15ae06d8677024a061c04a45418ad60d1a0e1c1450a81051e0a381c2813b051404e4bbf803e2efa273c06b09cd2e661298b98963301bc58c4bd980ee2faa59cc02117bd134601584d0852f0f6459c417b87fe2f620bcc17b052e05e25ffc38d08e12e3e0618b8e978f01dc5e340f5844a03d25cec40117392ff614484ae97f708cc23d4bf9846604325fbc01d05ba0ab227cc22f02190a060f4814c83670a040d94331852e0a540fa420d8212083429d84f8812f025c198459b87020b4a2a0c38d043e150219ec44107a5070e0e1833d0b352fd656384ed00091a46088869097e701dc17f4bf180722aea5f7c43f06f60d5a5f6c3ff00ee0c7417f40c195be030204ec21f071a0272256c3c1095916462c884749633069458c4beb862e00bc2c982fe97d30f845f3c3e712b52f961d3859697c70b4416a82d706e22eca5f0c36106be24b25c4cb890ad12f7e0c6814a97bb0fa41f783e314a12c460358b1097b701a42654bd9862a0bfa5ddc18f1776060a5ebc06f09952b6656c814e97ab09940fa44e789ce06125e9c3fd087212742484bd1898613bc55f80db023207725d4c01d17512f3e0ce8610979b0d7c5e5c2ad0a9e2b3c5e14b0b805e2c2a5e4c3cd078a114c1168456978f0c5c17d42eb97860bac1574bc5888209225e1c35f068d2f061bd82d4977f0634563814f09de146a5dec02b154501660b180589777000c2c54bb983d2162e2c581dc976f07a40ee449784ba125a0cfcb910a6d01262788551098e036402482ac833b067414a819e88e3087c2384bb5872e0d1a5d9c34515af2b5c1564bb180f20cac17e4baf88022bb25d6c4f30aa5072617282d2817b0a2409f40a9839202a405e42d985b20aaa0e5c1cb08312eae1c98b2a89b7136c2a94ba985b60aaa572c39305e22b941a44aa18a9a156c5504ba7839a098414c4ba597420aba5d1c06b09952e8656b8346973f0c0c0484b9d87420bfa5bac30716e9089e113847a973708c423d4b998b42143424c8243025503d607a810c8437086c223847081fb03f4141813c89c708cc087424b87020b52124c3a7075a0d5205fc0950122073c05f40a38072138c27a80a315fa03ca0fcc249051a092a0fbc1f9052607da5cbc9c9063a1d825bfcab9068d160e29c81dc8a1f00a42c182ac895b09e425644d18172016a05ac12b016a1344287457185e20c9c5bf82d4890f15c42938183081a121a5cac24303092e4e10081da972315441564b8f86fa0d5a03ac02b00e92e360128b7a97170e541a34b898ab62e1e03882f0970b00a41554b83957e076a57ac39715e9150e2a1841089cf139c0514b8180ee0c5c17e4ae980e22ba25bfc37106912df601482ae96f707cc0a64ab78abe2ada5bccadf0309074e19581d296b701a4263434396b60d0a5bbc30316eb01cc176452f831a145429741d387fe01dc18e82fc818301940c040bb800e02f405d81d300bd015e02b822f021d02c605880ad0392030258cc23d16312dce16b82d296e3168429f46db80321b6a5b7c307055e0bbc1ac838f06a9)) (q (ReplayFast.packedGroup 6 0xf45fa454182d62d3a0dfc8ab01862022020c9f70186211201ecbe900821ce401e81bf07ae209c0618b66837f00f402081bf0a82030c516458987c629ca01ec1e90eee0d8401e8c2510820f5c39c8720807b21041eb8739007a1622420c77706c207a40df803d07c222f46128a1e8eef1ce43bb482787c221a239cc7391016314240ac8e101862052020c041104e0f5c1f783e11379209e0df8bcc8f870f846304777837e0f840f1c7c307b20f5c54540418e7207ac0f18041004a1dda405c18f0f0708f4394809315811dde0c78073154d1ce61f081bf07ce315c54741bf87c206fc5f3472792b20f544ae42c9927e030c41042c5929a030c41241bf807a1c9c0df82c50e720b241f0876a859308f40148365180e2b0429b82c917211dae38f80c30e7b21a41ea886c8e731c9c0df83e10e63236c061880e8e5b2b0435485308b17162c0618a5d07aa297a162c029031e316428e85190a2a15442af85270e521cb4039830716ea0b14002472d919e030c40640d78286051406b472980de314a0dfc1e900521ca40398afb0a6e30d40df41c1937a0f544e041bf87c2010401481e90e5201cc553818f000a13b457d85370a3a31941b28b930382318c0df4729808200a401e87290e5a301c1f085068e5b00f43964729805200f40c787290e5b0f8446842c5858a0aaa394c06f10e51c9e1f0802906be1c9c01481e906be00f4468806f17a2010c4d3472780e62b0a392c07311a11c861f088e480c7018c061872107aa20aa391c88707aa222a390c94f0186209a38fca7307aa29da2c5c85d07aa21822c4c3e114c1141e53083d514c9137e1ae8b8a86932b1c5d682ae858700a4011874883c700f41f383e114c5070659784cb0585022600f8744807b00f45f4406392a60f544a7403d80c6078c01e80c3177500f601e834900c6078c390818d00ca00840e083c5001a22ac5d481270a3a137c283808906060bfc1c78ad304860e7c4ff41e38382018c01e81eb03c6030c2c48021031a021c0a780430a362afc560823d100d16260f584430e3e009411e8ac115b214c42c583d70e461c9416cc3650d51078e0e081eb069223a4010818d010e053c28d8abf158208f402188988383018c1a4803d03821c840108065031a078c061880910960f641ea8127108a2104423830d05b22c8404441e3869216240e0c063007a07040f180c30e521dac26ac021031a08f45dc41e3945207060318349005207040c681e3018607a40a7851d0a36154455f81dd047a135416c880e83c7063401481e9029e147428d8551157e077411e88db05b223741ea88e08383018c1a4803d0f05018e0318bf482e728041ea8a0480c7010401e806302e607ac04383e10e4d021e010808682e7018c0f5804101ba00f40148c07010e05cc1f081c082e714dc5c9872c810f01940c68aa680c7010401e808702e60f84031417382e6078c037802515f5078e39e83d90e6105ce28e853718b21ce41ec83d50eed021e1f0804102e600a40328afb010e06342958c5318c9021e014818d00ca2a9c0f1808682e700a401e83e1101614740b98c5b87aa1e32405c0dd15f601bc0e0476b902a0f6440547218ed6030c39048e9869200f462d478387c21e0c061872480c700840f48c7107b20f5c4748a8b00c631ce0c98aa698e300843e18193154e018c45e4a2986920f8453b83d91451319647483d511c9316e1f087828e531ca41ec872286930d245fac3e707c2280a5ddc3e110892ece0f98a0c9753063433b4ac38596132c60f4aa580c607cc5fa487395f608f462d42cb85960b245d94811871e0bfa1a4c34917d11dee06e80c48e731ce41eb8731180a1dea39cc73b180a1e3a393c7750e720f641eb823d0f1a1e2456081eb17750d261a48021007a0f9c1f0878a8b1721cc408872703d608f40c6858a8b0f2b0c0ee44dd906e0f5441d44d590220f5440a434998a201bc1f083e707de00f41e2800d037e2b4426382cb06920e3c17f830300de06fc26f878b031a2a920e0c80f0e72019457d41bf837e14743ad818d029e07ac4e041bf8a3a0f540b9818d18c905ce62c8788810f15fc28e83e107ce0fbc26580050aa613740c9830d029610445c28ba9010e06fc0e0817309aa161a16cc30d05b1311e5e18bdf16f9025e1af8c1e807b0f1401e8c47012d31be09185070a6d31b611e869098d714dc0ee44878486121a0cfc365033d31a65a88b9298cf00944874c6583d2053a0cfc1ed033d318e181856a96cf0f9c53e458987ce27ea04bc09716cd00f601e8be885030094140403d8582162401e8bcc98c30fbc1f389be90b3006c42c4c5f83d21a2a01ec3e107de00a44be83e107de07a444d803d18bb14dc61a4c5b8a56060a5c0c52b16212d6e11e8582807b00f45ad47c3946e0f5451942c7918a08f44f14097878a0b1c18b8b810582025c3e14bf7804a2fda62cc02503d22c4a163c2c717992eee0498bba98af0f645e64c5583da30d2047c0b9011d0b1e1e282c7001a0bf416080970b11314e11e818298a30f9c1f088e6858f0c0c1608589007a0f9c1f08be9058e00a4597806911cd2db608280d88b130c6c5b642c7858e16225fbc1e918112db63e183c517e60f9c1f0839b14e92ab65b689fa8f872ab41ec87c3179b0fbc1f389908f871f0c5fb8be900520f145f9838f07ce0f8438982db1799) (ReplayFast.packedGroup 6 0x32144de42e385c6016401e83c5001a0c741a4891106021eaa1a4c059007a310402c83c5001a0c043d088dd047a0f74430431d80b231da171c059007201ac43c88fb047a009c48384c7034e2a7a16ec05918f109ce61189c083170c9c2d1412587be2552082c95107ba2532056c3dd12a101d61f18a5a80bf063c0c0405d93720f544da405980ea062c1398059007e01bc02f4059824a01743bd8273031601d401480dd078e002400682dd00e207cc1b2805f006604143e487570dde02e402c830301220eac1d880ad09a20b3c1a7410586120d2202cc36503e600a40048c4515f2041402c42dd824a01743bd8273031601d422182a303e60d944bc8c53177e1c6c34c83da80bf0d940148aa506ca07cc0148009098e132c0028b150a3a154c276830316f60ab406c856b02c60b5c082810700bd0496139818b00ea00a401c88e900d2154c0928029000a13b4263851d001207cc1b28aa516f62c5415680d902c605a418182d7020a15ac02fc05f0d95049601c802904e601a400284ed098e14744748553031601d400481f306ca2dec15680d902c60b5c082810700be1bba02ec273031601d402e806f05b9017603a818b007a0d940f9827300520a8c004800d007200cc3eb86fd177e1d9c05c805d0a3a13c42a880db16fa04945cf405d80122dec0b182e300b90b761b28029007a2a9458a84c7000a1d9c181851d09da15aa139c18b18ad06ae4fd88ac831701d40148b9104e62e440378b9100ea062c0f58029035600e411e8ac10a6e14c427885150f92053c629818d05ba1664181836508e50b760f582d9134d06ae0148c06831700a40c581ab04e700fc60341ab831607ac01e823d06ca1cb44cd418b831600a413981ab050f00fc6344273888600f4032807306ca1ccc46388c9063a0b7437041ab807a22520c5c029007a00e403584c70a6e2e4c603889482db1474589407580ea05b40b983e3133a25fa0b6cb9100de05b40148287031e15020b6c28710221bd403a802912ee0c1c2cc851d0a5615fc0c7818b0296053c0c181810822103c35e816d03e209cc21381aa92ef25dc03a897892ef204437a807518a630a4143481180ea2e44014803d13ca01bc0c7854112ed1bd603a86f502e60f8c03a8811133b0f544c1481180ea1bd44bf47cf864e1be60d3842a8deb0a1c014807507ba2eb2143c0750052296203acb9100ea01bc100803f0052131c29b81e903b308f40ec4075972226744088c9703821f3c0f48c53135a01c4645807507aa1be411e81dd005214dc29885990a2a0c0c184814f050e1d8203ac1c110221f3c62989ad00e2322c0f480dd0dea08f403a859918d501d6181830900e91f3e3e583d50f9d1ffe3fd83d50ffd325e4d08b90985f0e741b4834e972f0c1c2cc481180520024006803900d204c464b81e9154e061c40889ad172e0f5411e808716aa04746178760972f00a455381870012003411e808716aa0474617875c902301a401484c70a56130c28283c5001a32741ea823d010e048c5cb8810993b01a44e3823d1937069c0c24c2f860630ba64cc51518b126765c8803d133a26860148c5e8d1b049c1da868c933b26841ea899c992f01a40148039098e14ac4394c95949e0f545294c9387c6239a648c3e907c629d2645cac902de293628e8280949729341ea8a4a94bb322c52e8c530fe9323e01c84c6936726cc646c3dd136d322e1ea8a5f18a61fda4fdc3dd13f5322616b8ae89207240c1ee890688e711cc2b5875a98470f744e64b4198de077a175c0030aa22b4417540ab9846245a03ac75d001200345a0807501720244055826b027a0a440cd4b6196c20aba643c3e907c62a22642c3dd138d1a7e1ca856f0ac215cc1b8869e97130e545c48bc291db0fa44764c83899628b2640cc7b140126b64d683d5135131fe63e83d507ba25aa63ec3dd12c531ee1ee8a0a98f322241ee888498ef25141f488fe98eb0fa41f18a6298e326ac1ee89a691a30fa446a485d90ba234219cc56f0aa62c54156830305ae0bfc169838f06712eb601c891b1302063c0358b81898e2e025c8cbad07c62e42631cc6317eb0f8c5fa4c6398c6280a2a1c543055d318e1f4897c98af2fac4564343940a0f7450942a7860e0e5440485590aba2abc5678343054d314e1e28c47801a0c025ddc307177530d65f389e498470f7448d4bf587ba26025f5c3dd11612fa605c809097cf0f744f34ad9873e2b622a0c03f0a812966456891700de063c5018a5912f92f7e1f488fa979b25e41f489ee977701cc5984bb9824603a40ef4bb18a0a048a5d6c89b11cf0fa44734b9187ba227a5b3c3e912b52d3e11e83f896432c841ee8b2f87c626aa590c9a715f70fa45314ad986360bfa569cbdd14c92b0e1f4878a868f15445688347055d2996467899a94c321044644a2d8ade154c5ae4a2986be009c61f49f781b2038c1a248bd91b622f44ad495987be25b2371c6e307d21ba24a7c00d0aa22b44623434797be0d1a474c03917b5237618087b691b70f741f18906919f0f741f1899e90c30f1400683010f6600e409881a710c2139a45ec3e9120521ce0c7872890c30c9c5f5485d87ba2352425c3dd1111211e01c8ba290830f74465428588d60a142584827867e1dea180cbb106560c02404c07118451dde42380c313f11ce61b083468e43212c06189fc807b))) (q (q (ReplayFast.packedGroup 6 0x1cc1f9c35f07e60e4c1938b2a8d9704a40208013002210f41e983fd137a00440208013087a0f4c1fe812919091a760e78c3682a7052c0a981808d3306940c7806f030104a60948c628b4701bc5ca458f93de0f944f942df85be0fa41f68a6c85bf0b7c4d541298252268445e436f87d229ba199c6cb037f2d2454141298d3a0dbc09488b1067a0cfc0df88bd00520dec19982d50aa60cac42387a286df04a434e88bd0d32154c0c58333917a00a4020801300220dec21f82d505a60f4c16b82f516d20ab2094c8bd025222a42d1889083170ccc1b788f2825322f40f4818b018600a437a871b0252063c2c74129840a04a238dc8bd03161c6c34c85528deb062c061833f0dea203238dc8bd005201040098011001200341bd843f05a60f4c16b82ad05560d641b28303061a0c1c1a788d70e6a0eac1d4809508ae2f245ea469d8ef61a7437c46e187d20172365c3dd18851a7634e8c62835728541ef8a0283171b840d586e103161b2c46a418b8dc2062a382cb830501062e45e80290d3215842a985a303151bf61f487048df301741f488988deb06fc45e807318b22e5c28e46e186be1a745dd88a88d3b1a7445e46cb87ba296a358c32b05a91aa61ee886481e701a401c813101e6130a353c3dd13851a961f48a988aff063c439806f047a14ac2bf854682db01ac0b645a3831e00a41838073167a2d522c5c069007204c45d884c2850b0a1423444ff87ca242a079c4f701e502fe1d880be89f70f743ad44dd87ba25f226dc89b07be228a25ec90b086e2422259c03b17461042226c3ed10e90fce013835f17c50e2e1f6896c86df0fb444f433d87ca22d2199c3e907ca228a072c12301ca077a16fc3e5135d0a9e13f84b2831726945ba830703150a8e22b8453045a11e210fc40115b108761838071163d067e120819e8253205c10088a281af100419e405986521be2024c38106f60312023c4db10ad010601e8041008e232401e80411082011e020803d008e2794023803d00822f9a023c04100b200f402380c30092035c64a836503da2924037823d184a0b2206bc02718be010401e89368093011c0618041007a0f1406b812903d208741af8049129e3172024c049184a290c1ea8a44843b07a4525836500931aa40244129808e030c0208059007a24d409482e712720f54037823d059224f2094c35f008200f449c893307aa30940f6893c81af009c62f803d008224ea056c39500e20c1c5b040478082016401e804710ad01262988c04808f00f402c84db00830124020833311590106037821f066601041af80ad0186035c014804900b20a8c0b9844303e60b7c0fb836f082228a464184f30b1a036c06c8ac716ca112c094821d008e0e3408484fb0b422e6424c86a708fa07e210fc33300820d7c02482a70716314c10f87d9007625f21c5c04913d50ce650583e5141d0cce0248bf4861f0f7441c42df81ae00a45bd851f08210b1642f83e91065087e06b8029078a0034265833882db00ec5c040e187ca213206bc0490155010605680c300920164020804913f502b60248059015a2bc402040ad95e2012402c83dd1559018e1ee88128093012402c8027015a07a4031835f082228a4279851f0a72163406b80db01b20a040a781dd03b6094c10b81bd04e2038462c8c65089611345d484b9173214fa070c58d02d605bc0b686b10386227422583d5114102b602488850092212a031c04900b21cc41ee805d9026030c46f4049815a01c402c803d004e08f402e836503da077429b853109e2154402484bd01b20abc156844b043e0e2c084830507e60b7a02ec2c5004e016403181e90d161dac1f1805d01861372031c2c500b2038403142c5815a009c1af8c2a824b0c9c5c440e1804e02b40388307163e03840618381024a0a9e1af82a6824b016409282c481c302b40138071060e2c7c02c8825018a0dec1ef882c815b02b402c806f047a0b2418784110a7207740f480e08593009c1b281ed03ba14dc29884f10aa2012425e8ac701b20ab4157844b07160ccc164430f847a01bc01380ad00b2162c0318c5303d20c3c27f83d503ba14dc263803b1076030c4dc44ff80b202b42c58c53061e018c0f4823d00de009c0ee85370a66131c293803b19390c3e52e80c30f3e0f543ce42c9843e0424187856509fd02b616480ad0b461a7620886998a3e31622d1c411004e240c6298473183902b60138c5f00b20b141ed80c30159166656f8ae08593009c164457f82c2131a164c0590592104428f857f18b223fa2bfc411099a0f8c43989408593317c164456b90de0f94435447380762f6a208c027081f0d7c51643db87ba20a21a4c3df07b503f61f18b6681bf0804587405981be00fc02c803d004e03f443f891105c701bc11e82dd84022d4a07ec05901fa01ac03780731102314c3d040fd81be103c1008027007e01642638537161a0b8c20780df007e009c263805901fa0b74295823d15c20fe44a28c530f6d0b8e5a6872281fb01cc61c40df80b200f462082e300e61dec02c834910f223ec482823d07aa07dc484836503da037c0ee40e198fe1c9a06fc0270a6e14e427884c716e603641a580df01c21a7407e86a4881f0164055434980b20b8c0398027060e2c7c3bd837b0692257c1edc3e512b50d263bd805905c60c1c0398027163e0dec1ee8958863b) (ReplayFast.packedGroup 6 0x2982157c49d15dd045600982af0d5a0452157c2af0026121a08ac3eb07ce23ca009c3f10afa30d41f880130afa3102009c01303d20d7c013809709e614e406d81dd022a0fd2009c1e9068e0d7c01382af0afa010400980110f4a0fb43d183fd0afe309452147a5984a265a3d1cc2515da291a1a3c1e906be009c1578401068e3172356c2af0082004c0088bae890f15f4020801300222ebc24346a1933e0f944d14347801a0d1a2d7c3930b5d0abe35082af18a11a862be82af14c116be5d08b56890f23341f288ca87e30d7c01383f0855f009c157835f07e30fc460f43f585962f42157c2af0afa2952157c2af072e009c1af8bc30ade0fc61658bd68747168424d42af872e15f4013835f178615a42b38aaf0f460abc1d183dd090d0e8e12181f9004e0e5c5e18567155e0d7c3d182ad067e16bc1d183f107ea1ab435081d5086516be1cb8bc30ad2009c1af8567155e0abc1818527008200341ff82ff0752107c0c3806f0b5d1e8e2be89e5097a24da3d0c07311a9121e52b806f090d15f619f857c8d4b20b41f288288cfb0f9448d459d87d21efa244c063091116061f28984891304a42448a008afb018c6314489825231ea199c59d0911057603684c680c705740318332859329e41ee8a8282bb0b24031815d07f307a4208851f0a720aa6605828082bb0fb41af80270252259c446823d07f205744a482a9188e1a943dd415d847a01bc1af8027072a160427c8bc302ba19f21fcc3fd12da25cc2be83f88f3f01a412082dc8f3b0f944e847679832115a399c96d07ba257a396c3df12c11c6e0d3806b16f11be611f803900d6136e5a88b4a8593018c26d82c912051bd624684910dc309fc12246a9893a115a0d4c13103521a4a352c03b17450d161f683e30d490aa61af8027001a15bc2a98bc3068a0e3c1b882ff05a60c0c16b82a88afb15f429540a38262028a352c3e9152116061ca823d0b022bf456646a387d22a4a2c4c1310245160e1ca8b29101115f65688bb48aeb2b0429c8a2c8a9f14c41f18a928a9714e434f42dd807e0b72171c03f05c514c64e883dd1389143e2818abf177114061ae8a2c886f0c2459840638ef6018a0cfc35d16b9018e013854f0a96166c16b8063033e010400980110a020f4c21e84370a1e09042ba81e903ba14dc29885510a2a0ab4140836502d629da2bac9b906ca30b2287c2d713762a1c0f483650a1e05ac53d45018a9e152c125832700c6067c09485750b0615f428083ff06561cb2280c24103d2077429b855f0a0201d22bec241136a0ffc0f489a503ba15f428045838b1226ea2bac3fd14fa0fa44da454f80c61be22a5c06309671aa44334063833e018c164c1e90f49076e2b6837880c70044020801300c60f4c21b843d033e0b242cd82d70966076c16b88f706ba07ac287816b11d512ce450857511490b2640c81db83d2160a031c19f02520b2403180c50496076c25983ff07c607a41af8c01151912ce1938063059212cc25ec1e906be3002259cb8906dd076e062824b064e067c03182c902521a8c38d873280c70b240ed83ff00c612cc408824a89670fa437a406383b60ffc164806304962294193880d112d018e031880e859304a4020801300222ebc1fe81db059212f412583270f3d0b26094883704960c9c5c489a883b704a40f484110a3e14e414081db02b222720cfc19f0252010400980110f3a092c2cd832705ae12cc2a783d3087a10dc2a586e10d4a0b9c62382410ed601bc16487f68dc32a1c0f683651009152e471881503da0d94156823f0a95153e259879d0496067c094854f0dc20ffc1958a810e5b1dac3fa46e1833e1e7412583270966153c370872d0b111a96120806f0d4a0b2452f472d96421a962808561099a1cb22c4c3e91509153e259819f02520ff42c444b38f3a166c16b824b064e067c020801300221e841e9843d086e1e8c62384b30a9e0e5c3b38bc30ade11cc3dc454f86be1a940f68411055a13cc29c854f01b607745678119178512ce62384b30f4e15d61af81ed08220ab429c854f03ba2b3c2ba8bc309062d923d3c76b0f4d12ce25987a88f471e8c3fd839706be2f0c600856903da156c28089468ff72e2453881ed0f4b2d6c20847a38f4a1e8c46b81ed0b0708fc2c184108f4b236447b81ed082201cc60847a18f3a092c0cf81290f42204c1ff832b07c61e941af8817176a15bc23987fa902f0fa454b47a591e21dac3d24813833e1e743d0824b064e0f8c408835f17120dbc1208bb50ad2149c1fc8a6290230c9c3eb88d1101b0e4c0398b2317851f5e1f488f48f470d7c1c98bca8f43092c19381290082004c0088baf07fa23b4094879f97120fa453545458026004421e854489bf322426f479d833e1cc61f187308ed700ec11f806b0b311cc61f4886a8e5b14e4039823f0996077c0ae81848d97133434f44bd87d221c20cfc6cb033e1cb439889010496116409480410026004439986a307a60d7c4e28c0103da12f23b3c39718991a8e19583ff05ea272c4e387cb03f206c411e81a7072e1a8a399c3271712269a398c19f11351cb60cf883489bf0d7456b84de833f1b2c020801300222e44187824b0b360c9c16b871b07a610dc39689bb033e26e2396c35f055a0f742a789d1159e2ed2391c39513611c6e646871b17122c8238dc12907fe321237ac85f10ee)) (q (ReplayFast.packedGroup 6 0x8a608b8886844304640e1835d10950826478818f111d070e08c88f7047e22ca0dec8d711c20e4c47b409d83ee0ea41d98083076e09a4063844f0946127c04e81f4828b178415285de822f06340c7873a813b003c1e782ff07a200441aa828f045208ac1108247013a172c32f80cb0bc90276005800f012a1c8c35081170ba617a42e885bd0bb2176c25c81bd02d205ac1388251013a08240e141178796002c15f87a1028a055c08b8085019616fa0abc615010a194a0a2c7230052051432481190e761cd439b85af0e7d0516008800b001e032c1af85c302321cda08bc0cb0b8d036603f80810c21031e0fb80c707660edc2518144818f099404183d1079602a6229822d03e9029e1e583cf018e0672041c3cb079e0eb41d780a7015201f4041819d04ca031e20b81d1033102a617483a50152029c1d883af075a0f3c0078c1903c20f2c06c81f7083e110c228818717aa09941478215045208ac11080c70bca17ac2de85d10bd217640ff838d092a169426784fd17fe11d422c845f07f6178c2ee838305ca03740228108818f110c1c481570ce612e406382450c8a18243368143079e165c32781170e461a84129827102560594269415788860f3c12e849b018e16942d484cf0a2204ac1228597022e190c3358bff08b2116c257866e822f046408b86cd0d4218fc3008157154d0e26008800b001e172c2e6825d093616a4288812b023209142e142e987620eb42028659028b05140ce41ff88fa120c12385da81b30ec41d680d9028b002c00780910d3a025206cc3a501520f3c0078c1906b207fa054c0110aee07da053c36d03ed020e0a283b10ba60eb430880810b6619641d28619079e0f2c1d7841f0016003c04a808306120ba44c786130152182c0d187e9014e17bc08988be81070f3c0078c1907960ebc1d6841f0cb20514308824d0762174c041835903c228840a7851d0a3613c42a88abf055a07dc1e783cb075e0eb420f800f183219644f689a9076205142e9861f04ba0d640f0844308a2126c30e85a501b20e245af84cf08e119660a283af0c3e0eb430883cf0796107c2c8c4070c360cc61988434828b05140fb440b96620fbc3a343f7831a09364948309128507fe0f087810f0a1db4612873a828b0f3c1e583af075a107c005800f076202541d28c1906b20784221836908160514126825f0b2e07fc1fb865b0cda193c04281190e750fde24d85a90a22215c0428655040f063439141ff8bca17ac2ed872309061e445df88f0828b102c2288443079e0f2c1d783ad083e0ec40fa8215045208ac11083f70bd617a42e885bd0bb212dc12d849b037a05142d285ab0a6a133c5ff820703fe25fa1fbc1f5044208a4205833106d2114422183cf07960ebc1d6841f0016003c1d88095074a30641ac81e104b219c424d85a90a22215c04286550cb2164430183f710cd19c632d86090c8a02140ac875c88170cc41e783cb075e0eb420f886f0cb6102c21a867090df0eb41d78331079e0f2c20f840d0812219e21a86568b2307d414782150456171c1c6859108fa120c123864690c317ac20685de90af1e043c2876d184a04aa409c0ff1026040a375c8570dca07b4375485783d207cc383435786a60e941ab484d8946115a425c8e3047e22aa423c401012d21061e3883b971e0df4416c3a506a5152618a83d70a92001c0bd83a9102f105c20f881583a210ca409c225021d20461708c3c901f00b4165480d88820d3a404c31507fe105a402c2430b110abe1ea82ae8ff70e642c54783831a1e0a0c0c18d03011fde1fe829b15cd1fd621e846a8f53131c526458580ce16123d3c303156d1e961eb841e8e0b07a438246c99582006c5a8468f806e1a3a2b8cad10abe15c22e2c243047e21ea141c28d03e9040614181010275170e2e185c500291b1e13581988beb17cc2fa8014823f0e5408f46c58d8e1b141b286c88d8f0d7c1b086c684cf099c0fa457786d215da0ddc421034a06ea1b7c36f1361162603485888f431e843d1c7a3072a0e5c51347a394620e6450e47a1918a22ec1c988b88e471b34447888307262202366c94b07320e5c49f46ad93a2227c1cc89aa8d431a844dd889907322692350c6a1072e0e4c44b46a18e4622922bec57d13160d844c9457d86ca0d7c4dc457788760d522bac35f0c290bbe033830905dd11e6119847885770af41d682ba8ae7068c0d389b68ad306340b6450f888230ba0a3c4bb028d035e14f80d68a070f84467429788760a5a25ec3e90da9039e07383e118c2039a243c29d15450dce1f186cc8603068c0da40e7804e0c040738b20868f0f741ef89ce81d7121c4e140e7847a0e5403880e7182e130428784c281cf0e5403880e70246140c299856903be03ac2b940e781ce312a180c30105c60d1c25e8c4f06e608140798800897b313c1b9820515ea121c04b84010ae9121e1f289be868f0b8c350830185c6240c18083c515a6025c17187c900de08f41a380390982149c0c28873034e27341ea89c686030a7c25e8487175e100418087c911d2104225ec2e3097a14c22bac3dd13a1121e1718a6487eb08f40ee85330a4e1ca21f8c3e915350fae5548b02868f0d7411e857481bf00fc06f4301801e0c02165c29f0aed04561f4890c812f01e41804013802604541a3809706be009c16583e70f42132a1a3c57d0026) (ReplayFast.packedGroup 6 0x175c2f585e10292095c0f484b70aae174c36085ab0a6a09bc0d085d5014b07140d7409d810202742ff85d1014a03a60698604814b020404e85ff0c12095c2e8800f079e30641d683a50c06181c0f9849b0b5214440f4898312f20db41b4897512f60c241ca812a813b020404e81f30c7a175c0748359074a02f431b8bbf0232029431640e988860204063c633088a032c31d8bfb0b8102f6040863d07a20f3c1d683a50c6e031c05e83ad04c2029c03e80a4818f002c1e5800f079e025420f860d015306343ae409d87960f3c04e80a9075a0e9406381e9102e25fa063c08107a20f3c31e85d70c6e097424d85a90a2204ac03e818d0c1a029c13080bd892218b424188a4815302041e883cb08ae228204ec08107a20f2c04e81e9047a175c316812703f2029422b863313921d841928b0b07720e742be40a583f20f4400583cb001e0f3c1d683a5091a09fc1228261012a107c3ae409d81020f4400583cb001e0f3c35f898312fe1af422b845506d230641d683a512f625e420f8417072a07442f2866d0c6e095409381ef0192126c3ab85cb0b3e16ac0488bf909c608cc29d80dd017206541378535041606e432181b30c51020e13080a681030f441e7809d03ee02041d380a90105023e27d875e8107029404083a704a607e404780c703ae03a409b8207090617940418111017a17e2041c081074e020c0638137040e120c32f808f002202941e882491096082418f835f031a21f2104c07d04b1081e1298081074e02940fc808f018e075c074807d00220f44124864d0bb60824103831904b3064411442098c9a0044005800f022602f42fa40e98bda19bc3288119090603a20ebc0c701020e9c0fc8137090211fc3264137814a023c12981f901d204dc09385da826f063411e8920818f023c1298081074e07e4052809d0bd6193c3368119018e19d424280e9831a223a063c09d0106199404083a70cda004412981f907a2092432785eb0232212c1a08669079607dc229822d08ca0a0c257408f8022094c04083a703f202941e88249013a020c1e581f708a6023c2f586650c9e19b412c81190256212c063850b07220d0424285130cd219d42328383095e2ff406e826f026e17ea047c081074e07e404180e9011e192432f81190906031a074c01104a602041d381f9014a0f4412485db0bca120c06380d1064a0c6c391823d031e2842063c081014a0824192873e811f029412d8081074e0f4404e8083079607dc229822d011e031c0fa828d03ae120c24085f90cde09d408884af02561194233850b0cce190c28983bf01d204da0ebc3d1013a020c1e581f708a608b404780c703ea0a34052825b01020e9c0fc864d0be611fc1de81130ca204ac257850b08b21194233856d0c9618fc1a080e9070a0dda063c08f01020e9c0638483090202f433740c781020e9c0fc864d08fe194405ec2890961023e052825b0022094c04083a703f20f44124809d01060f2c0fb8453045a110c06384970b3e16a42b685110256032c0fa828d017a19342e58111021e17e409f80d10016003c04740bd8022002c00781190226170c2fa8bf901ee037432583bb06820e141ba83ef1375029604083a707a20044124825303ee110c04e80c70106187c2e986190c2a097405e80a503f2183c08c848301b304ac2bc8496817b027404083a707a207dc1e780a997ca123412f86e0814b078405281f90c1d029630c85d30232120c24b88b7114a238c447859f046e0d0403280210a26185c06f8819019616fc07b85ef077a04da040c253013a031c041800b07960f3c15f83b9083e02a405286110c3e174c30780d9010216cc0eb8407017a186a0ebc1d704ca284412188ae84cb08fc11e88f083af0e7c0eb8251047a22fc18488d284a3277418489ec83af0c3418589d7047a22e206cc0c7013a029430f82530ba60974054860f0c220f3c1e5841f0016003c04a81f70886034423e84970b521444095859104cd03460688771047a1cfa068c243047e1cba052c0a9079e0f2c063809d083e002c0078253012a020c1dc82bf014a17ac32d864f010a03440be839f01b2090c128417d831e045e3a283070e91036608b872a81a3099c11440a58152099432382530bbe0784041809d03ee110c005800f018e02541e783cb083e0ee41c780d1014a10241988656817b075c21a40a5845204442fb80bd04ce03642db80a502fa1892133c23d0ed909961e783cb018e027420f800b001e094c04a808307720afc0f0840d04ce0e741cf83f70e761db411e826484cf07dc221840d03c2020c04e82530016003c0638095079e0f2c20f83b9071e02a406884a70272099c2ed80850eda0ccc0ee4267848608a2068c25b07a20f3c24780d1025e099c206849b0b52144409c82690bda1944042824684d3103412d84810bb60214095876d03ba01bc637413982721e4404285da84cf191c32e8481027206441284139848e06344b440d181a2177c323865d0bee1204088820881a3096c20682290936167c2d6851301a217b42e785db078209dc24084ad0956272c58c8a1081a30214123876d0eba1e4432486510be6034417183c104f21dac09c40a984be027404183d1079602a40fb426584521db43ae87810f0a0fbc0ee854b0efd094e1e8809d01060f2c0fb8453045a099a128c18f0ea9091e3c8823f0ed9)))) (q (q (q (ReplayFast.packedGroup 6 0x29402881378166013404e8081014a18f404181630016003c1d683a5017a08d4084860d012a06340a281370f1e30345c64145879e003c60c835904ba110c1b4849b0b52144442b40bd8c6e18f41e883cf0c5a124408c848311e102ce026809d07960f3c05983ad074a107c05e810987a20f3c0d940bd81020294026809d079e02cc1d286370c7a0f4431684910232120c3eb80bc816701340528083021207340a280b3033105160408633064a015e06880568213020405280518c660134028805781961702028c081014a020c02b862f045e043c02885b50676011431983d10796013404e84570c7a09743068b9b031a062431d80b7088a0e8c27440cd84c20662063c63707a20f3c316849104421e82052c04d013a020c04083d107960f3c06380a5082e10641d683a7064a0c640e6819908ae098424881b8814b002c040804d013a020c1e883cb001e0f3c05281c318320eb422a836d0462033404a8091030e07340ba80b9004a07a44bf816d0fb503360f480cc81a308bc005800f012a02440e6805102e903363b6818d04a22f3a063c08303aa013404e8177086a0a3c149822f07960f3c0f980c901a617241d683a5083e0e2403e80a680ab07a40f98a04809b020c02680c7019a0e942f283ad0102175c2f5825700aa07541e8800b0796003c1e7817702f210d41478215044608c41178045083e07fc2ec85e908aa16f40538499088e0e3404880b90b4a06b43ef84cf09fa175410d8109034608144c140cd83aa02042eb85e102ee08bc06685bc818f013404085d70016003c1d981a1012a174c0e5818d03f203442ed405583aa02ca026c0810bae020c1e8801107960f3c02685eb00aa105c20c83ad04920e9c18c8325039a115c2f085e50332112413084910bb606f4241823d1431015604085d7009a020c05283ad00aa0a54059c29302ed02961e883cb08ae070a02ac5e70bbe0cd404085d7009a17ac12b808307a2002c1e5800f079e070c221845708aa126c1d282310b4e0154248848d04fe2e9c14c80950ba6071c0c685d503761d7202ac1f902a1013604085d701060f44008800b0796003c1e783a9075e0ecc1aa82ff0bca178415f81cb009a1e840f4835f13f101361e5800b075e0ecc15f85e1010200441d485e5079e003c17f83d106aa175c0b184a50946106c2be8187039a06643d080910052051455a80b30bba145c02a84d90dd600d4026408381020f44008800b0796003c1e7808307520ebc1d9835505fe0afc04e85d70bc217442ef85e50396052410c85d304da07e42ed86a1049e05940b580a50342179c25d8147018e16c421081cf0516066c25186c4834309b4209819583a2066a063c335085d029611b8194813b068404e8291052a031c12283a9010218dc1d786330796002c1d982bf0c5a046405240c78752020431b83af0c660f2c00583b3057e00441e7800f05fe0f441aa81f90c5a1e8408c80c68343072c0fc81a10397127c25081c383d22eca0d0c3af07660f3c00783a905fe068425181b983d207cc06989f1143222cc1cc865e834307a40698a11115e059e1218648813b0f2c00583af07660afc0408011079e003c1d482ff07a20d543198637013a18b408c80a50f42031e1af884a814b127c25088ef06ca22fa04ec081075e18cc005801107a20ea41aa83b3001e098c0fc849f0942066c04a860d031a1e3c1b087848107020404e80c7074a0294041863d0bae17fc12e814302ca059c0dc81f9010218f425b83d1079e11f4246849904fe16ac29a81a1035e18820dcc29103ad020e05280c7074a0eb41e7809d0796020c0b2816702d605240dc841f0c3e174c3088143039609fc0e181d7852a09120e5c3d1079e12340fc41c384ae09fc21a81af0c36182c19a81a5085906e6005800f04c2029c04881cf03360f3c1e58433082d020e1e883cf03d2020c09b81b384c207e4370848c826f002c1e5800f079e107c04a876c810701f40c680830bf9029606383a5013a02041e883cf092202942ff86090ba218040d98606814b003c1d283cf07a212441d6808100160f2c052841f012a04dc0a4861f0ba6183c30c81b38232120c0f488b6826f18b4306818d048d02961d683a502ca059c09b800f079e0f442488c190102029431e85eb0c9e19b40f481f3023222a445b81c307260da445540a582ce05941d28081096e05440a1825d014a18b431b8119090612d445b85ab046e14d2052c4b702ce05940f481f3093616ac29a81a1032a02943114195847208ec45b4151801e0e941e78c190102175c2ed85e503d207cc24189f5116e28641ca836913fd04de1e783d109220204137828d014e01f409b84b702a2175c2ed85e504ae07a40f984830d862dc424d4151896e02040a1825d0a7e1684286849b096a04ac0f982430c5904de040863d0bd6193c336825503d2050c08c86b309a604aa088c27b048a190413e81510c4d03a600583cb063e0afa063c0e901020f441e5845703e618f406385d681d3027404081110bfe03a42e84111810205940b38111026e18f40698664826f050c04084b704ba126c2cf85ab0ada14d413781a1026e06540f481fd0c6618ac06585c101f2089407a8b0707de18d410785f101ba0efc1c2845906f106561e883cb08ae0f3c50681af014a072a09bc62101a6189a088c16702ca02041e883cb08ae) (ReplayFast.packedGroup 6 0x31e029804d07a200441aa839d03f2029432784490c91029e040800b00fe031c1e883cb08ae014c02680f5074e164c05786650bc2055c22380a70cc60a4c23d40f580fe031c03283b9060603d407b8319063e007c029804d03da245448988fb121e2c540218b31122103de0638053009a067430a819103da246207ac0530892034c2f540b38cda112432f407f87a202041e5845700a6013400583b5057e01fc48781ed125901fe1e8801107560d541e5800b076a0afc0408457009a02cc05786530cbe0c2403f80cb818e1d4203fc3cf001e0eac1da82ff009a0f44096807e818f014c02681ed0e8502ce1e7800f07560ed417f83d101020f2c22b809d80a6013404dc91303da251a045c3951115014e029804d01020f44008800b0796003c1e783b307520ebc15f82ff0c6e0d5431980af093e1c8a029c04d01020f44008800b0796022c22b863300a60ed41d582bf06aa02ba03fc6f50e45014e040808b0c660f441e58457009a002c04e81f900a6164c1ce80ae80a7022c04e81f908fa020400580110bae18cc1e883cb08ae18f4026863706aa0ee4057831f06420af40ce860d0196170402985f1022608243954053809a020407a80530c560854119863b088a0e1c04d890904062472029c04d0102043408780f700a618d42da834100fe1d2a04ec0810016022c31983d10796115c026862d013a164c057839d014b171405240af97c224941b28952814b248411e888e813b020431685d70c7a01341e883cf0c6e124408c8483111d022e026808107a20f3c1d283b1011618b40528491047a08fc447408b81020eb41d2863d07960f3c0458109083d022e04083b10bae0eb4318804d0016003c045860d012a1034042874e8117002c007819d04c2022a048c3d1079e1244391404d8102002c007804d080a0274057863d031e18340ce80b3075a0ec43188091080e073c21a863881670134202809d010202bc0c7860d033a0f4400883cb08ae18cc58580b30c620e9c12483b50636175c0638261033602f6148824481670134202809d010202bc0c7860d0c7a101c5b18638815f027402684050102002c1e5800f079e0ecc1d483af010618c417f82bf033a18340c9817c813b07a40268405013a02bc05983b3075e0edc041819d031e02da057c09d009a101404083d1079602bc1d983ad08ae18cc0c7860d033a0c6c19089d706ca27c2057c04d080a02040578083033a063c30640af810218c4026840500160f2c007863d080e103431c860d03a206740cd829304d609842eb8091014a0e942c98633009a1014040860d033a009406585c1021e02e4029862f054a25d40b687d4813b0274026840501020f4400883cb00e6063c306819d017a0c0c1d3824907660ed41d6808d0642029422b8633046a09842be818309ca066c2958523064e07142af857b015e188421181a30fb902f6202819d01020f4400583cb0c62020c183863d080e18e40e8819b04d6098405283a50b26115c31989e106c2124c4ec839d13c5029631685d70c7a0f441e786370922046424188b6813b0134202800b079602f404e80a5031e2f3c3b282bf06da07cc3b740a5880a064c1858bce813b02f4026840507a2002c00783cf0106051401281f306b20e941d880950122073c0cd8261092202741b6836907a20f3c2488147114e029445b4147826e278c05689fe813b027450c8137873204da041c00b001e0edc04a809104da020a0a2c0bd0796002c15f804d01020f44008845703e62784183865306be034c4fe85df07560d5205ec04d080a02041e8801107960c0c12483b3076a0eb422b81f1004a07cc4fe8983031e05b405b819d00fa023419089e106be02b42a185b9016a178205bc61501a6174a059c1f3009a101404083d100220f2c05983ad0492115c4fe89f1031e0c4c18d89e1033a15d2059c1f3009a101404083d100160f2c00783cf016e02f40488095039e066c13080b308ae0da43b383a513d212444fa88a9072e04de121864c816707cc1e5800f079e27c460c8adb01660bfc4f08a19073627f404e835f02cd02f604083d107960f3c1d883ab08ae2fcc4f840b783e60134202808107a20f2c00783cf016e115c1b6876713ae1da40c7830d179d02de026840500160f2c00783cf13e21dbc0c78c19179e0afc18689e08167003c1e78ad8814b01cc0c78307014a196c32a854d09062d1a052c02916ad022e0488083839e066a02bc97507d2277a028c08107a20f2c426404d81020f44008800b0796003c1e7804d07620ed41d583b708ae0afc1aa82ff00a2105c20f81d1030e1b1c03e808b00ae18cc31b8083014a0d7c5128395118502964fe83f511c1020e02683b501020ec41d583b707a20f2c22b83cf00a2107c20b81d10d8e01f404580570c6216d419b800b057e00441aa86330afa18f4222863b173617fc0b28169016e13a42b183650621015e0f983cf001e0bfc1e8801106aa020c04e805703d227f202bc39500ad02760f488b2810707a44f840578cda197c32a85bb04ae126c19b85a70aca0d7c1884051809a0f441d883cb01020edc22b81c3009a0ed41e7800f07560bfc1e883b100220d541e5800b057e02041db84570c6618dc028835f14fd01465158a21072a22fa026c0810106013404e80a5016604dc3198051039a06740cd8261017a0e9c02b40518102)) (q (ReplayFast.packedGroup 6 0x36c08c818283370f8c0ca4199807201ac5d184c3161e15bc27789f6832f0c0c2c14195808206244c641938a4e02ba0c4c3e9146905be0f5814d82de006c0a6404d80ca0132029c0c300a5060610b820c82fb0074347411f86c2047a074c07101d105ee033818081230dac04840a5888202920bcc06b163505de1ff854882eb0f5c404416d80520ab2063c43f018d02ee061884080b70b2c14f801500b601dc05d416980de1c92058c00d016104de09b818d031e1c720b3c23d16f102260128027011104b60f6812c82cb08040a44157805205b20a2c1450da904b60f4896a81ef04b407b81f30e8505460f48948829f0094485414980d60c020a3c39d166505160b487cc81cb076c1e140bd8872127407283d508a602f41168bd4817b0abc1d383fd07aa127420c80e517a6097c05e414387fa0f5421c814180160f4a05ec0bd086504f6015848682730ccc5a541378e3206443da412d83da03da095c0090575028e03480a2823f2dfc33b4117861e20d2089c027004a23f2088c3810fea12c4236405f80d6017a084c82b03da2072080c16902d61c4a07bc75103d21dba072c43907aa1aa2067c24100e20e64178855d0ac2141455f80e5024207740678c1281eb13dc07740e98286050408f40d980ee0c5c17f40d189961402066c003047e2d12065c29f15ed032600382b905e60b42063c00901830dec1ab40b980ee087a05bc077173902d6200842881671d6c1ef8762815f01ac64d407f8012003403f40ad815a218c1be8a46815b0dec1bf8854814f0f1c1ab40a587420d5204ec28902790256194806d17e102461ec843b1675022e1b3808d01160b3c04a82bf1676001c1e680908137080c587409586ce022c04682cf078a0f1c1aa800d01230bfc196408d85720adc00483c706a9022e1a78351078e2cd2042c2f905f60f1400382be81070a5421940818ae61f1a03fc3d70b2605ea03ecadb074a2f1a029c37d18320d42028c323057d01360c68021018100460148af3029d003e080813e801701f41e78051075e0f2c1d6801100fe107c005800f0762025460c8053009a177c2e9886112321d3c126836d010901f6040807d079e01441d783cb075a004403f841f00a601340418919010b07b44b24083802201fc1e7800f00a230641d68053009a0644308830b01350206028807d06da02041e78051075e0f2c1d6801100fe107c026807d024e221a040c01100fe0f3c007805118320eb402681910c220c34185892280fb0f3c02883af07960eb4008807f083e002c00783b1012a30641ac804d0e821d243a7807300fa1d1408b80810ea20da4205874a81030134005800f00a20eb41d8801100fe02543a181ed00a501f6005800f00a20eb41d8801100fe0254026836d0195004602883a500fa02040418137002201441d28577079e003c60c809c8107004402883a500fa15dc1e883cf075e1244029804d124207b44b84081802201441d2807d0aee014c026887b03da222a03fc3cf00a20ebc1d283d1036501f61e7800f00a230641d783a5009a0f442488091014a1932028c04d07a2004400583cb001e0f3c03e83b307520afc17f835500a202bc32f807f0c2a1c8c2508083033901fe03e83b3009a0f2c00582bf00220edc1e883a906aa014405786530bc2003c0c38085012a032a028c3d1002201f41d48355079e003c1d982ff0796002c15f83b7009a127c028808303f2067439185e50caa1864326808502fa08a4121813880fb014c026808107a20f2c22b807f00fa022c05b808d015e2c2c074819c811b014c008807f07a2013403e80d306aa0e740fc80a50bb5022e03e80a7010200441e883cb08ae01341e781870116259420f80e9049202ba045c0530102004403f83d10796115c02680a700fa034c0c888610ea2092458580ae80fb014c02683d101020f2c22b80a7123a004403f81e70cca178403e808b12ca064420687510ca60e9c124831b0cbe254c4a38393072a0362045c07d030e020400883d10796115c02680a7079e107c1d382490632197c4a9808b128d01f60468053010201fc1e883cb08ae013405385e101921724332891d03ce242430a80ad12ca126c20a85a90a2201f43a88127111501f62f0807d032e03440958605047a044432440ad8c2a023421280530102002c03f83d10796115c02680a70bc203242e480cf1212003c202819d032a05b458582930f7224b4087854301722e7a046c0530102004403f83d10796115c02680a70bc2033c332891d03ce242433080b30c2a031c2028407033a05b4329807d1616092418d808d125a254c4a385b9015a02d2063c04d07a202041e58457014e199433080b30c2a2474008805303ca079c35d86b912120f3c4b2849b082e0c642d583a704920c944a3865f00e6024411a80cd0a8e06dc0fe853481670f2c1e78187081210644b240a7809a031c03f805301ee02cc05383b906360244192808101ea0f441e58457161602bc33283cf0e46123413f8245052a098430a8435035e19843138409034a258a07bc08100fe03d402680c707a20f2c22b80a7161602bc0298665088e198c2f080f70c9202941cf81ed122a244c43d80cf09f22e6c0ad860481ef002c00780c7014e01fc1d38095010203d402683d10796115c58580af00a61994223866304c22e6c088860481eb014c02681ed11f5) (ReplayFast.packedGroup 6 0x11a4113846e82670ffc3d240f9805a2c041708213079600cc07c805a82570e04081411f8482077208cc1a7034a1f12076c0c315b9021604280ed0736022a042c085078a0f341b38b36821710fc5f7834f00660ac40954107965e298a07ac39d101903c6254813881df12a41208138811b0dac21d834e810b021418982cf06ce0e6c046408586260d9c1cd808481db0e6c17c40158016005206ec03d005e032a048c3d908760a8c1d983a90121036e12185a315d6162205fc36b0179012e2b0804a817728e41f1899481670b1c121823f114d029e11f8164814714bc291409381660fb41f4879280fb0a3c09f4079840608f40a4407780660dec053404380861ffc07681c1006e141c02187ff00da1c9c0f1802918ca068c0b381728087070401b850703c60f2c1e4803300ee00d406e8bbd017e0c240218c95007e1cf405d871f0e4e00a403e8c6480ef00dc283872703c600a401983cb07920f1c03b80dd177a02fc184806709962c542b0835906be1c7c1aa838f05dd01de1f78c950e4e00dc28381e3005201dc38f835f09f2319203bc0370a0e00cc05380bb06e21cf403b807118c901de078820102e500de01b806f18c900de39383c5038200dc05f80770ffe025c64a8043010e07a40b940778e4e06340ab81e2806f00dc06e803300ee1482015c02b019500de39381e3005200dc03c8077017e07040c683ea80f301e43ff80db192a028c39381e30052024c207871e812700dc01980bb014e319439e83710125036e01b80a30aa6155439381e3005200cc1e383c505b6036c0be4079806e028c2a985550e4e078c0148033078e0f1404b8079192a0b6c5c280db855a0c0c1ac82fd064e0b341b8835306be1c7a051c3c501b61ffc04b80a31929036e06d80ed8076070206dc72703c600a406d40dd8e2a0f5438840db97b6319205fcc5b0f11028e1f781c0806f0f1401880370ffe025c64a407d86be0e545d2404f8982132c2ad804b8aa62dba024c10d051e0a4c122404587aa115c20f8359180501060d380af0146149201ec0330012003418b8adb007a2acc580832b017d00f60198bd905ea01f2019c19507b2012408f803d12ba22144ad89170066036c4a04033832a0f64024803d12ba00cc412891703da030c4a6836103ee010444283d7023e10c41ca858315d2132420382b50d5500f602488da8067012463c811f007a037402481950396245c06280330dca084c1bd83df123d00ce0ca83d7086200f40248917008200cc213891a80670374022810b0032041c019803d00920f1c02580f5013a1a2403784bf09ea03b407781fb06e21184237891e809703740228195023e03140858107003200cc01e80490d6a245c35b8041026204cc3d58c53122601bc60980050ac2135c08c82d705660ad4027804b0d0a1a1c0b8833706160d8c2754119832a0b4c168834d06960c9c5bb808c81eb03740228107021619ea049c13100d2041c07a8b2c807b00f40498118823f00f408cc0491881024e04983dd01260374024819507b225740f681f7110a04644a0811f02760cbc3d9813106521a6a08fc1950092221406e80930232250403883d912ba07b402083f518aa064429b874d161206f43734119832a012444283d912ba036e629819b0f65024e024895b12b206541ec804912d60f5c21880dd00820f1c413895103ee0dec169821303da0acc15a86e902160d3c08383a90cfe1a042038682808306541eb8049008231f449340498092024c01e89e707ba0124049803d13c90156012821306e20732024c049012622b4024809317d5012606d818f009201bc049819507b201543838701023e19dc01286ff0a32030c29386d90306150436f405580aa006c06d806f012606541ec811f140a2c1428e84c7006a260a02ac01b01b6063c037819507b20464019885900aa2a9a08cc01b01b6024c0ca83d90e4207cc61380350232030c4bd4119812620ba06dc04900de073c049819507b20f5c5008a0d03861f6c381814d18a614744f68ad1034206b43bb4049832a084c04983d700920ce40ca82130092073c04987e1032a084c024809318a6163c0ca83d705c210c40c7821301260f6400480db140a284c2138ae913fa030c1a581bd05720674346876e81b7065417082d1064e063c0378009004a07cc33b851d0a3213c42af852705e20bb40c181190606165406d41cf812606541eb8c81039e00940348093031e047c33b851d0a32149c0bc8c8f1559073e04981cb832a0f641a141c7839600fc0e341cb83961e5c01a86ce839700ec01c81ca839b0d840f98b27039a159c0b184ed16da14f20e6cb8d15722c9a0dec19505c21342049c1bd07c6024a0e5c0310dad071e01c80330da507161708ae8812706f40e280931016239a0e2c19507b207144e0819507b20fa454741c5832a0f641f18c22812706541ec83d7012607144e4409381260f8c0de4093832a0f5c4de819507ae23940498a88838b06541ec83d707c62a2a066c18f019a30220dec19507ae0c740de81e9004a1a2c44d41bd87ba07a4012868b113d06ee0b580250f5106e62b88536836f07a42c3828083670fa447e419b98aa08f40c9c1930a6506560cd8041032a0f744c84093969e024c62a41af87d21f020d6c14d159214720d0c3950e71047e1b081f3004a01bc0c78677023e147428c84f10a4e))) (q (q (ReplayFast.packedGroup 6 0x3c02c804280030014021801d102202f45c88001004e319a000c1a30006000411e81b503f603b4097867909cd02f64088112803b010c0078005172201b4067801d00f224bc00d870a803b00a400e80790dd901b6378806c8087010c05e800502b61e5401480c10f3102f60ad80bd01830b84173832f05a102f60218b91017a03043d540bd8086001401487ef073202f20adc043000a006401286d082a7054c00c86dc82a70f7c36d4137826e0f7c00c8708826f006438040cf804e006437d4043800a010c01286a4811b0fb41f84043811a033c02140bf89ba2602046c0cf017e023400240cf804a0012046c003172204c4120839900b61314102832912d901b65ac88fc80b704c41208399168100166318153019e04dc002837b011a059445e83e300da00ec02d815a826f318c0678005026e054e6108004826f10fc0be88bd07c601b41f48731050e2a3a067c345000902563e98039107d01661be81c8809f2a841554005812a03ac002808b02ae1f0407881290f950016481809501d62e440678071000a013c0458974809f1104027897f01e2055a002c09501d62e44067815d0a5601c414e8153000a050c439810b00b220da067c10b06f600e40678157043a03c441b400587ba00140ae85370a3a0dec220813703d62c5c0b78aab03f6058c2358bfb132214f437b41378116264a002c005026e308a0a9c0710216110414e88350072301c4e080910286263402789bc801f030c408800e81d70d1c07540cf8072071c1098830812b054c04a87bf0fa610fc0be879706f60b545c88327019d02560a98095087e05f41bd82d5064e057c01c830e82bf01b417383dd0d5a2aea0a9c347012901664e380590f95052e0188170826f07cc16c413387b2070a088c315026503c6019854481df01bc0b34095812a0b9c06fc37d01dd025606f884514121f645018095073222b206fc0f106f6037c5c8856b04821fec61940f185ce03be19782d481bf2a541f28a9281831ef43dd87b704820e6407840bf8e5a25ca05ec7d50fd61fb40778798809f04a402740b78f3a2752051c3e513a9010e33e891e807f00941f780a3005a0f8c05b8a5b0882318c5208043007e216c06180c11722298c58c8a66808702dc1f1802d1482028c52d844118c602f406180c102d2010a05ecc6307c600b405b81e910b608045c8816916a2076205bc3ef0222037c1f18c63014601f45c8815f016e030c0af81e90d16042c15080350e1a294c527819d017a02fc3be835902a6286a05bca4914ee0a740f4868b016d037e03983e318c6037c1508111007e07a45c8815f0d1621b40a188688223318c5c881e900e631b206fc3e318c6028c06f8864816f050c53940a387c602dc08880a311ce00cc0048395026e07a411e8c2503ba0d6429b87a7057d04de009802503d2057c2bf8c25146e05cc51940b787de028c08883e30026276c4568033001204dc01a89e5016e1c0209bc02501ad028e1f18025026e01f40168afb0336028c5614137826e01f41f783e3029504de1f1818918c604dc088417f80e22e420a5c0170052052c0d68a1a82a701cc184818d02a505ee0128aba809b0194026413783d2065409b417982aa04da0a9cb1516fa054c2a940a380ce028c026c4c70a3a01320b5c48d054e12420a9c51f099a054a0afcc0703d60652008c2d70021056e06f885082b30f8c561415582c2056c382404d809a055459c40a382be056c051817a826f0d7c0f4805b05d6147429b82a880fb01f45c8410f8536068203ecc63004a0324610400f86fa003c409807d021d037e0f480de819301a401d80c8822300b463a40438376010c53340f987c60fb450340b7960202dc58e40d789f20d6415f83031579032611e8598816f0d640cb409b887a060a02fc3e3143d016e0f48158805b00b407e4049808a02da016c02d1925011601980d6808707a404d402d87de00b201bc3e3031100b605c8bdd108e00dc01480210036010c0168372806f2f744238037008a00d401d84bc808b2f74423806f098e14ac1f483e30f922c440c6878a806f2f74423802d006e00ec610402d88020a7c05a819105c200b41e3803305a2005402d82f305ee03245fd80f9075e1234248827f00920444153403797ba211c01b804387c604da01bc1cb17ba211c03784c70a562f5c2a9856f033e00dc60781a307c61e340c68178806f2f744238401053e10e40a08037008a05ac02186990ff900de0d1805f07c600da0a5c02900421dd209bc775039a1f9a022c02900de131c2658aab0a3a154c0f0814b030e04dc24e804482f305e45b5817e839b00842b441cb87d20f8c5288a750742035c0198bef07da2a420e1c36b163907061978bc0834300b400a410b888205f206ec3d90341022e1bd82d5073a042c045400b8016037205ac00b0169032e00580ca80b7002c02d413d801604f20dec00b101d06b60058486834b002c16541a180162bfa06bc00b01ad06760058bbc8337002c296419582b60584618415980522aac0ac8b0e832300b417082ba81230244046418380161fda0b2c37d02c905f61be8b8f018620b20b9c359017905c611f806b0d91023604683a7052d02461bd836b0121059621d80c3105a2a720abc43f018100ae005802a829b08fc348414984060804431413f83d21a4207fc3ed11f1003e00780fe8273) (ReplayFast.packedGroup 6 0x1f1c16e879a80a700a400087fb0965013e01480010ff203244dd404b83f604bc0148071026a027c5728bab009e0dc4231835b060a040c35780e48093000400687a300ae0124038804b12621eb447e8241008a207c029892f04961a7c193853908e62eac06a81dc80a709042a58ac48097012434f8539008602ea024c071000228c449287e513b2262c01d83ed145e0114427824b064e05ea022c0710402016a011c3db1049003645e803f017e0114011800d01ce00fc08b832f0495011601f803880470004082803f003b00044d9400d801a005e1a48732801b00fc075400380020b2400083e5037d000600080c302ae0d1400080c302ae03aa000c00506f600043588b21000a0dec21f800d002e0a1400180910391005e1bd808b03910036002843f053a000403b814106f61ac400682850806005c001c139000611ea00bc43f08ee0da4251834f08ae0e9c0fa8bd501061072006c005087e0a7403b814106f6143c09c848b013a000400280c702ae00345e0837b01ea0ec41d68be900e6143c1ce843f053a01dc0a083fd003a0c9c3588b9103ee022408d80f7002e00fc0118c3b0211008e2c2824d05d9005e1bd8b910a1e10fc14e807702820ff40ab800d003a00644ba897f002e23ea003c023000d00e64c883dd13190076087803306ce2c7200cc1e90039005e013806f00020a7418381290096063c0ce84e115aa1d5a002c005068a0d1c4df401587fe025a003c30915620bba002c3e907ca1a9a001c28f096100060018015000e00040e08a6d00020012003c003000e00561898084801f0f8c351400780020f9402240038006031c00a87e1002a000c0008007001e27bc00c8848801f003c00380150006031c00c80e0800f005400180c70356000c007801507d200240038b9d018e261c01c801700d6069c03d40158006031c4008015000601240298059018e00642264059800600540248053003220e2029c00101be217a024c0150006031c0048007002e01245ce805307da2a6c3cf88f280a700540018053018e273a029c003002e1be40018009000e01245ce801507be2a4a024c003018e00540008a6d008b0f7c531401587d2005200cc00702fa0f341cd8052802b000c1f280c70d4d003e00180c700020f94002c3dd14cd000e19f80050032000c00789df13020054556815701f1005614e8015006604a450583ed07fe026450a4015942e1f7445883ed142a2fbc1c781a301b5003e001859d00062f7c0018019000a0fa40078975002a20bc06181570b01005614e8015006604a44bf83ff07ca02644c240158052224401c806909860f94282898517de0e3c402400f87d2261a001c019000a003c00a896f120e000c41480c302ae0e2a001c7b700061e7c4444015983a04541f481b3053a011401980c3025221e440d890501420052022c15709fd003e00c8005001e01143f880c3067e153c02c802900fa00ec053804900b901f644f807d107101664c888c110a600943cf4045808a1f340ab8c14808b011402c80290ed6227c06584d50ebd024e0f483f480b323044c8815700f228f2022c9d111ea055c03c8a9a801f00640498033001e06bc09483e9053a1f2c1ff83e501321f42007c09301860014022809507d2030c0078059100d02861ff8099887e050204ac3e9112620c4089807d80d2090401c813e808b030c03e802907d2025402288a48127024c0ab83e91835024e00c80990142032c0ab800f07d2024c1f2818b0f0620f40b289d2801f00a401c800e8143001405980af164a14a204cc00500fa00a40ab809901fe229204cc1a701de00ec051407d87d2265203dc33d04862de202cc1e90482064c0ee4015807201a40988241004e162c00a811d071e259c0938bed0ea501260f4806904821a42022c23d0e35006600280010032030c5c88bcd058a1fcc63b803900d200942618abf06de010e1208bb6803300040ab82de802b00e426d400f847e1c6a002c005008a001422083a1080202945f783af02d50016002800100320054061800f1721005614e8015000a01ea00cc2c30ee6008449140058002012400280c317220164007c0190fe6003c1bd80f105aa1f3c021400f80021fcc061800f0033208401f8832801f00040618b9100b201a409d803909822b8c0008b91001e04c401c82c1003201a40d88211020e0464215869301420c9c071809908f204341ce80f50d2a0a3c149822b08be09141d8811b02a227ca02cc113007e009c4914043944604a4535400582ae1104002839d171d001600080490fe600140248b910002010c0078371028d010e410807d106500661b8800f015a210c03c8832801f03cc00789af040a25e2002c157088220ec0008049000a084400c803f128a244c410814902762e440d881a8803323fc0148988801f00fc1f68948800b1f8c01487ae80030b9c0e080050002010c09b4001800a0004007801902a6010e060800080831bdc1ee86f280330104002802500321b8a020c001001e0844002813303ee04ec5c88041040208140a74041900204c434b804107d204b2020c025003b07b44844001800a009c0008c670009000e013892a800300140008b910216009c00e800310010076012881e800708f40018205008200944954003804a24ba000c00105ce0702000c043000620440008005004e00943d640038086)) (q (ReplayFast.packedGroup 5 0xcc2988143016a2c8402e8903006b019418e403380ba001411f8061005e0ffc590807300360e4c48181b9176d00be18e8bf7120500ae5a1818480472c8414e81431722137c139401f805222f200dc05713650006000802a80271dac63140098336000602b877b000200240618c910002002406189b28013002400d80be8013006c481801b0026007c004807f009e024c5c84009803e006c009805d000200cc0048b211722001412586cb064e2f142ae8acf17160d6415f831f009e1ca200fc01b00260174000803d16422e44002824b064e2f142ae8acf17160d64017800a8037318c02e8001003600240098037117a01fc01e83e307d2321c3e4878b02aa007a00dc01300ba000c0118b21172202ac00d86fc8047008c0bf8b2080470174001802318ee21741f1803f0e1e29a401a824100c5008e02e80030026014c45e8b910d3e14e400d83e300861c5a00dc0330012006c0114001818a0004024804680cb318c03288731721019617380030a46145403286ef160a25f2032cc990a4501765ee805c80af000402b805c809f063c054401f803e013a031c025027d014e01f80fc80170174029831d00c6002c0068b9110e61b2c59040638de2317c5c84053800600ac005805280c30a7406e405d80ba267c1f089be80bb140c1f3899a80a7014c00b405b80ce10da009c013002d016602b8074806f069401b80fb0d61015e0008bdc805700ac001405380021222028c2e7000501160bb83af0089013e0f4806118e5008611f8020809b01ac0a6402f805e0f5c028404b8062021a024c3e707c221aa022c111102a05d201dc23f03d200860328020806f0cac01b800b016100e61b08c48806f064401981bc804700d406b4021831a2d1200ec0210099001e1af8c3e80072e44003800318e9001e6388003801a0714631800d0006005c0008063027a007457482d7072a001c0ac401d95d20b5c1ca8007011d005e01b8038801b0004648801c8007318c024800d00e200040318003072a039c00b803b04821a7c28485390246077c09781fb0256008c000806300e20e542848123025e07ec09580e70052132c0b0811680770e540388045121a1ef401d8bc3167e15ba022c0e7005201c434f84cb008a00ec1f18802808b20fc092824a802f00340248003008a005c40080290482039c1ca800100c601c41608ae90d3e0b5c284853917b603a4091804b03bd0116006808d016d000e038800100061c8c48087b112ae011401d882300f225541258327004e2aea001c0710006013c1cc824100a6092c2cd832705ae2e1c2ac855d155e141455f816d0242034c08f4053848200a4038800100a6) (q (ReplayFast.packedGroup 4 0x600083f91179000602b83e900b200b4542810517ee00ec11f802914fa1e1c0db8013002a00040a2400580060fa4002800700be00b44958a3f02aa00940f4801d17ee01343bc8a3b03a61faa003c00307c60fa4590802d008a03f40078bf71511001600180fd007e01441f4800f020206dc1208b908007002400b8057000a009c001853100ba08fc0058b21002a1f24481806b176e07a429b802b000e0202005c0030a62017403983f300190016001802f0a61000e02e801900360024002800300da008c590801100b62eec482800b0eb9006600480168023006c004835f002d001600d8009002e0d7c02e88470f92002400b829d003e240c00c81e904e606640a18117000a0c742cd818f00210066035802703da03440cc8031000e104429b858d09e62c340ee844b00721174138838d0301002602b87c3006609cc004899903da0d8400c8b2100420e3c44a8c0118aa14c429b840109e22b1c06c87588043015c3e18009133200cc139836103da2b2c11e88948033015c3e18009133200cc139836103da309444a4009806e000c4818b21000a00cc00c8273008200d404d85310042052c04780090f9100de01982731206006c01e803700aa010201ec0330032240c2988045019a0c7201bc0330032240c42380b90f92012c04740338536) (ReplayFast.packedGroup 0 0x18c6017400180fd0006001400081790019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18372 : (runProg 6 (evenMask 217) (s18372,get4 s18372 0) p18372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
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
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h74 h77 h82 h83 h85 h89 h110 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s18372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7161 u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1374,(R (R Z7718 u89 89) u116 116),Z1374,Z1374⟩,(R u113 Z2724 113),Z4270⟩,⟨⟨Z262,(R (R Z7403 u77 77) u82 82),Z262,Z262⟩,⟨(R u96 Z1603 96),Z7826,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z3109,Z4987⟩,⟨⟨(R Z562 u67 67),(R (R Z7494 u82 82) u83 83),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1923,Z3439,(R (R Z6833 u89 89) u116 116)⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R (R Z7584 u83 83) u89 89) u119 119),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2235,Z3823,Z7011⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7312 u82 82),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1440 96),Z7743,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2786,Z4370⟩,⟨⟨Z321,(R (R Z7420 u77 77) u83 83),Z321,Z321⟩,(R u113 (R u65 Z1705 65) 113),(R u110 Z3192 110),Z5368⟩,⟨⟨(R Z643 u9 9),(R (R Z7521 u82 82) u89 89),(R Z643 u9 9),(R Z643 u9 9)⟩,(R u110 Z1968 110),Z3515,(R Z6921 u89 89)⟩,⟨⟨(R u21 Z1159 21),(R Z7602 u83 83),(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2338,Z3874,(R (R Z7068 u77 77) u82 82)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z7343 u89 89),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1485,(R Z7770 u116 116),Z1485,Z1485⟩,(R u113 Z2936 113),Z4486⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z7449 u77 77) u119 119),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1765,Z3321,(R Z6521 u89 89)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7540 u82 82) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2084,Z3616,(R (R Z6946 u82 82) u83 83)⟩,⟨⟨(R u32 Z1219 32),(R (R Z7620 u83 83) u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2411 48),Z4070,(R Z7097 u83 83)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7374,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1547 96),(R Z7803 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z3018,Z4658⟩,⟨⟨Z520,(R Z7471 u77 77),Z520,Z520⟩,Z1848,Z3380,(R Z6784 u77 77)⟩,⟨⟨(R u51 Z956 51),(R (R Z7556 u82 82) u116 116),(R u51 Z956 51),(R u51 Z956 51)⟩,(R u10 Z2146 10),Z3670,(R Z6968 u83 83)⟩,⟨⟨Z1307,(R Z7694 u89 89),Z1307,Z1307⟩,(R u51 (R u49 Z2578 49) 51),Z4162,(R Z7126 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7296 u77 77) u89 89),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1380,(R (R Z7722 u89 89) u116 116),Z1380,Z1380⟩,Z2749,Z4306⟩,⟨⟨Z272,(R (R (R Z7407 u77 77) u82 82) u119 119),Z272,Z272⟩,⟨(R u96 Z1608 96),(R (R Z7833 u116 116) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z3131 u53 53) u57 57),Z5053⟩,⟨⟨Z590,(R (R Z7498 u82 82) u83 83),Z590,Z590⟩,Z1931,Z3449,(R Z6837 u89 89)⟩,⟨⟨(R u21 Z1096 21),(R Z7589 u83 83),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u48 Z2259 48),Z3842,(R Z7022 u116 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7316 u82 82) u119 119),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1450 96),(R Z7748 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2853,Z4402⟩,⟨⟨Z336,(R (R Z7436 u77 77) u89 89),Z336,Z336⟩,(R Z1734 u33 33),Z3222,Z5603⟩,⟨⟨(R u10 Z677 10),(R Z7526 u82 82),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1993,Z3522,Z6929⟩,⟨⟨Z1167,(R Z7607 u83 83),Z1167,Z1167⟩,(R u112 (R u110 Z2377 110) 112),Z3878,(R Z7081 u77 77)⟩⟩,⟨⟨⟨Z150,(R (R Z7349 u89 89) u119 119),Z150,Z150⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z7776 u116 116),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,Z2965,Z4526⟩,⟨⟨(R u10 Z471 10),(R (R Z7455 u77 77) u116 116),(R u10 Z471 10),(R u10 Z471 10)⟩,(R u51 Z1775 51),Z3326,Z6641⟩,⟨⟨Z894,(R Z7544 u82 82),Z894,Z894⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3620,(R Z6951 u82 82)⟩,⟨⟨(R u96 Z1235 96),(R Z7624 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u113 Z2509 113),Z4094,(R (R Z7101 u83 83) u116 116)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z7383 u116 116),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1558 96),(R Z7807 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z3046 u115 115),Z4686⟩,⟨⟨Z531,(R (R Z7476 u77 77) u116 116),Z531,Z531⟩,Z1873,Z3393,(R (R Z6802 u82 82) u119 119)⟩,⟨⟨Z992,(R Z7560 u82 82),Z992,Z992⟩,(R u110 Z2168 110),Z3701,(R Z6984 u89 89)⟩,⟨⟨(R u10 Z1315 10),(R Z7705 u89 89),(R u10 Z1315 10),(R u10 Z1315 10)⟩,(R u51 (R u49 Z2588 49) 51),Z4178,Z7132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7302 u77 77),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7726 u89 89),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R (R Z2757 u50 50) u53 53),Z4334⟩,⟨⟨Z295,(R (R (R Z7412 u77 77) u83 83) u89 89),Z295,Z295⟩,⟨(R u96 Z1645 96),(R (R Z7838 u116 116) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3156,Z5122⟩,⟨⟨Z621,(R (R Z7513 u82 82) u89 89),Z621,Z621⟩,(R Z1950 u46 46),Z3456,(R Z6869 u116 116)⟩,⟨⟨(R u21 Z1105 21),(R (R Z7593 u83 83) u119 119),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2307,Z3859,Z7030⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7322 u83 83),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1457 96),Z7753,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R (R (R Z2887 u104 104) u116 116) u119 119) u128 128),Z4434⟩,⟨⟨(R Z352 u67 67),(R (R (R Z7440 u77 77) u89 89) u119 119),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1749,(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R Z6299 u77 77) u83 83)⟩,⟨⟨Z735,(R Z7530 u82 82),Z735,Z735⟩,(R (R (R Z2028 u104 104) u111 111) u119 119),Z3553,(R Z6936 u77 77)⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z7611 u83 83),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,(R u112 (R u110 Z2387 110) 112),Z3978,(R Z7088 u82 82)⟩⟩,⟨⟨⟨Z184,(R Z7356 u116 116),Z184,Z184⟩,⟨(R u32 Z1521 32),(R (R Z7783 u116 116) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2988,Z4550⟩,⟨⟨(R u10 Z477 10),(R (R Z7462 u77 77) u116 116),(R u10 Z477 10),(R u10 Z477 10)⟩,(R (R Z1814 u67 67) u115 115),Z3335,(R Z6734 u82 82)⟩,⟨⟨Z941,(R (R Z7548 u82 82) u119 119),Z941,Z941⟩,Z2131,Z3639,(R Z6956 u82 82)⟩,⟨⟨(R u96 Z1242 96),(R (R Z7629 u83 83) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u113 Z2519 113),Z4126,(R Z7105 u83 83)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z7388 u119 119),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1573 32),Z7816,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z3075,Z4714⟩,⟨⟨(R Z536 u9 9),(R Z7482 u77 77),(R Z536 u9 9),(R Z536 u9 9)⟩,(R (R Z1897 u33 33) u53 53),Z3418,(R Z6808 u83 83)⟩,⟨⟨Z1008,(R Z7565 u82 82),Z1008,Z1008⟩,Z2189,Z3716,(R Z6991 u89 89)⟩,⟨⟨(R u10 Z1324 10),(R Z7709 u89 89),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u51 Z2634 51),Z4202,(R Z7141 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z7306 u77 77),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u32 Z1424 32),(R Z7731 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2782,Z4350⟩,⟨⟨Z308,(R (R Z7416 u77 77) u83 83),Z308,Z308⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7850 u119 119),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R Z3182 u46 46),Z5236⟩,⟨⟨Z628,(R (R Z7517 u82 82) u89 89),Z628,Z628⟩,(R u110 Z1958 110),Z3491,(R Z6887 u82 82)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7598 u83 83),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2315,Z3868,Z7058⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7328 u83 83) u119 119),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1480 21),(R Z7758 u116 116),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u113 Z2924 113),Z4454⟩,⟨⟨Z380,(R Z7445 u77 77),Z380,Z380⟩,Z1760,(R u48 (R u32 Z3283 32) 48),(R Z6389 u82 82)⟩,⟨⟨Z749,(R Z7534 u82 82),Z749,Z749⟩,(R u48 Z2047 48),Z3561,(R (R Z6940 u77 77) u116 116)⟩,⟨⟨(R u32 Z1206 32),(R Z7615 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u110 Z2399 110),Z4022,(R Z7092 u82 82)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z7366 u119 119),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1533 32),(R Z7793 u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2999,Z4610⟩,⟨⟨(R u10 (R Z483 u9 9) 10),(R Z7467 u77 77),(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,Z1821,Z3352,(R Z6768 u89 89)⟩,⟨⟨(R u51 Z945 51),(R (R Z7552 u82 82) u116 116),(R u51 Z945 51),(R u51 Z945 51)⟩,Z2136,Z3661,(R Z6962 u83 83)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z7690 u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u113 Z2556 113),Z4142,(R (R Z7122 u89 89) u116 116)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z7398 u77 77) u82 82) u83 83),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1582 32),(R Z7821 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R (R Z3103 u108 108) u116 116) u128 128),Z4929⟩,⟨⟨Z548,(R Z7488 u77 77),Z548,Z548⟩,Z1918,Z3432,(R Z6815 u83 83)⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R Z7580 u83 83) u89 89),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,Z2214,Z3763,(R Z6997 u119 119)⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z7713 u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,Z2647,Z4234,Z7157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7162 u116 116),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1375,(R (R (R Z7719 u89 89) u116 116) u119 119),Z1375,Z1375⟩,(R (R Z2731 u85 85) u119 119),Z4278⟩,⟨⟨Z265,(R (R Z7404 u77 77) u82 82),Z265,Z265⟩,⟨(R u96 Z1604 96),(R Z7828 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z3115,Z4989⟩,⟨⟨(R Z564 u67 67),(R (R (R Z7495 u82 82) u83 83) u116 116),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1924,Z3445,(R Z6834 u89 89)⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R Z7585 u83 83) u89 89),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,(R (R Z2238 u108 108) u111 111),Z3829,(R Z7016 u116 116)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7313 u82 82),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1444 96),(R Z7744 u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2797,Z4378⟩,⟨⟨Z326,(R (R Z7421 u77 77) u83 83),Z326,Z326⟩,Z1712,(R u110 Z3201 110),Z5537⟩,⟨⟨(R Z644 u9 9),(R Z7523 u82 82),(R Z644 u9 9),(R Z644 u9 9)⟩,Z1969,Z3517,Z6922⟩,⟨⟨(R u21 Z1160 21),(R Z7603 u83 83),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R (R Z2347 u77 77) u111 111),Z3875,(R (R Z7071 u77 77) u89 89)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7345 u89 89),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1486 21),Z7771,(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z2946,Z4494⟩,⟨⟨(R u65 Z447 65),(R Z7450 u77 77),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u51 Z1771 51),Z3323,(R Z6529 u89 89)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7541 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2105 u9 9) u33 33),Z3617,(R (R Z6948 u82 82) u89 89)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7621 u83 83) u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 (R Z2471 u46 46) 48),Z4078,(R Z7098 u83 83)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z7375,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1549 96),(R (R Z7804 u116 116) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u51 Z3019 51),Z4662⟩,⟨⟨Z522,(R Z7473 u77 77),Z522,Z522⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),Z3384,(R (R Z6793 u82 82) u83 83)⟩,⟨⟨Z989,(R (R Z7557 u82 82) u119 119),Z989,Z989⟩,(R u10 Z2152 10),Z3672,(R Z6969 u83 83)⟩,⟨⟨Z1309,(R Z7696 u89 89),Z1309,Z1309⟩,(R u51 (R u49 Z2579 49) 51),Z4166,Z7129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7297 u77 77),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1381,(R (R Z7723 u89 89) u119 119),Z1381,Z1381⟩,Z2750,Z4314⟩,⟨⟨Z287,(R (R Z7408 u77 77) u82 82),Z287,Z287⟩,⟨(R u32 Z1642 32),(R Z7834 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3146,Z5060⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z7499 u82 82) u83 83),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,Z1934,Z3451,Z6846⟩,⟨⟨(R u21 Z1099 21),(R Z7590 u83 83),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u48 Z2260 48),Z3847,(R (R Z7023 u116 116) u119 119)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7317 u82 82),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1451 96),Z7749,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2864,Z4422⟩,⟨⟨(R Z347 u67 67),(R (R Z7437 u77 77) u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,(R (R Z1735 u33 33) u50 50),Z3234,Z5634⟩,⟨⟨(R Z695 u46 46),(R (R Z7527 u82 82) u119 119),(R Z695 u46 46),(R Z695 u46 46)⟩,Z2016,Z3524,(R (R Z6932 u77 77) u82 82)⟩,⟨⟨Z1173,(R (R Z7608 u83 83) u119 119),Z1173,Z1173⟩,(R u112 (R u110 Z2378 110) 112),Z3879,(R (R Z7084 u82 82) u89 89)⟩⟩,⟨⟨⟨Z163,(R Z7350 u89 89),Z163,Z163⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z7777,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R (R Z2970 u50 50) u57 57),Z4530⟩,⟨⟨(R u10 Z472 10),(R (R Z7457 u77 77) u119 119),(R u10 Z472 10),(R u10 Z472 10)⟩,(R u51 Z1785 51),Z3327,(R Z6720 u89 89)⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z7545 u82 82),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2113,Z3632,(R Z6952 u82 82)⟩,⟨⟨(R u96 Z1236 96),(R Z7626 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u113 Z2510 113),Z4102,(R Z7102 u83 83)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R Z7384 u116 116) u119 119),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1559 96),(R Z7808 u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z3049 u115 115),Z4698⟩,⟨⟨Z532,(R (R Z7478 u77 77) u116 116),Z532,Z532⟩,Z1880,Z3395,(R Z6803 u82 82)⟩,⟨⟨Z993,(R (R Z7561 u82 82) u119 119),Z993,Z993⟩,Z2170,Z3703,(R Z6985 u89 89)⟩,⟨⟨Z1316,(R (R Z7706 u89 89) u116 116),Z1316,Z1316⟩,(R u51 (R u49 Z2589 49) 51),Z4182,(R Z7133 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7303 u77 77) u119 119),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z7727 u89 89) u119 119),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,Z2775,Z4338⟩,⟨⟨Z296,(R (R Z7413 u77 77) u83 83),Z296,Z296⟩,⟨(R u96 Z1648 96),(R (R Z7839 u116 116) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3163,Z5223⟩,⟨⟨Z622,(R (R Z7514 u82 82) u89 89),Z622,Z622⟩,(R u110 Z1955 110),Z3460,(R (R Z6870 u116 116) u119 119)⟩,⟨⟨Z1114,(R Z7594 u83 83),Z1114,Z1114⟩,Z2312,Z3860,(R Z7032 u119 119)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z7324 u83 83),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1458 96),(R Z7754 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R (R (R (R Z2891 u104 104) u116 116) u119 119) u128 128),Z4442⟩,⟨⟨Z353,(R (R Z7441 u77 77) u89 89),Z353,Z353⟩,Z1750,(R (R (R Z3262 u111 111) u119 119) u128 128),(R (R Z6307 u77 77) u89 89)⟩,⟨⟨Z737,(R Z7531 u82 82),Z737,Z737⟩,(R u48 Z2041 48),Z3557,(R Z6937 u77 77)⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R (R Z7612 u83 83) u116 116),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,(R u112 (R u110 Z2388 110) 112),Z3990,(R (R Z7089 u82 82) u116 116)⟩⟩,⟨⟨⟨Z185,(R Z7358 u119 119),Z185,Z185⟩,⟨(R u32 Z1522 32),(R Z7784 u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2993,Z4594⟩,⟨⟨(R u10 Z478 10),(R Z7463 u77 77),(R u10 Z478 10),(R u10 Z478 10)⟩,(R (R Z1815 u67 67) u115 115),Z3337,(R Z6735 u83 83)⟩,⟨⟨Z942,(R Z7549 u82 82),Z942,Z942⟩,Z2133,Z3641,(R Z6957 u82 82)⟩,⟨⟨(R u96 Z1244 96),(R Z7630 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R (R u113 Z2521 113) u115 115),Z4130,(R Z7106 u83 83)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z7389,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1574 32),(R Z7818 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z3077,Z4722⟩,⟨⟨(R Z538 u9 9),(R (R Z7484 u77 77) u119 119),(R Z538 u9 9),(R Z538 u9 9)⟩,Z1901,Z3420,(R (R Z6812 u83 83) u116 116)⟩,⟨⟨Z1014,(R Z7566 u82 82),Z1014,Z1014⟩,Z2205,Z3756,Z6993⟩,⟨⟨(R u10 Z1327 10),(R Z7710 u89 89),(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R u51 Z2636 51),Z4210,(R Z7146 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7307 u82 82) u83 83),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1426 32),(R Z7735 u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2783,Z4354⟩,⟨⟨Z309,(R (R (R Z7417 u77 77) u83 83) u116 116),Z309,Z309⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7851 u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z3184 u46 46),Z5239⟩,⟨⟨Z634,(R (R (R Z7518 u82 82) u89 89) u119 119),Z634,Z634⟩,(R u110 Z1959 110),Z3493,(R Z6890 u89 89)⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z7599 u83 83) u116 116),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u110 Z2326 110),Z3869,Z7061⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7329 u83 83),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1481 21),(R Z7759 u119 119),(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R u113 Z2927 113),Z4458⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z7446 u77 77),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1761,(R u48 (R u32 Z3284 32) 48),(R Z6391 u82 82)⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R (R Z7535 u82 82) u119 119),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,(R u48 Z2048 48),Z3572,(R Z6941 u77 77)⟩,⟨⟨(R u32 Z1210 32),(R Z7617 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2402 48),Z4030,(R Z7093 u82 82)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z7371 u116 116),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1534 32),(R Z7797 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z3006,Z4614⟩,⟨⟨(R u10 (R Z484 u9 9) 10),(R (R Z7468 u77 77) u116 116),(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,Z1822,Z3359,(R Z6773 u116 116)⟩,⟨⟨(R u51 Z946 51),(R (R (R Z7553 u82 82) u116 116) u119 119),(R u51 Z946 51),(R u51 Z946 51)⟩,Z2138,Z3665,(R (R Z6965 u83 83) u116 116)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7691 u89 89) u116 116),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R (R Z2574 u82 82) u116 116),Z4146,(R Z7123 u89 89)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R (R (R Z7400 u77 77) u82 82) u89 89),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1599 96),(R Z7822 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R (R Z3104 u108 108) u116 116) u128 128),Z4933⟩,⟨⟨Z551,(R (R (R Z7490 u82 82) u83 83) u89 89),Z551,Z551⟩,Z1919,Z3433,(R Z6829 u89 89)⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R Z7581 u83 83) u89 89),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,Z2229,Z3810,Z6998⟩,⟨⟨Z1360,(R (R Z7714 u89 89) u119 119),Z1360,Z1360⟩,Z2648,Z4246,(R Z7158 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z7168 u119 119),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1376,(R (R Z7720 u89 89) u116 116),Z1376,Z1376⟩,Z2734,Z4286⟩,⟨⟨Z267,(R (R (R Z7405 u77 77) u82 82) u116 116),Z267,Z267⟩,⟨(R u96 Z1605 96),(R Z7829 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z3121,Z5025⟩,⟨⟨Z565,(R (R Z7496 u82 82) u83 83),Z565,Z565⟩,Z1925,Z3446,(R (R Z6835 u89 89) u119 119)⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R Z7586 u83 83) u89 89),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,(R u48 Z2243 48),Z3830,Z7017⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z7314 u82 82) u116 116),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u96 Z1445 96),Z7745,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2840,Z4386⟩,⟨⟨Z334,(R (R Z7422 u77 77) u83 83),Z334,Z334⟩,Z1723,(R u110 Z3204 110),Z5591⟩,⟨⟨Z671,(R Z7524 u82 82),Z671,Z671⟩,(R u110 Z1970 110),Z3519,(R Z6926 u116 116)⟩,⟨⟨(R u21 Z1161 21),(R Z7605 u83 83),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u112 (R u110 Z2375 110) 112),Z3876,(R Z7077 u77 77)⟩⟩,⟨⟨⟨Z141,(R (R Z7347 u89 89) u116 116),Z141,Z141⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z7773,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,Z2958,Z4506⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),(R Z7452 u77 77),(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,Z1772,Z3324,Z6541⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7542 u82 82) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3618,(R Z6949 u82 82)⟩,⟨⟨(R u96 Z1229 96),(R (R Z7622 u83 83) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u113 Z2507 113),Z4080,(R Z7099 u83 83)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z7377 u116 116),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1556 96),(R Z7805 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z3031,Z4666⟩,⟨⟨Z529,(R (R Z7474 u77 77) u116 116),Z529,Z529⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),Z3385,(R (R Z6795 u82 82) u89 89)⟩,⟨⟨Z990,(R Z7558 u82 82),Z990,Z990⟩,(R u10 Z2156 10),Z3675,(R Z6982 u89 89)⟩,⟨⟨(R u10 Z1310 10),(R (R Z7699 u89 89) u116 116),(R u10 Z1310 10),(R u10 Z1310 10)⟩,(R u51 (R u49 Z2586 49) 51),Z4170,Z7130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7299 u77 77),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1385,(R Z7724 u89 89),Z1385,Z1385⟩,Z2754,Z4318⟩,⟨⟨Z289,(R (R Z7409 u77 77) u82 82),Z289,Z289⟩,⟨(R u96 Z1643 96),(R Z7836 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3152,Z5098⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z7500 u82 82) u83 83),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,Z1943,Z3452,(R Z6850 u116 116)⟩,⟨⟨(R u21 Z1101 21),(R (R Z7591 u83 83) u116 116),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u48 Z2261 48),Z3848,(R Z7024 u116 116)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7318 u82 82),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1452 96),(R Z7750 u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2865,Z4426⟩,⟨⟨(R Z348 u67 67),(R (R (R Z7438 u77 77) u89 89) u116 116),(R Z348 u67 67),(R Z348 u67 67)⟩,(R (R Z1736 u33 33) u50 50),Z3235,Z5743⟩,⟨⟨(R u110 Z717 110),(R Z7528 u82 82),(R u110 Z717 110),(R u110 Z717 110)⟩,(R (R (R Z2024 u104 104) u111 111) u119 119),Z3525,(R (R Z6933 u77 77) u83 83)⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7609 u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u112 (R u110 Z2385 110) 112),Z3880,(R Z7085 u82 82)⟩⟩,⟨⟨⟨Z164,(R Z7351 u89 89),Z164,Z164⟩,⟨Z1519,Z7779,Z1519,Z1519⟩,(R (R Z2971 u50 50) u57 57),Z4534⟩,⟨⟨(R u10 Z475 10),(R Z7459 u77 77),(R u10 Z475 10),(R u10 Z475 10)⟩,(R Z1787 u33 33),Z3328,(R Z6725 u116 116)⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z7546 u82 82) u116 116),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z2122,Z3635,(R (R Z6953 u82 82) u116 116)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7627 u83 83) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u113 Z2515 113),Z4114,(R (R Z7103 u83 83) u119 119)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z7385 u116 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1560 96),(R Z7813 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z3050 u115 115),Z4702⟩,⟨⟨(R Z533 u9 9),(R (R Z7479 u77 77) u119 119),(R Z533 u9 9),(R Z533 u9 9)⟩,(R (R Z1894 u33 33) u53 53),Z3412,(R Z6804 u82 82)⟩,⟨⟨Z1004,(R (R Z7562 u82 82) u119 119),Z1004,Z1004⟩,(R u110 Z2179 110),Z3704,(R Z6987 u89 89)⟩,⟨⟨(R u10 Z1317 10),(R Z7707 u89 89),(R u10 Z1317 10),(R u10 Z1317 10)⟩,(R u51 (R u49 Z2590 49) 51),Z4186,Z7135⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z7304 u77 77),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1413,(R (R Z7728 u89 89) u119 119),Z1413,Z1413⟩,Z2776,Z4342⟩,⟨⟨Z298,(R (R Z7414 u77 77) u83 83),Z298,Z298⟩,⟨(R u96 Z1649 96),(R Z7842 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z3179 u46 46),Z5232⟩,⟨⟨Z626,(R (R Z7515 u82 82) u89 89),Z626,Z626⟩,Z1956,Z3488,(R Z6871 u116 116)⟩,⟨⟨Z1137,(R Z7596 u83 83),Z1137,Z1137⟩,Z2313,Z3861,(R Z7054 u82 82)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7326 u83 83) u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1466,(R (R Z7755 u116 116) u119 119),Z1466,Z1466⟩,(R (R (R Z2892 u104 104) u116 116) u128 128),Z4446⟩,⟨⟨Z377,(R (R Z7442 u77 77) u89 89),Z377,Z377⟩,Z1752,(R u48 (R u32 Z3274 32) 48),(R (R Z6357 u82 82) u89 89)⟩,⟨⟨Z739,(R Z7532 u82 82),Z739,Z739⟩,(R u48 Z2044 48),Z3559,(R Z6938 u77 77)⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z7613 u83 83),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,(R u112 (R u110 Z2389 110) 112),Z3998,(R Z7090 u82 82)⟩⟩,⟨⟨⟨Z186,Z7362,Z186,Z186⟩,⟨(R u32 Z1531 32),(R Z7786 u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2994,Z4602⟩,⟨⟨(R u10 Z479 10),(R (R Z7464 u77 77) u119 119),(R u10 Z479 10),(R u10 Z479 10)⟩,(R (R Z1817 u67 67) u115 115),Z3339,(R Z6744 u119 119)⟩,⟨⟨(R u51 Z943 51),(R Z7550 u82 82),(R u51 Z943 51),(R u51 Z943 51)⟩,Z2134,Z3651,(R Z6958 u82 82)⟩,⟨⟨(R u96 Z1245 96),(R Z7632 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u113 Z2553 113),Z4134,(R Z7118 u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7393 u119 119),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1575 32),(R (R Z7819 u116 116) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z3078,Z4730⟩,⟨⟨Z544,(R (R Z7485 u77 77) u119 119),Z544,Z544⟩,Z1911,Z3424,(R Z6813 u83 83)⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z7578 u83 83) u89 89),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,Z2211,Z3758,(R Z6995 u116 116)⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z7711 u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u51 Z2638 51),Z4212,Z7153⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7309 u82 82) u89 89),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1430 32),Z7741,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2784,Z4358⟩,⟨⟨Z310,(R (R Z7418 u77 77) u83 83),Z310,Z310⟩,(R u113 (R u65 Z1701 65) 113),Z3189,Z5240⟩,⟨⟨(R Z639 u9 9),(R (R Z7519 u82 82) u89 89),(R Z639 u9 9),(R Z639 u9 9)⟩,Z1960,Z3495,Z6896⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z7600 u83 83),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u110 Z2327 110),Z3872,Z7063⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7330 u83 83),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1483 21),(R Z7764 u119 119),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u113 Z2930 113),Z4462⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z7447 u77 77) u116 116),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1762,Z3317,(R (R Z6405 u83 83) u89 89)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R Z7536 u82 82),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,(R u48 Z2050 48),Z3613,(R Z6943 u77 77)⟩,⟨⟨(R u32 Z1212 32),(R (R Z7618 u83 83) u116 116),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2405 48),Z4050,(R Z7094 u82 82)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z7372,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1535 32),Z7798,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u51 Z3008 51),Z4618⟩,⟨⟨Z512,(R Z7469 u77 77),Z512,Z512⟩,Z1834,Z3372,Z6777⟩,⟨⟨Z953,(R (R Z7554 u82 82) u116 116),Z953,Z953⟩,Z2144,Z3666,(R Z6966 u83 83)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7692 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u51 (R u49 Z2576 49) 51),Z4150,(R (R Z7124 u89 89) u119 119)⟩⟩,⟨⟨⟨Z247,(R (R Z7401 u77 77) u82 82),Z247,Z247⟩,⟨(R u96 Z1600 96),(R Z7823 u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3105,Z4971⟩,⟨⟨Z557,(R (R Z7491 u82 82) u83 83),Z557,Z557⟩,Z1920,Z3434,(R Z6830 u89 89)⟩,⟨⟨(R u21 Z1044 21),(R (R (R Z7582 u83 83) u89 89) u116 116),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2230,Z3813,(R Z7003 u116 116)⟩,⟨⟨Z1371,(R Z7715 u89 89),Z1371,Z1371⟩,(R u113 Z2712 113),Z4254,(R (R Z7159 u116 116) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7294 u77 77) u83 83),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1378,(R (R Z7721 u89 89) u116 116),Z1378,Z1378⟩,Z2748,Z4294⟩,⟨⟨Z270,(R (R Z7406 u77 77) u82 82),Z270,Z270⟩,⟨(R u96 Z1606 96),Z7831,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z3130 u53 53) u57 57),Z5038⟩,⟨⟨(R u10 Z567 10),(R (R (R Z7497 u82 82) u83 83) u119 119),(R u10 Z567 10),(R u10 Z567 10)⟩,Z1930,Z3447,(R Z6836 u89 89)⟩,⟨⟨Z1095,(R (R Z7587 u83 83) u89 89),Z1095,Z1095⟩,(R u48 Z2254 48),Z3832,(R Z7018 u119 119)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z7315 u82 82),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u96 Z1446 96),Z7747,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2841,Z4394⟩,⟨⟨Z335,(R (R Z7434 u77 77) u89 89),Z335,Z335⟩,(R (R Z1733 u33 33) u50 50),Z3211,Z5601⟩,⟨⟨(R u10 Z676 10),(R (R Z7525 u82 82) u116 116),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1977,Z3521,Z6927⟩,⟨⟨(R u21 Z1164 21),(R (R Z7606 u83 83) u116 116),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u112 (R u110 Z2376 110) 112),Z3877,(R Z7079 u77 77)⟩⟩,⟨⟨⟨Z149,(R Z7348 u89 89),Z149,Z149⟩,⟨(R (R Z1514 u85 85) u89 89),Z7774,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2959,Z4518⟩,⟨⟨(R u10 Z470 10),(R Z7453 u77 77),(R u10 Z470 10),(R u10 Z470 10)⟩,(R u51 Z1773 51),Z3325,Z6557⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7543 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3619,(R Z6950 u82 82)⟩,⟨⟨(R u96 Z1232 96),(R (R Z7623 u83 83) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u113 Z2508 113),Z4086,(R Z7100 u83 83)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7379 u119 119),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1557 96),(R Z7806 u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z3032,Z4674⟩,⟨⟨Z530,(R (R (R Z7475 u77 77) u116 116) u119 119),Z530,Z530⟩,Z1871,Z3388,(R (R Z6800 u82 82) u116 116)⟩,⟨⟨Z991,(R Z7559 u82 82),Z991,Z991⟩,(R u110 Z2167 110),Z3697,(R Z6983 u89 89)⟩,⟨⟨(R u10 Z1313 10),(R (R Z7701 u89 89) u119 119),(R u10 Z1313 10),(R u10 Z1313 10)⟩,(R u51 (R u49 Z2587 49) 51),Z4174,(R Z7131 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7301 u77 77) u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7725 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R (R Z2756 u50 50) u53 53),Z4326⟩,⟨⟨Z294,(R (R Z7410 u77 77) u82 82),Z294,Z294⟩,⟨(R u96 Z1644 96),(R (R Z7837 u116 116) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3153,Z5116⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z7512 u82 82) u89 89),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,(R Z1948 u46 46),Z3455,(R Z6857 u116 116)⟩,⟨⟨(R u21 Z1102 21),(R Z7592 u83 83),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2295,Z3854,Z7028⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7321 u83 83) u89 89),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1456 96),Z7752,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2866,Z4430⟩,⟨⟨(R Z349 u67 67),(R (R Z7439 u77 77) u89 89),(R Z349 u67 67),(R Z349 u67 67)⟩,(R (R Z1737 u33 33) u50 50),(R (R Z3260 u111 111) u128 128),Z6287⟩,⟨⟨Z724,(R Z7529 u82 82),Z724,Z724⟩,(R (R (R Z2027 u104 104) u111 111) u119 119),Z3540,(R (R Z6935 u77 77) u89 89)⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z7610 u83 83),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,(R u112 (R u110 Z2386 110) 112),Z3881,(R Z7087 u82 82)⟩⟩,⟨⟨⟨Z165,Z7355,Z165,Z165⟩,⟨(R u32 Z1520 32),(R Z7782 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2985,Z4546⟩,⟨⟨(R u10 Z476 10),(R Z7461 u77 77),(R u10 Z476 10),(R u10 Z476 10)⟩,Z1796,Z3333,Z6732⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z7547 u82 82),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z2130,Z3637,(R Z6954 u82 82)⟩,⟨⟨(R u96 Z1241 96),(R (R Z7628 u83 83) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u113 Z2517 113),Z4122,(R Z7104 u83 83)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z7386 u116 116),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1572,(R Z7814 u119 119),Z1572,Z1572⟩,(R Z3051 u115 115),Z4706⟩,⟨⟨(R Z534 u9 9),(R Z7480 u77 77),(R Z534 u9 9),(R Z534 u9 9)⟩,(R (R Z1896 u33 33) u53 53),Z3417,(R (R Z6807 u83 83) u89 89)⟩,⟨⟨Z1005,(R (R Z7563 u82 82) u119 119),Z1005,Z1005⟩,(R (R Z2186 u74 74) u108 108),Z3706,(R Z6989 u89 89)⟩,⟨⟨(R u10 Z1321 10),(R (R Z7708 u89 89) u119 119),(R u10 Z1321 10),(R u10 Z1321 10)⟩,(R u51 (R u49 Z2591 49) 51),Z4194,Z7136⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7305 u77 77),Z35,Z35⟩,⟨(R u32 Z1419 32),(R (R Z7729 u89 89) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2781,Z4346⟩,⟨⟨Z300,(R (R Z7415 u77 77) u83 83),Z300,Z300⟩,⟨(R u96 Z1652 96),(R Z7845 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z3181 u46 46),Z5235⟩,⟨⟨Z627,(R (R (R Z7516 u82 82) u89 89) u116 116),Z627,Z627⟩,Z1957,Z3489,(R Z6873 u116 116)⟩,⟨⟨Z1141,(R Z7597 u83 83),Z1141,Z1141⟩,Z2314,Z3866,(R Z7055 u83 83)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7327 u83 83),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1477 21),(R Z7756 u116 116),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u113 Z2921 113),Z4450⟩,⟨⟨Z379,(R (R Z7443 u77 77) u89 89),Z379,Z379⟩,Z1759,(R u48 (R u32 Z3280 32) 48),(R (R Z6359 u82 82) u89 89)⟩,⟨⟨Z747,(R (R Z7533 u82 82) u116 116),Z747,Z747⟩,(R u48 Z2045 48),Z3560,(R Z6939 u77 77)⟩,⟨⟨Z1201,(R (R Z7614 u83 83) u119 119),Z1201,Z1201⟩,(R u112 (R u110 Z2390 110) 112),Z4014,(R (R Z7091 u82 82) u119 119)⟩⟩,⟨⟨⟨Z187,(R Z7364 u116 116),Z187,Z187⟩,⟨(R u32 Z1532 32),(R Z7787 u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2997,Z4606⟩,⟨⟨(R u10 (R Z480 u9 9) 10),(R Z7465 u77 77),(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,Z1818,Z3351,(R Z6766 u83 83)⟩,⟨⟨Z944,(R Z7551 u82 82),Z944,Z944⟩,Z2135,Z3660,(R (R Z6960 u83 83) u89 89)⟩,⟨⟨(R u96 Z1247 96),(R Z7689 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u113 Z2554 113),Z4138,(R Z7119 u89 89)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7394 u119 119),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1576 32),(R Z7820 u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z3082,Z4923⟩,⟨⟨Z545,(R Z7487 u77 77),Z545,Z545⟩,Z1912,Z3427,(R (R Z6814 u83 83) u119 119)⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R Z7579 u83 83) u89 89),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,Z2212,Z3761,Z6996⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z7712 u89 89) u116 116),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,Z2646,Z4218,Z7155⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z7310 u82 82),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u32 Z1432 32),(R Z7742 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2785,Z4362⟩,⟨⟨Z318,(R (R (R Z7419 u77 77) u83 83) u119 119),Z318,Z318⟩,(R u113 (R u65 Z1704 65) 113),(R u110 Z3190 110),Z5242⟩,⟨⟨(R Z640 u9 9),(R (R Z7520 u82 82) u89 89),(R Z640 u9 9),(R Z640 u9 9)⟩,(R u110 Z1967 110),Z3496,(R Z6917 u77 77)⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R Z7601 u83 83) u119 119),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R u110 Z2329 110),Z3873,Z7065⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7331 u83 83),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1484 21),(R Z7765 u119 119),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u113 Z2933 113),Z4470⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z7448 u77 77),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1763,Z3319,(R (R Z6407 u83 83) u89 89)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R Z7539 u82 82),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,Z2083,Z3615,(R Z6945 u77 77)⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z7619 u83 83) u116 116) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2408 48),Z4062,(R (R Z7096 u83 83) u89 89)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z7373 u119 119),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1546 96),Z7800,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z3009,Z4654⟩,⟨⟨Z517,(R (R Z7470 u77 77) u119 119),Z517,Z517⟩,Z1843,Z3378,(R (R Z6780 u77 77) u83 83)⟩,⟨⟨(R u51 Z955 51),(R (R Z7555 u82 82) u116 116),(R u51 Z955 51),(R u51 Z955 51)⟩,(R u10 Z2145 10),Z3668,(R (R Z6967 u83 83) u119 119)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7693 u89 89) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u51 (R u49 Z2577 49) 51),Z4154,(R Z7125 u89 89)⟩⟩,⟨⟨⟨Z261,(R (R Z7402 u77 77) u82 82),Z261,Z261⟩,⟨(R u96 Z1602 96),Z7824,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z3108,Z4982⟩,⟨⟨(R Z560 u67 67),(R (R Z7493 u82 82) u83 83),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1922,Z3436,(R Z6832 u89 89)⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R (R Z7583 u83 83) u89 89),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,Z2231,Z3816,Z7004⟩,⟨⟨Z1373,(R Z7717 u89 89),Z1373,Z1373⟩,(R u113 Z2713 113),Z4262,(R Z7160 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18372 ok18372)
