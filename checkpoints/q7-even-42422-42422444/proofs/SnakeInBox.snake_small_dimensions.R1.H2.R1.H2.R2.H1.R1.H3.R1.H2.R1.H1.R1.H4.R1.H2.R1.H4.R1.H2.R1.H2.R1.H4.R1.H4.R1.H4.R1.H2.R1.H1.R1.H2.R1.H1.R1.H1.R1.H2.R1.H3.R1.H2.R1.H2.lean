import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s36470 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3260715) (lf 2113542) (lf 2113542)) (node (lf 1417261) (lf 6863008536317934354460) (lf 1417261) (lf 1417261)) (node (lf 181425459003467) (lf 1126007669787672644) (lf 181425459003467) (lf 181425459003467)) (node (lf 15906676901) (lf 6272640672762163413028) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3277173) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 7822257243650597011486) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728646) (lf 738665113061720072) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8523735087) (lf 882796793812254758) (lf 8523735087) (lf 8523735087))) (node (node (lf 3691192327) (lf 6862900443329807499280) (lf 3691192327) (lf 3691192327)) (node (lf 8254890043) (lf 7822239241346715402292) (lf 8254890043) (lf 8254890043)) (node (lf 7986667603) (lf 7453124193896525578252) (lf 7986667603) (lf 7986667603)) (node (lf 113643749955257345633878072) (lf 1098971775352242218) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 160532187676709) (lf 7895990173451506008088) (lf 160532187676709) (lf 160532187676709)) (node (lf 1515697) (lf 909815644810723340) (lf 1515697) (lf 1515697)) (node (lf 8389369941) (lf 6125057700878335901710) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 1126008766681956422) (lf 1056893) (lf 1056893)))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 103915460059277) (lf 8043699236229295472668) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458688581) (lf 115459526295634) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584161865) (lf 7305793448880598712356) (lf 7584161865) (lf 7584161865))) (node (node (lf 43433863667727) (lf 3391869) (lf 43433863667727) (lf 43433863667727)) (node (lf 102266796671122) (lf 8043735266125826129950) (lf 102266796671122) (lf 102266796671122)) (node (lf 14027448521) (lf 7748398197666958622728) (lf 14027448521) (lf 14027448521)) (node (lf 2007283) (lf 9076707902657212792870) (lf 2007283) (lf 2007283))) (node (node (lf 101165808427144) (lf 7379508356586416799760) (lf 101165808427144) (lf 101165808427144)) (node (lf 4094124061) (lf 8855401025763917086774) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 7305658327697637818380) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140443) (lf 9224263857341322543172) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 2751782919) (lf 7822338305145354944536) (lf 2751782919) (lf 2751782919)) (node (lf 125907840344261) (lf 945844441963970574) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087631) (lf 9002758783581515202574) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 9076861044835752968266) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060971) (lf 8043537107742221467678) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 134151224066152) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 909817292064899108) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 878304192388087836) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675520925860) (lf 7822320299542938452008) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 118211795902611) (lf 8707754990291166740488) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028053) (lf 1107976775717994534) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6241361933) (lf 9298275985030361579536) (lf 6241361933) (lf 6241361933)) (node (lf 16980091037) (lf 9150666041026793046100) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 882782500161093644) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 1062957271581818948) (lf 2072701) (lf 2072701))) (node (node (lf 101716168335525) (lf 7895918118056491204636) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839118407) (lf 1098968479837356068) (lf 5839118407) (lf 5839118407)) (node (lf 14966972575) (lf 7748524301755060109326) (lf 14966972575) (lf 14966972575)) (node (lf 3375377) (lf 1098993765584846930) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13624270987) (lf 3408225) (lf 13624270987) (lf 13624270987)) (node (lf 792729753094504590) (lf 7379508364282998194206) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 52232104534087) (lf 6051171642093026263048) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104127590605) (lf 9224434976534976888868) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7674566190327676371080) (lf 7526956208386795044880) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639541) (lf 7896017206044386557996) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206611) (lf 1062924286098735112) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147479) (lf 9076689890457726533674) (lf 8121147479) (lf 8121147479))) (node (node (lf 122058542678175) (lf 7895918115857467949080) (lf 122058542678175) (lf 122058542678175)) (node (lf 17114325175) (lf 882794046778015752) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066955) (lf 945832894944395276) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513900345131196) (lf 8707809067571555745862) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 163830319906859) (lf 7822194192156302082076) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912455614661) (lf 891806195512819754) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826977) (lf 9002956941965119864846) (lf 1826977) (lf 1826977)) (node (lf 3277083) (lf 1126029657402884204) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 8043600157037493141532) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314784459) (lf 108862456528966) (lf 129207314784459) (lf 129207314784459)) (node (lf 1099008066820014244) (lf 747687705076613156) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 9150422816960100646942) (lf 16174686353) (lf 16174686353)) (node (lf 999913480378695822) (lf 7231871349203642138632) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 62129856946281) (lf 7453376409769309945894) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838725127) (lf 7379454313390888255504) (lf 5838725127) (lf 5838725127)) (node (lf 11585104751533025091626) (lf 8855392017465150701620) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 119311441748167) (lf 639588120282644492) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 9076861027243566923818) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99517145063557) (lf 9297969744653746339864) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 1062938032141598732) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 7453223274187839537166) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 8707809069770579001418) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577741) (lf 8855392004271011168284) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458688525) (lf 115456103563297) (lf 51132458688525) (lf 51132458688525)) (node (lf 7047028777) (lf 882795694300626980) (lf 7047028777) (lf 7047028777))) (node (node (lf 96216999387275) (lf 3539325) (lf 96216999387275) (lf 96216999387275)) (node (lf 133053390700690) (lf 8855401012569777553438) (lf 133053390700690) (lf 133053390700690)) (node (lf 16174948557) (lf 9002776794681489833992) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 945847188595556390) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959676957) (lf 7379535378184181071888) (lf 3959676957) (lf 3959676957)) (node (lf 4094009373) (lf 8043699252721969889338) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 8707610877302113878028) (lf 8120901717) (lf 8120901717)) (node (lf 139105067163835) (lf 909834884250943556) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 100067236446375) (lf 9371909843336049639448) (lf 100067236446375) (lf 100067236446375)) (node (lf 125907840311429) (lf 1098966829294845966) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523604055) (lf 8707628892800135020558) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 1126010965705211978) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92918464454789) (lf 3539277) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049810447) (lf 7527046288075924013086) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871693) (lf 1099008062255956076) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441600868396) (lf 945846088681275428) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 82209907429036952849072140) (lf 878304192522305566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7986405415) (lf 9298059825442386935848) (lf 7986405415) (lf 7986405415)) (node (lf 8929188018558074372242) (lf 7748542312855034740744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 7305793452179133595690) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 120958896832669) (lf 6715317487938654404632) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228341791) (lf 88520082333708) (lf 4228341791) (lf 4228341791)) (node (lf 6241869899) (lf 7748524300655548481548) (lf 6241869899) (lf 6241869899)) (node (lf 114852675792889672658419772) (lf 1107993268392411204) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97318121808009) (lf 9297870667660967264284) (lf 97318121808009) (lf 97318121808009)) (node (lf 963883583378350274) (lf 882796797234806822) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778321) (lf 9002902898769591320590) (lf 778321) (lf 778321)) (node (lf 3490065) (lf 9224471030620763357266) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719401) (lf 9297969747952281223198) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556239) (lf 7748272096877392019464) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368016167116) (lf 9076897052742051069988) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1728659) (lf 5829873768000938803216) (lf 1728659) (lf 1728659)) (node (lf 12416639157) (lf 9371756731943835041836) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 1125974681821446152) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672183) (lf 8707773023381373927466) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270365) (lf 6641584554839210524696) (lf 270365) (lf 270365)) (node (lf 516157) (lf 88519813693448) (lf 516157) (lf 516157)) (node (lf 9224371956933029675210) (lf 1062926485121990668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089087) (lf 9224317901636362715206) (lf 2089087) (lf 2089087))) (node (node (lf 96218878664843) (lf 9371720694350722990108) (lf 96218878664843) (lf 96218878664843)) (node (lf 119310502125705) (lf 1062942981353209898) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777873) (lf 78072708399118) (lf 1777873) (lf 1777873)) (lf 3227941)))) (node (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 8043618171436002656284) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8634058124478226456770) (lf 1126008769299300422) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 860199) (lf 9076545771971115532324) (lf 860199) (lf 860199))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 16308953269) (lf 7822320294045380313118) (lf 16308953269) (lf 16308953269)) (node (lf 5436465225) (lf 747672311913824264) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279994892218925104) (lf 891803993067012134) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1252047979033067526) (lf 7379472327789397770256) (lf 1252047979033067526) (lf 1252047979033067526)) (node (lf 12819325099) (lf 9150548929844295155764) (lf 12819325099) (lf 12819325099)) (node (lf 135804653068487) (lf 6272631652368769122316) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979483) (lf 9076897056040585953322) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 810742502202318980) (lf 8855256894083166552088) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1613893) (lf 1125988426924900364) (lf 1613893) (lf 1613893)) (node (lf 14832853149) (lf 738668411596603406) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 9224317903835385970762) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884109) (lf 9298140883638609985564) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 1108000967859552338) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500509225) (lf 7453376408669798318116) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198697611) (lf 3473791) (lf 113811198697611) (lf 113811198697611)) (node (lf 7852171301) (lf 9298140884738121613342) (lf 7852171301) (lf 7852171301)) (node (lf 16174948497) (lf 7748515291257270468616) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 1062940778773151782) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 155035032076316) (lf 7822320286348798918672) (lf 155035032076316) (lf 155035032076316)) (node (lf 12685107373) (lf 8855419042361449857082) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 9224119711366920847372) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 945863680867319876) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1384489) (lf 6420178592157042720796) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 765702107411333156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070935) (lf 7453367389375915655182) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 115456103743570) (lf 3178765) (lf 3178765)))) (node (node (node (lf 900803498022609028) (lf 3195219) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318524510351) (lf 6862972508620426952734) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 141303753916526) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 9076743930354720194596) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97316511015053) (lf 878300894926897196) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819292327) (lf 6641611587432091074604) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158341) (lf 9002920909869565952008) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513076) (lf 9002893906963499352106) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 253967) (lf 7822122132363240767512) (lf 253967) (lf 253967)) (node (lf 8523341871) (lf 111061479989322) (lf 8523341871) (lf 8523341871)) (node (lf 8255168603) (lf 9076689873965052117004) (lf 8255168603) (lf 8255168603)) (node (lf 139105067245805) (lf 7748542346939895201862) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 792726454291169416) (lf 7379454319987958022172) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1646665) (lf 91270270484518) (lf 1646665) (lf 1646665)) (node (lf 1056857) (lf 909805197034340366) (lf 1056857) (lf 1056857)) (node (lf 3227925) (lf 1108015258624950376) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1207006483456327693) (lf 3309933) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3288670225) (lf 7822239229252087496734) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 9224011622776840503304) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298226494919463764140) (lf 765703203097755686) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704687645) (lf 7600761199080276983824) (lf 5704687645) (lf 5704687645)) (node (lf 12416622761) (lf 9371864818334892130348) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269653364932) (lf 1107960283043577864) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144050661371822294) (lf 945849387216158762) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1319069) (lf 7895963151853741735960) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 1107974028146950152) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1126020867820241098) (lf 1062926485256241164) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 115457138711704186097745982) (lf 1107994367903989830) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 102816082649227) (lf 7600842270470639566876) (lf 102816082649227) (lf 102816082649227)) (node (lf 7969930299079227113608) (lf 891820489163980868) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925349) (lf 1062927584767868942) (lf 1925349) (lf 1925349)) (lf 3162407)))) (node (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 9371783744745506291740) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634058124478159274122) (lf 111061479833674) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974919) (lf 7453250307880231714852) (lf 974919) (lf 974919))) (node (node (lf 43432789811215) (lf 3244411) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550856851) (lf 7600977379558972555294) (lf 12550856851) (lf 12550856851)) (node (lf 7583965257) (lf 9076545756577952743432) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011597390000) (lf 909818391173873702) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 466969) (lf 7379481334988652527632) (lf 466969) (lf 466969)) (node (lf 1126004373065261226) (lf 7896107283534492270646) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1108007568621101254) (lf 9076536751577721241612) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1702428837122097210) (lf 891820485338775620) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1026919682631049348) (lf 8043618169236979400728) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 178125984563269) (lf 882794047180668942) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353229) (lf 7748380186566983991310) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 1107996566927245386) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134925950983) (lf 3195211) (lf 40134925950983) (lf 40134925950983)) (node (lf 8707709976289488486540) (lf 6862945487022662680606) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 129753177489512) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250187) (lf 891802893555384356) (lf 16846250187) (lf 16846250187))) (node (node (lf 927837190414786698) (lf 900827138058944536) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16443220149) (lf 7822230227550390878248) (lf 16443220149) (lf 16443220149)) (node (lf 185823237144659) (lf 9076680864566774104072) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675405039931916340) (lf 1125991174495862822) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1286173) (lf 8043708236831480463376) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 8855365006862502707272) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 9076563773175485513740) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034555501002938) (lf 1062957271447568452) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 57727112224777) (lf 7379409283991684235292) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834058006599) (lf 945846092506480676) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 882783599672721422) (lf 14967038159) (lf 14967038159)) (node (lf 3326221) (lf 1062964968163213394) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597722763) (lf 3342675) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904783) (lf 7895990176750040891422) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 7748263089678137262088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 1098968476817358884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114910844559503) (lf 963886881576763476) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107989974287311014) (lf 7379508371979579588652) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241820741) (lf 945830695921139720) (lf 6241820741) (lf 6241820741)) (node (lf 9298276040562678857908) (lf 891806191687614506) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6375596047) (lf 6420178589958019465240) (lf 6375596047) (lf 6375596047)) (node (lf 12819325087) (lf 725157614459142152) (lf 12819325087) (lf 12819325087)) (node (lf 8255135819) (lf 909804097925365772) (lf 8255135819) (lf 8255135819)) (node (lf 139105067180221) (lf 9002920943954426413126) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 141298385141798) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827037) (lf 9076707889463073259534) (lf 1827037) (lf 1827037)) (node (lf 3211543) (lf 1108019656671527016) (lf 3211543) (lf 3211543)))) (node (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702697) (lf 9371765731446508404766) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 7305649318299359805448) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584210991) (lf 9224137740059081523238) (lf 7584210991) (lf 7584210991))) (node (node (lf 151738242203676) (lf 9150287701274697891856) (lf 151738242203676) (lf 151738242203676)) (node (lf 16711622825) (lf 7896026214343152943150) (lf 16711622825) (lf 16711622825)) (node (lf 7986683991) (lf 9224479997138087886856) (lf 7986683991) (lf 7986683991)) (node (lf 66528440393833) (lf 9076743933653255077930) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29140078370853) (lf 7822194189957278826520) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564833) (lf 747686058225090572) (lf 1564833) (lf 1564833)) (node (lf 6241869901) (lf 1107962482066833420) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099733975230) (lf 9076861042636729712710) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1053944579064430763) (lf 7822230220953321111580) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 972891882211803272) (lf 1062957275004371012) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1925315) (lf 1107963581578461198) (lf 1925315) (lf 1925315)) (lf 3522857))))) (node (node (node (node (node (lf 1138821) (lf 3309867) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 7379517370382741323804) (lf 26941055131685) (lf 26941055131685)) (node (lf 181425459019851) (lf 909835981346619425) (lf 181425459019851) (lf 181425459019851)) (node (lf 16443547845) (lf 7231871364596804927524) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 3309941) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 7896044219945569435678) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 9076536749378697986056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 9002893904764476096550) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838675975) (lf 7379409277394614468624) (lf 5838675975) (lf 5838675975)) (node (lf 4228341803) (lf 8043618184630142189620) (lf 4228341803) (lf 4228341803)) (node (lf 7986733143) (lf 7748272099076415275020) (lf 7986733143) (lf 7986733143)) (node (lf 136905775554777) (lf 1107978974741200938) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99517413531813) (lf 7379508360984463310872) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 945844441829752844) (lf 1515681) (lf 1515681)) (node (lf 6241820701) (lf 6272631653468280750094) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 9224471024023693590598) (lf 1056889) (lf 1056889)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 8043708243428550230044) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710789) (lf 1062964968028782625) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161833) (lf 7453367401470543560740) (lf 7584161833) (lf 7584161833))) (node (node (lf 9961593097067841052678) (lf 3416479) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 133053390700724) (lf 8855392005370522796062) (lf 133053390700724) (lf 133053390700724)) (node (lf 16174948559) (lf 765686710423339016) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 9224281855247157641254) (lf 16846348531) (lf 16846348531))) (node (node (lf 118757994471560) (lf 7822230214356251344912) (lf 118757994471560) (lf 118757994471560)) (node (lf 8389107771) (lf 9150548930943806783542) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 7453232280287582666764) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140411) (lf 7748542345840383574084) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 3154436103) (lf 8043699234030272217112) (lf 3154436103) (lf 3154436103)) (node (lf 125908377215173) (lf 88520216346638) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604059) (lf 9224119712466432475150) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 9224434997425697816650) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740061028098951421958) (lf 3391821) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 25841409253391) (lf 6420241643651337650206) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 135250735710312) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 9002920925262728740900) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854093) (lf 918841536836894748) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 8043681228427855724584) (lf 1499191) (lf 1499191)) (node (lf 133605092909203) (lf 891787500392595464) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028021) (lf 1125991174495911974) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 121508719730829) (lf 5829873772398985314328) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564735) (lf 9371927891819419615318) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 9002893890470824935436) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084845) (lf 9003074065242245660740) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 92919941079177) (lf 8043492070646436053020) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839052807) (lf 1107975679092113444) (lf 5839052807) (lf 5839052807)) (node (lf 17114587295) (lf 891790798524825614) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 1108000964973805650) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13624500363) (lf 3440993) (lf 13624500363) (lf 13624500363)) (node (lf 855780697969082510) (lf 7822230222052832739358) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 61028197556295) (lf 6124958618387998687240) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590573) (lf 1098968476817408036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7674638256168252850316) (lf 7822104113566684741648) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 8043591158634331406380) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 74774173515784) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523800631) (lf 9224263843047671382058) (lf 8523800631) (lf 8523800631))) (node (node (lf 999903581619609742) (lf 8043492068447412797464) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819226783) (lf 891801246032773128) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356819) (lf 9002956940865608237068) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513900345000124) (lf 945864780781600838) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 163831125213227) (lf 8043555121041219354652) (lf 163831125213227) (lf 163831125213227)) (node (lf 119310502125765) (lf 909820594022334506) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810649) (lf 9076743918260092289038) (lf 1810649) (lf 1810649)) (node (lf 3293467) (lf 1108019656671527022) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1597579) (lf 3522861) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 7379535384781250838556) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410282221707) (lf 108862456578118) (lf 120410282221707) (lf 120410282221707)) (node (lf 909417) (lf 8707610890496253411364) (lf 909417) (lf 909417))) (node (node (lf 7527046286980976582794) (lf 3408249) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8855234388183685070992) (lf 9297996769550045495326) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 999912930287337614) (lf 7305658325498614562824) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991999184976) (lf 7748524314949199642662) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5838921759) (lf 7822176171160722800656) (lf 5838921759) (lf 5838921759)) (node (lf 12685107371) (lf 9150539922645040398388) (lf 12685107371) (lf 12685107371)) (node (lf 135804250415303) (lf 9002650696090946486284) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315055288) (lf 1098971775352291370) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 125906229469349) (lf 7379517368183718068248) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 88520082178060) (lf 1630403) (lf 1630403)) (node (lf 14832853205) (lf 7748371179367729233934) (lf 14832853205) (lf 14832853205)) (node (lf 2105593) (lf 945866979804856394) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 8043744272225569259548) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710733) (lf 115459526344786) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642313) (lf 9002893903664964468772) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 9371909846634584522782) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 9076563770976462258184) (lf 14027432081) (lf 14027432081)) (node (lf 2056435) (lf 9002956955159259398182) (lf 2056435) (lf 2056435))) (node (node (lf 6107160605) (lf 8043618164838932889616) (lf 6107160605) (lf 6107160605)) (node (lf 8389107757) (lf 7896161328929044070458) (lf 8389107757) (lf 8389107757)) (node (lf 5973385241) (lf 747674511339733004) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 9002920942854914785348) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11678318759) (lf 9371927857734559154200) (lf 11678318759) (lf 11678318759)) (node (lf 125908377182341) (lf 1107974028549603342) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523604047) (lf 765690009360875534) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 9076897073632771997770) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110510650499205) (lf 3359055) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049777679) (lf 7600833264370896437278) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 1126029660020228204) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639371844329504812) (lf 8707809048879858073636) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 82209907429036952849072136) (lf 927848736225869854) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639143) (lf 9150566937645734903848) (lf 12416639143) (lf 12416639143)) (node (lf 8929206032956583854226) (lf 909801898499457032) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664330421) (lf 7748515309948968140842) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990895282853224588) (lf 6862891440528599253016) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341883) (lf 88520216551438) (lf 8523341883) (lf 8523341883)) (node (lf 8255152219) (lf 891789699013197836) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792889672658288700) (lf 1126007667170328644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101716168319113) (lf 9371657643955939688476) (lf 101716168319113) (lf 101716168319113)) (node (lf 113263121064130) (lf 891803996489564198) (lf 113263121064130) (lf 113263121064130)) (node (lf 761945) (lf 9076689875064563744782) (lf 761945) (lf 761945)) (node (lf 3522833) (lf 9224480037820018114642) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42334217707533) (lf 3539297) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 6863008537417445982238) (lf 3288719377) (lf 3288719377)) (node (lf 61028197523471) (lf 639585920856735752) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167084) (lf 9224480012531250675748) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3557007385) (lf 6420169578360718196752) (lf 3557007385) (lf 3557007385)) (node (lf 12416639145) (lf 7527109346167288709164) (lf 12416639145) (lf 12416639145)) (node (lf 990910679573217476) (lf 1062924286232985608) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775308983) (lf 909820590599782442) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270361) (lf 6715371531134182948888) (lf 270361) (lf 270361)) (node (lf 516153) (lf 1062938031873163272) (lf 516153) (lf 516153)) (node (lf 999920078253867210) (lf 76973196771340) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 69827243729007) (lf 1062958370959196230) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102815948431499) (lf 6862972507520915324956) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455598217) (lf 93469293789226) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777825) (lf 1098956382189453326) (lf 1777825) (lf 1777825)) (lf 3260709)))) (node (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 8855274910680699322396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8043708269824413548682) (lf 945866983227408458) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974959) (lf 9224119724561060380708) (lf 974959) (lf 974959))) (node (node (lf 17043571204103) (lf 3539321) (lf 17043571204103) (lf 17043571204103)) (node (lf 12550840467) (lf 7896107270340352737310) (lf 12550840467) (lf 12550840467)) (node (lf 5436465169) (lf 8707610875103090622472) (lf 5436465169) (lf 5436465169)) (node (lf 140753663525072) (lf 9002902911963730853926) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1252047979033116678) (lf 7600833256674315042832) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 16845889723) (lf 9298140896832749518900) (lf 16845889723) (lf 16845889723)) (node (lf 999917878962176198) (lf 7305649320498383061004) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827377979451) (lf 9224480015829785559082) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1026919682631073957) (lf 9150404799263056248856) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 46734412161093) (lf 738678859104550926) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 9076536752677232869390) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 1062960569982451786) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 9371927859933582409756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 1126015363751493665) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 7748524313849688014884) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198828687) (lf 3506559) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622757) (lf 9371927861033094037534) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 882780300735184904) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 91266847932454) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 155037179559964) (lf 7896107262643771342864) (lf 155037179559964) (lf 155037179559964)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 7305676342096147333132) (lf 14564384981) (lf 14564384981)) (node (lf 138004481663163) (lf 8707809066472044118084) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 22542605918217) (lf 6641539521041959993372) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 882795697723179044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967070927) (lf 7748515294555805351950) (lf 14967070927) (lf 14967070927)) (node (lf 3244301) (lf 1098993765584797778) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900812294115631236) (lf 3227987) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 97318524477583) (lf 7379481342685233922078) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 137449758998638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 9224317882944665042980) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059469) (lf 963877534318641198) (lf 114908697059469) (lf 114908697059469)) (node (lf 16577454263) (lf 7527055302971760164908) (lf 16577454263) (lf 16577454263)) (node (lf 5704933445) (lf 9076707886164538376200) (lf 5704933445) (lf 5704933445)) (node (lf 9298276040563618382004) (lf 9076680883258471776298) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 516127) (lf 7895909108658213191704) (lf 516127) (lf 516127)) (node (lf 8523341855) (lf 137449759055994) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694859) (lf 9224263826554996965388) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 909835983359918150) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 828755251310133384) (lf 8043537106642709839900) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 141298385092646) (lf 57729259987013) (lf 57729259987013)) (node (lf 729121) (lf 8707773007988211138574) (lf 729121) (lf 729121)) (node (lf 3277077) (lf 134148204118120) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1207006484530069517) (lf 3285391) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7583703081) (lf 8043600158137004769310) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 6125057697579801018376) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298240007367613317292) (lf 8707628905994274553894) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 151736094523416) (lf 7822122127965194256400) (lf 151736094523416) (lf 151736094523416)) (node (lf 12416622745) (lf 9298140892434703007788) (lf 12416622745) (lf 12416622745)) (node (lf 1098999269854716100) (lf 1125974681821495304) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1144050661371822262) (lf 8707809052178392956970) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1319065) (lf 8855193843688383250456) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 725157614727577612) (lf 1564861) (lf 1564861)) (node (lf 1126021967331868874) (lf 9003074034455920082956) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457138711701987074490430) (lf 1126008766681907270) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 129205167055019) (lf 7822203199355556839452) (lf 129205167055019) (lf 129205167055019)) (node (lf 936859236700815496) (lf 909834887673495620) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1990885) (lf 9003074035555431710734) (lf 1990885) (lf 1990885)) (lf 3211559)))) (node (node (node (node (lf 13221798021) (lf 3473729) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 7527172387765978988572) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 1098989370558283850) (lf 1679437) (lf 1679437)) (node (lf 974887) (lf 7748398213060121411620) (lf 974887) (lf 974887))) (node (node (lf 43433863553039) (lf 3309947) (lf 43433863553039) (lf 43433863553039)) (node (lf 16308986039) (lf 8043699237328807100446) (lf 16308986039) (lf 16308986039)) (node (lf 5436416017) (lf 7231889363602151653384) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 8707773021182350671910) (lf 16577896691) (lf 16577896691))) (node (node (lf 729113) (lf 7527055287578597376016) (lf 729113) (lf 729113)) (node (lf 1548349) (lf 8043699250522946633782) (lf 1548349) (lf 1548349)) (node (lf 1108007568553951430) (lf 9224110704167666089996) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1702429936633724986) (lf 8707755023276515573828) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1368103) (lf 7822320290746845429784) (lf 1368103) (lf 1368103)) (node (lf 178126521434181) (lf 1157532865903755278) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832738461) (lf 747675610448707598) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 1126010965705162826) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709974640019669132) (lf 7379454321087469649950) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 10805428328) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 9002902910864219226148) (lf 16846250155) (lf 16846250155))) (node (node (lf 927837191354318991) (lf 963877532842246168) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443154597) (lf 7896026211044618059816) (lf 16443154597) (lf 16443154597)) (node (lf 185823505580115) (lf 7453376393276635529224) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407238955171892) (lf 1062940778907402278) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 237581) (lf 9150566924451595370512) (lf 237581) (lf 237581)) (node (lf 16980091061) (lf 8855392030659290234956) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 7748515293456293724172) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034554964132026) (lf 107759522349124) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 89464347826477860678582280) (lf 7526983236581629083676) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 43435608825863) (lf 90170758856740) (lf 43435608825863) (lf 43435608825863)) (node (lf 17114587351) (lf 9076680867865308987406) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 9003074072938827055186) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11476770955) (lf 3359063) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 8043564129339985739806) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 8707493781512778776584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 1107975676206317604) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97316510998665) (lf 5756068777307456864272) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655833) (lf 7527082324569524437036) (lf 3825655833) (lf 3825655833)) (node (lf 7852433477) (lf 9002956938666584981512) (lf 7852433477) (lf 7852433477)) (node (lf 2023543) (lf 8707755008982864412714) (lf 2023543) (lf 2023543))) (node (node (lf 6375858207) (lf 6862900447727854010392) (lf 6375858207) (lf 6375858207)) (node (lf 17114325179) (lf 738678858701897736) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439179) (lf 9076707888363561631756) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 9076707920249398837318) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 32438747504683) (lf 6862963500321660567580) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259970569) (lf 1098969579348983846) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827033) (lf 945833994053369870) (lf 1827033) (lf 1827033)) (node (lf 3277079) (lf 1126035154961088616) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112709673787525) (lf 3506545) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702673) (lf 7379535385880762466334) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 7453223270889304653832) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 7748515307749944885286) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080579591) (lf 9371648630159615164432) (lf 2080579591) (lf 2080579591)) (node (lf 16711622809) (lf 9371765740242601426990) (lf 16711622809) (lf 16711622809)) (node (lf 6376054867) (lf 6051171644292049518604) (lf 6376054867) (lf 6376054867)) (node (lf 113643749955258445950943320) (lf 9224317886243199926314) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1315079681447624741) (lf 8043555118842196099096) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548473) (lf 765700456734605324) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 1125976880844750860) (lf 8389369947) (lf 8389369947)) (node (lf 1153061709118423230) (lf 9224434995226674561094) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1053937981860438154) (lf 8043591149838238384156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1663051) (lf 107762944950340) (lf 1663051) (lf 1663051)) (node (lf 133056612303042) (lf 1125977980356378638) (lf 133056612303042) (lf 133056612303042)) (lf 3162411))))) (node (node (node (node (node (lf 1204357) (lf 3326251) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 7822239228152575868956) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 909835987185123398) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547813) (lf 7453232293481722200100) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 3342709) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879653521) (lf 8043618172535514284062) (lf 11879653521) (lf 11879653521)) (node (lf 936862535504150670) (lf 9224110701968642834440) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69826438094895) (lf 9076680881059448520742) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5838921753) (lf 7526983229984559317008) (lf 5838921753) (lf 5838921753)) (node (lf 8254906427) (lf 7822320306140008218676) (lf 8254906427) (lf 8254906427)) (node (lf 7986667591) (lf 639588119879991308) (lf 7986667591) (lf 7986667591)) (node (lf 136905775554745) (lf 1062942977930657834) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 95119098552453) (lf 7822230218754297856024) (lf 95119098552453) (lf 95119098552453)) (node (lf 1450145) (lf 1157540562351046668) (lf 1450145) (lf 1450145)) (node (lf 8389369933) (lf 7231862345302922264590) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 9224480031222948347974) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 7896161312436369653788) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1062964971585765458) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121032777) (lf 7748515306650433257508) (lf 8121032777) (lf 8121032777))) (node (node (lf 9961593105863934074886) (lf 3473789) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 133053122248850) (lf 9150539910550412492830) (lf 133053122248850) (lf 133053122248850)) (node (lf 14027448465) (lf 8707628889501600137224) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 945847188192903206) (lf 16577880275) (lf 16577880275))) (node (node (lf 118759605141657) (lf 8043591143241168617488) (lf 118759605141657) (lf 118759605141657)) (node (lf 4094074909) (lf 9371909859828724056118) (lf 4094074909) (lf 4094074909)) (node (lf 5973401625) (lf 7748380185467472363532) (lf 5973401625) (lf 5973401625)) (node (lf 139105067229371) (lf 909834883848290372) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10846928735012546469894) (lf 7896134288639582126104) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 125907571875973) (lf 1062938032275816462) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376087583) (lf 7748398200965493506062) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 1098989367538335818) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143287027277830) (lf 3457357) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 61026049810471) (lf 6641602572536254922782) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629963) (lf 141303753916520) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930605) (lf 9076707901557701165092) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82208726765350394861289480) (lf 963877533110681628) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7986421815) (lf 8855337967672552390696) (lf 7986421815) (lf 7986421815)) (node (lf 8929206034056162730178) (lf 9076689871766028861448) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641074869) (lf 9076897053841562697766) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 103364831715468) (lf 6346382606463792283672) (lf 103364831715468) (lf 103364831715468)) (node (lf 4228341815) (lf 9298239996915272777818) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 9076680866765797359628) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366109) (lf 9076861041537218084932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 97318121824393) (lf 8855148809891132719132) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027664488512367419398) (lf 765703206922960934) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 778333) (lf 8707754993589701623822) (lf 778333) (lf 778333)) (node (lf 3440913) (lf 1126015363751723090) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 855780697969049742) (lf 8043591150937750011934) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 43435743043599) (lf 6272532570977943535624) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307497500845) (lf 1107975676206366756) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638256168252850312) (lf 7895891089861657165840) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 8855247897879028072492) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771141) (lf 1098953083654569992) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775538359) (lf 7748542331546732412970) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1318945) (lf 8855148807692109463576) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 909815644542287880) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356811) (lf 9076743917160580661260) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513899808129212) (lf 9002956972751445442630) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 163831125229611) (lf 8855211860285916020764) (lf 163831125229611) (lf 163831125229611)) (node (lf 110514274869385) (lf 945849391041364010) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810641) (lf 9224317870850037137422) (lf 1810641) (lf 1810641)) (node (lf 3326235) (lf 1126034055449444462) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1597587) (lf 3359023) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 7527109337371195686940) (lf 59926403915789) (lf 59926403915789)) (node (lf 129207314800843) (lf 1098987171535028294) (lf 129207314800843) (lf 129207314800843)) (node (lf 974953) (lf 747687705479266340) (lf 974953) (lf 974953))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550856885) (lf 9371783745845017919518) (lf 12550856885) (lf 12550856885)) (node (lf 1712209) (lf 7453232278088559411208) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991998988336) (lf 891803992664358950) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1252030385236410374) (lf 6420241635954756255760) (lf 1252030385236410374) (lf 1252030385236410374)) (node (lf 16845873339) (lf 9298113875234985246772) (lf 16845873339) (lf 16845873339)) (node (lf 122609976631495) (lf 9076437672385918910476) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410180837560) (lf 1107978974741250090) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 99517413499013) (lf 7527091320773662916632) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 1098966829160628236) (lf 1663171) (lf 1663171)) (node (lf 14832853197) (lf 738668411193950222) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 9002956974950468698186) (lf 2105585) (lf 2105585)))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 130304812884133) (lf 8855419025868775440412) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 115457378861138) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 9076680879959936892964) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639461) (lf 8855419026968287068190) (lf 3825639461) (lf 3825639461)) (node (lf 16174948553) (lf 7305793433487435923464) (lf 16174948553) (lf 16174948553)) (node (lf 1990867) (lf 9076743931454231822374) (lf 1990867) (lf 1990867))) (node (node (lf 6107389981) (lf 7527172381168909221904) (lf 6107389981) (lf 6107389981)) (node (lf 8389107741) (lf 8043735281518988918842) (lf 8389107741) (lf 8389107741)) (node (lf 8120901705) (lf 9002758782482003574796) (lf 8120901705) (lf 8120901705)) (node (lf 140204578791643) (lf 9076707919149887209540) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 12215189671) (lf 6198817663272125448220) (lf 12215189671) (lf 12215189671)) (node (lf 8412670172896167502018) (lf 1125988427059118094) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6375989279) (lf 9076563774274997141518) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 9224480033421971603530) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110512261177481) (lf 3457359) (lf 110512261177481) (lf 110512261177481)) (node (lf 91277957943850287122137102) (lf 8043555122140730982430) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 134151224066158) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 945846089083928612) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 82209907429036952849055752) (lf 981891931754414110) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577405111) (lf 9150666016837537234984) (lf 16577405111) (lf 16577405111)) (node (lf 8929206034056095482002) (lf 8707773004689676255240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 134705544077493) (lf 882798992432857130) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 990895282853224588) (lf 7379400274593406222360) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228309023) (lf 93469293944874) (lf 4228309023) (lf 4228309023)) (node (lf 6376087635) (lf 8707754992490189996044) (lf 6376087635) (lf 6376087635)) (node (lf 114852675792889672121417788) (lf 9076897070334237114436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6789194545579406164104) (lf 6641584557038233780252) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117661167575234) (lf 909818394999078950) (lf 117661167575234) (lf 117661167575234)) (node (lf 761937) (lf 9224263827654508593166) (lf 761937) (lf 761937)) (node (lf 3178773) (lf 129749754937448) (lf 3178773) (lf 3178773)))) (node (node (node (lf 42334217805837) (lf 3178861) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 7379517371482252951582) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330831) (lf 8707502788712033533960) (lf 61029271330831) (lf 61029271330831)) (node (lf 8855504637150434525356) (lf 7231889380094826070054) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5704491033) (lf 6862891436130552741904) (lf 5704491033) (lf 5704491033)) (node (lf 12416639129) (lf 8043618180232095678508) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269854716114) (lf 9076861008551869251592) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310421719) (lf 9002920928561263624234) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 270353) (lf 7379454317788934766616) (lf 270353) (lf 270353)) (node (lf 516145) (lf 88519813742600) (lf 516145) (lf 516145)) (node (lf 1126021967399051474) (lf 1098955282677825548) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 115457138711704186634747966) (lf 108859033976902) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 129205167038635) (lf 7379481341585722294300) (lf 129205167038635) (lf 129205167038635)) (node (lf 119310502109321) (lf 1098971778372239402) (lf 119310502109321) (lf 119310502109321)) (node (lf 1712289) (lf 1107963581578412046) (lf 1712289) (lf 1712289)) (lf 3309861)))) (node (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 9150422815860589019164) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 111061479784522) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 909383) (lf 7231889378995314442276) (lf 909383) (lf 909383))) (node (node (lf 25839664226311) (lf 3187075) (lf 25839664226311) (lf 25839664226311)) (node (lf 16308986037) (lf 8043681222930297585694) (lf 16308986037) (lf 16308986037)) (node (lf 5436448841) (lf 747672312316477448) (lf 5436448841) (lf 5436448841)) (node (lf 140753663525040) (lf 9076689888258703278118) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1253401) (lf 8043555114444149587984) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 9298239976024551850036) (lf 138001528610987) (lf 138001528610987)) (node (lf 1108007568621101266) (lf 7748371178268217606156) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727731871803) (lf 7453376426261984362564) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1026915284316102788) (lf 9371765728147973521432) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1459212463857270853) (lf 747686058359308302) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353237) (lf 9224110705267177717774) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 111058057232458) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13745036271623) (lf 3539273) (lf 13745036271623) (lf 13745036271623)) (node (lf 8707709976289488486564) (lf 6420223629252828135454) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 1126015366369067090) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 891802893152731172) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206245908618) (lf 3539327) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16443187381) (lf 7379481348182792060968) (lf 16443187381) (lf 16443187381)) (node (lf 50033618231379) (lf 8707745983091911983112) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768852) (lf 1098969576328986662) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 155037179789340) (lf 8043681215233716191248) (lf 155037179789340) (lf 155037179789340)) (node (lf 16980091067) (lf 9298140900131284402234) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 7748398199865981878284) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501134042) (lf 945863681269973060) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 57727112241189) (lf 6715326497336932417564) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 891802896977936420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587355) (lf 882783599270068238) (lf 17114587355) (lf 17114587355)) (node (lf 3260685) (lf 1108000964973756498) (lf 3260685) (lf 3260685)))) (node (node (node (lf 900812294652502148) (lf 3277139) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105015105904807) (lf 7600842271570151194654) (lf 105015105904807) (lf 105015105904807)) (node (lf 8117504253868195217548) (lf 6124949611188743929864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 1062939679261524004) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316511015049) (lf 963877534855512118) (lf 97316511015049) (lf 97316511015049)) (node (lf 16577388711) (lf 7600842279266732589100) (lf 16577388711) (lf 16577388711)) (node (lf 7852433491) (lf 945830695518486536) (lf 7852433491) (lf 7852433491)) (node (lf 9150688575524852891828) (lf 7453376411968333201450) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 778271) (lf 8043483061248158040088) (lf 778271) (lf 778271)) (node (lf 12819325111) (lf 725156514947497992) (lf 12819325111) (lf 12819325111)) (node (lf 6107586635) (lf 7748542315054057996300) (lf 6107586635) (lf 6107586635)) (node (lf 139105067245757) (lf 8707773038774536716358) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 828759099802173576) (lf 8855193845887406506012) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 40136939708425) (lf 1062940782329954342) (lf 40136939708425) (lf 40136939708425)) (node (lf 1056849) (lf 909805197436993550) (lf 1056849) (lf 1056849)) (node (lf 3293461) (lf 135247849963624) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1207006484530167821) (lf 3375473) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7583703057) (lf 8855256897381701435422) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 6272631650169745866760) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751535) (lf 765703203500408870) (lf 8523751535) (lf 8523751535))) (node (node (lf 151738242007064) (lf 7895909104260166680592) (lf 151738242007064) (lf 151738242007064)) (node (lf 16711622837) (lf 8043591159733843034158) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 9076897037348888281096) (lf 1761367) (lf 1761367)) (node (lf 1117028513516011702) (lf 945849387618811946) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1319057) (lf 6641602569237720039448) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 738678858970333196) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 9076861010750892507148) (lf 1810525) (lf 1810525)) (node (lf 1153061709118619870) (lf 1062958371093446726) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 129205167022219) (lf 6862999529118679597084) (lf 129205167022219) (lf 129205167022219)) (node (lf 972888033719779464) (lf 945863684692525124) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1876163) (lf 9224434964440348983310) (lf 1876163) (lf 1876163)) (lf 3309863)))) (node (node (node (node (lf 882795696314450053) (lf 3506497) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 95119232770189) (lf 8043681221830785957916) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 1107996569813041226) (lf 44535388921925) (lf 44535388921925)) (node (lf 581671) (lf 765702103988781092) (lf 581671) (lf 581671))) (node (node (lf 43432789794823) (lf 3342715) (lf 43432789794823) (lf 43432789794823)) (node (lf 16308953235) (lf 8043708244528061857822) (lf 16308953235) (lf 16308953235)) (node (lf 7583965201) (lf 7305676339897124077576) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 909818391576526886) (lf 16846332147) (lf 16846332147))) (node (node (lf 3825410057) (lf 8043564121643404345360) (lf 3825410057) (lf 3825410057)) (node (lf 4094124085) (lf 8855355989767643299894) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 6272640659568023879692) (lf 1777753) (lf 1777753)) (node (lf 140204713140467) (lf 891820485741428804) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 30239724216359) (lf 7896107267041817853976) (lf 30239724216359) (lf 30239724216359)) (node (lf 178126521466949) (lf 891801246435426318) (lf 178126521466949) (lf 178126521466949)) (node (lf 16980353181) (lf 8707610878401625505806) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 1062960570116702282) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852274697) (lf 3260747) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709976289488437388) (lf 7822176178857304195102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 8657944680) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 7748542328248197529636) (lf 15772246187) (lf 15772246187))) (node (node (lf 927837191354310794) (lf 981891931351760920) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 134702591025317) (lf 8043618178033072422952) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823505596499) (lf 7748524298456525225992) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664576213) (lf 9076861025044543668262) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 499741) (lf 9298140877041540218896) (lf 499741) (lf 499741)) (node (lf 12684992669) (lf 8043744303011894837332) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 882782499758440460) (lf 16711885013) (lf 16711885013)) (node (lf 9298289549712696230074) (lf 1098986069003403332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 89464347826477860678565896) (lf 7600770212876601507868) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5839069255) (lf 1062939682818326564) (lf 5839069255) (lf 5839069255)) (node (lf 14967038111) (lf 9224254820455253835790) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 9076861049233799479378) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 8855220868584682405918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 9002641686692668473352) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 1062939679395774500) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114908697043081) (lf 6346364587667236257808) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639465) (lf 7600869300864496861228) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530437) (lf 9076743914961557405704) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523817079) (lf 891806192090267690) (lf 8523817079) (lf 8523817079))) (node (node (lf 104464343359630) (lf 7379409281792660979736) (lf 104464343359630) (lf 104464343359630)) (node (lf 12819292335) (lf 747686057956655112) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139091) (lf 945832894541742092) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 9224281872839343685702) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1342104577880981547) (lf 7379472334386467536924) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 99135164195684672269221896) (lf 1125991177113255974) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1827025) (lf 8707809036785230168078) (lf 1827025) (lf 1827025)) (node (lf 3195163) (lf 1099008059236008044) (lf 3195163) (lf 3195163)))) (node (node (node (lf 112710479126669) (lf 3539313) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 7527109338470707314718) (lf 16174686383) (lf 16174686383)) (node (lf 122609439694991) (lf 7748371176069194350600) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826572574767) (lf 882796793409601574) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3691241497) (lf 6198817656675055681552) (lf 3691241497) (lf 3691241497)) (node (lf 1531963) (lf 7600959373956556062766) (lf 1531963) (lf 1531963)) (node (lf 65426781003847) (lf 6124958620587021942796) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 1062942977796407338) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 160531650773029) (lf 7379481339386699038744) (lf 160531650773029) (lf 160531650773029)) (node (lf 1548465) (lf 882794047046451212) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 9076897039547911536652) (lf 6241869853) (lf 6241869853)) (node (lf 1153061708849987774) (lf 1098987168515080262) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1053944578930204810) (lf 9150395794262824747036) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 50033081294923) (lf 1098986072023400516) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443613413) (lf 9076897040647423164430) (lf 16443613413) (lf 16443613413)) (lf 3195179))))) (node (node (node (node (node (lf 1597573) (lf 3391789) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 7896026204447548293148) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455051) (lf 945864784204152902) (lf 113813212455051) (lf 113813212455051)) (node (lf 15369543845) (lf 7748380198661611896868) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686377) (lf 8855274911780210950174) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378728590) (lf 6272640657369000624136) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1974385) (lf 9224254833649393369126) (lf 1974385) (lf 1974385))) (node (node (lf 3691241479) (lf 8043492064049366286352) (lf 3691241479) (lf 3691241479)) (node (lf 8254873643) (lf 7822338320538517733428) (lf 8254873643) (lf 8254873643)) (node (lf 103367511432038939215151174) (lf 8707502790911056789516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284664) (lf 9003074050948594499626) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 125905692598437) (lf 9150395792063801491480) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445588753034933305504) (lf 88520082128908) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 7305649321597894688782) (lf 6241755165) (lf 6241755165)) (node (lf 2105599) (lf 945866979402203210) (lf 2105599) (lf 2105599)))) (node (node (node (lf 122887) (lf 3227973) (lf 122887) (lf 122887)) (node (lf 130304007577765) (lf 8043735265026314502172) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625469003) (lf 1062964969438281810) (lf 59929625469003) (lf 59929625469003)) (node (lf 8121032745) (lf 882795693897973796) (lf 8121032745) (lf 8121032745))) (node (node (lf 9961593105864873598982) (lf 3506557) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 133053390684306) (lf 8043744273325080887326) (lf 133053390684306) (lf 133053390684306)) (node (lf 14027432137) (lf 765686710825992200) (lf 14027432137) (lf 14027432137)) (node (lf 2023667) (lf 8707809049979369701414) (lf 2023667) (lf 2023667))) (node (node (lf 972878685320454280) (lf 7379517363785671557136) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107765) (lf 8043681238323460374586) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 747674510937079820) (lf 5973385289) (lf 5973385289)) (node (lf 139105067163867) (lf 8707773037675025088580) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 100617059377319) (lf 8855401009271242670104) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 88520216395790) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054863) (lf 765690008958222350) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 1107996566927294538) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083657170950) (lf 3490125) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 61027123585067) (lf 6862963501421172195358) (lf 61027123585067) (lf 61027123585067)) (node (lf 121509793849485) (lf 137449758998632) (lf 121509793849485) (lf 121509793849485)) (node (lf 68726792233005) (lf 9224281854147646013476) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907356971112272592904) (lf 981891931620196380) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7986470967) (lf 9150485872852442087464) (lf 7986470967) (lf 7986470967)) (node (lf 8043744303020015894674) (lf 9224263824355973709832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 9224480013630762303526) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120957017759884) (lf 6641530511643681980440) (lf 120957017759884) (lf 120957017759884)) (node (lf 4228341807) (lf 9372026973210245202010) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 7453376395475658784780) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 1098986069003452484) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101716168335497) (lf 9150296715071022415900) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211393167559) (lf 1157518573862993958) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 891790798927478798) (lf 778329) (lf 778329)) (node (lf 3457297) (lf 9076897078030818508882) (lf 3457297) (lf 3457297)))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780147877691534) (lf 8855247890182446678046) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 52232104534031) (lf 7231763262812585050120) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104127393965) (lf 1125990074984284196) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252833928) (lf 8043465042451602014224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 9150395803058917769260) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206597) (lf 1107960283043528712) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672215) (lf 909820590197129258) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270367) (lf 9371657641756916432920) (lf 270367) (lf 270367)) (node (lf 17114325151) (lf 945844441561317384) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855819) (lf 9224317869750525509644) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872510601273245884) (lf 9076743949046417866822) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 102816082665643) (lf 9297933718055750565916) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614601) (lf 93469293740074) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810593) (lf 1062927584633618446) (lf 1810593) (lf 1810593)) (node (lf 3178789) (lf 1126035154961088622) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 106662426919044) (lf 3408175) (lf 106662426919044) (lf 106662426919044)) (node (lf 59927477723149) (lf 7822257242551085383708) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410416439435) (lf 1107994370789785670) (lf 120410416439435) (lf 120410416439435)) (node (lf 860231) (lf 9002758795676143108132) (lf 860231) (lf 860231))) (node (node (lf 7527046286980976582788) (lf 3449251) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12282405011) (lf 7600959365160463040542) (lf 12282405011) (lf 12282405011)) (node (lf 5436465229) (lf 7748380183268449107976) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991730552880) (lf 8707755006783841157158) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1252047977422454790) (lf 6641602564839673528336) (lf 1252047977422454790) (lf 1252047977422454790)) (node (lf 138001394393259) (lf 9371900851529957670964) (lf 138001394393259) (lf 138001394393259)) (node (lf 135804116164807) (lf 6125057699778824273932) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 1125993373519167530) (lf 2056315) (lf 2056315))) (node (node (lf 125906229502117) (lf 7896026202248525037592) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 1107974028415385612) (lf 1728707) (lf 1728707)) (node (lf 16980353243) (lf 8707601871202370748430) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 9076743951245441122378) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 9150566931048665137180) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 1098993768604794962) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129453998121) (lf 9224254832549881741348) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198713999) (lf 3408255) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094074917) (lf 9150566932148176764958) (lf 4094074917) (lf 4094074917)) (node (lf 14027399313) (lf 7453367386077380771848) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 9224317884044176670758) (lf 2007157) (lf 2007157))) (node (node (lf 6107389983) (lf 7600959357463881646096) (lf 6107389983) (lf 6107389983)) (node (lf 12685107381) (lf 8043744288718243676218) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 9076545758776975998988) (lf 5973286937) (lf 5973286937)) (node (lf 140204578791611) (lf 9224281871739832057924) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 12215238823) (lf 6346391615862070296604) (lf 12215238823) (lf 12215238823)) (node (lf 7822338331541218279556) (lf 747687708901818404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523603999) (lf 7305793436785970806798) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 1062964968028962898) (lf 3326217) (lf 3326217)))) (node (node (node (lf 756688309946753156) (lf 3162451) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 97318524510375) (lf 6715398556030482104350) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 135250735710318) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 9002956954059747770404) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724190736521) (lf 963877533915988008) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 9298239969427482083368) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 909801898902110216) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 882798992835510314) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302559) (lf 7526974227183351070744) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 107762945105988) (lf 4228243487) (lf 4228243487)) (node (lf 6376087627) (lf 891789699415851020) (lf 6376087627) (lf 6376087627)) (node (lf 114852675792886373586534460) (lf 9224480030123436720196) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 828759099802173604) (lf 6862945485923151052828) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 117661570228418) (lf 945847192018108454) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056861) (lf 7748542316153569624078) (lf 1056861) (lf 1056861)) (node (lf 3195157) (lf 1099008059235991656) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1206988891270283277) (lf 3244397) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288702993) (lf 7527091324072197799966) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 639585921259388936) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368015970476) (lf 7748398214159633039398) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704687641) (lf 7379400270195359711248) (lf 5704687641) (lf 5704687641)) (node (lf 16711622839) (lf 7527172396562072010796) (lf 16711622839) (lf 16711622839)) (node (lf 1098997070630109380) (lf 1098953083654619144) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204310192311) (lf 9076707904856236048426) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319071) (lf 7822176175558769311768) (lf 1319071) (lf 1319071)) (node (lf 499761) (lf 1098966828892192776) (lf 499761) (lf 499761)) (node (lf 1126021967399051466) (lf 1107962482066784268) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 115457138711704186634616894) (lf 1098987168515031110) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 129204227498123) (lf 7527055294175667142684) (lf 129204227498123) (lf 129204227498123)) (node (lf 972891882211819716) (lf 1107978977626996778) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9445732885817342951584) (lf 1125977980356329486) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3326245)))) (node (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 9297996768450533867548) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058123378647646346) (lf 1062960573539254346) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 909351) (lf 7305676355290286866468) (lf 909351) (lf 909351))) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308936851) (lf 9298059819944828796958) (lf 16308936851) (lf 16308936851)) (node (lf 5436448785) (lf 9002758780282980319240) (lf 5436448785) (lf 5436448785)) (node (lf 140753663295664) (lf 7748542329347709157414) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 204809) (lf 9371720687753653223440) (lf 204809) (lf 204809)) (node (lf 16845856939) (lf 8043618185729653817398) (lf 16845856939) (lf 16845856939)) (node (lf 1108004270019068102) (lf 738667312084975628) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69827243499579) (lf 7748524331441874059332) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1026919682362613892) (lf 7379535382582227583000) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1459212463857270853) (lf 765700456868823054) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832803997) (lf 6272640660667535507470) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 1098989367538286666) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133315338247) (lf 3162443) (lf 40133315338247) (lf 40133315338247)) (node (lf 8707655931444491223180) (lf 6715371534432717832222) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 1126015364221583442) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 8707755005684329529380) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394321764490) (lf 878288798956634136) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685058213) (lf 7600842277067709333544) (lf 12685058213) (lf 12685058213)) (node (lf 1522266157846528083) (lf 882780301137838088) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407239156768820) (lf 1107976775717945382) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 155037179789342) (lf 7600977371862391160848) (lf 155037179789342) (lf 155037179789342)) (node (lf 12685058221) (lf 9371927876426256826426) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 765688909446594572) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034555501134010) (lf 9224317900536851087428) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 57727112241161) (lf 6862900449926877265948) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 909817295487451172) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 8707745986390446866446) (lf 14967070879) (lf 14967070879)) (node (lf 3293453) (lf 1126015363751673938) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900812294652559497) (lf 3293523) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 96218744414351) (lf 7822203200455068467230) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 7453115184498247565320) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091621) (lf 90167336304676) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114908697059465) (lf 981891933633462330) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322663) (lf 6862999537914772619308) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385285) (lf 8707809033486695284744) (lf 5973385285) (lf 5973385285)) (node (lf 9298262528114529304756) (lf 7748524317148222898218) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 4228112399) (lf 6198817661073102192664) (lf 4228112399) (lf 4228112399)) (node (lf 12819325103) (lf 630578723279699976) (lf 12819325103) (lf 12819325103)) (node (lf 8255135827) (lf 909804097522712588) (lf 8255135827) (lf 8255135827)) (node (lf 139105067180253) (lf 909835983762571334) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 828759099802157192) (lf 9297915703657241051164) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 57729259986953) (lf 91270270533670) (lf 57729259986953) (lf 57729259986953)) (node (lf 106390194915959185433296928) (lf 9002920913168100835342) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326229) (lf 137447141654632) (lf 3326229) (lf 3326229)))) (node (node (node (lf 112709673787531) (lf 3457393) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702701) (lf 9150404802561591132190) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 7231862342004387381256) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 9076563787469136674854) (lf 7584211023) (lf 7584211023))) (node (node (lf 151738242203672) (lf 8043483056850111528976) (lf 151738242203672) (lf 151738242203672)) (node (lf 12416524441) (lf 7600878309163263246382) (lf 12416524441) (lf 12416524441)) (node (lf 5973401683) (lf 9224470989938833129480) (lf 5973401683) (lf 5973401683)) (node (lf 1144050111280234678) (lf 9002956957358282653738) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1351717) (lf 7527046284777389129752) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 1157515273583230988) (lf 1564849) (lf 1564849)) (node (lf 6241869909) (lf 1098955282677874700) (lf 6241869909) (lf 6241869909)) (node (lf 1153061709118619838) (lf 9003074066341757288518) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 837765199746654346) (lf 7379508363183486566428) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 972891882211819656) (lf 107762944901188) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1990891) (lf 1098956382189502478) (lf 1990891) (lf 1990891)) (lf 3424553)))) (node (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 7822338307344378200092) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921869) (lf 1126010968322555978) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121098345) (lf 9076563786369625047076) (lf 8121098345) (lf 8121098345))) (node (node (lf 43433863536647) (lf 3375485) (lf 43433863536647) (lf 43433863536647)) (node (lf 16308986003) (lf 7896161313535881281566) (lf 16308986003) (lf 16308986003)) (node (lf 14027448525) (lf 7453250292487068925960) (lf 14027448525) (lf 14027448525)) (node (lf 16443662547) (lf 9002920926362240368678) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972893705) (lf 8855220860888101011472) (lf 5972893705) (lf 5972893705)) (node (lf 4094124077) (lf 7896161326730020814902) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 7231871351402665394188) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140459) (lf 9076689904751377694788) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 3154452519) (lf 8043681219631762702360) (lf 3154452519) (lf 3154452519)) (node (lf 117111747322053) (lf 909815644944941070) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 747675610851360782) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 9003074068540780544074) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 7895963155152276619294) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 17247879272) (lf 121509793849541) (lf 121509793849541)) (node (lf 1126029664986939562) (lf 909817291662245924) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 1187857) (lf 878288799225069596) (lf 1187857) (lf 1187857)) (node (lf 134702859460773) (lf 7600959370658021179432) (lf 134702859460773) (lf 134702859460773)) (node (lf 120410953392339) (lf 891787499989942280) (lf 120410953392339) (lf 120410953392339)) (node (lf 134706483601589) (lf 1098969576329035814) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 761885) (lf 9298239956233342550032) (lf 761885) (lf 761885)) (node (lf 16980091053) (lf 9371909876321398472788) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 8707745985290935238668) (lf 14564368537) (lf 14564368537)) (node (lf 9372076526007534436538) (lf 1107993268392362052) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 97318121824421) (lf 7822131141761518780444) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528711) (lf 90170758905892) (lf 4899528711) (lf 4899528711)) (node (lf 17114587343) (lf 7453376396575170412558) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 9224435001823744327762) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11476787339) (lf 3375457) (lf 11476787339) (lf 11476787339)) (node (lf 855780697969082534) (lf 6862999530218191224862) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1695823) (lf 9076428662987640897544) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 9076861023945032040484) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6493974569610265067656) (lf 7379382255796850196496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639449) (lf 7822230229749414133804) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 9224317867551502254088) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511255) (lf 9002902914162754109482) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 122056529404046) (lf 7526983234382605828120) (lf 122056529404046) (lf 122056529404046)) (node (lf 12819292319) (lf 765700456466169864) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139083) (lf 8707809035685718540300) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131228) (lf 945864780378947654) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1342104577880981547) (lf 7527046286976412385308) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 99135754527527676485877768) (lf 882798996258062378) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105567) (lf 945833994456023054) (lf 2105567) (lf 2105567)) (node (lf 3244315) (lf 1108015258624966764) (lf 3244315) (lf 3244315)))) (node (node (node (lf 112711552868493) (lf 3178869) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 7600896314765679738910) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 738665112659066888) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856700463) (lf 8707745999584586399782) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5838725145) (lf 6346391609265000529936) (lf 5838725145) (lf 5838725145)) (node (lf 4094124075) (lf 8043708253324154880046) (lf 4094124075) (lf 4094124075)) (node (lf 5839151175) (lf 6272532573176966791180) (lf 5839151175) (lf 5839151175)) (node (lf 113643749955258445145505848) (lf 93465871188010) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 160532187643941) (lf 7600842268271616311320) (lf 160532187643941) (lf 160532187643941)) (node (lf 1548449) (lf 891801246301208588) (lf 1548449) (lf 1548449)) (node (lf 6241820749) (lf 9224479999337111142412) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 1107994367904038982) (lf 1056895) (lf 1056895))) (node (node (lf 1053944579064422538) (lf 9297969746852769595420) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 181424653697099) (lf 1107993271278157892) (lf 181424653697099) (lf 181424653697099)) (node (lf 15906676933) (lf 9224470993237368012814) (lf 15906676933) (lf 15906676933)) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p36470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x442e02d9132a08b05cc88c4083867a020a447c063208920660dd837110321fde44787f6903f1834759480786e2175c403881ea207166c2294815902a0dc2245c3711042207a242c059019e0222133c48b0bba1212130c26106ee099a456c46b20152036456880ca09f017c881483f80be442a38dc71b209e20fa899c637044607f23cbc797000144c612b81ae98a330fc3068c50a25f095c2fd912d853606ba895c67b166d2bce02f80bc9597030405247bf90ba1efa561cacb0c562b0a52ec5590805227638d903909792016402871b1026227248fc67b123e026452e493795da1c4c579491b923624dc0508904923b44a448380a1123944a604c809b14b524be529892ea017054401387bd814e000480587bc8d7b1af436385faa24f0a0407143f58b6a1df21f9c3f30bd20fd2892c4a70b1a17ba347c7850d1d448e25780e2a2431b2c2ca8762a23f1e2417a86c30e1105360b8814ca13f079c84f511d8d4e03a4266511b865a1d3288cc2ed221d445e2ff83b0a22b17fc1da51138a6a16e425085eea05700048158130a2230174209510f8a720492886c01b001d0ece1d783b30bfe1162885c25703fd21de43b839a837b0b940de510988860174043510790f61f2643487c8a20b09d424e80c8a08315e4820510384ae02f2880c38b002a0f941d84a338d3617ea50cc3e500a927a630185fa939727a45198a19025e272a4f4c9e9151a04ac59b50ff871617ea81ed03d0d2143f61f2805293d304b40948ab2922f0c1c0f148fb93d223ec036891693d301a403589e8a1f70f94028488b865a16243a5888b0df943e625f84eaa1ef018c00750f580be003a879c6070765436e3c5878705aa436a878c81906e143be1368690a1db018400747c78bae032443287a38f461f1a875c1c321c943a624383cea1cf181436850e58c0a065a871c39d21c3431c0bf47cb84ae06aa3d3c7a70f95437e074800ea1bb0e6443bd0c702f91b663d188768ce7005c160466f8ce617c433746d38db217cc36950db8d4e1bca86cc017001d435e008800ea1ab004c00750d382ee0b023fcc7a70ff14346040800ea19f017400750cd84ea1274348488b9116228645188a0a1970e74864c82d0fde0602863c7ed1057217441550c58d3e17ea861c319054543062f98ffea17f12f442ac00110aa21cc3cb50bd9fe2214a85dc1172173000402387a90f1d42de3f887a9912a1ea285ac2b1030142ce2a984baa16318a41cd50af8f0e16fc2f750ad84fe060c0e649e7a15a0c8c18f89e6a15b276c1958a16a1570dc437f87a110314276253909ca153164485250a78bae1dcc846885ea14b0ce40a448ab915622b444f50a3866605260b8814895fb2bf42b550a18d3a17ea84fc277047142761cf83f0a13714ec276488d871212842d99097111a17bc202853b076941fe3c6907e8bbf177c2f08386a1330e7c2c984548d331e3434c50978b1616341da4817902e0dc284ac2a70d5a1a84276488d894222342f7509384560e1a57ec4c709921aa42b74a8f8c2234f2529ca8f013602645294a8f951e025c57e509187120eca847d08f06e1057e0b7815e911b0f8c24148678d461bc2403c7a710d51e863d0888c8297228c403408382e2166c041814a8f4b1e9443385d6886f0cac2c28647042610dc404884790d2211a847c815211b22b445547d9912e1f62845ce530aaa391a844c5410e15421e25d8137210b214c3efc8870fbd420e02d800ea1030c4c35582d1054541fe2568698a0fb18cc338507b86260b4483cc6ab055141de319866c96ef2ddc5ba8386a0eb09fc19b8183046541ce35185faa0e301e4007506f8ca617ea836c33704fe0e1a090c173024105760b7815ca0d70e7c1fc50698c6617ea833c5b70ad541960b7817312ad2f1e5e28bc7070d418e1c5800e907720ec3ec48018fc221cc40050618c1a391282fce450c26390282ec3a10bf5416e1ff9007a00e078a82cc5ff0bf5415e1688386a0ab1aac2fd483982de0d640ae47bb8f76225c41c5053880241463ff8852a09f217444d504d8c7617ea825c63d0bf5412644387bca08f08fc8215045871a18f420c50438c76410a408c8ad1021410e18b81fea0830ff421943c987160f223b9c77f0ee540fe3c2868f207b0dc443b8879103540ee3c087850c9140e64298899910e226281bc05b043a021281ac6050bf540ce35385fa90b722b442d48578d4e1bd2425c8ad10950f3e1c583ce8f3712ec42b86bb0f36220a818c7fb10db225443647db90e61f6a817c0e90ad940b680684028f271e4c000502ba0161f7a80ac05920291e7e3cf8804a053200c3ccc0010f361e62813c403204b401c0f247dd82a204dc05387dd2047225c3dd483b912e21423ffc88710751e563ff817d0f2a1fa23f7c79f0fdd40861c6801908860ed280fc7e70ff54076411884e9ff300047fc81808f9b22543e6501b827604d280cc85d10ad405e4398854a02b00640075013827603e2808c00f03d606623f3c8950fcd1ec644a87b0a01f1004806c0011076402e4438792a013400c1cc50079006401642e883ea00720dc411c8951045400602c80cf01713ffe07482a89ffb05fc7fdc0011ff31f9c44a878e9fef08342158ff5827601d27f9c059001d3fc644387fe8fe7225c3f94fef848a07927f6c49904e618bc3474feb834e073a7f4c3c707dd) (ReplayFast.packedGroup 6 0x48063ff8400a3ff0aec15251fd8a6a16f428a51fba30a458a8fcc547097547de00b8ff2872b0e541e883cd236713d48d951f5803e32528f9c20b00e547c625c91ef87a247b627a83cca127183440f90931f61465e8cb88408dc3184c370860d1cad47ae0108792a283108c1ce408f8f2646c43ff91408117023c001808aa3cf3fec0be514f858645e2370c6e1226f186489ac60d1ed91b8640f8209229e18343708f3b084644da370c60d01d230ec61f86a90db6479c26784e31fa60ac485a9135227e1fa43f58ff110d6078c0f086b90d760bf411f86e10dba1d040d582eb23d217c48ee81d706ee0df413f82c115d22b842dd877ca3d31cf439b836107e9479e35484c9099614242a3856307c20f2c22f91350805479619d8766a3c70bbc38451e181d20a9a8a7d14f23bf18347d851dda2020f9420d9014a3b71fa48eccff103c5475e1f283cca3ab021c13b833d0469474e09780a6a3a3151c26584cf239f46141ce51cd9006472e415900523930e648a0d14107fd462e30d918aa38f46e426545638aba158c2f751c580320ec28e1c61b0c1a39f28e0c603076146fe3068ea4a37b138c8ddc4c9237300141da51b78d52133240fc61b103d46d64118398a36712e4429884f0ffe208c1ff9141072946c68c28398a35f00843cb51ad89521a628d5c4032337414425d514f8c26453c8cd51a989aa12e28d3c55522a5469682884028f7f1efc40151a390aa12e28d0c3b5233f133c25d519d8f7220b28cdc61b2311466605b827b04bd465e3cf81e0a32b00541f29090a3270b9c403473b87c20f2a39cc73b0bee1ce28c8c1b302f9463e12481e0a31b184c706518b8c32184c74851898c26207a8c3d01f03c146164118000a307090c0f050938c1a424a8c0c2c322ff06c40d6517d838606428bdc6f90d71424e84986191ed942b685681c3057e06ac0d6835d070d424e849914ea2f3045c01081110fb61e5a849c6db0a02424c2aa91551116214c3ff84010806106c215842308be35ac79d83cf002e0f8c84484b309da176428a5093987630fc30282bb210215548aa888b07a2214c42787ff104610048b4842b1e7635ac00d82bd21ca06640df9092a2ef007c3cc5175861a0a9a15ec2bd038243928b9c607143145c625580e4a2df1c742fd414d8b3a0d040a6516d85fa078a8b5c1bf035545a62118398a2cf030403951658412457a80ad0150795458e21184d3073945860d8817ca2bf06e40be515d858606ba8a7c6190c1a3db472b82090aaa453c89a915b91164566201915789ea117c1e751558aaa0f2c1e6845f09ea454e2019051111544de89b845f07960f441cc8827105a3fc43f79132a2a31e4c0008ff10fce22560f1818105fa22528a7c853109e45367f887e72265452e0108798a29340643f65147867e1d9a8a2c2c3227f06bc0d6823f036244fa8a1c23f035d45061e8845f079544fe3ca81e0a27b1a743a9873ca277133c1d75139803e03043c987b300e544de104842307fe44d641b88410fce1e7c899c17d224f0784891c1b1047e06aa890c3890d3a27a288dc201033143f626884b8a1df1e9445950898c0e0ed2836c2fd03c940d6303801b0769405622f83fe9433006c0cc491f897240741ce48a38d3a40d244bc42b07fd225615582a69117155425e4887a00a100a440c6d910c121fe2c6856c90f31a1448f43b387120eca439c781111521be00a8a1890d3005487e485d8f02446a419c78521dd2086178906c8e031e0c38046ff8f061bfa37dc7830df51dbe3bf876e8ee31dfc3b8476d8efe1db2062c16d0189031e0b680c68dfb1e0c37e47498f021d22066c16d019903260b680c88d171e1434546918f0a1a423a5c7810e951d3e3c0874e8e8f1e043a3474d8f021d32346c7850d19202e410880a902721a4419479d90261e723f2c8130fc91f5e40987d68f73204c3dc47af90261eba3f1c85d0fc51f5642e87d48f6f21743db47ad90ba1eb2426c8791099211643c88449087228c421486b90e622023f0c8730fc11f4e43987d290cb221c43747b3910e1eca3d5c8970f55218e44a887e8baf21ac2eb486190ca175a42fc8630bad207643085d69037217c2eb4371903a0dc23c7c81b06e100063c780008f3b1e7400047918f2200023c3c3892029032e0b680ca87eb1e1c1fa47898f1244823c5c78b211144760ba9126a23305d489151098032442288bc38f2239443e0b9910ea1e7006c87951158712445a888c38d2221427e198909ea20b0e2488a50eb82da4412866c785219942b600990eaa12f0e2484b509d8a76427284cc2f1215940de25390988f1b005c81b40e782ea039a070c17501c1037e0ba80de81cb05d407243b187120ec2071c17501c5051e0b88146828b05c40a24415871a10520b0c16f02c11a5e3c686968d2b1e3434a46938f1a1a4a1d7c389075d0ed61c483b489930e3c26444c7871e131a262c38f09893fb63c28fec875b0e241d643cd87160f321e5c38b0795132e1c784ca899b0e3c2664411871a104220cc38d0831049e0b98126824705cc091412582e60492209c38d0825105e1c684168ecf1e243b3470d8f161c323bec7870ef91c2e3c5870a8e131e2c38447078f161c1a0b1c16f02c51dee3c3877a8ef31e1c3bc47778f0e1dda3bac7870ee91d963c487648ec71e243b147618f121d823afc7890ebd)) (q (ReplayFast.packedGroup 6 0x18dc10d837d03fa000c0cc833b25f1116e031841488af116c2f28456a2fb004c8be53418de61bdc29b870ca67f16fc3bd533d866602123d7c7af10594cee28786f6a6730f541cc533785f2075a99ac5bf0ef94cce08b8046a2a7154c8a9531da63a20fa998c567236d4cbe0ff833103f54cb6127828703554cae93b8266a59f1cc496751258a6a4492994c46908054c9e82884bca64b18dc2fd46e585de490438686e524b94c8e18781fca63706ac98d81fea64310fc1f185eea63f018c31e9273263b06ac98dc1fb06aa4c661759312a62f07fc98981faa62b0d7c2de81628f7711a4053c4030f76029a93bc63d24ed4c4e13f8331070d4c4626d839aa61f12ec986c7d710b14c2e0ba81730026070c027530982ea05bc9825307a6060e72982c25701694c0e80e84ba934b0f4402b496182ea05bc05a48e582ea05bc0b989a511ca02644b053018d5a132297fc66b0cda0cec97ec5990ec54bee251827d0d2d4be6338866b25ef12a434b52f5895a1a4a979c5bd02bd4bc629992ef8b7217ba976c73105514bae2b38416a5d31aac15352e788460ffa972c2bb05454b8e35582a4a5c301640678011090a021c96fc33d02914b760308639082d4b6e177870ca3c71bac8f152d98a6e1c2a96bc533097e145290ac3370662478428a45d38b9617442e987130696485296ac2f90e19052e2c488a102961d34183821085c30b8435986fca59f16ec96752d381764b462de835f02c14b3e1b086ef0ef1490e2209242a59b0cfc333876493bb151417d812692232774034806d122127764ee806b11dd4b2e35082b905454b262a281249573151438649cd92d22ae407689cca38b113c8e252c780b607ec1ab81fca58b16342c984caa5870234043828101c94b0601390230fb2029c8ab8112a4370b3c0d64a7594ea486a856ca752159158e53a8562a24b29d4892511394ea444a446ca751119208653a88208bdf29d42f7438794ea0e1a95fc6970d2609f495ec21903f54aee8c2839aa5731fbc0be52b789ea0f12586d297156127fe587867516112626586898901da27fa95ac12b142d4ace8a484baa1c343841cd52b1838606b2957c47b08314ab610581e0a5571f6c08652a9938203f44a94949936a03fc4a452a78d524132947c6a3209928865108a9b02522ca2575caeb13be04a45244a4da51e277a523c9af149a04b452352a5819e0142948d2911611046608c8806a547117c950c7ff07fd4a7e00d8194a177008485d489991323fc40f186470e314a7618381e4a53728dc55d80ff12d54a66415839aa52f2cd40948a30a52b08248a852938ab20c1c81352918c8a2b7a947c12b14914a360a4808aa517016c044448580221212944c55509754a1e3d0885ea50b0f441cd528389a20e6a803d00708014a0620d808ca4ff2194325527d80c202f293dc76b11391f7601387dca4f31efc0534a8d8e222a3293bc06303f949d603d80e6a4e7018c0ff527180ba110c20a4b398d12118c59c526f843a005c0ca526d8db61dba935c01303860152933c01324cd49a60c18234a04b40941ff526783860652932c2b102fd498e1cc88230ff5077e4138ff103bd49861118454a4bf121c1e5525d8bfa17ea92dc2ab054948260d89208a32f465c1ff525988360e6480183fea4af208c1cd5255a052079286dc151014d4326864839897a711ec9224a7594ea436c5e9525383624946100817c900b20140f2524f8c6e088c02d81faa3b303a426651078c0217ea0c6c005031a0a9a61fc8a110392f66866910721d5221e443880297a72f645e98c3e97b3182c5ec4c518aa612f25ecc61117b129d653a8c50988b47644294a758c26182c6224991932203fc53a4bd38c2e2f4a874c51521d1493610387e702f9492e30e8bc6a493106c33748b18db222c2923c1c30355491631a805d08921052921c63508294906177870aa47f000c07180e1050a015291ec58b0add48ee00d83b0a47309841318279035948de29d853307912e6e5cc8b9b0bdd48d605e80b7246709ec0735231851e06428aec23f22b948be1fc85dd0a2948b62809178a4571ee442052298c26207a90ac74b23bb228440b51378a0212e2860cff123d5424e211839d0802133c2a384caa0af40a40f1481f8c1a1b8482b80171ad610ac105801b1e7630ec61f9093103e44dc8e681e1047e48a282bd1dd1e76108c61d8c3f21261b8432086db103e44dc82b9229047e47340f25057987630fc35482fd218203a48ba91e1055241ec1599057245a48c41c350c185fa1aa42f8860501d243048f0907b23d248548f285d90ef947763708607245648bc4019005226e47748a58ce2a46309dc0ca522f8dc2181c61d8c3f21261aa40f081e504020bf40ca819905e203a41549057103d48ae11f922aa45b415c0d5522b987630fc84986e1103e48a60d581af0382415e0df80e922ea415a913c1c1059606b2912d11b03c5488e13f8238a443009c047521f8f2e1f84099521d82c202f290dc33704ee0e1a90cc4db1ac5485e00f808ea42b1cfc39b858f23c92e165c28b83070d484e2a38400a42340a40f046b78df21ada907c3e503a946ce21584231a3d0e561ca88270ffe0ffc22f91b3079d45d635582b722e9483629f8124a4170a0c34c52098556065a903c59308b1481625183caa407008c3ce508fa11e1dc28b4c3db22d1) (q (ReplayFast.packedGroup 6 0x5c008817302de25740b8894d133e24840b9816f12ba05c44a6892701e2266c87c899d02124aea493c17313060a340b9898b02de257408380010f521f9c49381b112fa2d6c0d68baf132f06dc5dd497d80021f9c0ba81712362060420d82010115249e023817f16b524865b08bb3004200043d48047036206cc5e481ad058645e427a83cd17e2141416a8bfe8feb04a44cb47f1831200449ea87f1022e2d823f8c1890006005c00887f1124e03ac076839b105a1fbc0c083290fea09c401d93d50bd605bc2f3892101f64f8401381031522298453680c5152613cc365828d0f8643e43578a9714f6228454a85890e2a1d2a494c61716d9249e0c4801700221fc40b78171137203ec490c17502e21e7400091b1105a1f9c20d839b011603bc412c20103011fd63f8838302de05c41c293e5137227440e687f5034e280a3fac17102de26e40ba80b513da025c08b8b588fe3045c5ad4189a7aa0e0c0ba816f02e20dfc1c2837916fa25f43f889031372495c51d80eb27ca29840c48b768fe325f407d897d27aa2df41c1817502e20dfc1c283790fe204a447789f724ae2d5400993eb00011fc64be817502e21fc44778929104a03ac493828d12411fc64be93d516fa0e0c1bf838506f242dc92b93dd16f21fd49ef89f705862d540d280130fe24fae9f48b76a7bb25f492b93d516fa0e0c0ba837f070a0de40b993eb16aa4c2c02b8b7727ca4f740d393dea7d7045c4be53e990461f9c1cd80ef02fd495e0ba8173036200ec02b8b5492fb05c40b9897d129920be92b882ea7cf20a41cd53e388be02da4bec7f5104a05cc4c593e30bc20b545c793e725ae25f29f3c173133a0f342828b7e92fb05d40b987f5104a262c46f816f12ba42dc4be81a700ae4f545be899b09b603c400e8b8d0576260a412c7f505864f848bf8824a7c305bc0b9810702022572412c17327c21fd49ea8b7d27ce070c0c48b55022e011c4c187ab01e220929f3c17302de4f545be838306fe0e141bc8b7727ca25749f1810b133a43e44cd80f11ff94f9607680eb21c14f860b78173147603f44b650b7800605d40b790b68feb05d40b987f500ae2d545bc93e112da06dc5c350f98bd6179c87c53e382e605bc4ae899f8256267a9f0c7f502ea05cc02b93e08feb2de40028383070a1fd416182c9171e1a9c1528189039d1fd60d8800302ea05bc0b993e311be25743fa90b7847e025c05a8b728feb4f545be838306fe0e141bc90b716aa004c5bb87f5005a06923fac7f50fe220ac3f3839b01e205fa85bc023008e42dc0d253e383624f545be838306fe0e141bc80ed01d643845bb801327c3045c5aa49f780664f545be838302ea05c41c2817311de253401a803b13a24f7411f93df0586069c0e68b79031206944fb87f501de4a629efc17302e225340b789b9140703f450153dd82e205bc4dc817511de000c05a93df13d94f5600a801916aa4f740d893d4a7bb005400c8b55022e4f729efc09716e54f7600a801916aa4f6e01090b8a7b31eac3c853d580320de41c2838306fe006c5bb93d527af06e45c353d582e6045c4b653d387b60f4c5b153d188920174337872b082d4dee252937aa79f32c466a83d319790bc617882e903594f3600b822f03314f2e2ab84bca793013c02a84af223908ee1648bcc846f08dc1be823aa54300ac23292a10f254f1e1c0837b05d2065c0c8860104714f1602a804f0a6a12bc2f753c384ea1274347451b87160e3425184808a2f146c2ed8516a78317b42f583eea77f0bac13c81a703a94ef617386fca777170c0b1531581d21ab498a883905514c5635680e906be4c540b185b709994ee62ab84baa76f06bc0d682a505520d5c13c82f105720e1a9dac53b0a660f329d9c50d079d4ec637b86f30a161c3214bc5f3052e0662116c5d90bca121a115c22d044e0e1a112c22504560e1a9d7c4b9203b40741cd53ad86c216ec377877ca7574b4c1e7478986761e229d4c05904b602d41af81aea74f018423d8414a2270e2c1e391132476164c8795205a692481434b507fa0fe481434c53a587960f3c29a83f8a74709f497d934907954e869a486970962014a9cfc63920e54e7627f84b8a737136c1cd80f727331f5c4165397822e03ca9cac59d02914e4e2518692a723181c0cb526b802649ac9c7c2ed03594e3602d938b843a07f2935c04f223249aa9c4c7610ece17642c7877d0e7d4e1e1fc83cca70b163c3b2538383fa07fc10d8215270309541c3537f843e4df6300866c94671814519537b84f602bc071537987a60e629bbc21d043e11729bac63d06ca0d6c93953738a8214f487953718c7a0d741aa9272a6df0d9499a536d8e721cfc34e8766a6d7006c30380630c7a4d440cc819503fa0cbc9ab5369866a07f29b3c0630c7a422422d5113a22616e487985330bdd422600d86072112105c91d853b0b66162c25085eea6cb18f422d888f26c70f2c1e791258b6244929b0c6890c954d7e10f86010ce14d4e00b821d24de4d349a98198a6bb154c8d5535b987e1d2a9acc23f03f54d560fe81fb032a06649a8832f26a94d4e1979352a6af18f493b81fb26ab0d5c9a9c279070d2096412839aa6a306641788194a69f004c0e58196a69b087400b926f05e206629a5c7e510814d262568696a68f004c0e19342a68b164c2f75343832a0cdc0cb52f98c02) (ReplayFast.packedGroup 6 0xde4374c6e90ef90c26294812902de23340b88309068e0d141a58a5b14e6272c0d3908f0bc20e141bc8814a11f069c1c1837f0bce0e143b287670e3e423a40ac77d0ef6097c351863b0e790c26294812902ea05bc48385ed070a0c2413a88ae861314a4094911702de0c8428f85eb02ca122c454944f14ca0c2455792d50d5e1b0c59788118e962ac2184c529025205bca278a6512c6059488b832128822ab440a8811091622a41bf85e706121d9c36580ed1541513e29480eb12c50c2629483210252147c0b7817106fe0e145978ab110ba1d2c359864514ca291c0c1823503b20c22a26c03d0936512609d80cca22f05bc3c28a31a8822ab2457c699155914a64b1817106fe179c2948a310ece22bc517c6c30d8227ec0778a26915f179c1bf81710a5228c43b287670d3a05bc4e18349118e258c2f68385145e1a6451688af0e3e445c18e89fb0d9217ea88bc17102ea23dc13a853105ce1e0c35781650916224c30f8700a11f228c0e748af82e205d447b83850bda14a45188963145e0b9c34c8a2d04ea1e0c2f3837f0eca1d9c34e816f13860d2428f81650e7e272c31d85af0e8a0bfc24588b50edb1b743b7474597d62f9c3448be88a5305bc0b889c30692258c19188af145e1d0417385310a521ce43c0817102ea23dc2f081650bda0e141bc8699145a09d424588930e8a1bfc36d877c8e8b05c41c285ed0d32187c51645298f0205c40ba88f702de270c28f85e102ca17b41c28379189614a43bc89cb0b5e1d1434c8a2d04ea1a24847474582de05c44e185af0f0205d447b8165288228b413a849d0916201c44987450e0114a636d851f18961e040b8817511ee17ac0b781650bda179c1c28699188e28b434482750c56190c2458a1d144222d4449876d0dfa14a44e586af144e0e7c27486a701d20aa43779116915f0c8c3c0874102de05c44e1834902ea23dc4b1851f0bd60e0c0b285ed070a512439c89cb18961a64385870d188e28b436d86af0d1209d43b688af116a2284245874b05be16044fd944b8d8a289aa24c5e106f21df40b781711386258c37480fd1411147e2f083790e1e1dec28f544782ea05bc4808275150d28560b78171151204ac50a52b582de05c495a544582de05c40b9894b0256256aa21c13b21d550fe5178129155d2cbe09485891561258e0b7817102e6258c0948954926f1e0c1738531250e1bfa28fc5e706fe1c3c3b2817502de05c42f689cb287a1c44495943f0a3e09bc13a893724162cc228fc1711422179c1bf870f0eca2cd42c4832d02de2a142d783530efe05942f683850a3e122c45a87730db62cbc877c69916612cbe0b28173133205d449585eb0706127440385310e162cca28fc16f150a16bc1a98173133205d4495877f0bd60e0c0b282db05ce0b7c58b8b3316065104598849d0e16505436d86eb165a1dcc597851f21dd51062f683850d3150fe0b781711396179c1bf870f0eca50f438885ed070a1a6433a8b30a87b05bc0b887170e262c32388c16f02e21c4495ad2b5151550ee2f085ed00be018c2435439888600649388417274e22341d8543785d20b6227ec4fd235150d69da85eea86703c41ce54318a8e1062a17c60f0c2a395aa16c277047950ae2c6913ca8530f2c1e7942787a213d49d74e2b89aa134c71552df8b224b7aa12c5c102c20dcc1ba835f06b2508e16082a2a8430c2c153800903f9507e103817ca83b185c30e941b8c223db29c3d40f270d50662d88512a82f05a40b6806e8a5314a435886fc8a4314842d385d688b718f422d541585ea1b1438654138502039a272c4e509ce17baa08c441082d029e234824b014d503e1e684a1079d503680f81808d371a6c92e540b8d4618cc39f482f905e0f1293cd27903c9502620b849f0831501e319869d0ea21cf2a02c015075d500e2518696a8030e3c34f9106a7ff007c234902ca7fb210420153fba02e4fd29fcc4d122f54fde15d86a10dad4c6600990f4a5e3110c20950e586aa066498c90e4a36f127c35492c50d5246dc97884caa7eb134c25d53f38a1e0f3a879c38921e54fc6103901303024fbe3e987eaa7db00447f950398aa612ec81c8718a7d7490c2d98416a7cb30643058c14a7c305d40b8837f0bda179c1c2845301164cec11a53df800a021a9eec25f01694f560ba816f0c3a18545eb930517d54cee0ba8171002e021a4b7c50124f5242e485803d12dd2e6e15d90e4964b014400981ce9643179c2f685e10bd62e6c032801107f22d641ed8188955705d40b9801100a12aa65d1860b174d269e0b7817316422aa407e89a6935305bc0b98b25155603f44d452bb8c362f2a92bc7430f35492e30b8c0aa1f305d40b780b6a16f17ac0ba85ed02e6013c02b801507dd2ffe0ba816f152f11ec05b4a618c3a2e52501c1b1009d27de3a184db05621aea4f6c98b133f187430a8bd6933b2fc430a8bfa9317302c4c1c617179525f60ba816f02e200140438405016d25761ea8188926b1ab416a933a92672f3430b8c18924f0e0c1bf838506f2492c5f0492197c20f545af48ef979a2d948c88bb691bf301c30a8c2a8feb17ac2f085ed0bce2e6c2698ba0831305d40b7817102e64f540c488ef11be240c07689310fea43e409589348feb05d40b7890302e6237c07f89328fe30cb43a5418983124f543f8817302de25740b8894d0fea)))) (q (q (ReplayFast.packedGroup 6 0x622365c06102ea05bc0de46758bc20de43bd464585aa06ba321d3270801174e2348249232d174617385312155147e3bd82e385c61c543898ab285c72a3454242e180b243e20dec23f0169056e0b8815b037a04bc0b7812d2882271428f837f0bce174c3b382e302e2056c0de812f02de04b417089b30bce0dfc3b389c9064615ec2e8817511d251044e2849d04ea1e140b989430a3e17840b285ed070a0de43be877b0d961a8c39e881d10c218e431d88a10f461d3432186451376291c22c823500ca060c066803b13590b860de816f02b604bc09681710bce0dfc3b389c9064615ec2e8817511d251044e2849d04ea1e140b989430bc205941bc82df0cea1df436d86cb10be201c3d0834505c226d440a89c68d9705c40b781731286149429889c106d6271a33ac15b037a04bc0b78171025a179c1bf87672882271428f89cb0e7219d462945d38ba205c40ad81bd025e05d40b7812d11d251044e2849d04ea1e140b989430a3e059435786cb139215ec191874b114e1e9429585250a6226fc4e089c70d8a0dac4d989cb05be174a365c5d102e2056c0de812f02ea05bc09688e92882271424e82750f0a22fc0b9894302ca0dfc2f387650d3a1bf436186cb0d92271c4df85fb209a0b9c29885770e3e1e944e5834b06e20bfc3a246fd8bce0dfc3b285d102e2056c0de812f02ea05bc09688e92882271413a878502e6250c28f81650bda0e141bc89b3063a0b7c37e89cb26da0d2c31c863b06e2122c3e488b50ee219f44d88263012243ac0328459047226ec0358a468dfb05c40b789b30bce0dfc3b288bf02e6250c38f86bd01de26fa2e8c15b037a04bc0b8816f025a22fc0b989430bc20dfc2f383790b3e168c2a7854d0b4227044e589bd0efa1dec37687f10c7217ec39e87670d8e1b24294c9bf01de26ca0dec17502de17b41c281bd12021bf42f683850d32056ca228529142a14c40b2816f02e206f44db857d0ba227d44e585a30f4a21ec0ba8901150e2a2c33a93c2951705bc0de815b0a52285430f8a8693eb056ca228529142a05bc0b881bd136e15f42f081650bda0e141bc89f50d321df454386db0c3e24da50bc7a7289127d60ad816f037a51142cf854f0a9a16845418a7f02de05c44db88c90bc20dfc2f383790efa1dec37687f10c721cf42fd87670d9223023f8c5e10bda12042878c128a5317440b781bd02b605c43f889f50a52167c2d18a8306d6272a2e8c16f037a17b41c287850ba127d60b781bd02e226dc0ad94450bd614ac5409415118303ac52f47f182de05d448085ed070a1bf624e85d08a53056c0b78171037a26dc2be81650f4a229c29445d18d322a1a294c15b02de05c40de89b70afa511428f85eb070614a4357870c8a5305bc0b889b706fe179c3f88a8b0ece1b04192c0ed150106f60ad944502e20dfc2f3812b064a1d9c0de8a15064f1b043618a0f01de27d20dec17102b604aca208a130b4a05bc0de89cb0efe05d4476849d0bce0dfc19287670d5e1d949b68639288a0b9c298861f02ca30543808549250d0c960b8815b0256510450981bd0a3e0b8e39c8c4b18a61a2462341bd82e2056c09585ed070a06f434c8a12837b056c09585e102e20de43be877b0db61a8c1718a15064a15ec50b871f03790c960ad94450a620b9c0ba8171025623b424e82750f0a054c2d2816506fe179c1c28937100e1e943168891139e1bf43578767256a1cf44f383270c7649a44fa42e382e204aca22881501fa28020dec17111820dfc2f3857b0aee285c50786bd0ecd056e0de85ed070a43bc0b981bd13320b8c599853105ce17440b88a1102ea24ac0b78a8502ca056c09e815882b705bc0a98a8482b3056424e8275027f04fc403415984ea05620abc27505ce0cb40ab815982b605641b887c92885055e1968589093a09d429882e7100e175c0ab87a728850b8e2e881bd02e626640b88175125605bc542851f0bd60c9429482e305b60b7c55e8b171606510440a8b31139612742d792d502e626640b88a1102de2a140b286af0d8a1b0c59692970b0614ac9ad45d1837a17b41c2878521dd14a60de8a31064a14a40b9899902e228440b78a850a3e17ac1c18165102e22840768b2d0ba21c32518c16f150a05c41a9834d1396205458b432582e206f4508816f150a0dfc2f38325065a2c0ca279296915f03b459648118f9251322e8c6af0d824a5c2c4874a8a5305d4495827528822cc20dec51f02ea05bc0b2817112c614a40948321120e06f42e385d10b9614ac292853115422a9c557830906d6272c3e287f7091609d451847f78bd605bc17182df1482299436292d48f8b17ac1c1816f116a22a43b786db0e121abc360881086d717841bc86e70ef90c260b78171068a0d2c5398815139506f60b78529025205d4483832112c60e0c0b2817106fe0c24520803b04e20b8c1b589cb28822ab43c2849d115e0d145398815155e18b409d80cd01d61f1453287a10fee1c040de86af21a522be171827100760dc43e4944886d7258c171817502de04a4483827100760c840b285ed070a1dfc1a5837102761f24066849d115d0c260b78529025205d448389630a3e05940b8837f0bce445c184836b05b60b9c16f8a73155e2994a208aad093a20544e5908f0db61bac55385a90ede22cc3d28b2f289f1b0c3b3508f8bd60e0c38548158bc2) (ReplayFast.packedGroup 6 0xc1406587c102b24234936430582e605c44aa817511ee00f401a8a1d23620b8e1cf8c0082b303340b880c514222c34191878102de270c1a4817312aa056c32085eb070605943e187c911420dc43a482e70d5e1c24535414b82de05c40628151138503260b8816f161a04fc2c28a21018a231c2f083790192288c99a877b0d46434a064c171018a2c3409f8581144e05bc2c28a210b8a28441918781027a270c1a4817312aa05d447b8165013203f4504881514d60b9c3c787a3109a032c0648033007a019450e9037213a0fec1db846e827f2c3409f80cd8e1e17841bc816f02e22c3406280cd142104fe0b880c514220c8c3c0813d02de270c1a4817312aa056c32085eb070605943a6889f114e22a4846848b05b60b9c16f8a0914d627ec40a89cb0b5e1dbc3d286db0a56512c384413d82e20314508816f13860d240b9895502ea23dc463815b0c8217ac0b285d50b9a125c24e8a21145a197c326865b161a279c09e874d1152122c16d82e714121b94535413d8bc205bc0b883790e1e0336389877b139503160ad864102ea05bc09e8129120e052c0ac813f060a0d1c0668b0d165e217445288a90f460b8c50b813b0926402c06242e3827a04a40b78175120e258c0a58159027e0d1c52d834506d629ca066c13d12c604a40a58159027e0c24535853102de05c41a589cb068e296c1a28a73060605d4483832102b619042f081650bda0b8c516849d019a291c3338663153601a42c3846d10f61f2442387a5019210d4233809107f6121c54e446d82ea05bc483849d119a17841c283790d2218b452084378ef61df40d3928f04bd033624e8067042220243e480cd06d700cc01d93bf14810b8e0b788cd02ea241c2f0817106f2196c32b865d1536022c3bd877d00d24a3c5bd415982ea05bc09e8129120e056c0b887850f0228b4558865b0cba2a6c04580691691052e0ba816f027a04a4483815b0bc205c41bc826f04ea291c516864f0cba052c3bd877d02af1a8c39e414b82ea05bc09e8129120e09d4516815b02e209bc523865f153601a432e8b0d0cb2193c466896307060dfc39c82e3172208bc07585fb14ca1a84160413f82de04f4094832112c605940b8837f0bce04fc2e385cb0a4a14ac2988aa7154229ac1b587f71396122c3e2870f287a1b043b1413f82de04f4094896302b619040b8813f05b60b9c16f8a7314d6299440a89cb02822c34597943d10ba227c846814b0b522a9c375908e82971dbc36d908e8283056c2f5837f0bce447c361940b0ec504fe0ba816f027a04a4483832112c605943c7881706e2211436c88110296050409f813d025205bc54a815b0c8217b41c281570d1a1a5c51641578b8a02440b7813d025223340ba890702b619042f081710bda0de42368a9d090e12241fd8635078e2a9c2d489cb0ef61df4351873d21562a6c03484348283059409e8321102e052c24588a90f1e1e8c0ba816f0252241c0ad86410bc205c41bc8141019217140338069148e28843338b0d0e9a1c3c28f414b82ea05bc09e8129120e0c840ad864102e2125c24e8a21145a196c32f8b0d148e019c0a541418f1e201c3d18141019104f60b9899902ae29ac2988783086e04f40ba892b02de2a140b28b331662054c0ac48af8b121d3a0abc5eb07061c34518843702ae04f40ba892b02e626640b78a8502b619040b28171280e19d44e5877f16662cc413a81590916172c29588a9165a1d3c3608b34886f05cc4cc82e705be29ac58184370d8a22ba21bc17313320b9c53582db140217ac96d415782b60dfc2f386af02ae2cd43b1863302e6266446b85eb01da2cb427984ed0bfe084e35485fa82af40f453586b1165a1acc5818173133210dc0ba892b02ae2bb4033826f0d5e04f40ad86410bd60e0c1bf85e7058213cc0bb839f04262c9c4088808a07b1abc594c5eb07061c3221bc6af0bd60e0c594928702ea24ac24b815715da019c13786af0bd60e0c1bf85e70d661ac45818b2d058213cc0bb8391086d055e357815b207a2c340ab8b310c9e19640b989990bd6179c0768b2d09da1ab44fa41578f0205d44958173133205bc54285eb070605940ab92878e1a29aa81ec15b06fe179c32987630cc6235c82a4c3f8e9e125c61f488184ea127481e48438cb61c423a3c49d11024332294c84308690c9e294944502b6501c357864102de05c433a89cb064e05bc0b889b706a616942f58383256a1c442bd92870e8d14a60ad94070d5e19042f5838302de05c4096812f0cea272c38b85a3069614a44e483230e924a1e44f908d0ede1b6c385452982de05cc0b889430d821b0c294526982de05c40ad94070cea272c4b18a2f287928b60b78171145a04a45564b338bda0e1434b4a6b94d62cca586c16f02e22c328c9c38506f207f40fc805f04c9445e10f81f8962f404c3e6800094d705bc0b8943e940305bc0b88b1714d604ac50050ef80ba105a875c3ef00a1434e0ad86330e7a1cfc855c6330cc245ba57fc73d0e721a8c99a491582ea05c448a806913c524e60ba816f153a24e404b8afe95eb009c816492594ca249404b8af4957b1a9428784cc955f0e0c1bf86a705aa0a8c154800d0d36441c1604a8d82ea05bc00580b6951714c48c949f5871e17ea4d9c63500ba112420b485f871a441a38fc5ed0bce0e341c484528e2b205436846fd87e2)) (q (ReplayFast.packedGroup 6 0x5d4474878302b619040b283230e9a122c453827504de1e944e28a47092e197c4dd414181920314065812d02de05cc0b8812f12860b9c298817511d21e0c0ad864102ca1c5c2d1834b028227242bd83230e9a229c45487a50916125c24e826f1376271432f8a468283032c1a580c50b461c5c064812d02de05cc0b8812f12860b9c0ba88e90f06056c32085eb02ca17b40a085790aee26ec4df865b0cce27145238275063e2204245862b116a26e43b8876f073e19ec36f83ef137a0f1c4e0414182b60314065812d025e03341a585a30e2e03240b7817302e2250c298878302ca206c846876c819b05c40ba816f11d2125c24e89bb0cb62712065c0c90f0603140ad864102ea05bc0b28171288a14c406586af280e0334095857d120219d44e585a3029600f424d815902821e941b7826f114e1d3c523865d2569052e062816f02e2056c0659407019a04ac33a89cb0b4605d4480857d0d5e0324a2285310f0605940a584970f4a224416f414b818a0334095816f02e2056c06585fd280e232433a89cb0b4615f406494450a621e0c53e814b028219340758a5f01da17ec35f8a80828305bc0ba890102ca2a1ca23849d0281052e0b78a7d14f617ac2f6803307f20e7c19240cd82b6032ca0380c5288a05d40b888ed019a00f401a8a0b029615e42bb854b141a46c41718a0e829703140b78171136e05d4476944502b6032ca03867513960d4c2d286af01920b9c298878302ca052c180889111261e942458497093a2834509865f0cb6279a180c53105bf1b749de414b82e205d447680c5288a033401d89cf02de26dc135830113d503360b7817102b6032ca038675139603144db85a502ea23b435780c9288a0b9c29887830c82059406683051426052c1b7826f13b6197c32e8a0d187e4ad20a5c17102ca05d4476816f136e16941828a1306a60b7c24b814b10862832182c275093a0b7a066c16f02e226dc0ad80cb280e0314a2285790aee15242a58a0d183e1104600839d105a03ec3ce40cb82e20314066812b288a0c142bc8577141e0c240ad80c5060a033409581710af228342bb8a0f1666284c064864102a2032a184c17106122832065c17502e223b424e82750bd6179c06587c910f6433431584f3073e282a184c17502e223b42f585ed006600f48358a0a860b05d40b880c5019a04ac4768b331426169406494450a621e0c0ad864102ca187c3a34301818a511401993bf01fa280216fc15105b7175c3d380ca829705d40b888ed0c8205942e68497141a197c32d89e7256a122c454874c819b0314a22815b0bd605d40b781710bce24044db80cd1396052c16d8497093a29f4543865f0cb6291c39c8067172203b422784f3150103360b780cd147205d448080c9018a056c2f0837905be125c24e8a7d150e1df43bd864d0cb6055a16fd44502de05d4480803b04e205c44db8641142e21f409f8b33150d04fe31690cc819b17b41c2813f018a05bc0b889b70afa05d448080c9288a0b9c3c1815b0c82059406689cb05b6052c24b849d092629f45438a7f0cbe196c97d8a47256a2944194874d06a247720a5c0c502de05c44e582db0b4626dc2be80c9288a14c43c1815b0c8205941bf85e70f4a229c42e92b502961d8a16dc37f0bce1c3c3b1871082b300f424d8141942e175a066c0c502de05c44db857d01925114298878302b603340b788c902e226dc0ba89010bda0e140a08697150d05062f0838302ca0e141bc849d0bae285c3be877b006618cc35182da819b05bc46480c502b617841c1838506f2153c2a685a10b3e29fc541877d0ef61fc437686ef0c661cf488390ab039e4b7406681ae827f1a5ca2340c9818a0324095816f025a2a240b9895b027e03b454086c5118104fe06280c9025a05bc0958b291511032606285eb07060324193870c827b066c0b78171070a0de4048824b04ca26c2064c16f02e2285409789c6818b03140648171142205d447b8275166628b2064c16f02e203144e18151019103362f085ed070a0de43bd8263090e42ac319943b082d03260648171018a28440b789c3069205cc4aa816506fe179c066870f06021d8c357867513961dfc9348a6b0a620b9c87887a1027d03360648171018a28440b9895502ea23dc0ad80cd006600ec01a89d30f321fb409e831f05fe0c744f1817d13f6194c84c8183172620fc5d8413d82e605c40628955019205d447b80cd0076274c09e8a6b05ce1e0c508816f138600cc1a488c702b60e0c0b2838521e21e840a0863302b21c7416dd10703ad05660ad814b8c661aac39f414182e605c4062895513a604f453582e70a620dfc2f387630d5e04fe9de860d0e0104f60b98171018a25542f58a2f25a90336064813d02e20314508816f13860d240ba88f702b617ac1c1816501961f2409f814114d61c24066911f280e27ec5a9831d06e105060b88175018a23dc09e80cb0f920324508816f13860d240b9895502b617ac2f081650f060b9c1b880fd01fe0c7c18e8a091456278c4fd85150ca6198c14889f4827f05c40ba80c511ee04f406587c1211a28440b789c3069205cc4aa86db01fa03fc0aa8a0914561dbc37789ca819b05cc0b880c512aa0b6c16f8a0913f620540a040c9827a05c40628a1102de270c1a4817511ee2c3409f85c50b0a16045108a27019a03244e587390296) (q (ReplayFast.packedGroup 6 0x45e45ac478f81d201742f884150ae21e3c23c8319144217ac4fa4a21a1de11cc2ad85ef143b2eac3098ba6942f37dc3098dfc942b364c3098d909417224c41485f31256282a509c05b060528461b2877a941f098c0d549f5861627d41278386941b120c2d985b903a5282e4f58dcb0c1a370a504c60f1bd928062f484a1094a128c2798b09160a248c3108bd893f708c4114838693eb0c2c0fd8217070d27ae30a86191bf124ae074892a9053224c4dc882913c5279e3058dde93c7377c4edc60b1bb5274e2aa915509760f4480e4829905227224e7c60b1bed272e25c84bb0a0215546ec48298722241c277882892b70e741cd841b07a20f341e584f512b6213c25c495b8fce218c0bf81810d7606c41008741035624de97d866e9053256c41688290fde405c43585f30972140415892650d7224dc3138dec92b70e741cd841b07a20f3427a82b107a212e442787cd0fce256c07b926512c6000c08a81170362015463549c99bee271e3058dea93871f9c411886302fe0e6c31886b89383370430a8dde937326c44d649b78aaa10024dac829202e4e724d8c6150c1e37a24d6cdc312fb182c6e349638fce208c858926492b70ac493290b501f203dc314820102720104046801118d524de16a82a3160220e40858a6292570b5415249079b2224063058d8c877b216441684b9077a0e6a47bc80b1b4123b613d826491af00b43ce48cd9bee13446ef48c987221822463c0e90549230617e8352917f0c5c88548b58fda05fa449c8a51125229e30b8dde914b185c3088de8913f162c2c984169127367c3058d9a91031e7442c888a90c31554201485d89b62ea2426c31706a5211e2fa90d6908b08049ac48438ace15c48db8418902f162c2f7481582fe204631386b8901718446f548098aaa403a278c855277113be27885e309dd1fde43587ea8f831f046d247f185fa08fc0ff47c988360e72181c22106051f1622385ee8f87179c2b680c48f8308246ee47a381d21e8626d8de08f1f0df41988333019701742fa85f1082a032c045477f8a8e1d1a3b6c4150e9f4d8c20c474d805e1d2627f91a28e8f106c20b472581f242d438ec1390402023238bc855097505ae0b58a8a869318141a447118f0a1d1a384c16d110117460b585d08e0318041a246ff82d624da290c05d2871124624885208ddf070c93546ed80322c82372c63327a11b6630290e48d8b181c88946bf80c64d5a346c35726a519d61f093208cbb4c6c0d74659a1121052180c49f0601195e17593c68ca311049f5464d801225f22eac05d12c1173612a81aa8b974c7c0d745c9849e45aa2e3c011254916be30191bc8b47123c820459f8c6e445a2c2c6352821160630293f683a71ab48ec41d183a60e040e84297800a0a5a2bdc061152d15de02e92f08ae716c496b45718c724baa2a7c05f2611153602f93048a931a8497245318b12217218fc63d063d04fe300813e81930d6c064452b8a7a5052292c06117fd146e2df851a8a3f18049e6449786ce4eea237c54125a90bee17d8ab888db0e249b944678a6e478a21bc5ff238910d6074930086e30bec964436f8b324b321b6c63d24e50dae3568ffe86d3181c91d43538d5a47821a8c38d20950d2635082bb25ca0a9417e800524490d1631b821f032606640018005002607ec9df82a486530f6c1cd4327835a06bc0e081bf27010c9618582b705450c8e17b8124863f018c20b4309867e0c162ca8764860718ec99143018bca17a425083b1075e0b8e30184ec85bf15cc2ec857084231a8436a415b86f60df47f541578a5a18ac37f414b84ee09720a0c3350e4a1d8a09fc017045e0652066cdc31bd2118c6e840cb894a039486b80e281931cc42da877a818b17840b7817106f2056c0a089cb018a1dec3be863302ad03160b781710282272c06280cb025e04b40ad813f019a153c2e485c5019205cc4a182e702ea23a445f87830c82059433a86330e3a42ac2fd89bb0cc6291c045806b170210d493b884916f60c0c16f413f8e1e19d2066c16f02e205044e580c9018a032c0968173025e250c298817511d21e0c0ad86410bc205941bc814b06d20c1406689c90e9a229c3d28497093a124c4dd89c5137a193457f877a819b056c0648783018a032c096812f02de05cc0b889430a62052c1b4814113960d144da834713620c14180880b06060db40ba88e9117e19042f08165070a0de406688610db20b8c4dd8211148e197433189c5027e10dc4d6421180d60842171c64102de05c432d86510cce0b8c4e2430582de05c445f837f0bce15ec2bc8577139226ec4df865121561af43b142e382e205d40b788e9070a0de409f89ad034e464c12f414b82de05c40a089cb01920314065812d02e604bc4a18531117e1e0c0ad85e106f2052c1718a47063e0c042bd8579139226ec855877a860322a4320816f02ca05c42eb874d019a2722171c17102ea05bc474816505c6175c24b849d1376197c4e242e382de05c4171414b81920314065812d02de05cc0b8812f12860b9c0ba88e90f06056c0b282df148e052c171c57b0af2272433389ba829705c40b780c5019604bc0b280c90f0604b40ba88e902e6250c17382df148e05044e588bf02b617841bc814b1392194c331916f0ef50b7e18f826f0915052e06480c5019604b40b7817302e204bc4a182e70a62) (ReplayFast.packedGroup 6 0x3a400485f119b633243ce87990f2e21043f687d314ba42d466f82011e56328410483ff19ae106c2ff872509b632c2795c31703f9056e2f99425211e03a40ad92a4905f117c84785f3285e20bc2fe85ff284a056c79592e4905f117c84792eb0c062ffc97284ff0c1e20bc95a8f24a5d750bc22f908f01d24a9497592e48e2f155438b52eba59a183c95a8f96a5cb4ad496bc60f19954b262aa84d50e2d3cae01292c91e564b3608b92cc9e573cac967c55520594b3626a82b1273a4c3407b52c989fe20be01283d509a620ba95ac4ff234d4a96067800517fe0c0493f848125c2176c1d083238b8e0c8c02952978c1e31fa0add08f000a00242f980cf016a4a5c33284510bbe02141bd833921460a8c0ad91d8a52f49fc97051d5819e001400491d509094a1e00280090446442c927830b015e177a5ffd27f17fe4b8293fc5d90bca1202939c2b109b603dc936d399073949ae0d391d98f42013a847d1d9211e03a4934cf630c163d7a8dbc009236d495e8f18fae8f5b06e486687ad24c948ee93f8826a44b0824900c30720ad47c630a860f1f61478e1588b04a3c3182c79a51dd8c263ed28ecd08f0c1e03a430a8fb0a38b164404351bd8c2a3f128dbc0cf1fd616dc05b51998042464e7fd9164a30b3c648b8c60b1e3943c613d8386a1cb002416a82d302c2466405e508f9bfa439484785fd22e243c4a0e860b0c1a3a447ba8f7f15da3b728b8d1710c1a45c4a0e860b1d2245bc7bf51719eda50743098e8d1ee245be16a9130a23f134c88bc1b92227008408b83db06521ebc02350f19eda3dac76c820921623a344e586131ee142c601690b09ee73dcc3058f80a1cb42ac8474feb80123faa870c64b0c5e05f2869c2d50de9433601783d703724cca858c245242142ae30186150c1e3cec854c4d30e99423e6fe906b211d427610080bf0111423e84c90890be2423a84cc44308921822847c4d521de151c25d884f0f9a1f9c392c00500120ac439250899ede3df63058f7ca0d7183c30a8fd3209713543a6504184021212181c303070d40f607486151c9940de194802123093ffe11f86449fd7033c80080b71c730d8c0b04dfda85e37e671a860b1c7137b600485f11517106420a854708364c1a540d38923d128e62118a15a402209a25bc55510aa12da4e5c2d5227d23261588de090530ac44e647a1824204942a180528dbb17cc2f88221284118962ec85e30a25177e04280890b36052206ec3870bbe17ac28940cb8c4a26e444988c905e2032c07487a114be0aac1c885f3058227d4092837306fa0cec28786dd142a20a406e8a8a92b711442f740dd80060df41b98a8104620df487090e307a2106c028866f01ba1a5a414c84715151e862f8805b16920b02065c7a11052002446480cb120e0bc415585f305820cbc15482d512b6376c3068de292b7256c42789ca92b71f9c411817f12b60e6c3148dea9053232441482f11472211c160837306fa2a2e0eb8a0e9473241c46487a1000a0bc415582c1051e0ce41188a3890530bc42fa85f100b62a544148a5b001d032e1788a8b01960b02545c9b30892017454548299052442a6ecc82b203236868f8839a952b002454a443d80ba10f42f784730829366e211808e987f37742118dce97ff127c2294bd986320aa25a9c5f30be20c44154835d03fd2d26185833703f921fe20c84150b6221fa59ac47908792cbe042917101192ca613281fe964f1dec3794b21866e08d2587c8a71b312c3617a870c960b08247fc4b03884646c257fc17102ea0212065c44906fa0ce411880ca95db0b5455cc209227d1eb63d687ec954f00bc3cc4a9d85aa06a254bc55324ad2a562f8829305e207f419b82c09517001485482f1011a08c41604829862220a2544c8650fd12a0e1ae8a748c4b189436e89b8919b37ac30588cc8dbb1e8426785f3151213242878a8309b61b72544c4d30f452a1e2118a8587aa46c2541c4db1bf92a060d88a0e94ff0d943794a7d83fa29f48518453011929f60fe90a3011a12ac04247c586aa0e1a21ec43d0f8929ee23c93b28f43134c3d04a7386aa290252fc5f314bd29ae1f483cc845b179411693a494a31cac5284a658cde023419a939494bf14249da84c894b71bb45d14a51866a1d8a523c41928124bba520c357035d28e604681ad083606c48714a2b94560e1a518c5d90bb613ca517c5e50bd213ca515c2cf1447071c0d64a0b8b6e057a176c2ed024928064c280ff14c527d62648a23099920a602d89f48f1f048c4c246dd8c1a37aa313c6270c2618346f446279bda182c6fc46259192224c4148a0b145e28541c8878f0c4a10d49da8a2a8c4b17cc07482a505961c1c1a98a3107221424312841b08a2438c27986268c4b17cc07482a50a1214341658707146219041c886dd105a0e6c1e883cb045a13cc5008b0b0bde18945d146dd8a1217cc07482a505961c1c1a98a310fde06040bf8201036206ac51c8a410c4e13cc2f285970b2a4e94045866f002209ec9d046279616132c31392cf1bda1b745874a41878e4bec582866f0b2a13ca51cc6291bda184c6f44a31946218341588dea94630ac46fe4a2f8be624aa516c27b01c928ae21a81d31447162c279478f80ba0e442fa85f301d20d4c15282cb001e0d5416180110f1e10f49628a23086a4ed42794a2389ea143428485ef1443))))) (q (q (q (ReplayFast.packedGroup 6 0x3e52a3fd47f1ea552763088e88966b106459a8416a937526430586111ce9526677f86171ce1525e0108c6aa92b182c3088d2aa927185c6b55491a8f23a32a47c6111d3d5236292874ea91711ec29293649d271844749548990b220b46d0547da8fa4cfe99f8e56a90f39c43058e74a3f3009c8fc5485801220ac80c877ea907182c72054818c163baaa3fc60b1ead51c66c88bbf28e151f630586111c1951ee2f8800917d61d3c6d554798c16184474854738c163b724bed06b22d225f299fc6171c114c76a398f6c888f117c3b64303801217c48b48ba30cba093c12a936508f211cc2f98201041a341422385ef0a161c0c98e86f5267e0b3c1815477a0d63a348b48dc2a8eb08248a654739bd230eca38c47b26c945360138001229a1e4aa1ac5f1001250d2a37c0270f3951b628583cca86b227ca1a4a6b8a1629aaa35c5f10012227c9da84ea8e9f4e9c23d874ea8d3178c2f4845325c1519e26a84baa8cb136c8e750538846414aa31c42b1fee48ae9158400a7fb119496b93fca8c30d640b0545f8be617c441c51e7836a479aa2ec41b0909516e3088faea8b304e40424f399e72180c2ff8fcea8af3e742fe8fa4a65b45a46ea4a0b88ca402a41cca0b1072125c39f4e59a65a1a5272ace550c0217f472c54559f1217f47c654539d6217f475a533da67a177aa28c60f1f99395672a86051f9d513e7c986011c7d51367d785fd1f65512e7c985fd1f2d414e2aa905325131344944526da4da404aa24cf870c163e2aa23c60f1f2941ae074906aa88b082c03a535b82a200243cb902b0fc20bf409981ff0a8e4d6a99ac1512669510e70d8e0722d2362aa20d4411c9e18047dd54418c0a17f4725543f9f661814724519da33a01d2a1ec2071ff150e62fe8d6ca82b3a9c8b48ddca82308341588ff8a81703a479854098b820582835d06b23e1501e7d986031e614fde6f08eab22d23bda9f5c431041a01d2134c26910314f460da941ea15713549d9506ba15641aa9e6c20d21c14f1e10390b4a77b0ac49f853bb840e272a9cec4d127394ece1588b1693f34e644fc539b8862473a1e1c20d21690efe1e183bf275d27e609d89f8a7330514199833d03f94e56027911900a934466888cfb22d2343a8fcc5f10012473c3ce841b10b247e420b53819b1a181c6da52efa5de3962893d127283d3fb626a939c90fb3fb40dd87f910f94dce739820d1a391dfe9fa877f07394db616a81aca6c70c1c44c47478be2002409b81310a8e1d1ca19535b88324d6611f845f20154d5e401929ca63717c4004931b02a2117c3c98ff908321f7c100854703fa0bf409b535383aa064299ac50502251b962f892451366088c885924f0b664bec22386e50ad92996002800908924914111910b249e4bec532532788361c92991d1cf0f2e1fb420d87d30e494c6e2f8800926354c8611f81e4a63f00c40128c8ea63b17cc38186f0a6373fe4422900aa61b08243f6880322654c2640181e2a1df200c8c14447800a002422390ef0b220232982c12d01f145a60049168a60300ac3cc4f399e7a17f479c48ed8012001410e8aff05320c2c2ef832711d945fe16a917f24c94bc60d782eb03554bbe3038f3ca5af00ac3ce52cd85aa4ac295ac85927e94a9616781aea4af0aac0bf51c5822a03da8b4c54f22c717c4866c257263a44c284ec4d11bd9423e1e98c7e9c8706ac0d782eb03ad2c563a18689162938ee30a860f1e7532b675b860b1d812c0e1c886410c112a26028804f07a206c486e46298c5243741cc8623247518a6314862102fa28e6544864a8f5b0ac426a8a868e93033c002800921de4714970415b81d226e4847874902b626d430185fd0f5a3d4465e8f171ebe2c0c7b047ad94721eb471d8cac960700841ed8b029c77001400481170042452c00087ed0f5238ec0dc911f22be05fc0218f1b0402082415580bf0bbe1b747644e3b9e3247ec7b54cad995a3304710c555084628548b14a399c6231e47108e35147238da4dac15b01d226d47198cbd1eca3d7c5ffc2b1116b06e48a588b4936b423c0ad89b517fe390c71d503da2924992721c021022e0014004855525921e748a580011ede21043f687a9037210048af80430836427271dccbf0c16330a5ffccbb1eb23d4c08b82b109aa06e4543c0f727de49924dace311c7631e4417c4d500421c5a3d6ccbb1e2a447c7a9415ba11e4ad40ad86030bfa2ffa3a4c9b9211e03a441792b50e9200bc3d686030bfa4b9454393cf19622c0c66b47ad81d240f43d6802f136a495c23180010f5243347d849b581d21eb401792a508c633623d6cf8d19921eb47c347499372423c41792b50e92180c44092d7136a183c7924a398aaa28e48b447499c8622043a4529789a60e6a440c02f09fe2202825cffb24c91d263a492cd0c1e3e5a4dac3d509a626d41cd4749805e334426a87489c874a5c72184ff004a12dc26a860f1cb1390e8258e42a56b3fac2ec85dd0bb64b8419183a107dd0c8e0678005064520be84780e9105e4ad430185fd17fe00bc97792e5150f183c7988a871f5d4bbe3078cd4a56b20bc22f908f01d2056c017903d254a4b9492bc0e9001217c430792b50bfe3ecc92b879d1de2452c42087ed14ba42d49778fb6a56b183c08b80e91f663cc415892b4a5df080479552eb89b63eea972c60f1f0d4ad61ea939aa54b) (ReplayFast.packedGroup 6 0x377c8b48ea8a1570ffc84ec4691ec542261728f598c2e3d563088fb094731fec51c86289def00140048201040e357c19180cf090a0f9c8814e93a7ee361c2fe94149b0f361c7794e899eca17f47b04d019a0237b67c494af1bb937266d2948d1dc9361e2fe8ef69aaf182c7e04d4b88464882691c2e51a433a94685c60b1d5134062fe8a719f1a52bc6f049b587a245524b1ce090c16383240ac5bd016d0c0e3058ebe85cb258c18185fd0c020b9440a8a7109a24a24429884f0ffe208c680906b1b0e26d46898425073934062aa8d01285134162688cba92c729c426982e512c650a422f8d0492c70b942698a710e2e009c181860120d64a244278823073a10940ad89631a952c06067848525c24ea410085e713f60b2c89f4a7194e22c02515c009019e47549d480b52812400250aca1507390c0e2698a2b0605330630b86111f99247e3058eba8607134c48f860505ca0c0c8358f6b1eee183481b8f7919824b34747802d259134162aa91a52511340622f840293a7134c4e9491f923e29c62698a2ba852117c1728a018aaa46949fa491f902a0b94181906b09a64c740ad8d4d084a3724280891e93871e74483c859108215548ad4815804e2052466c4692015205617286e589a61c5a172c2e502ee0c0c372944f0c02182c7ce46e58dca180418191f91d111b96835860106060d3235fc24f14550cae05f8139010d0b96172830306561afc3729483289d1b96172832b0d7e0c0c25983910be6233448385fd09de134ca149489284a1f5c37288151a020ac44e180f7109e045425c8a01020a03fc1478a709a031fbc3eb800500123b9c3ce93c7056242d40108d5701f2080466580cf28b11b9626994890fae50a448385fd22d24a1c3728d010c223a4c6914d019d32355c01690aa8dcb0c0c372490786063e743058f92919b374c2fe84d31bae522415887d72026032c6804815a896182ca2b46e5a91e512a35fd4af120e1afca5783030be2134ca4287ed11063a242fe89c90dca0ac440a46e5a95e369c9e380cb1a091afe1c884b328d623340ec94af060617c40048ded290a522423c87ed11061f5c0af8d210bfa1b949cc8f551a161e7401682b1202645ec35f4d0b8fae342c09d879d01ea03ec4df4f55a95e37ac6828e938562404a466c4d1295e12cc74985fd11993a4e1818e89a95e34866f3860b1be11ae63058e6286573444172c32b05ca0c0c83586b91eaa38c476a85fd1eb213440ad93bd1a8d1ae683584d302b62c046fc906b0be252143f688830d723a241589265278e4fe40d881b51aa24db46904e89a78e352a35cd06b1db234cc158926520261ae431887d327cd2c061818b009b9341ac71b8edb1a9a3de410389cb1ed6479c7474b01a0d62c042fe908896134c840d74b01a0d60d367b5860b1ee90cae181906b004e134c8fc8f551c6217f48ce42e5a0d644cc744906b1bf212cc1c88303263a17f427784d302b617cc2f880091b9242741589485284a1fb44419265216a1aec35c820106561e0417281fd03f60a6414992fb26f62c045318b0912460d3431687089b9341ac6e48f6f22d23a4a98ed06b1b8a45a474786111ed544ce181906b004e44cc7aa8e310bfa134c8cecf591ea6258c000513389a61fc2181ce210605440e88180848c5308248994303860618a4a504cbb8f3a5222314ccbb0c520c0c269860d0c163e9c9669037199d32ee65d86290606134c7ca94890c261e747cc8021259a332a65dc6290606134c8358f530c1a40dc7ad8cbb259a5272314c30329420c0c314919d1dce38fc7ca82090c26272c7cc519d8606520c18186290c1a182c7758aed1f4d18a67108628a1df41b46ea4629860618a487794a0a2ff185c3088f94a1df45a4996906d8c163742744cdbf22d233f2515c255145518a63148d1189a652c267ece89197f18447a94629a0d60c0c01391fb28fd0c0e18185f30c5218148fc8cbf295e224c67e86270316070416a82a3276206bc1ad9238997f18a4181906b0be625f4a0e8d110c16184c7b88e8d05aa4b340d781ad197e08fc0c5914b0546200c8364d1189a641ac7b68e910c1a40dc7bf92cd19852aa60108c608c5318a418191f915513436218813b233a0e72554d4af09a652243f78aa9120e08240be81b119fb189c9b68892955352bca3d860b1b4d18a618184d323f2056c8358df920d617c4a4287ed100625f4104817d036218a430b860b1d1a06ac11f81e08c533db46a784310c5125f6a398ed8864b1e64877430392fa134ca5785f306061fc4313889305aa0c9455483268d7f1abc0658d111a1a45fc67e43038c820e44304897d09a61fc4a57906b29121fbc313889305aa06b40d886bf0c163634181817c8d7f06c42f985f1263a2e9c6c8911f02fa05fc63782010556071ca1086bea9671b2439b5477805a473a4bec4d320d61fc44be947920d65074746497d833625f4a3b47f18be2002401381510f2e473c3f0841b082e10542a3845f026e1fc480551f989a647e2a58d46f291152be2f8938b80125232476c5f1001208749c581fb258e23b2870c42307292cd6411839910da1f9c8704565841252b221ecb350aca157c21e51e7805a479aa56c02704924842a55c027236152a602683caa94f1f8409b54a5847e4b028dac3d12369528e30b8e56a943528430586111d39528674c949f8c2e)) (q (ReplayFast.packedGroup 6 0x11443028d5688a350fc3058e4c82870b948359268822b136c3f8410d821a00b40a182e501d20014004879900021fb43e682b109b642d49329013239e03e410081b5083604e40468d5c821b050c08a89f90e4a050c17280e9000a00240868d250562136c7528a2b191e033c871841b090a021c1008139216a4fbc07c410d85ca03a4086815b9ac2182c6ae410d8e4a0b94086811502b6050c07484510562136c9398a870e8f33643058cd48897112c4ad44518e4a0454228814305ca04340ad80e917ca1d1c7798ef1145632840678b352752438c0d6841b038e27ec2424747a77a050a392c1430d5e0b94086811501d205dc46487a324da28e2228c14305ca043408a80e902ee0ac426d926d08a245a4692928b150e323a228c6af01d228e20a1c2e5021a04540ad80e90e8e050c01687990fda11446cd8d87289a28ac0da91e7011e507c100841b0e4a121466d85fd19ad11466f085fd0f81050e3a3811505ca04340ad83fb01d20e445328143289e3a4ca268a2b08a20ff4392445181d217cc002800914fa17f466d80cf166a2c043328451010a429485182a294fb335ca348b351dee44fa0a1c2e501d2043408a815b0e8e29941fd8177072217c4320842325f6023c3f6880310e200840a18065041a115c11b864b14fa3aac737813b03c6277c17e8307028e3abc2c8913c94fb18a477a86891de1050e0a18e6f04123a9432586891d51050e3208177072218a477a8ca11a6a050c778820126c129966f08da51b3217f46ee89dba5f64c323a3c11505ca04340ad80e90e8e00b43088d9b28991d1e0ec815b07f603a41c88e930c82108c97d910310e2276c8b48ea50d12192c100820d14fa34920adc0e902ee41ac0ad8d490e8e27e615884db24d91d1e2128f5f1d123fdc3d987b70fd2209c43893cd0731045608680e905ca04543a384db13f200b49d98b03295e29946aa4b0389b64ecc6818a658f324c8a4fcc9f905ca03a408681150e8e136c1588a651b9e3b9474b93f11aaa49cc6648a87822e4c748d74a6589b60ac435780e902ee52bc6d293f1147127e617280e9021a04543a384db05621abc0bb89f9005a4ecc5328dcf1aaa4a2c5438cc894cb1abca578a398196340a4fcc0e9001242641c880e909de17c400494af1b322a545818ded14ca27e46814747822a0b940868a390e8d1f066ed87c123cd28e60748a390c223e1a53ec5f1000a00240fe81fb14fa0c2c2f185e50bbe033c05783f9079528e607494af114d1d1e17280e9022a04346808747229a373c7728f871d2e082489f91991f1633243448b35147210c46aa514d81d24f9a3a3c0e90012440c3a390999b9e304c8b18e968e8f03a4a5789da822b0b94074810d02ee41ac0ad8dc11a9204ec08a93270562136c01693f11d1645a476b411581d20b94835810d02ee056c6a48dc11ebe3a24218820d23ce01d474587b30f6e45a43f488030c523b5a086c0e905ca0014013946f02a220b43cc879300021fb482487df0f9a043484c82b109b64ecc85a9265239e0e6c07b820103620f4408a811701461d1a84cd099021a352c94380270f261f7c82487991006054407482e51b0e48842128725014608048a69183289d1c966b185fd1abd028e20d80050012028a086c02700021f343cc87ed28de20b407482e5000a043415884db276649948e7839b01ee06c420d83d1022a045c392874780aa3162223c249088e402a086d287004e1e6440180e905ca1d1c08694551dca090c8cec20903c1043684c80e90be2002408681b5233a0674805845f079610541e8841b29551d1e94380e905ca1d1ca2a8ee528ea3a5a3a3d287004e1e440a8909901d20b9408681b123f23aac73785fd1d4e1594754410d804e1e443ec87930fbe1e643f6800128de20b40a890990be605fc155874705fa0a8c161810d022647bc9f45287804e1e643f6909928ae4c6c94382012169515e01387990fda1e440a8909901d20b9498d8d4b250e5134100861102fa06c48fc944f9d5617f4753531b81d20b9498d9448a1570aac1515099804e03a4172906b28de210484c8f5121564c9e00087cd0f321fb483584db2766473c9938d48a15741ac744842321554266013906b01d20b9400087cd0f32200c3f6931b1dae4264104947523063a2a84cc17720d63a2435784db2766352484c8724a5171abc0bb8391000a033c871841b2516088c3045273966a033c89f90e304025172936c42524d9438e26d82b1000a49cc871811514052a1e0d98117150d449e973900322810ff6103842523961fb440191268147022404680bf0272028c1fe8132a84b3bd43058ef0a7f310948e553e7a95e278a9dec6af02ee2c0a800c6131f1d2cd600280cf27522cd40d38053009e0fa41764b35819e002480080b508fe0582515c02107b6045c0dc90b8828700140048a2b019e51a42ef80850646050c1f3845294732cd451c535b88be4cb6124900aa637009c2f8931b0fe203c49ad53219dfa17f4780531d8fa603da6f3cde70bfa37aa97dc42323954b8612481e4a50f009c3cb87e102a217c400481fd03f60bf411f813720160ff491051f9835a06ac16194a4a3ab0bf48154f6b9ed617f47b7519d805a0b94835944d1ebe46746cd8f86a33b41ac1728f5f005a52bc6ed81510f224b041258fb0a2f711fc23b85eea267144423f83cea207) (q (ReplayFast.packedGroup 6 0x37263098e109b23182c7044d8d8fb6044a6abc6131b2529962a38a648e9f06bc0d6847b2266096c1e581610af601346ab46d59b221b541728dc9227a11ec3a7860b28de36326c8cdc90daa44f423d82e50e9e51bc6c8528b8c26387a943c3070d03155c9e5889d10a63fc434081e48e9f372436a874f227a0b9423d946f112549ce124929ca4cf165c9614d9fa8de367a3ebc60b1a4d1d3e00280a31ba212cc1c8874f0fae0b923e1c00d20621f0a889c01f2159355e00483cb274a17942ee85ed094e1db420986390ad91d3e292874e8f870d446ab829f0f851f5e3eb926728de31aa3ebc7d709a6182c889946f18dd444e0518005222549b61bc838504c5472629282628e9f002423d874f07964e9431c90b98bca1774253856d0825372636a90b91b924722904c4d307293d9628090be9ba34c2c7b24dc99c4237246e88f9509a6028c0028c191eca0b9466787d72227045c889920901ed374674e8dc989a6220c32080a3000a00241c894a11ba237240e1860b19960b94933c0210f3937463058dd1215947e63058f9aa3931b5426988831c821b542698883236f182c71f51698c2639128a6c47b227b134ca14512789a61e748e7885908364fd42a3831ea2073c3c8718daa8f5f0f6c0db83290f5e3932871d3b928de216285cc6d5005a42b62698cbaa14708740cc487f90fe0f3a84cc63b03fd39262ac8400966b185c7d846d581d22cd47d88b3501d2392430b86d49a6b184c75646d5801a028c8519031000a308475290991f6e00846ab8ef10f3a0c1c3cc882d100634d40f282491bb50c2636a83090da1428e05180050c2e3e1c6cd8021213330847528f6519a939260748b351c9142263098e50a0ff185c7034221844207da818c63920a93fbe355904c9ecb4d1c92381c324ce06b40cb827706ba0bc41c34ef788464722749ce411c3a1b84732481f903e3bfa744c2f114e939be3098ea09cb318ec4514dd1804e00846e88ccb04ae491a726c021266537b630586111d5137260cb8195268606b40d582f104ee08e41ae93e104493666004854f2199361e23483fe9ac71b5c36782f525b12cd659a80e90146182c308860d001a39346158ea91f86355c77a86a7259a0b542fd8cd9035e18e48a5823f26ae3f126abcca106a134d6004839108f60f2c1e783d10a6a0e641cd841b0862133c26d93a7082618e42d8856d0b1e17942c083f9236e358a691c63908793406218839c966b03a4305860d1f1639347e18423166a023a650c29d052e086c1934c3f8042045c1ed90b8842718e41094b41a182078a59dc33d02892cd6466802d19b24b347544b0388d24cb2580d267248e09dc8564a719fde00b481448838aaa108c50a481191062042192c0290649299620d831e9453134c870491f923e441c514491f9cba18147ee47498c163c02172c4d329110456306891e821b1844a5140a381d2028c844811481470434172906b14e2028c0748e328147180453882e520d6028c0748f608147028c016879d105a41ac1728a710c0a299426d91410e9129960748f648e9303a4051802d0f3a20b43028a7105ca41ac2f8800907223d947a88f5f09b60e741cd9037083610c49e784151a921d2422f8a651b8129f672094af1b2129c607480a314e2043417286111c9129c607480a314e21804172945a94e3028c08682e501d229c4308943e94e3028c016879d105a366c26d839b07a20f2c22f8a6507a20f2c05182e50c22376c23d8f8694cb090c8054a3986660512514c5fd1cc5256e1e6846f0de9247e3098e5691db247c75848cd87b600848d848c987a2133c1cd445186063ad2223d4811dcd028e07480a28287182c71a40a385ca050c08a84471a420b9446486010e4a114446486050c02028c17283910846233426d84ef224e450422f882707963fc447692f512b628a466c93a50d12129c59d4a298386491c0d6823f03c20804147917c92b733540e19247035a08fc59a92ad1ab923b66ed8c690c1a4b346f148cd8042366a3d1d0310c95028e1728027119218043c987911b36488482487df084a05446af91f9030e028a223c2e51a4204540a1810d05ca0e4422387a30c0218146f68a7109de136c4668f87206e33247c592cd0386491c3448f8f035a4e8c37c82cb0e0e2d02466c2e527cd111e08682e50be2009c22888cd088e3e1c0a884db0f2240dc8fc81c31991111e2f882e500120544223860b004e136c3c8903723f2070c66c44479f62308422348cd80122ee471e876d26b639323d1ce3d295e362a392cfb90c163eba08acd23022a0b94a1241158e4a1abc08a83fb02860434172839122d213bc46694430f4618042e488ed20fe505461f8ddb1bbe115c3448b3a919b17c48b4810d05ca009c466860111da136c6cd91cf084a357a466c0091772197411f88cd1c99232608682e50fe339343e0c60b1c911c9608a8143021a0b9439282e5021a352ca20411582860b9422881151d2e39bc26d94af0fe2366208ac3910d5e13bc08a860102860b942f880090f823bc47728be51b923bcca57876d09b6054477a847908e61a240af869315451f0630083910d5e13bc17285f1001245a44768e5927321f043d194151a06376c6ef813b0d1228a23e0c02705ca136c3f88f892736355208ac10d05ca386ca2181151c791c96a21860527ed1146172810d287e) (ReplayFast.packedGroup 6 0x1a9c1c882d522de06bc0f9824f04aa0314151815d05e20e1c15c833909de28242ab8555144f18547d447c38f8618dc26983c10dc60a5c50b93f510b251bc513916f19fa220c38b802d1d1d289e2698dbf1106371250bc5570aaa3d72504caa1165a04a451347c3801a028c81983c08dc74fa41e0c297078218dc31e86e309a61f0c1df86150e2e3e9a3e1cf5b11063de2371c3c10c7a18dc14b84d30c32184c7ba88831ead0f063e184b3052e145c051800d07221b8c58f84d30bf60a743509131035e13bc504823f04aa009c0a8900b02ba285c1e08a9e963f1b8c05187c3052e00342fd829d226228240139126941328246e546e3814612cc14b8517001a0e4437182df0c32184c2fd8f5709a61a84280855509de2cf243fc5571eb91f0e3e186370c7a2c7c269829723163a844418ebc8f871f0c43f8b1f8c36134c14b802d0c3a285e38b8f5a90ff1f0c269829710fe3a54750802f0e2d21fe14b918a8f870a5c3e1887f0c3a185c7bf487f8c361f0e14b86e31d2a185476046e380122a2c25980a3001a17ec14f81ff26de0e4435084ef053a134c14b85170a022c7c3718b3e852f12cc6d580a3001a00246d68fef052e1f0c31e835110fe1a8414f845f03fa07fc100823f05ca1fbca458d99216a402c50b4d99a916402c6ab94708f8700340518dab1fde0a5c6d68dd30c6e17ec3508009053e07f410082e50fde44f422f81ff047e134c80587c31b3242d46eb87eb1bfd36666ca87eb1b111f0e6d58dad1ba618dc6cc4297801a028c6d58fef052e37d431e948b10fe11e43e184471b3a42b26fac0a31b560a5c6d68dd2852f003431b821f052e17ea6e9d13d08be111c4e993cf26a936666cc89d31cdd36b66d58dad001a18dc05190329b5b028c0068dab251e111c353835109a6274c7d18f9d2772216474d82d5226251bc6e941cb85762e6c0cc81cb044a0c4c169c2d30a9136ae172913d13a637d422380a3001a51bc7748f930c6a11ec2fd8dab0d4e184c6d64f939bea274c89e82e528de3b9ca40847b0c1636aa774cee908f636a26fac0a3001a274c6fa85fb0d4e1aac856802709a63e4c3058613250e3f6a7c9d13d08be3e4c9c586269f274ef47ca4df585ca1e7c8568027005a44f42698447014600347ff860b250e3e4c31a903108f637d27c9cf930c663e6a943c3070aae4a1c843c109210d3e4e2238f929fff117c2238fff0c6a11ec6f84fff888e3e7474e86331f523e5494e8fff277952c626887eaa94f16ec3ba54a58ed62012a51c23f2539527625783f8a9331124338548f8486377a9abd3571df13ed67da860b1f85522672f86131cb93996732860b1cb53c163098f04a90b092492a547b804e3a8aa3ace1f0c263872842d08520352a2e2698a8aa8d70fa41e4545b8ea21b5aa2cc5e10bd614549c3545788f20f3aa2ac0290f39513e30d94498c225122960c1512581512630b8fd4a887183474c54418042045c088543f884a34a29f8cce70c26338a9e7c6131f394ef6305860d14023e9a9aaca011f414a2630b8beaa4a718dc34d478f8066045c3c752518c2e3f5a8efc5e70ad946ae0a881369b3718dc6cd519b884a023a8acc555233626da6cec02d004e3672881cceb0c163382761cec30c163ae274dc6171d3542ae234935ca03b1344a444395884a0e52751c5531b471e7485f884122b136862128207200d367e2688da09b370014004821f26a9365e0068a298d4641a24dac9b514512c3e3cf89069453134480e928891ef1554751486b89a61fae89e855308be46aa3a7c20921611b563be8734888f03a42234681848a4672223c681001a028c22390310e9e1b541a8948b0c7a0a7c587887f26b20db236ac6d5279e3aa477a93bd1f891a0617287ef088e44f423d874f0daa028c34083510d420a7c93b8201216a51bc47b468185ca1e7c223913d08f6134c00680a320621d3c3f586171b2e1b54104868103c209246d147eb888e44f423d82e50e9e235c6cf474f801a028c22390310daa28a43a7925306a2522c31e87eb0d4e0a74350887f10d606bc22f93f1047e184c8058de28e9f28a400680a3088e40c436a83911b36184c3058fb505aa1d3c0d790ab047e1fa47f88fb7253a3bc26cdca290daa3bd4104913f05aa477a514c00d0146111c81886d509a644f4172847b0fde18a492991030c2642aca378dac888f03a422394a11b3628a40168d20888f03a422382e51dee51226a5c5bb0ef5111e22386d50fde49446a5946f21dd352e5148d4aa4a3002489887cb04ae0a640d8925103ed111e36a844705ca3bdc7c58ee50c2608244e58f8e888f1b54314844714525092314c79f0fde18a2737ce6f2853185c30d8fa69cdf39bc74e5415a7ee4c76309931ca7ef3c343068efe94cb134c25d8a65073934d669a8ea89def20b44208ef6a3bb47748efd1df1f85477630591dca7e33f044fb8fc4a4a7028c1a8829d053e06b49299276a7d3028c9f3c6a706a142ae35382d5035a06bc0d8827904c605fc53990aaa79f182c9e6c6171d494ef60169224a7330aac7fe535b9eaa3aa26a5cd4b13c54d5e3098ef4a66711ec1e74d8d804e05446c6879690ff002443f53278c2e3e9a991cf0d263b182c781531b83361844a4c4d97a8de365a8dac60b1f2d22660138151294e1e5a340c3070aae1a049dc84f510a6213c1e688992369)))) (q (q (ReplayFast.packedGroup 6 0x20403c8ab7053a24842e995138bc205d40b785ed090202da490c29d15120fec2f085ed070a0de424090f904c606ac0d8817d21ba1fb43f48921200a3fc4a88c40103c6543e2a382fd01892a160128a84aa1b17842f3856aaa1717841bf85e706f21aac3568569203f0c64062429d871643fc007829701d22f945dc829d227d2ade2f385ed07220fec22a80790102114c111822f083605d40b7838506f2097c05a820107060e142e9950b039a2ada2e9cbb1177e174c5c94ab78bc217b41fd8487070a0de412f838306fe407c5f58b5f178e2e5c234824b03662ada80fd50d0ba62db45eb9191203e460aa86cba716b22e5412291872321542e1008a88980b08045db8a89176e30141c5800f052e03a46094c0596ca30141ea90dd03723052544c17502e62a228add019200a456aa84c6a70549541e13f81d4aa0b0d6c18c51ff8d4247faa81c2f7221d54062c984eca9ff16e428a54fd88da1c2a1b1d4f1035e0d8c1c342118576181410854c38c0e006c0e494c300ad53ee2128a14a9f3539c09254f785aa53c2a7ac7610ece15742ca94b4a9e71c2c96c853d099153c60d68279035d53be0e28253035553b63b09385276e1d92a75c77d07ea16ec0e954e985e6231aa73c5390a7e1322a72c6a70de650dc29b8b0c9fd314d47f454e3850a039aa70c5330b2a17baa6fc05d0add53761ae835706ea0dcc16086a10551536e19d8762a38313ac8e084ec91630c34974487f916221fc7a848b18aaa15647b4468f8cf61a3c4588770a9b318040ca459b871a17e42fa83890cd619c42cd84a908a9535e34b866e8cc7198c3b350f186ba43c2a6ac2810465534e1aa82d8a9a306ac16c54cf8c0e065203ec4ab00fa166c22c54cd8aaa04caa65c27b03f553263bd86f0a98f016c10e81f6a98b08540e481948db31a8415d86d8a9870a040ca54c18b2e13b29dbc4e127791f1617487c4a61f1a8400693b6a2d7094c8b54b4989aa4c3c8094a8385d243ec54190428dbb17c402d8b490db91e8e3d181e0a97f1a8415347af89b61ebaa5ec0e90d5a45e48d782c30fa60a9415580f6a977373c2ac8de49e5f52ec2aa85571e5d52ee79b85591e45422e84585590aae38f2a5cc2d102c144be31e838d107e36ac89754b78c7a018c188825503fd4e4600d93909d5f00140cc48f791ee3abc2ac8e9691ef155c47b54b58d5a03a42654a47913e291a9afc63726bd5266031863d03f55236300866aa9030aec3028192a8f351e416f54378d4e0b5437b4e8386d650dc1a94e7b9d5639ec26a8e829d57136c2698eaaa8ff145c28a8535079551e62b6858d08b551c61a992e905bd50261b582a90d560b7a9f7c21b056e07f42f885f70332001415353e9816a502405c48c78d5a231a9e7c6a70d561dda36cc6d9054d4ef634f84ca81ef045c07b539f8cda19a49c5c33f26c716543b153558d3e138c2644a478a66291a9a2c58b0a6616c42f75287a50e4242981c42508014a9e2568668a54b0ba417786d0a0a3222c82889b6a50f0ed489284caa3f316cc2f7518b8b72121a8b1d091076214cc9a2514588860ec2824c55711312b2e8248aca834b0aac0fd82a5047e0b0c0d25141840e0c9285cc4d10efd032e03280ca9543005c5504b01894242e2388c605160105b60b687108e131e1438441418be60502109c38d042544f61c6939ea0630e3481848438c72210a377c3810ddd367602f8d9c9b3718046cd5135871e4a9a893c60f28f124ae352892aa1f718ec79546518c6a194287bc01521f516be34f85ae82b305b40ac50ed8c2e31ba866c2451bed42b630b8efe9fe70e2c7f950a18c163252843c38d21ed41f6305860d1e1901260248e42a0831a7431985fd21fd3ffe13f833f04713e9e3058fa68a9f153c02f90cc9f4708fc84c4f9d8c1a39c27c9c60b0c1a3b02710ce211d6d3de62ed856a9ee71d4439a4ee98bfa428274dc60b1bf53a5601f80729d1f1f4c07a4d9d84ae153c9528d9c9c43184c7594dff8a8e22626fac6151fcd374e30a8fa69b57153c6d54dcd8c2632526e3cffb232136fe00981969b5b017c0fe4dab80be458a6cec7cb04ae2a7c98b477f90b220b43bf443d8c722efc21e8d169b3308248a24cfd871a43b2663c47b0795330e030948c967f1d4483e4b3da7de404a595c6190c1e3c0a341cf5b0c263d5a1dfd1351efd0d363098682852f42a41df8b2b0c720a5c1a68e2128fd0d361df8b2b0c660a5c1a641138fb604bc0894b2d801a3fba595c3bf0146003482a4b1f801a4a3a550c197033207041124a9f85ae096c0d74a178aa6285a508c1af0de61bd42dd8a10942f4c0c8a04a098a8e26ca3e1d1f91f5105063e1910b1366163c0a047c38c7a088ca4c46e39efe1a0e3058f70878314046c643bfa152134c1df82970782285c9fa8853109e216480b87df1fe2208c1ce841b28de25f43ce91af0dc63d747c08dcd198e280421286831aa641040f046e3860e4a1c80d81e31b8e330c8208d4e87830efc14b80a3001a0f042fd86351ee6134c14b85572772214c427885910460e74371860b1db24a1c3ce46e39dba4d8c7ba43c189a60efc14b84b307221a9c350829f0a2e13bc1e08f850c263e021e0c557277221641e083070f3a421c59543c19dc2184c76e43bf8f86134c00680a307821a9c37185fb141218741df86150e2e3a72504c4b305be) (ReplayFast.packedGroup 6 0x136c4c28041139918c61c1837f058205c40b983db16b62dbc26d82b1161618c44e645ad97ce0f6c5af4093870a0dfc11a85fd013a08cc100838302ea05bc00180590cca16b45f68b9714760b0415884db01263fe22d6c201070a0dfc119809d0be608d42fe800300b219942d68ba3188217ac1c1817502de0dfc2f384f305820ac426d91510127298c04989228b5b08041c2837f0466027411a85fd0006016433286550bd60e0c0ba85ed02e616b4160885d13a20fe402781b102fa1fa47f881e305fa4ba24e8c17502e6014426d8b6f10ef007c7fd915e8b5b000c100809d070a0dfc11a82330bfa016433288770bc217b492f85ac90ef17ac0ba85ed02e60f441fc8a0310ed16b62f581750bda05cc1f78051125e21dc0dc85ac8ccb2eec5c98bc109b605d40b9903728de2d6c416928500a10276040838506fe08cc11a820117e62f7c04e80090016016432a8b990c66199406282fd2a1627442aa8bf5099617ec51dc5eb0bce17f427949d197be08040f18803200a2e64201846917f519965d985e10bce15ac354802722a102760ba8171010e001c008950b013a17ec31986558bc2179c2b78902813b2d845d985eb070605c41bf85e7070a05cc2fe8bfd09e60b040eb8bf7056206e44e64081806e0e141bf82350466113c32a86650102542c4e8809d16c127462f581750bda05cc87f90ea8f6b18745f8409d806e080420d837f070a08d4119844f17e62f7c010879d0f3221044019510812b02048384037883617b42f38391012a4ddc01b8201013a1ed414b80e916ce2ee40a58bce915b452c3f647b5852e08040ba816f02e205cc2a680e916ce2ee45d08021022e51bc0a8882d1ff250cc4a1409d800a05d40b7817300a2013c54483d1013a15340f5d4ab172502761c18385039d00de04a81eb00c60e341c885ed0bce4ddc100841b006e22b404e80c503ce0bf40ba816f001e004405a896d0f6a009c0168b9492db0e0c1bf838506f22ebc5c98b77005224860a8813b2055242685a84db1211027604a81eb00c60e3404e800e9213431c1ce47b582ea05cc8d8800107a21f9c8b08056813b00dc04a81eb080a0e442f685e726ee080420d837f070a004411e866500c643e431e838d0bf6151c356863d00c62a2c5c18ba102ea05c409d80750f6a1ecc3f087930266024c04e88f0915b0e442f685e7012a4ddc1bf8385006e07ac1c68063001e004411e8665115a101406281e7225a4c92456c37f070a0e34031800f002208f431e8419264a17847f786ad28f1052e0118dc6806f080404a83910bda179c9bb81eb02961014456806302ea05bc01b80b716b20e4420d85ed16d24e949e98b63005646c201bc41b1212248401b87ed22be2e1c89c8ba29243018c87c490980c607641c1837f070a0de45bb9139172614949ea8bb4806f1edc41587990732007c01b807316e522b60f5809500c60e34868485f8c262db238fc89917391c565da8b93115a2efa0f5c095072217b42f3926108a5052e04a80c503d60e34868814a8e134f545e546678c3a492a0a5c095072217b42f393770295197e0dc81b7175d16b63078b628b4b2e1c3078b7e82970e4400e9086812b0e441bf85ed0bce0e141bc8079047211543328095080a169204ac09506fe0e1403c82390caa179c2f6839108aa080420d838302ea05bc1bc814b00120a5c20c80b70b5a159c5b38ba122722e122d6c5e10bce40ba0a5c37f070a01e411c86670cca19542f385ed0722115411985e1029616b4001841910be1a7c34e856c8b5b0e341bf8379001e102c06283190d3a1cd415d87150549052e2d68003070a0dfc03c8233030a052c0ba816f016e0a761c28379141d052e0ba816f0b5a000c05b8379029602541bf838500f208e432f86670c82179c2f6839108aa17ac1c183f90e1a0f2c497829c8c9b010447145d383c62e5a2d6c5e70bda0e4403c8455071a0e141bf82390cca0de4007840b0b4b16b4062429d87060e140ea85a5053916b681883188b4b0de40a585a5172a2e8c0db8b588b4b05d40b785d28b1340cc741429d82ea05bc0b88173158a25b451d89d115922b1c4848ab50f0a09d41738589065a12741a7816b0e1216942d68ac3080a2afa04ac09500f20dfc1c282390466199c32a85e7072217aca0084eb0b01025603c85e70bda0e4422a841b0bd6179c1c884f3070a0dfc119930b040205bc2f68379053a0f441cc91b1104e1ecc1f785250296193426d871f16f22e540398093012a295a38fc52500523fd45b9464d97b600a45d4429d8026077e0ba817300a101e614e81df00f208bc38f80810402437c3264903818a0dfc1bc83188c9b19340078297179e2e841928be48c9b05d40b7838506f24f72261cbcf17ca29c461541df80f20e4414e822f27c20204100841b02ea05bc98584c319fa149405a864d052e08fc06282fd01d2301c5f28b6703be4ce2261d26d053a4c2c03c8391045e4f84490871f010217ac48193870356003c0c38297088e43fc2618c24925f4f4c5b483d5181124861bf8379081218e480f4903853a4c2c48186151233182c60449038bda178424483910bd60fc40ba816f18162db45d383d50ba7294c2e989190142240a2e9c17502de24ba14ec07901020a7420d837f070a08d42248c04853b0e44100841b0bda179c1fd845308aa08bc11186550cca)) (q (ReplayFast.packedGroup 6 0x1a84992467387060dfc33949e180d62782531c08714c300dc57f407982ea05c400b878d00f11ac69e3820723b50a760b8817313121ac414e4993932603fc5914a5382ea05c41bf83850bfe442411e4a3b8d461bd2331d04313de0e141bc826507163fbc87d83170d5618ec1bf85e71476294c16a866323d1294e15482a3035a062c54a4a3b87163fbc87d89fd0c7617ac1bf85ed070a41043029121047a0fe44ae80370cc9286e44c8b9893fb0e2c4f7863b0bd617841bf85ed070a286c1e683cb13fa0c5c87d80c5090e159c28a8aaf05aa06b451d823d2616181c52949fd8bd6178494789fc94a70e0c1c281d70c76294c0c38f2a94a70e2c947913528b128ee1c1817502e20e143c68aab03ad286e4f7838506f209948214a0f843e5362501c38302ea0e140b98b2503a927f689a851493df05d40b7854d13de27c65eb860b17a127be308861718750fde2f585ed07ed274635583170551265e18b836a930f17842f3838d071e15aa4c2c31701891bf603285eb0bda006437e484589a64eba052c45f256d01be052884500dd25760ba81710022021a496c4d3239d04f609e891b82762dfa32fc91b0cbe2f421ebcbcb07ae2d7248dc1b3132d02863cb87e12035026e0ba816f02e2028448d809b15a6019c4f7409b812e026c54c49238bfe19c21f8c5eb0bda0edc1f8407982ea05c457f8079010d03be4ec894501de27821f8c3f112b9024e0ba81710116021c02e8092922306240ba81711222286c496806715dd244e2f085e7210e15ba486c63b03e247a2478c081011523ae5c08c1b278e2eda472c44122290f5e1eb8bd08ccb2fdc3058bfa827b2f2c60585e102ea05c42f6838506f22e742448265049604f4475809913e113f62aa8bf2853b27f407689868477306ca328bf2814305d40b7823b053a13f403688ff0142243227ec17502de05c447580a111d10a760b7817100d6026403489ae847708ec0348664847705d40b8891300da23c2040c23b053a13f42f085ed090202041c2837904c619123d1c5ed070a1a5c2f583f70bc212045cf8b5917462e9c5d28b9d07ae2ce2040c29d010205d40b7837f070a02dc54680590caa08e4376c6a30c9d13f611d838b053a02049858201070605d40b8837f070a0de435382d5035e06b411f8185030e060c2fd892b054a0a8c32a80091b2e0bf439787290472098c87c94372762021c22f84f50b02106c26784fd17c6306460a8c170d121e8a27ed05b16be2f9401084b6853b1954376838f053a02041bf83850d5203a427e485f90be2c6407f8a6c90bf041407e8a928ddb17842f3856b0bc217ac28a829d0caa1aac040820102ea05c41bf8385018a0bf4376838b079e217c327845f0012001411c808708364f9482d89228ddb0a7432a80810d560dfc1c2951300160164376485f86fe0e141c584fda3ee1bb214ec5eb0bc217b414e90e904760e141bc8a0f0d5a03a411d80812616061c4c281d3099613d426784fc8a0b45e45b244fda97a120e42f8b70853b020411d829d0bd6178428c85ed09064c2c4e884fd0c322dc227ec505022e452c8d78803202e23948bc8b9717562e8416184fd06922ea2282c4ff0a0a30c24e8cb63173a303c60381170a0223924dec11716c90a7604085eb0bce08ec2f08519086a074c4de84f30c0e0a744c2c6ad071e02040c1898506a526f635680e9071e020430282bb297e26164c285fa932b26f44978bf0931f264c4c786df1329273620d9006937b24bc5fb83d716c126163998654847708ec4f6497f8f6a2f224acc1050216256249cca61173919960b7817113e2025c4de423b82ea05bc1bf838506f2199411c823b00b24f7211dc23b04022fac5d3832517ad248e5f7860d17cd2476354864e8ccb020432a838b0cc9221e27683b484770e2c04085e106fe179c1c28379110e08ec02c8239123a1ab48838633063221e248ec081110e08ec1c2837906fe016411c838b0bc2179c2b580c506321996355864e847708ec332488784760e141bc825f02ea05bc05a86658c2e2e5211dc38506f2097c2f085ed0122121c11d93f30cc91bb611c864f8c66441a11dc5e10bda0244243838b010208ec905864f0dda441a43cc56f01891bb62f585e10d5a14541e74665aa1a199430b8bcd0aaa2f3a11dc3790bc21df437685ed0122121c1c2825f070605bc0b982d9047625fc52a80fd15ed1bb61c1837f070a0de4443408186fe0e1411a82330102027404983890bfe1bb211dc38306f20b640ba816f08d221e460e823b15f5221e124824b178d02760ba817100124f7a049c081070a0dfc119823502ea05c4049809d010e002c376c6550c66542c2fd466582ea05bc48e8938813f221c0f0409d870a0dfc119950b0022001c049809d00ca08d410085eb0bda0fe40c4892f0b5a19941ed8b5b16ca027c15582b116de248c15291e716ba410416a83cd0ae6240a04fc00302ea05bc0c087ed0fd240147f881e303c20bf411f80c5016a151c3768403013e3fe2332c383070a075c1008bbb16d219944c288ad915a06024c2c2010bd6179c1558923212a0bf45a04923a0de1b5a332cbbb0bd60e0c0b8837f0bce05cc27982c10cca3102049c09d01020e141bf823300ca08d42f5838302ea05c42f685e702e617f43868093010e00440eb83f909e60b040c48631177631045b486658562) (q (ReplayFast.packedGroup 6 0x1334a5a87d909ea133c08791cf137a108c2ac8c4a91e32e7c2ac8bac915b22645cf8ba50846403a384c17502de2e445c0855911322dcc2a6805f16f200b43ce884127c629722eac5d5037a24540ac8709063e151c2c488990b4b2dcc29285a48bab06f448a81590e120c7c2a38063124e1ab4074858902ea05c4045878d14c6298444c8beb0baa00bc0108b630a4a2d622eac2011ff2000415587e7054e05f40f381b10baa2d648c881ab17291c2649385e102ea05c41bf85e706f22dec18c808b1206537c03c8a6106a608045d88b5f055622b22a8c17502e223c45bd41598e1219542c4891502b205d40b7854d0bc2179c2b781730aa224cc4af89a3143630d42aa89209437156480749a38bc2179c2b78173005a2f3c47b90510206268a4afc17502de15341c1837901d21ab426694b5099e473c01686cd02022f74287855905b22c6a499c589122a1c2432a815902ea05bc2a68932924342fc54d80ff134515462128932872f2a64279415982b210945cf8027124105662f085e70ade05640b9854b173e2eb41cb85591345152e2a58c13143a30d22a5c8992092155460f4397973e2e848288103101105662f085e70ade05d40b78173296a133c50d8b51183e2e7c0a8889928de009c815895f120a15442a5882d01860e5c2978158943717842f3856f296a133c0b781731436156454d89a301f6403a50ec5591131286e5d68027239d24d691c81ae8e1306f449a80610a4a1c240ba816f0a9a4f545f049278bc20dfc2f3837915f615b455f4709926a14940de8709124d24d60de858906fe0de449a8319172e37fc06249358b1217842f3831f0a8e15b444c8935158a2e7249ac8990bc20de43bd8ba7126a2e5401680a0935f2e4c8c88b58926b24d44bfc613175524560de858917be26bc5be897f180217840ba816f0bce2fcc2b78559018a286c2a68bc9005a1e743c988410fbe100c200813508be01b405d81e7122926be0de8bdf180216242f0817502de05c42f3808b00b625fc5f9856f0ab2031450d81e7016925fe18f854712fe286a0dec1d9037a19522e9c5d311b926760ba816f0f3a4954420823f0806117c05d48ff82ea05bc0b88a49135e01a447f41bd837a162447d8b99004e49541248bfa91f714944ce41bd83b206f432a46cb82de05cc0f1897714922bdc40145d382e205cc4a2806912ed06f62c486cb11f6174c0de86cb071a01940ec837f0bce0e141bc8263174e184c5d586a7143a18d434d91070ec608cc3da4a1d80ca07641bf838504722e94105843115a523ee01392548d9708fc0de85d303b216241bf83790d9623ec50e8ac986322bea50ec1d906fe0de418c80c506d6151c050802d172a0b5450e48fb804e2dc404d46cb847e06f42e985eb0bc217b41bc877b09121b2c1248245175a2e540d782c305aa2eac3b588fb2616288427a938691f701940ec817502e20dfc1c28233172623ec1038af08d9708fc5d3824317ae06bc16a8c4f0c1a30ea0dec5d30b1205d40b78061037a14942f0838306fe0e141bc81e510061fec3f38b410f32452c3668b6326161dec6058bb50c26081c6078181286e0b5415588c701b9174e2c48bd10ba62dcc5648b7f005e2ff4365925497fb076432a4b41805e4952564c1d90a4a19522e9c1d90bc205d40b885e70116240ca6f820101022984564852516b243042e94ac98bc2076448185e729be29845648b4116c52fae5c98b5b0a4a0fc45da4bd1804e16240ba81711672022c5b8c20120ad2ce60138799100607941248b8a92272dcca378841080611a45c5458985fa2bec07480c50b12000c48985e10bce537c2a3856f00c22ce45bd8b17172d2ce617e80c50a8e0c1c5c88bad162f04ec59247b58bda0e14a6b46cd805a00bc5e545898bc2179c17e80c515f615bc2c48c01060e2f7c22d836d0d9a2f244fa87b48b1317842f382fd018a2bec074856f0d5a0e3c1c183850b12116c93b836d0d9a27d4007818d039e42dc58c801c93eb0e141bc852504c91b361b6816f06d60b0c1a980c50bd617840ba85ed02e615340d384890d9a13d41e380570ce7363451045898bc2179c17e80c502e22bec2b783530d5a0e3c0ba83850b12022c03c80870ce62c8431a925c8b13162458b8b0a8d9b1ab4074843513ea0f3c366840d21fd2c5e17e8afb06d60b542f085e7018a15bc1a982ab0a8e2c5c1838b9102762c945d68525182218546294b1796f604ec58b8525172e2c960138151243d2c5e2f585e10a322f8421a802f099e2c5a585cbc5060e2f722c4c5e10bce0bf40628afb0ade066c585837906a60e3c0ba8171070a022c03c80870ce62c8431a85fd0b112c6649786fc961700b417e8afb00021f341bc819b1d060d4c1558b0b1722404c26784350a1e18746084b0b860e4a2257dc0c50bc2477a083c79d217104060b781730202041c4af4af781f61e62577c45f20592b2e565879292ff05d40b7854d0a4a25fa384c66700c607640ba816f0a9a14943844ac9954e4c22563c06101692b1601780a095871a5c3364abf863e0c6255bc80310e24ab455ac6790c952aae10381e0953317f49924a6382ea05c45314a61802229844ae4a8982ea05c4040808b0bda179c1c283790c66098c229805915112a4e34e85ed0bce17ec89085fd08a52a36005800715fd2a2e319838920b12a2600c8afe94db) (ReplayFast.packedGroup 6 0x14941318ba70c2e2e540d782d512fd046614b809302b218e420b85710bd6178428981190a0213fc6078c0b1306083e351943705aa4bb208cc09302b218e420b854700f2029c0ba816f02322f845ce84bd217e214c01086cd1fe202d45b1930b047e2aac5da4119805e42fa053c159012617842f6806308b627bc331848880f305640498079014e0c7c031845b13de151c22f810116e5029e2d28b7b07060dfc1c2837928de216405385470ace4fd45c240a7818a0bf459c40798126056431c817502e2022c02e820114c601e44ae8571082a029c08c85eb0bda0fe40c485ad125e52b421e8c3b16da447c615411980ba298c4ae8a5b0a4a265437e40a793de01742f085ed014e1222080c89920160bf47d140a78bd617b41fc89fc813b040447f406782e205cc4a7817502e625dc03388e0812705640b88093013a1e4c3ef80a713de09bc212820f023204eca3288c31cb22ea208cc425023109be5cf813b04770544098950f1649083e00087b10f3a20b408c8b93173e3fdc1ce813b174a217403a82010c5104660b7817102a204ec4dd410182ea05bc0b881011376019c482410182ea05bc0b8806d00d623a2053c093013a056404080a70c5202040b881010232305c09d84310416277a08cc79910061e74420817502de05c4212930307fe151c2aa8a4d08be0314103820b05fa2ef4612925503a6181415d8349047e13d40cc82c3013602ec0098a208203020400087b10f3a21040b7816502e205cc5a68be317d2109409d939b13be26ec038894f09ae13641ff826f041e05540a984930231029e040809d012617ac2f384f3014e17ac2f384f302ea05c460d823b0276136c4f088f2814f1e7442084252606151c2aa94b528ca30ba04ec09302b20e0c0ba817106fe0e141bc809d014e02042a8808b0f262e047f881e30ba62ddc1048b890c5217540808b728bab2e042f585e70baa2672314c5fd167d174e3c98ff103ca08fc3ce884102ea05c404581590bd605bc2f3810116e6267405d85470aaa117c5c192e7296a2e240dec601167e13ca080cb031715029e0ac89ef013a04040538b72820327bc04e805b14c6296c0ac80a79132151c4c2409d812605640ba817105fa00043f381010aa227bc0de809d16e62e54045805b0f1a08044ae89ae813b031400087e70f3a20b442085e10bce15ac354817502e2174c053809d0116016c111820112ba18a484988ee8c532dac5de919117a9029e0a880c50a8e029a2e9c151018a151c0ba81710f1a029e5c08b79014e2e2a2c4c70d0de106f62a889ef05fa03142a3817502e206f43c6930b17022dcc5aa93ff171506f62a882fd13de17842f380c50ad605d40b880e906a60dac15582c305aa06f4045805b0402198c84c823f1ff21c520dec7910fb21e7441689870bc2179c5b98b8f1b1a4cd427a8b7f15fa23241e6410181260bf406280010fce1e7442081590bc2179c2b589870a8e0e0c0ba817106fe0e141bc81d90102022c5c0840106a6100c21182ab08be2e240de810116aa24745bb93d702fd06f617e835305561aa45bc81bd0c9e2dd20dec0010fce05fc0da8b8682030aac1c1817502de0dfc1c2837902e64c2c5bb817f0362013c00180b71225024e0ac85e1070605d40b8837f0bce00b40178021012627bc040808b037a040417e80c50ad6174c5bc8b7f16aa4c2c2c4835320820b022e9c6a905fa03142a389ef005e10942e98be1142a133c0748be7099218342878bee8ba70bf40b78171084a2bac35480c5130e151c010802f2606081c105883710c618a42e98b5b0c9e2daa314c6a9005a2ebc3278bd48ba74c2c5da8bbd06a618cc82087b5155e0aac5e0874117861adc5dd41bd82ea05c4040808b004200b40b98be317022d945e6930b176e081c47f80fb0ba504060ba817102b2024c4f78081011600b42f6838502022de45e284250d96081c1058baf17aa18cc3008ac2820305d40b88159012627bc040808b0bd605bc2f381bd016a02dca89823f08be040421284230aa22e2481390410bab151c2aa8b8309e652d2080c23f004205d40b78173020240945af83ff106e208c1cc83d100ae069c53780fb131906f60ba817102b2024c4f78081011600842f68385037a4c2c5aa8b5f084a1b2c105869716d618cc9be41bd82ea05c404989ef0102022c01081bd16aa2d7c5ad8425040e1b2a0dec003012627bc0ba816f0bda0e140b9804f00a206c41e893c10d2e06f42c4842502020e644138ff10ffe0ffc22f80bb047e069c0f28745163916260ba81710102022c1c1837f070a0de42a88b8913b62dda0dec17502e202040458159208206f45c3860b171506f62128399105a1fbc0de8bbf0c162eea0ded41f02fe0ac45f64093804e0084017802d02b22e545ce8b59173e4c2c5c98589037a2e948208ba9012627e45b940938012000c02d8092837b009c0108b5902e605d4001804f036200b45ca930b172600bc5ce8b9f1dee06f4314855100b62dca2c4c027005a2e540108b5926162e4c0178b9d02b20dfc1c2817312ba2dcc2128589208208f45d2820d12ee03ec47f4589a6162e4c4fc8ba8837b083495c8ef682b317840ba816f02e2179c2c481bd122a05642ea85510ade0314384809d0116016c1118a6103ce02d445688f18042009c5ac48ad8bc2179c2b788ad11e205442a587910d5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a240dc897313aa2b3c566811d023e21ca08cc9191815027614a85fa80f31bac3674075870605bc1bf838506f22f345e38bd708d205441248a5480cf00dc1c183850a1e483c1e640578d4600dc30383890bda179c89e864f08b100de03c80670232112404e8525006e2e1c08d8ba2806f01e403381190892027429286650836233401b83d100ae077c03a40578cca019c20d88cd00f20464224809d0a4a015c03acb5502362d6202bc005006e0f4404e817502e6015c00981b114060f2c1e6845f09ea01d480580fba2ba363203ac06700f2101408c8449013a14941c6866508362dcc5c980750fda20ac1ce84cf10ba4ef43fa4075a4ca507c5d48b9700db17f453640378cca01e40338119089202742928037083605c42f6817302ca054c00991b129560e640368b73104e04ec3d987df00ea081c5cb927705fa406c0988547021203ec44789531fd225320b2c66500ce106c03c809d0a4a23c48d8415380f2046431a806708920274292866508360e140b99395036246c4a558399005a20b45ca87ef261601b49328ba90bfa1a8487f41198cca01e42f385ed00ce117402e8a61006e027429288f1083646c43c887d9239e2bfc002811907a201e42928665022e05940a8815310b905961e891ed021d054e26780790a4a019c3fa93bd080a0f2a08cc067083601e433280370bda179c22e805d14c2027429288f1239e133c3c887d915fe00145ac946509a6054408c8b6f16ce03b434f810f09ea132204ec07900ce199401b85ed0bce027422e805d14c22c6457f4101822e46bc3e980f2813b0404033809d0cca106c0b2930b13150406332807900ce112404e8b7f0c6a0e3401b838302e20dfc1c28bb502a605ac0e781010d362f8448d8c0d0582081c15889d882d74f0404e866500ce106c0ba817300ae05965b188cd1811054e332807900ce112431a841b02ea05cc6078153036205ac3668bcb236206cc0b2416b80f2019c2248635181e054c0d8866516fe106c0808be1040e42dc5b1802123d646c43d98e9482cb26945b1415396fe019c20d92bb02022f84a0f82070fda1edc48d8074820301e40338665006e17840ba816f0bda018c93b854d05fa1c7c2449430813b00bc03c863500ce199420d879d105a4de48d886650f261f7c033841b125e473c267809d09a6308204ec5ed0bd60fbc04e807900ce199401b85e1086a146435284cb0a8e102c202856721f2311c5d191ab05fa0c1c0fe8be6813b05d40b9800500a101e6332809d00f2179c2f6806708aa106c26d9465073a0084478882716ca4a8c170409d80f2019c33280370bce17b422a8a8d00ca114c2f5838302ea05c41c2809d0c6e016c3c68aff02022a4c1fc81d70e1a31042798631031104060a985e70bda019c22a809d08a6199401b8a8d0bd617842b78101072e52d2080c5e7013a054c2f6806708aa199401b8a8d08a62a64080415982ea05bc016802111e215345ae410180f2019c20d810082a7019c03c841b0d421ab4080cc1b16de30bc0108808813b542c2f685e700ce114c22a86550c66199401b8a8d013a2a4c2f385ed00ce115403c866500ca106c60d8b6f00420fc40478c0c813b179c2f6806708aa195403c86650836298c004805911e21e4c3ff8101099e054c60d809d1012151c2658c2e82a717b42f3806708a618cc332803708aa2a34549410180f219942f385ed00ce1154531805911e2106c8e7409d8802306a03cc5ed0bd605d42f3806708aa00440b9866514c2014402d950b006e2a34229865507de013c1e880590c9e06c43328067083641040368399236220b401387ef24ca2ea2036c66500ce106c0f5406b94b203f44c0406780f2019c035820100da2e64013809d16fa017499d895d17662d843cc87ed22be2fda04ec07900da046c5cc406d80f223ec033406b80f2019c04e815111f62e62033c07902ea05c40b98101173227bc040808b013a2df403580fb00ce08ec034806d11b901ae2f085e702ca15ac074854700f205d40b8815902022e644f7808101162df404e815302aa2fcc5ef8b4f02de26743ce879905fa0bfc09488411006502411d8401080603fc215841f0852117c5fc80bb0c5208fc0f0820500d605ac47a846711f1059603c817502e205640808b9913de02040458b7d013a2fcc5ef85eb0bce031417e816509fa04ac5fa94b5047603ec3cc880303c6081c1058bb3037a2fe211dc17502e205cc033894500d6236a0b2c0c505fa05d40b88173133a03ec033895500d2239a080c15902a202740408317018a01e42a3810116fa046e09d8118820301e40a8809d01022fcc0ac805b0cc604042328bf0813b01e40ba8171011602745be4119804e1e5c3f0823a814f10ac1068ada812705d40b8808b010e016c04040798126029c08c838506fe01e40328151013a08cc11c86012062056208cc0a700f20564049817502de05940b8838506f205cc08c8003001201845a5826f0fea10f41a4825d027623cc4a889bf143e27cc08d811702aa10b4217826b05b510f62f585e709d50d262f585e102de05c40b9813b12a226fc07e80ff140a289416a851484df2e5c31c85e102ea17b41c2837902e6159c99880c5082213d417e826f04c612240d783c705860144510426f972a29c45d3411982b2024c2b881191742149446f41198126029c1c283790232) (ReplayFast.packedGroup 6 0xe241c1837f070a0de40eb85fb22420b041a988c7109a0bf416c81ab00ce12fc1d183cc80cf02041c285ed006e17fc34c85eb00ae0e0c385817302ea43dc03a823f006e0e141bc82630f0e019a03ac37f0bce1d9c1c182c117622fb4158811e80cf079440187fb0fc61f9c475899d0042406c5aa4057806e17ac1c1837f0d4e025402b80e900ea143c0e9935500ce0b041a987310b11019e01b83890a1e03a40e9820f0136181c00d8fef0102019c0ca4075812a015c04d80370bc20e0c1bf85ed017618ec240811b00f20b0406e873306d60b5403a40798be203a4353935509c6132c399872700f20daa08dc5e1012a015c04d85ed0176120431d892b00e9037602b8037296a02ec04a80c50e5e026c31d80810be21a9c50c828d0a561bca03ac66700e902ee02b803707120e0c1bf80bb296a074c27184f5023a037205dc095006e015c04d80e9071217ac1c1837f02364d54386903310ce181c06482c128e101d60ba816f070a0de412f80bb00ea2e5208dc095006e0e241c1837f09ea037408d811d8582181c819411ba24200da06ec09500ae03740ba816f070a0de4463892b109a0b0c12f80bb1b1a24e206ec09b0bc217b4240409b81d217842f685670c724cc4a5a850f0136104496e8488813700dc1d3903080af025401b85eb0bc205d42f3817300ae026c2b580c505fa0c5c5f284c305aa056428990f7035e04f45b3409b80ae025401b838302ea05bc1c2817307f60594610809b21ee14945b390311742181c0a880c11772075c0dc88fc8137015c04a80370c720e24839838507060de41bf80dd006e1a9c61585eb0c06181c2ff870d177230948698bcf0e9e046a02bc09500ae05d40b7838506f2026c0b5811d04be2b1c04a8057013605ac0a99031006e05c40ba910907060e140b98607039e062487b90b6831300dc30388f10f321fb44f88617171630ec9e88bbe82d700dc3538639071217ac2f08383070a0de416a90732242181c529870d14761bcc28980c90a4a06bc93b826282a7046c818411d8c720e141bc89ef062e018c594411b806e05c40ba91090c0e294c08d806321f5046e01b85ff0c0e2f9c5bd8bc5176204748f3409b806e025402b863902e205d4884870f0db617ac1c1837f0bce0e141bc8173018a0bf418b90312242181c2ff816b21ee14940eb811b04c623c454e87990fda13b4160815312da062408e809b22be2d7a0c4c0370c0e054c9e3896c82d71a9c2f583830e1a0dfc1c2837901ba434c4f64057812a17842f3856b018a0c5c17e80370bd617840ba817300ae2f8c60c8a71179a0b540ac851321ee06bc5b2813d847e008492a4057818a0c5c17e80370bc205d42f681730aaa015c22f8481090e43dc09e9027133a08fc01680210c8a2d7209ecb5f004240b202bc0c5062e1a9c01b85eb0bc20e0c0ba816f0bce0e141bc8173027a43e405d82e10006002412f82d5035a0a940ac851321ee075c30382bb00ae221a0acc2d5006e17ac1c18857286e1cbc890870c827b031417e855511320e141bc8263172e2e9c5388645172902563538037071205d41bf837902e6025409e8afb05fa0c64819835103e607d44b0854b17422e7c4408b9d21ee05644e14165806e0e0c0ba817106fe0e141bc8c1322122e1209ec0950bc20dfc1bc8165018a0c643bd80c5006e52d4271816b0712074c28784f501d21a9c8198351264a07b40f981f512c20624161813d1b1a1e8a09ec037002a2bfc4cf813c83131a9c01b838907060dfc152910d058105ae16a94e51255059607480950d4e17841bf85e706f215bc0b282d506a22f620b2c0950bc2179c2b786a706a205941bc85e1006e179c2b7877b02e205d4884837f063205ac0c481bd0c3a246a0dec3530d4e143c21a852b0de106261bc837f06320d4c155802d0f2e1f4c9cb892882d70de41bf831902e205cc5bc8b5d02762c2c08b894a82cb00dc04a85e10bce15bc0b88175221203a40b990f7002a33f436693e7027a1e5c3f0861d006e05c40ba85e10bce15bc884854716f204ec58581348263110431a8668813705c40b98c4116d2197c4144095806e17ac1c186030e1a1a9c2f083790262031404a8299164d02561bc837f0262031418c809b006e0e240ba81712212006402d8aff012a024a04dc0370706181c353860306fe0b0415282d502ea05c40b9809b21ee054c0b28611175e2f6c5ae813b0562045c4a34165806e0e0c3038385039e0dfc2f385ff0c061d9c0b88c411872311c5b487430cbe04ec4eb4153806e0e0c3038385039e180c1bf82c102e6059204dc0370c0e17fc1bf8385047a0e0c353860305820a9416a81cf05860de409880c5063205cc85b83f702a6026c0b2cb8716f22dd45c68b55056206d408b896882a700dc0a989270752421a0a9c5e7006e180c2f584ed0706181c1c281cf216e17fc1bf823d0bda0ecc22c89110cce0f5a04dc0c5006e0e242f694b503a60e9c1d584f5063e003c0f8805f1442283404d4131806e181c30185f10bc20e0c0ba817106fe179c1bc856f0ada442452980e905820d4c4958319210e018c0fd801507520e9448889f507ae18745bf891b16c6045c11d411f8bd605c40b9829d13121e3c9488b6a823b081c1068be882370e142f680370bfe1a641bf85e70c061d9c2f583830e1a181c0b88173178231246268c4116de)) (q (ReplayFast.packedGroup 6 0x19a4214c2830d2d107e3eb8d2a881706cc0da8ca2815b102c05680af1485102e52580ab15a9101683585fa87f316dc2de81d287ef0fdc2e183671b3a1df21fbc5c306ce0fc631d877a87af0c1c40241c7838a071c05843ab8b3a0d040a443a387460d241e643a98b720ec424f8362874f1a7c2718382874b1e540f1439f847a06f4a5480b6872f18e46614383870613221c3c2a9054a29cc19780b0806f00dc36c4385806e4c3a1c1c037250d0dfe01b8e8886f300dc8784363806e458a1a4c03729c10c9e01b8a4685ff00dc54142e1806e4d1216dc0370f890b2601b8362839700dc0e5429f806e2a8214ec03708950a6e01b8ca0852b00dc3884293806e366a137c0370ed9097601b86be847b00dc8bd423b806e50d2115c0371a45089601b8842841f00dc4fd4205806e13920fac037064d07c601b852083d700dc11241df806e4e0a0e6c037045506f601b93c4831300dc8924175806e1b120b9c037262d05c601b931282df00dc346416b806e4daa0b2c03726cd056601b867482a700dc9b2413d806e172a08fc0370cb9047601b8658823700dc53a4119806e158a07bc0371119037601b90ae818b00dc41040bb806e17ba058c037070d029e01b83cf0b66503c2648a5f102d027601b84410bfe44141d6800307c60f8432885850bde163c334867105064d2204dc5530c8502560308650812700dc2c584eb0a1e503c8fc83ce8103038c88e94ca80f3181c94f4067a552281a02bc5ff0882490c00183b0806f015c01b8067181e18546274075802a33f2035c46507fd019e30c8119006f05cc01b817521ee0e242f085ed0bce019c303801b00d601e42fd8095018a151c03a9035083610242b7856b0c9e03a421a845909ea3fcc478900f0a0901d602b803700ce006c04a80c50c0e151c1c480790bf605cc0ba90f70bc2179c2678573079a0f3c1e8839f08be1034049856f0ad641341a98081055606540d880750f9e1f443d587ff1c9a100c5b24095806e0e24033860700f217ec00d817302ea43dc1c18385014e06540ea8067006e181c1c480790bf6029c50c801b032a06c41bc828d05560bf40b9817521ee0dfc2f685e7035e08fc0f983192062193c04a8a8908b20f2c04d903480f3019c01b801b0c0e0e2435586ad15f601e414a829f202101ae01b80670c0e015c1c485eb0bc201ac28a86ad0bf602741c185eb00ae019c16185e100d614541b580370036181c0b9817521ee0e1405381d50329029e1bf837903da0c648188080813b0b0c2f085eb00ae01ac28a836b05fa231c155806701d21ab401b860702e605d487b837f06f206bc87f81ad047e07cc0d88319206202543998a890796132c04dc3d1099e01d43e787d10f563fc472681e516bd01d607b901316a901ae161803700ce181c1c4837f06f201ac1e781af00ea025418c81e703e6027450c4095806e006c303838906f20c5c8189239010202c450c8293001d01d62f085e7018a0dac2b5903115f501ae01b80670036181c1c1817302ea43dc1c282c303aa065402b85e10bda179c1bc877d0d2e029c05d80950cfa01ac12f826503d2198c0f3852510f1019e0b9803702ea43dc02b85eb0bc20e0c1c280670a2a01d40e6811b0136037203ac0750bc217ac02b80670a2a05cc01b817521ee0e241c1816f0bda0e142a683cd079e075c0d68487287618f43318afb124e0a6c82e411b8bc217ac28a8173006e05d487b8383070a0de416c81cd0236026e32f8b6916b606d45ae40758bc217ac02b80670a2a05cc01b817521ee0e0c1c28075039a026a08dc16f02e64a6a06ec0dd0216041483240dd82de05cc4b880fd147d026e1c1837905b217841c2877d04be2ccc04a809b0176029c33e806a813717ac1c1870b06f217843be809b13522be45918abb0cfa18b461d409b8bd60e0c38583790bc21df40b7809b149e29e453b867d0dbe313a04dc5eb07061c2c0b980ff1326263c4b5862d188502560b78173013626444d3406b82de05cc04a806a814f029c5eb40bb82de05cc4d4810b020a259a053c2c9189d026e0b78173134e042c0828964812b05bc0b9895880eb17840338173006e05d487b85e7070a0de47218075018a47242b5407580ae17842f580670a2a0f3c0b9803702ea43dc1c28e4326de0e0c0eb81ad079a01e4355838906fe179c14c828d00ea43fc89085ff074a1d9c0078735081e15aa03ac2fd070617ac02b870b0be21ca4368807480f30dfc1bc8ac880cf05cc01b817521ee015c1bf838506f2019c03c83190caa3a0c29282631c8501e603c8067006e05cc0ba90f700ae17841c1837f0bce0e141bc863d0ade0314a5a81f309c60b0446381d729a101e6356803707120e0c1bf807913d20b0203cc0370d5a019c074817302ea43dc02b8389070605bc1bf838506f20d4c463831905860b642a690ff1c8607c400783ab099213d433940678d5a00dc0b9817521ee015c1c1837f0bce0e141bc8067018a52d417e831709c60b0446382d900ea43fc72185ff07461d9c1e5936f0e6901d602b8173006e05d487b83850c6618e4721823f151201d492a8021090501d62f385ed08b20e141bf823507060b045f18bb117da2dec5f482b1014d019e07486ad006e015c2f5838306fe159c03385f10e661c9ca3882c109c61c2c36740678ace151c07486ad006e05cc0ba90f700ae) (q (ReplayFast.packedGroup 6 0x1cf22b9c30d062e02c4913825e8ae317c43008a808ad3001491844e5879e1cec272456380620282246c6ab0919154603092ae8a97000c1d78407079512d61e284b50805151600285438a1e14be26684c9079e503c2d9858b276a02ea296c637257905c61ab81708457017411542db865e0b6a291c5b3093e02ea28ec5b906c5141e1aa8199032e0bac0b844eb9e0a3c22274c6392241135e1e88e4c896353e429f82ed29d11266693860d1a5d12462238ff2891b0c5c1dcc2a707720aa2230c389001d11260578a2c886726cc92285b30892006447285ff0602441429d909701750f76234842507fd0ee6174836d24ee4dc408d4291851a0a448f4434b8bf217d40fe81fb03324d4413c851882eb0f2c1e6849f02e902d605a84d701790d06218820d2191029e2f980a709990b8e17184ea81bb0f3ca0780dc865b159c26543278be617c414694b28637074c19394b485f74aac3cb42e786ce14aa170c2eb016109d6189873f06c20aa2136c37306fa098a0b6c3e50795055e2348af482531d8419f9368824f180c34f91c68167137c06380b3078e04a41da91c7000617dc093412989be02cc06383c70be217cc2658009024f105c93f40c7875e0eb400285f3099502ce26284c70be646e2056c411082617c400183b4806f00dc8ff40ab865a22ba034c287269100f601e80ab06760cfc1a0837b13b217a409280f0807b02ac19f833b015a2b942568ad9007a14b429782fb15cd00f61a0833f0676276405580ad15ca12a456d85870962243c03484a315ba022c2568ad90bd212342f28169066a2b5c1bd8373007a02cc42480c7106a0e441ee85a308660ee4571846115c2175c25f8b57002a4702063c37306760cfc19a8ad706822764055848d015a2b94258890f09522b6c034858706f617a42568ad9007a02cc2518add0bca05a451784eb0d822b9c3c185d70922168457084bf15c502ce3d380c70122158a056c33f066a0cec56b834113b2167405585e90bca0d0419f833b13b20cd456b80ad15ce02cc38787590eaa1c84574834b02522b6c2c3812715c212fc2764129891a12ac253849f121e2b6456e82750c5616ac34740b3867e0cec0568ae70156177424685e506e602cc25584a7093e243c56c8add04ea14b431581290ebe190421d86910ad221d425984bf10b62b841dc85a70a0e1b6c36f877915d104a605585dd0bca15bc19f833b0166234420486bc81670cfc19d80ad015617742f2834113b22b6c2c380b3025212fc2b641298eba0cfc19d8ae7015617741b98ae10b12049e2918785015612342f28341067e0cec4ec8169066a2b5c1a586df0b521754853862b0cf62b642508adc81670d0419f833b13b22b6c2c380ad15ce1e1434380ab0bba12342f28169066a2b5c1be83730ebe049c3bc8ae9069604a433686370c6a15a425f8ae10a461b7c2d48571214e291433d867d15ba2b440598262825317fc51741278d0e17a42ee85e5024e4e7c2f985ff09d212fca6441278bba17942fb86350ef615a425f86f0815b02ac2f4837b024d02ae19d833f068227641bd80ad0b062b7c0558ae70a7a049a055c33f066a0cec0948ae906822764056857d15c6160c56f82e10b0e2b6c2e785c50aea0c6c1be83730ae229142db80bb0a7614fc4ba855105ce2b6457086df15ae0d2c31581570ba2222413a826d211a243c5688773015619ec1318add079a4caa094c33f06760d044ec80ad0afa2b8c1b985b50ae502b619f833b015a2ba409483730ef60d0419f833b13b20cd456b87210b3902b619f833b0b962b94094854315b216b405d80ad0a7a2b9c3158594815b04a42d680bb0a3a0cfc19d854315b2172c57284990ba60d044ec83350a8a2b9c31585a5015a16a42f040ad8c8205a41be83730f4a152c0b6887b121e1a2c419867b15a22b74056937b2216098a2a2c54501e1169619f833b02520d044ec833515ae179c2d280ba8bcf0cfc19d8595066a2b5c1a5854315b214b42e58ae50932174c1a089d902d2178c2ea85e195c214e407845d58b521b7c3d288b311221dbc37d870f0d5e1d7a2cac33f0676150c56c85cb15ca12640948595069202ec570853f0b521b7c37f89748ba70cec19f878515ca172e1be869682530cfc19d834113b20cd40948ad6824f1b04386403d806600f409389748a870d0419f833b13b20cd456b85ad0a8604a405d42fb92ea1b0417d454386760cfc1a0854313b104a6094812d148a16dc57145ad86820cfc19d89d9066a2b5c2d2c58f0b3b04b457145898ef62ba22a1c53b0a8603c22b9c7210ef515c619f833506762b5c1a0812913b1158e094812d148a2b8c2db81628aa32b9432d91ac8a9704a456b40f181e225d40768ade81e303c407589788a57170c0b040ff80220164242833d010d03f629580fd12e2042c4b540fd81fa03fc55d452b947e255c0828a368a4314ac2908edb041a34ca295ce371a26082c70b45259db23b6c3448edc8a4308241038d4c8a330cbc1ab80b08a0b29040b844fd803606ac0d69391299e0dfe1ae837e89e7490c2ff858501ee2392272d02105c215da26cc4430239135e25294e2898714441e744bd9d6606e47064493836a32241e98c8a890731e48478c768903113c1da4467840e484222cce2b1c4a136c7274453884a4562225c8030fc604d221ec4d325d510be1038d28885b) (ReplayFast.packedGroup 6 0xd86352854486b3163429143158b1e29420e5c017039508be37a85bb0de504fe21b844f045e04fc28f806920ee0b6a173d3a303550a4e149800e85b701e400d910506d21e24034866e82d3045c0b442b98026421a144c01b0c560da213ac6ab04ea1b52141ccfd071a003c028805d247d020e0028009017a02dc114808324650a0637b86f30c4a144c2de8537017508a600484a12469089e01288548223045c3d587d91c9a460408841bd8856154c80741b783ae074417581ae82c718443068c8b0a1632620a2c65f040e0824683412b840e08346d440fd81fa0142085c535095e02ea082c50b017503f605d853901c6038414281bc8173183c7ea408389560ec2033cdf11a1210c46dc405386ca0d5c39b40418bfa1a7483485d501720cdc34e85fd0ea21b3c17a8633071a002c003838b07120e3c0b180fd020a0bf402084f502160a0c114822704ee09fc14086690356014c1468083057227742e982e700cd042e17a869d01620b6c1ad85d30dee1c2c2f18f78820b18cc39e87370b6a15ac2f2858d085903f608584a7254d010634e87510baa17f436782f501720e3c1c683370c6601041ac80b1050619a429581b680831a743a885d50bfa1b3c17a80b90016058c00383370c660a2483a8041028a19a414180fd2742277207ec69d0bfa1d44367812b11b2231407688ba80831a743a882f50016058c1449075071e0e24003838d066e020c15c85d3020a0d6c0d581cd051a535402989dd025603f402042b98b1a15ac2ee845485130c4c1074163866e18cc10c80b1062a1cdc84c810586ca046a05cc69d0bfa1d4436786330c5219ac254867d071a0e3c08281b70b860d9c05c873d285602ec38183f481730414314867d071a0e3c0db83670b8618cc2fe87510cd6146c34e86cf0016175417a832f016209f414480b902c506de2e9858d20cd041634e85fd0ea21b3c31985d5020a0a3439e87370b6a0d84374419d8b1a16c405d41058d3a17f43a886cf0cfa0414095c38f0716145c29b94190dce174a085c54107dd041633e800d0712001c005838d0c5218cc2fe87510cd612a42ea869d0d9e0ae42c082a9062643ec1c2837105fa199c14382890bbe166c22a858d00cf019c02040fd91a623540ce88ce80cf0e2c1c48007009e0fcc07e806710be22e2033c389071606dc2418a7108150106003804f01fa019c02088b7025622f2020c38b07120fcc42f8041036e124c648406780ce25240858105128519f63198ee88ceb082c8b343ed87da43cc29f80508ce71ab407488410f3e20dc3f382091129173e49582d50b9d19b64cb82ff109912d63ce8831108212d41de42d78aaa4ffa167c2d7059e02c2333c2b5057202c2332c0111fe5198e31c85670821197e67d820b1b1d197622085ff11ca14ec1da465b88d2474c9944659800a14741e64655905640646cf464d8aae42149dc444b922e0c1c2254645a56642d2179c2f32419190e05881eb039206420b7c601221605bc9274631862a02c2317c62f10f918b602c80cf27d118ae31b8a0f00d24dfa2fcc6ab062e410c00482a68bdf05641da45ed816e38e405c43a78012000c30183a689070e241c584bd036f06dc24183db07aa38d20dbcc771c4e06dc701403f99660a5c66a403b80761934498403b807e00ec4cd44bd8bda12f464a45ed836606d467145eb9fa613547d845e7996e136c677404b809649d22f0c72b2709144e2ee85e90a25175e23b83e1079110e621c80ba87a70f4c98845d58d3a17f4a2d45d38d3a18cc7b945d1918e173e2d3836a8b9711cc39d4095812a01841028475248517168ff9241042116de37a86f306b6352a2d3c32f14e653c42d3422580c208922d9c4cd099616b628684df017516a626a82b10f35022604392df0111169e17880b08943128425780b68b4b0b0c6c645a388ea10522d0c3cd29fe0f2a263c3d5004a0f1420184f50a8e0e6c26784c68b3b1f6c0874169a7b201120b3c16902ce53322cac6891389129622f816c88931294224458b835a065c0d5837f0329160e54f94f1016115d60d780c9268115ce07480368ae30e34867456985b206fc058433f86ee0b440ea40c9867e0d949e7922701921dec6a587770bb60b54869870d0c0a0aec75791fe819315a4064833f06ca15cc397872304f215c4a7b81ad26de0a4420c8003032115c62b88569062e0d942b9827d067e1cbc391948d04f201e4a40825329ee1df49b794eb0b760f3c2ba45718ad20c5c1b2857304fa0cfc3978723291a09e4a40825305fa08fc2b894f729d515c62b885830c2a162c77a8f8b1f72119421190248b175144a2384650aaa414c8138f0a8b07160c30a8dd48b0718546f88ddf20a637da2becdb90c1636d22b8c0791c7515a61b2823f244e4f3c19f8569056e0aec05882790b92094c03c857d05520b543be877726de53ac2b885bb206206541e780070c9e15d42c185870b1636dc6dd92291b61162e5058f290b1311ac99645879d9e182c766458380f215c40ca80070c9e15d4161802f0f3a21648f884ff0c1e4e746c68dea8aeb15d42c186830b0e37149148dca8b0f009c5818f7523f63d8a2c1cf1d1b5e2c0c78a457d851e53c22b4c2a3054e069c2b445759db63b5476b8edf20a63b2219fc365244e09dc058833f039a07ac84f811b279e063415182d5034e0fd43bb93430be2)))) (q (q (ReplayFast.packedGroup 6 0x6c40dc856d0742110c21f83cd010202ec43481628adb062423c823b295e12cc01f85f1000a002420b83af0a8e15b42c883e5169219ea322c677096604a401f86030be2001400486451d663ad418084d505622a1c3098c911d6e0f948eb8a6b079645542dc80bb1d3210fc44f83ae8c8b19140c4845f295e19dc094803f0c06185c4498fd30206067c8054645807e180c322949f0cee13542aa87170342197a33bc12901d24d6c9e680e9025237b22e0c3e328d9057e979815f0b820f3a291c03f0c06181c2f98009208643ec18b827704ca0dcc1ba835d284505760748fc0825300fc2ff80090c0617c42f98607152a047c12782550d2204a46d5815d01d208fc12585230d3219dc6ee8ddf1bb637941588b148cef00fc2ff824b0d6e0ac40a8900b0cee299a35bcfc51f720ac40a8874314d1148e01f85ff0012180c2f885f30c0e2a5408f824f04aa1a4409480e9000a0c046d5823f0d82062423c823b0a461adc01f85ff0496180c35f89c7056213544ff46bf807e180c2ff8df71bf61afc6f846c1847e00fc30185ff05be1b0435b8df71bf637c415887430aae2c4a360c03f0c061b043058555120e45543ce83e5292e11a416b85c319c91b0635b906c8d7f1d0c2ab85a88d6f00fc301900b004e51bc22f879110b20f3c1e584f507a20f949e58111235233da17bc2f7271d1a6601f86031f823784805845f08d206247c64691a1f60c5c15182cb05aa47a4058875b228d1a3e1368e428d17009c0108c628d0f0f948aa467ba5863152322c6171fa5178630883028bab11a48d3454186ea075a1d5c6131e05092e97a9393079508d61e585b90602121a076d06b1ebe52bc6ed40afa36a3e9201fc0e9007e184411a80ed015e17542f082d50a8206ba076c45f0496028c83583ab1e3a0f3c0c484f51e5202bc2ea802702a21e5c076859c8c4b18347694545961e4a721d5c0a323c102be2a280af007e0eac2f0c60b014615d63068f488757489c30285f305aa15d2057c03f015e028c3058e28846b028c33d40af8a8a028c6d5803f0d0e02bc01f80a301d24782057c625007e17842aa8235015e0ac426a865f22b62042057c5e1014617cc00280091e8e184c7a6913305aa06bc89f8201040e350c32280af0316177c0428339054508d631285e1014617f41d5868b046a08242cd868d9e96184c7a743ab8bfa178405185f322660b5454f94f7035e2ae489f86670402081c1518d3f031602bc32242358bfa189401f8dab02ee028c2f985f10d16082455c922907560a648f491990eaa32e4a7782348d17028c334cf410c263d121d5c5f30be244fc147829905960b448f483ab0d8e1d5407780b129de04822a2c03f0a8a028c33446878c163b3a33dc03f0cd3182c740465fa07a519a322c3cb079e14747f58535293918ae21588088c4b028c2f094af007e182c79445e1814641ac8b8803e8bab00fc051860b1b7103b62aa84b701da2c92241c4830ba745dc3f645c3a34a519a2cdcb0f122d12e626a82b1041242d420287ed0fd21f547f880f9025a078a081d2650fda406426a87ad0972040c3cc45458c2200fa125c60b007d063e12a80b083170014004933c8227106c8ac403f814603a479881131e4a15542a28ecd007e41ac78c8f3b1606184c6da8f3f22660b548728e7d08be00b4816411381461514766906b1e320624a57845f1e764cb46da403f8146151476680e91e62092c17e85f305460aac01f8e7d005a1e743cb88590fa6044c26a930528cd044e79e8f390c0a2c14713403f8be6092c17e82a3055600fc05180e91e6241ac78c81af29e206b417881b10316389c0bf87ed200a1e640138db5295e096c79292050cce02c42aa84010c120cec924403f8146151476680e90402044c01680211cfa00fc79d86131e7e0b54966913f1c4d044e051824b01d23cc417e85f3031e0a8c161859b1cfa0b5479f85010f2e044c7b245bb82a2295a2a2c0a31e7615140518db504960bf400485f103fe08fc0fe906b1e3217cc013818f054616d616192c10f21063e10082ab031e3fe47134545814636ac30b8e7c8497028ca0580a320d63c6479d824b1e4a166c73e85451b6a36ac76689070c261e7c79f82d516111516051859b1cfa3cec1258f2508d2151411f85550fb9166e051856b8c2e3cea2a2c0a31e7606bc30982d51e7d092e0518f3b20d63c642f88009295e36d42a2823f0496092473e811f1d991516051906b1e3252bc6da8151004e062422f8f3b24f2185c76685451cf915a63098f3e8a8b028c8358f19027a52bc6da93590311150611f900a8a630b3c0fa452b883238a2291d3750ef5147e3098e2c8833182c7134189879617c400483cf0832062420a451d80120f3c40a85ec8a37156c05d45138da21b5c29e92408a17169c15445078cf61c4c29888ab0ee112f613b827b0bbd12c612982cf0b0512a615385072a11129e00a91d707ca0c0428e83ca86030c0439d4493884a2332241c1b902fd05a6010816888ab05dc25e442d85d615a2078c6ad096103be07880ee88170b54a7241cb8c0a072a16dc2db22e50fb600a83ec880b1354322433f86ea0cfa1a5c00b069504fe303813e8097129c025412789c6049a196c6a906590fd60068404813b18d404e41318bfe04c21f9c01922890fbe00994c4870b0c2c9f74371802637421b3c3350bc1) (ReplayFast.packedGroup 6 0x158a291d1411ca90bee17d84c3007e017442341dd85f6130c01f81dd0972109e008857083bb07741e2c5f1004e00bc21341dd9caa081c01f85f300021e4ca1e87e71fe20aaca0f81b1035608fc0ee82fd054d0bee72a846f0a46379c1e2805d097217f4a2981890586054408b82fa8bfb081c6e343c58a46379c1e285a99ed60b962858f390b520b94a2645a988de00fc05384f5013d16762f884d30efd0f16237850b105a20c479c803f0be617c41e2452388de142c41688311e7200fc2f985f1198601847b583c587aa0e641cd841b099e105422f83c509ea1324269944c8a1717c4a378de719863dac272c02f0f39130e67285fd19c112e6a1c8d68891736ac30e945288fb18747b5446f8be2007c01284279bce330c7b5440d89a60e862aa930685df03a435684c9118e1b4c17786eb29e50e1e2fa85f30be2247a179c7930f3a1ffc4169092855b142c152428f8a7e0bcc90682ed06ea0dec9718318849717f436b8671099e1f22123c3770b5109060e381aa810f18148624085810a021c10089cc8477119c891941e83e30b540c4d4f1007e17cc1c382f10549057612492e125821ff2094c42b0276511207cc8b125c603be16580b081db00fc0028009088640841f980ed222244049da83e108f611e493380ba81db00fc0f8840d09c9028e01f800920420fcc938889f0a76020623e80ba80fb170401f800500120f2c26181590176425c209404387c614241e6403f80fa00fc303804301d21fc203ec043007e180c30380a300fa1ae4977407d81da0fec04094af007e00142598301031211e411d845f02be17fc12580430c06181c26a807d02a22a8c077868b1cad03be31186210c3e28f4548846f154901f60408043014601f4305938081db02040768021008600fc30380ef2906010c01f86070c1645541f28c8081df38fc3438c7e81db010c01f86030c0e028c07692ef259238fa076c60b008600fc30186071c824b24731409f82a2045c2ce91ae810300fc303906b008637e203fc2f7024101f6021803f0c0e29f201ec03d0ec1010e03e8043007e180c8358f7d008641ac03f808101d23d8a040c07f056201f4021803f0c0641ac2598103036202040d682cb05aa0a3c38385171efe1be42808b108103040c0da804320d63a4203fc60b00fb010c01f860320d63dbc0748f5f020606c403e86131ee201fc9b68e8c80ff010ca0e407da0d63db4021c0e9010201fca12807f008603a401f80a30412027c0769407056242d458287ed229600b466a807d1d4903b603f803f01da117c1e583e500860824074919923ce323c55c860d05aa3372076c60b01d901f61f2807d23ad03b604f807f008603a401f86031f163f0407c919907ca336204fc18908be01fc02180e9013e3ec409480ec813f03a403f94af13ce03a4021807f013e009c8f1409f807e180c7d9860b02b901fe021803f0c06148c10484b900fe52bc04f8fd3295a37aa04fc03f0c06010c29184b900fe52bc0c4845f139e08248f3803f0c060e843058027047e3afc3cc81ab0fda458203fc0430a4612e401f8603013e03bc03f83cf23ae117c677919900424b3c7cb40ef813e010c29184b9041200fc30191e71fa501fe27a80430a4612e401f860300fe46648bc8d991d6901fe04f80430a4612e401f860300fe0f94677407f813e010c29184b9007e180c75f807d22aa334203ec043041200fc0748005060217fc55c82d5051e41142d080510bc64ed41d783b300fe01f4077409f8086148c25c8209007e03a400283010c0652b4858809f1bae3e5c74f91991572334416a83e523ae16849da812c813f010c2918209216212e401f86030b36184c04f845f079e0f2c27a83e50482325c8cc8eb484832ae416182d522f233d204fc555041242c425c902d10c2027c0108837107a090412387e710da1f840c0817d2076059c15782ad1032122c344936111521924213874a8a47010c01f80810c0619ec33b852322aa3bb233dc18908be52bc0af803f01d200141808479047617fc33d824b0102180c3a484d50c8a040c3458c650372369a345c151201619e4551467b810200fc3018eff1e160ac432288b5194d148e32285228cef0f441f285231e0232a408b81b927b5148e15884d5150e327c2aa8522825309241d04043807e17fc3018081008619dc33d8129295e062422f868b0c8a37cc9968fdc8d1733ac9968c6c825300fc2ff804302520f948814129807e17fc0219103007e17fc3018677079a13d409491551f3d19ee7838645194919de01f85ff01d21c92021c0e9007e180c2ff80431f5e2ffc7dd4043810200fc30185ff0be6191c7e78f070372045c0108791229622d43d587ed05563934021915f283e0f4405f82011ae60f340c584f5229e0a8a323c2b109aa2a1a322d1d709ea04a22d4c28527d104b62f185390b8e0eca07cc209000a0ac485a87ed0fd21f548028ff108060ffc0f1812d083644ec07c456d8aaa1354291c4050b52191c8ac43a1a33a1efc181c02721b5058e016868a8253135415891a90252213c0d887cd238a21ba040c6450c220202094d265229246a2040c6450cee04a401f860301020c0c0b18e9d020645541f2845482c7182c32240818c8a04a401f8603060604a4a578523007e19dc25980050602040c1588677031211e4a578645025200fc83585f10012)) (q (ReplayFast.packedGroup 6 0x1b1e65b860b19651b1610f8dac87cf0f9c05d44bf8de24b6c37b44ad8c6a248a0b6c015220205b41f291d7007e11cc822828289474ccc23d8061097e104a044c05d01110c1619a830480af128c256805688eb006404644118bfe18d49cf408188ea02021f0c41107c11ad6a0180570d2919ee35680e90a5d13b600c805d09e502ce2ec85db09d902b62ad80b30159104626e83e30d6a297c1d643e187c2172c208851b08f219ea1f0c0c70be217dc8dd84dd09be0f341f0945701751b0635680e907711afe26e851a8d1337743448dda8d6f04ec22544c589c61a7c2624461802a003a21cc01508c1031e35b850d0a1210e423983c70b5a146c06346b78e76143428484390b5a146c05644118b96146c20845719bbe030466c453381da00642b843eb802e15c2085c0610bda042c1e543b3a96e02c2096c0150a6a14cc0964051802a0fac06b8050824f180c34f8d630b32163c09343af802a0f9435b91950d6a0ebc1d985f325891ae61be827f2519127e1f0849f07591ade1f09405093f127c39d41058a22041235ac005007e424234cc237285a4262348c5ed01ce48cc1bb921c887310fc21c468b860e4a7440091aa85db0bb4a7481248b4701842d1467b816602ea2c6d3a70b1a1542148c33b0521125e183867a8503125c14046879076510233dc557113919de18390488cbb082c2fe45238862148a2fec4310bf9192616082a4865f0aa419782a48bfb48ec1cc451b8ac2146a2d4c7b910b1161626d8d0c8ac7082c686443d887a3ccc26a8f428a47498c95641458c223cfa095c14519fe04ac6c1417b8412461c0bd450ba49a1fea0dfc1bf038202c2266c2cb24d508ee7fd823a898f18dc2a740ff819e03fa04ac061088219742c283b5212e025427644c3873a432c41382ab1fe245b41a944b98302432c3f684cf200a484ca5a44b5803e18aa245d0912a020ec223ec013032911be18880b0844b03a411243f98d5a03a41c58189035e0aa40f985fa87ab1d5c3a9860884a3227c29d80ba8237094412c811b0a3236b21e2c3f928c10ef624c861b0777185c6bc417b841205ea1cdc24f06370c2c05841799a32184c68b405583120b2c01f85f302f2491c0e1801300aa0c6c15b83790f410c6e8be909f054d069605381a503e2525217dc60d03b5069605381a503b50b9615382a91d060ba41b982c083bb07746ba41ff8a02468a0eec6131ae1076e3058d78834b183405340dd81ba1bc20bcc03f0bea435202ad24703860152054c66701f101560018055009e02a413d911882671aac15493ad0e71047e1b9830d29d61ce207dc0e929ea0cec4584099807e0262053d4931a4e35ac0f886131add02966b786131ad5026628780a6812f1e043c186b480df00fc2fa809709720264990805b00de435c261406f9e7200946f3806f1ed600ac018944b0f3a20b4420883108ca00fc1ea84c7096a513204cc031289600946f3806f1ed600ac2328f3901321e74052944d01df12d41c983bc814b00c4a2580251bce01bc7b58465005640b42a380a528a600fc2f984cd09ea03ec3c8902323a64952052c47d00df00946f38027012e12e42f8806f28a60294990805b023e095412786dd01de0622052c0a500de514c0128de70b6a0622052c06f28a608fc0d782c30062512c0128de71caa00fc2f98d8d02a21e5c8a884f50fc2076c05380a5026d01be04b84b9004a379c01f85f300de130c423805b26421e4405fc24324aa0bf415482c3258102962aa944c812f00c4a258f39084a026404b8f6a813300c4a2580252542379a04bc03128963ce421280252442379a038c4250819009672a807128a636ac99080a50fda200c0128097097100960128099098600c4a258f39150a3dac010808e804b026426180bf1ed6009479c83d500e2514c01f8dab264239542f9808b000245443d481791c9902fe0389453007e02642618dab2642395479c85f3004200043d4808b03124544161817922f247bc726408b8042106c7fc8a87020208041c9813902d202fc04540a58132452c261409980e2514c6d593210062512c72a8f39007e17d49f684b9084a0ff47b58099105640143cc839907760ffa04cc7ed1006025ea0f9123155501c6016803128963ce401f85f50be601c426193ed097210943ce91cf1082133c269944d0996151c98140718c3a3dac037c03128963ce403786e5289901be01f80a709ea39540d9803f0be600048bc87e70586496c0bf403183ba4c84031803f0be202940188f6b1986211c6f381530972117c09d83c500021e443d8902300dd00c60ee932100e200c401594531b56379a038c1dd264201c42458de680e302940ee932100c600fc2fa85f1001e004425c8797000204ec3f087b1012e117c44784150a8e106c099809900e1025e05281dd2642018c2fa803f0f22408c00087b1001e004425c813b0be201be037900b047e025c8ea81fe814b142c4168f3909860694a2980a5289a0b947b583d5252d0b960ee93211b560b946f340a583ba4c846d58de708de142c41688311e7216a401f85f307aa2a141cd841b099e116c05284c8834b130c2378e550366077499080631caa00fc2f985f100021e443f387f302fa05fc10081a483bb142c72a8f39007e17cc2f881dd28a60bec25c85231bce330c0308f6b006250f415582a705fa1674a26831b0a8e) (q (ReplayFast.packedGroup 6 0x30f440d450b8062527a264c61b1e05130e7ab86651ab112fe7ad8cd30cca356a0d0c0e91f19067e0d087990fda067a201c8030fda1cda1bbc4c30dfa0dda1d3c79d108210948e8930281ab03540274377a60620dc42087e70f3e1cda10bc05f08b1068e3089492833f119c0cf941e8343068c0d081cf8a162aaa0dac3ff20060e72091d19d04125032049c09301d21874091412f807e2c7a091c031012645fc09188a7007e001414b86111b8636d4314802306b231aa091c6171eaa024c018917f0c2e00a414b85551eca1844049803f001a066c7b68f3b1faa1aac1b1904d02be11540e881228127024c4524123833642b4130824302a228d2049c09303360744201812f03661aa498a8151022e255ca738122825f024c05fc617042d02660d992648127187404986610c76100c354819b0cda213418b89d10006016c17480991d060ddca7c80be81330e3c04c9032817f073c9ca409388060e3c0978093002a003c1d386a9097e02fa049c4030d52024c05fc611017d024e55e850f14d6024c26440bf80521e44354861b017e3c0a097c031197e184476c80cd0052090c0da9255025e40b2340cfcd0dc23f52331c6111e75196620d91a08807187420143ad8bfe0eb2201cf5908062292089d10102264652314c717099e0ed420d880888b31aac38844038062100c018845922fd100e0148cbf0aaa1e7442084030c220332089c4cf0225168e3518a8a8ad718cc89044738d562a2a22cc0291385103e3128ecc865b0ac45a4428f862e4ba2018c03102190a2e77a86151dad03de00c80f707e50a0e01f8658842f184467141b58052090c3de41498a3e38a2020c4cf00821162068c0d1042e0a2a018c61d0c725074661941d0062018c141822b142606d40a4828f029505262f485e30032110c0a492c2851f00c41968297091906d6141941d036a08aa141d41d0c72330c018819b08e5052e308856a8257185c30d8f488063507431c8cc326365074095822b065a06d4018814b05061e6430b87ed1b7231bc6f484ed22ca37c2141c0230a66319a0a5c02904861e644018611233a185c79d84ed1f9900c602e86390062185c6378de900460f6c0a5879d2362080410490b9083637c43148df6806318e41c6802928aa1e6485c88030062184489e85fb0d3a186c7ec41b594d6513a095d41d072e04ac0da8023005243b20dad31b283a0e5c0cd87991006185c30888932306081c6b5412ba83a0e5c0da812b049700a445241b58c720e341ac85cb07ca00542f9803f0796003c1418479081e152c1d1828f0e7904aea0e839702561844125412b865a50741cb879910064c6c3ce882d10b2367c095880b006240c2095d31b283a0e5c31c838d0d3a17ec018812b036a01bc3408de88063090c8ce86110061092e69e8ecd228236d2095c7990f3a3ff43f6882d055605f4100812b0ea2092a051c4430b46028a330c6172835159e818803f091911ce35580630c720c5c87d904304ee09941b9837526e2014c34c82a30ea20b02196c6170e7109d626d93b28427084c01f93310a1a159c55e832d0c720e3413a86bd01f60d2433084730cc51ce63088f6d1f62159c109803f157a186c7ea4737840e078c0c082fd05564ba239ac42b0801130e103842509850976103915083130e2435382d50e6a06240d781ad2066284412a825d03e64b2c15192d50816176c3bd473585aa1a9ca7b81ad266e2842399c55320591cc63e58dab04ae017c1ac82471c8515363e5913108ee538c968854c8e5f0d6401f88468e5b06c454e45118b9e1442395c2b1150d1ca60108da28e4f18fc87f4725840e060217fc2970995031631986ab062e274483d92e9018a0bfa391c55302ad1c862808021217d1c7e5359133053a121238dc2d513a101262a6825700be1f2c1428049001d1c5602d90d6849f1d7418c40d98a1a142405d86d504a6036496940c585e2093c0d580c503f1093e127890d0eb202c2381c0d30bd912e62128207239a078c38184b88e271c6c201471185fe27422dbc6a70b6e0aa237fc85521650ea637f89d086b300548eb83e507520f2a093c12706b11c3e27a8c5080d7108c03546ff965a1bfa384c7290a251c0e15588c08dff1aac17f800b1fdd0bfe18b82ff054d1bf6267854729691bae37583cc8df7274400686f993a200fc7f746f5855605ea378c18920a91a1e267804086d306bc35380c9276105d60ba83688b5f489c0e694808a230b54353838903e206b4a7b84a72066075c1bd82f105f208bc15140a9a0f602a2271c1f120650b3e16780b114fe06ba265c6a705aa0ab21b1c01507ca0d8a1f8c00506c70f34180851106c508be11783f0898b004c01b449f8a021a1c89b43678d5a181415d91ff06a6144c1aa83670e561d743808318867f1a7c6b184cb00820cfa1f8c6f306b61cbc1f8950486b313142d7804306b20f3a093c50f0a1a142430184e3024e127c05d46eb8daa0f2a374c23d07911a96287867a885b28c491e433f8b1e15ba19ac2bb0c0a1a848ff8513067e10b419a82a68a871a942a146e78aba4eda25fc0e9071e02642878abd14d640cc39684be819b03343738f9508ca3db2373c46b08d23d4a36fcc5b196a109466646d9848a090c03341db83b635ba36ac50904791b4e17581ce8da316fc3ba46cf8b7202ea366cf850aae3d9a365d3fb0f2d) (ReplayFast.packedGroup 6 0x3a41c5855123ee1d548c4424f8a86074c21a842d0ab6128c517841508b9072607486ad057616ac8ff860506a6144c1aa824e82671ab415d87010b5503ee0e98367085903d62a180e9042e15cc15d91ff0dce000c1a9835525a21b5416c80bd0702097a079c61b01e503562a1801301d20e2c8fb91750ae64c64356852f07ce193c284855d01f60bb409983130e4e0a9415980b103920352079c5510956150c074838b23ee03cc07486ad0cf60ab427a82c3080503ce64480211a3e03a435687970fa6045c09d80f501e6133c1558435054a13d4161869e8d3b45d4913907b0ac345ac05844ab8a8603a41c5855123ee1d548e1428d805a0e9a06bc3c7051901ee2a1805f0cc211ec22d888f082a1b042b083c50bda49f403d84ab01ae48ca2a8c61b0cf6154428d804981d2150c1c583f925a201222a8c61b0aa1174607486ad0ea60b922a8c51b0ba211da107c0e90d5a150c15682d1059619ec286850900b2128414e820f021615bc90283490cdd11de07486ad055a19ec3068476898703a43568543055a0b4433d80590942042c2f283490aa1100e30684028943150c02c85090a1a1b5438180ba851b150c28484c281f303a43568543055a0b2c33d850d20f60584284810b01f202c4146833b0266157408c84a10dd5042e1298247035502a607486ad0a860ab4054867a81b3150c53d847b0cf64e942f2810a81531b9c06c80a8882b10542a145d18c36150c34e85d1082b018431a84148ba31a7411994430d3a08cc2e891c30f3612e48c6479b8d3a08cc7ce45d18a861a7411980e90cca0ef2119c0e90d5a150c33d85d129de48141f385090a1a0b2c16885e504651a7628d811f81d21ab42a1811f07ce018423d855b258a104a2c6c20b041a380208fc0e90d5a150c1c5867b0ba253bc1f382cb05a217941a480b10aa21a742ae811e8aa3199c27082ee89833a043058e7c81af150c02f84c108f618f49d385510b1a158422e80d70bd91ba600b90a2882b150c23d8414898310e401f84c08a37184c28d44c18a860f9421c919509be137426086e88da3529c36883ce8a373e4c7594415882a1544922843b0ac2146c348850928d51a7e8bc8c888b331a7c2a1806108f6330c99985f10a1a042c2ad84e1082616646b147958c1a1dbc40f8fcc8e57136c395478f9f5a3f6c6bf849319f11e363058fda87cf0f9c29747898c6a330a1f3c50d0a12150c1f386ea8f031e04641462d819e14749d4845f0c5a08fc9494785884a40249814783a2964c323c0c9db19d91dfe7778cab1e06124c69c477d84921d9a2fdc03f0bf51de626d90368d8b184c7774295802615ca043d2270e6e03a404382950c7e0cd42d744558d8a0f3a1f0c60d08a905667d38f98818f031c1f083cd079e11e40ac47778c2249423bac7f713ed1dbe309876e8ee73eb43068f9a8ebf1d7c0a947718c1a3f5a3b7c60d1f291db61838a708ecf0c1c92a475fa6b204f23adcf290c263cb22a0d4f1035a150491c475985ee443a2b7c5e5145e15bca5a475580aa0dc2324c2d90c911d4e197835505b20dec18c42e581d21ab4172432f854a0cbc1608375063110b60e9842d08691b16a0786c48ea332543a7c60b19211d2e8bc8cb88b5703a435691ff057618141a9835505b20deca7692a48b47065ca83819880ef0e2c1f2910121ee003c2558077247d15d62ba85a28a8703a42a185aa8e930aac41247459e7e0e9c6b7469d8c121a722d5d44f0b551cfe8bc8caa8e7745e4676429185960b4407c829101611cde2e480b1056e0c2c1a945ab8e6e03a42a185ab0c4d1a3e1be868e8e7309243dd47378d4a1aa2393c65705b10e9e07486ad074d1bf63708d8e8d8b4e1c2ed84868d73182c67845758c1615d235ac60706b11aa67c98e208d3b18fc2fd4699802e00da2d5c67b0ba213d42d2436781d20d9a117c5f7045d0da616a83688a0f16ac28340c58e3603121f8c03f07e11a1e1c586f08c5f0a1435c441188821042123c279048d12f61be84bc810700fc04144a98d4e12a2139c2730c5d0d262ec8348812b17fc04a439b84aa0e6a02ac60100a916b626e85ac8cdb4d2435a412d8bd204b204fc01f013d03e683d80f881e303a407844ad8c6e1b1221fc441095902b621f80ac8cc30e3c86f4087871e021a1a5c38b24a5001e003834a8b2300fc6cb41478b22051a30ec03f16a500960bb80248223008408845a39e7e184c79d458f8ab240b22bfc20d12110eae1d58efe8a1f15640ab450b8c263a1213bc4db297908ce11992c5069219ba119d215041e08cc13b82408693163c1a494b4874b0e9410381a4899345e46414477858613d422ac4550c2645e46734455a2f2338a201d17919650d86304872685e7009c554418b860e28720b3c4770e75024e067818a804b184401280e902cd009630e861102ce024c0188361293e009430b84031ad61e1c79d4025871e1aac016819b06ee0bcc30b80011ad61f9c9f684c9004a115493244c98d5617ec3198fcc86c300c404982171dce3b6401680010f620d847fb8efd0a163b342d184c886c334dc7f983610991142e0168275084a3c04343947682cf059c59a44c3a93a14342f6448f8986333a201c02d0f32100a238c20723cd059e308861d0a16024c2aa802d0122235c3cb88410fc2059c30b902d0802123c38b90bf0afe13ec27b84711096))))) (q (q (q (ReplayFast.packedGroup 6 0x13c17b80b0850f0b9c143920487070e0c3098e5e87071b8471682ed21c10dde981934b2035050e00e814286cf0d6401f807486c30e2c1f2828308c10d4e398947c86930f2c58093a4836f06ac1be81b6867f380c1778a171c150cbe30490fe862b36547238c85003e14cc09e81531a3608fc22f8aca85df134c70142ed89a638b2172c60b004231fa16cc60b267d0ad6a17814284e309c43e3429d8032420a14ac63d00c60dcc1be8265265d0a3670a82971c35074e0e98e2c847b1dac2ac823c84ef34649f68d9284bf36049f68d0e849f18d434d423d860e1c4a0cecd95033a125a11ac32f055108ce81492ac844b49cc6c94213800a002404a84f2841f0c1c32641d38ed6125a0e8c315126d02867358d190392155c05041c9860e39aa0cecd950ed6364a0a2cf13013634e2099c5530ed649ec8ab8712814b0bec052412da7e2049e30686b8823f18ec2a7411b803a278a08cc01d1a76276c6af4115a0823e82073c01507ca00748eb80e7079503f61c586ec81cf16e42d085e901cd03e610381e281eb109490440f38c263bfa04dc553084a1e148f7809a81e300746b040e78a72178c07e40d987ca00741e683cb0b7204b428a40d78ede3e6206ac01507ca08d41e640d1853a03fa063c01d27f2357a05bc14b098102a600e8f5880f739ec1ce40518c363f2a024c1151cc9010e3628eea806746cca1f401d8d4a150c00e80c700a2017c330801b009239bc074854300a201ec00e812700be198400d803300921ab4172830b062219241c083c5010e150c3c3804302ce16cc073854715de02da043c02d0042326203dc01d0a86014402f8661003600cc02486ad01d2049c172830b062219241c087870086059c29785b301ce14342a385ed08be40b4016851a8093012433d4051803a03a435680510c0e006c1c1854302ce16b42974051806603a42a1801d0f0e031c03d80511dde334c7228f991ab6081c8a587ed22bd0146043801d00f603a42a1878700661ab433d82ad0086059c27a850d058616cc2d6819d023e13242a380510e7e1cec339873480f701ec043c01d01d21ab42a18043024e059c17285b302321d4a03dc03308ed014688283ad00060f1c348403381d2150c00e8787018e0ebc1f284df09ba03c411e80510b5a0f2200ed44f003a00cc03d867b01e603a42a1838b010e47dc12f80a8810f19ec0248cac803b150c019805f0cc201ec33d80e9003a03cc3328013009232b40a280871c8a3eac6ad802d04e9021e2a180e90cca08ca019c01d01e603a42a1838b006647dc04380d1028a035411280d681ab03546698f990f5e3eaa06ac28d1ade317c3d78d7c81a300cc043854301d20e2c8fb801d01aa034406bc0d7049d034606a80d1006603cc2a180e9071647dc043801d0d5a02a4913867b055a45ac168920509ea142428682c3016215bc15b921501760d249d28353258a19bc22f82fd0efe0b6408f842520b6082c39d40d58066021c2a180e9071647dc07982130d3a02a2068c08701e60342043c54301d20e2c01991f7003a03cc009875519fa0354043814528520a341de40879d0a34bc7628ea103a63b1a019c01d01e6021c01980d9033603d401285d081eb396c64187af1cd1036601980d90066021c00e80f301d21ab413b867b055a13d4161811b01f2132408f82d906ee03d208fd17918bd03e63568543003a016407c820f06c1046e7818cab1e22387c26d911681eb4c8c07a8e5b1a32124c64140f58f1e0c1c2ac8da103b500ce00e8543023e00cc11285d0806703cc00e80e90a86047c01983b705ca0bf407a8eef097e39143588faa81eb047c079808701d2150c33282331959021e0798f3f0c2203cc04380d181d21ab4742867b055a13d4161874a810f03cc79f811f0c223a1200ec6ad0a86072407a805f0cf619840438049003a074425085e509c20d246b182ef0be2187415a8667257e046c068408781d2150c07a82170b32021c09940f58b320a5404380f481533a1475b8ea11932124c697408785760d4c07491ff06aa02a4043429581e6072414a944904ed0a560e4859901e603a4356867b055a130c27a82c309921d2c07486ad055a0b0c33d84f50e7e0a5416cd17919a50a56054878f060e03a435682ad058619ec28684f513b6156439d8da1034a0cfc62f84cf297909de7428eb71c2228ac64c41c98b3203cc07485430716199414a81c90cf6012413b814504664c9a13bc0e9042e3a147508e111a5e3b1c2128e49106e1ec47fb806d1d79072614a81c8846700b41d383ba839303a42a186650066166407983b7023e0724119827705b23bbc25f84711f310b66079802d0c221d1213bce45051a3462119ced31c5a35142388f3e839339dc7428ea11c2212e4697411f8466047a079c61b01e503d607a81c881e71544079867b0a36097e286854301d20e2c98c91f704ae0fe42a694b915e5074e2ac84db29f503ee09d810081e703cc2a180e9071615448fb825f05b203ec23b81c9049e13d40e980d78a86018423d80d70795074e64682771d3d03ee2a8854301d20e2c8fb82d904be03cc1fd80fb09ea0bb40e481d285db03a435682ad05860f8216cc25f01e6150c074838b0aa247dc109869d01ea074c74f8e990ef232320e9c1d3074e00846e641d398aa349c3bc8d2c81eb150c074869d06ce03d40e9425f8a86) (ReplayFast.packedGroup 6 0x3202165c6131f090ad60e98d6084f740047c542718ede374a12fc6191be9093e1c6824e848318543078efe842f132c0e241d3840e1ada0e2c0b9036f0d341df419d8c263b820bccd451e9e081c48b415d8d9a3b847c286b71aa1050e09d814282af00bc2ab90be829304ec10381438aae112a09ec2090eea42d206ac4cb0173185430c80b8813f185404f40a1805e08ea04fc6191f85020e3098f66808318540a187c10c2e0ad40418041014203540978e031b02027c2348a00825f18ec3558317071643fc3788221007e47a41ea82a7018a1b248f2409f813e0104041863b056a3814110916881ab18ec18b8217107e0a5c70140a181420ad404f813d01aa028404f82b50aaa055c097413d9c0a38fc2889060825f36046c48c610a2215543908d9281430104041809f0c760c5c15a8217107e00fc0978e050aaa044c050409f8082159c041c617013e010415a838b027a05240ce815d052e020c265871501ea05e20aec3fb1b0a11a48d384f5079e503c24385bf286e14047164149827a0fec04f82b501aa020e09e83fb013e422c15a82f31b450106020907f008205747128083056a052416a908882a7011c8bc41498d560e2c37882ad0c6606da023c02100021ea48f587ff022e13d428184f9079e0f3422f83d107fe05a40238421084a107413840418c2e057412f82b50106054c0ae82e30292074c02082ed16063602020cdc9056a020c0a9815d05c6074c0a486ab05de0a5c83d82ad05ca0b2c1be81c5048209ec8ec801105b2010431990ff0aaa53ec0d242ef82ba147a0a4c14904bf3804176928a829302440e9838b02920bb470182ef052e114c12f42ed89960a5c20c414983a602441c581491c060bbc14b839504bd0526a7782e5052e0522172c6ab055a0a44319838285c7185c172815d02a6020c15a82e305da380c1778c73206e3822176c4cb052e1b1c2aa872885b32c0c16c42e582ba184c71682ed190640dc72d42e38d56381463d8e2309a60a5c26582ad1c8a0b0c24f42d98dfa364a13bc5dd0bd214542eb415d85b2054c15a851104ee03548ee82f302b90a360a8873884ef09dc70d81531c7a020c3558a8b1c9648a47284277856a054c28880d905ca05763ce8907236d054e04186ab056a0e2c31c8031072e054c0ae8d811c02381c13082ef0492372489e945f201605440138a5708be495427786bd246e0b8c17e855f0e79057615a8083072e18e41c586f10586057470d8d8b04924b04013879082bb18e435590ff007e08841c586f105220df4168815d048208fc13d84cd000609bc22f827682bb18e41c586f10586088417987911aae363496085010492387a0a9c0830062364415a8083072e18e4355838b0de208840298a8b22420b0c168868f15020bf4313815d28e904f604f8083056a054c09e81d39c0a388c14b83a2827b074c09e8d8105de438a13bd00b1aad08861c584e283a736543af8e1282a70ad40a98e050a2245a20a9c2b50106027c0a985570a66074c09ec63d00c604f413741d39b022c5c687413d88be04f411f900b1201054e7098e47062a018c0a985cb06c1027e30b82b50106522c04f81d304ee0134701833f1b920d2ca588e0e809b017c12b810b0f9644c48aa92f105a202c49f4830b095e013411094e284ef384c71784c709a6220c73041d39c0a45bc8b4409f856a0d4c041c09f20fe027c7298e1b060e020c71282b503a6362c013948483a7394c18381d31c7a422c1bb8d150c26394416a84cb035e18b411f8c7d044b00843b341d380961e240dbc4471c95020e04f8e1b1ca60ad40418d8b049249cc3fe90230c2639442888e07036e12941814083813e386c72982b50106381c12281b706ce38f42529292836f31f401187668107394c70d83070a221b44728876b01060b7c84580d9294a2cdc11f8a73036e0c62041c47b00960d9c2999333079647f4041419d9c260bbc8558d80813f027ca3e406188f601841b385330d210286708872118e5027e15a809f07f60284845819d1b0651bc483419d833a144416a84cb035e0a5c11f8e2f0d1636120cec9070f3e06741128e6a833b0e9c28085d51b29028604f83fb056a422c05083ad051a144406c8e1f0e4231d2050c3fb21160ad40508009052e042c0ce81d30a220b5471781af047e15120e9c29707f639ac716890701b207263cf94a31c85067614b83fb0db614041d39155111638bc1e8885101b2044464240a187f6422c048838b0996241c3f286130392406c13b87291905027e0e9809f1b12391c70c908b04921a2a04fc1d3056a028404f828d0a224a2a04fc297013e361471782490aae1a2a04fc511013d0286265928b03a6132c3098e6b039241246c9409f8a66039c17980a105e614040ce9485060e027c64243ad89964a2a0e9c2b5075a0a5c0e98e471c32422c71183070a2225bc72241d380124ccc23d851d069251fc0e985bd075e0a321a4c47b0796144416a81ad009a0d220e9d33309ea11ec14b947f0b7a0ebc0e98e2e875f11ec1b3853301050eb6265804b1c8e3864722908b074f0c1c4b7404b899633f4661933308f601842fb83cb055a14d49688515021615ec2d8804b08250e8e265916885ef18ec355821705cf00342fd416d804218a2029c5cb06ce0f9431c84a7079a0f2c2f985b906c2101c2a5816d074606bc0299238809f)) (q (ReplayFast.packedGroup 6 0x1a454f94f705aa199c0d782a3061a08bc38284b08117272c05c40698c2a3f7a026c03f000a26dc2aa86588097183c30a85ea808710fc2148130805f010c017916f23b900be021804b00120134017810b00d23b2c2238ef326ae44cc54f82d50d4e1dec0ce406980960024017810b009a010c3f880950126022c0e482df0da209ec2ac83fd00d218b403f80bd02123f0a05ec613185a30a40238cd8811700bc0258043009a1fc404a8093088e00240858c33186e3e4411e8fbf0116337c39580471f923f2c3509133153e0b543bd86f302e21bda045c0090216001406793a90a3a013c23f80d107d20f343ac85c6808f02440108117235e011c0a98791011e1f6c08782c3058a0b1c0888421083a022c0aa913f07b20abc101880681270b7c79b8f231e5e0c1c0e98d3b0c5a01fc0498cb1047e045c0d78299133102560268043005e012c004878908f64ccc1e5851d16020d24a3f85d90b6216f420980bd08ba08fc0678093088e3efc1128cd681273cdc1128cb0805f010c1458043038e01340258095005e3da47b18f171ea221fc1838da10c2635247b382d5139606bc100823f253a1d9c4018021200a32f4a2e8e48805f18547e28f8b0ab21394553802f056a210440187931c921f7c04940958096010c0e3803f001a02540998f630c263d9c81989cb0c6a08247b04133813e0b540d7823f005e1d9a04ac04304ad013602194250086012c0268095007e129c00280090a22042c721823f04b61fc40998307253a200c3f1900502ba15649498e49026a04dc22f841b0272053c1e583cf076a08a41f1851501660234350866721fe18fc32982310a26430a0aed14b199104ce66f8fb70042464c0dc879108ce3efc3d58d6709ae10da049c41b04bd013602191f124d1010e02582970126010c099948b22de01343ad41338126012c004815d021604cc0e4d133153e088416a86a70ef618fc0cec1ad0de61bdc17c934102e32a7c16a81ad05f202c429b9503035e44cc0b086a7007e0014004866725961d7414381d702e219bc36b8593073d04ce02582970086103c02582970126010c0ae8f2f0d1a14ac004810b033a0724483862d0f3e04ca0e4c2971e520e9c796419d833a0724483419d852e32bc3908f2c82bb010c049804b052e00243c4847b26660f2c27a853507a22c0428e83490a2a17642d885bd082602f422e823f019e1a349e5885110b21e7c94e81111935010e04987310096024c04a803f094e00240ae85110216390c11f8043120e1e7c94e907d0142328a021c55700860c1c0ce92550042333a0cec307253a5294401914b19a505760258093012a144401f84a70ee6055e050812c812b059c23d9333075e0f2c03e91fc8127012c14b809505be024c797819d22de145c0ab8f211e2a3c740ae8f1e833b012c14b809501263cbc0ab8f211d923c540ce8f1f074e3c720cec2d522860672049c09322de055c0db415d8a021dac8a98b4308be0fdc8274093812a055c0ae887f012606dc16a81af047e25f40ced29d07ae200c3b490190e1e50da049c04b1bfa02540ab887f1f023b8c3098f8529ee0b5435381ad035e28440d882f90cbe12c47c192cb0662075c04993bb1aa5057604a81571c62012c43f8f5d1daa074c6a3803f001a3d5c1d38f5b20661a9c0ce863e82af055c0ae419d889e0b920aec0951102289a0a4d45d0801028601f800502d90256897804b1bfa0a5c01f800d012a02840ab8ec91e3a0c1c2ab896f1e3e40cc31a8aed1e35028614b8246812b012c6fe803f000a025405082cb0292028c22190210bee133c172815d1dba3dd418382e282bb133c2ab93b910a61f7c7f8825f0339052616580a10096001404a8dfd046e14840ae8edd0292353a0aec005012a155c0ae8d330c2604ec2028ee11dbe2a7ca7b82d50d4e199c34a8525054628e44f2415d9396184c0ae42cb82ae028212fc00500120c1c48b871d0269055e27f81568143012c00280951bfa02847c08ee31ef608244e582ca8143012c05080a3088617dc12f82e5a9ee0b5450881ad05f2160c07f81d6814337f430a8f0f014235ea171d3b90412311216cd3b9217a245a034cd6100d2359212bd1bd1ed105663b7815882f318647f34133860e05e409980f91a81091e79086151e9508f677d8d6707fa3e420e3d42f1c65013e0e3804e8097012c0a2c05f04ae44c43e592f105a2091c0b980b10bee0c2c153833703ed012e02580aa8213337401081170ece40b434289aa80d31564183876b047a529422f867f047e0f2c5a38069035502ae26591dc8097085c02582df09960b6405581090aaa45541e881451e1a14043908845194e036476741458aaa368c2658613004232ac06c8665028a3b4a084c4cb008502ae0cd809105c6155417283070b36241c6d1820904061f943cf8137026a4a7411f834f035606c432f82ed049a203c45080ab0e32226c80c810911150bb6483879f253a042424b8685234d0b96171855509960b9430991551b460f44010850119e6211406c8f4a85cb15541728f4f07fa134c6bf866519f200849679157096d0b963c380d91afe01fc67c82070276045c4bd8b3b12a90b8e26583b705c6155c0e982e5074e1c8424742e5897e356c8d78787202e4fd479642e389961dca16cc21700823874733804b1c82154c18389070fca406c68b86650e52) (q (ReplayFast.packedGroup 6 0x3367f7803f08b1014e92a8ffd047e1cb2026c053009a04440689185031249a408c80cd1eae062c76e40cd804e182c7a980cd0e6504667718f8116063d72068c11100a6013408c80d1230a047c76e8027024613b45768f74824708ec6a7411f8c163b6412480270ecd03467718f211f020924013856508ce034208cc1892309044602981b681a3354c2768f7a818b4e64151405380a6013414380c50d4e088416a94f70a2206bc11f82df1e5e057c073863f01a248e4136864114460d0c5398365059e0a8c9d886c302a2402c44c8b2515622ab42838ab281cf0b540d681af29ee0884353825503e60a8c17886672762352c4ad40c5a3ba014c02680c501b3009c06c80931fcd036601380930f190316029804d0c26009c3b880939d460562029c0530aea1a9c11082d50c7a06bc0d69239036229cc15182ab004e3ff2029c51100a647740ec85110a66009c07380d101b208ec0ed40538a221d7ca0a404d80a601348c28093004e51bc3c88841204615d41c581f105aa28a44e581af041208fc7938f410cb64952049c38b0aea07c4947858680af0e2c355904d00ae00fc062404d8126044493486ab151651bc4208859004e01343058b031ea501367ab8f75009a4a52088c389036e0b5437c897c8127024c3558a8b0a22025405ec0270f3202f49868fb8817b15945818f88812b51bc48381588127024c89086030c76129ca1280d10586144404a8f03245a328a04ac51120f9024e3558a8b0712144402b83ab0d562a2c1c4851120fa015e35583171fde18ec37c91e9007e0b449c4833b25d1014e02b805309d2025478c405380ae18e402984731e323cec110856880a7015c31c86ab00a60cbc78c40538ace043c04985670c721aac29990ff017a0884343805320f61a3c54082fd074a06c40d5823f03ca200c8bb812c821f18e476c8ef104421a1c06c8f0280af015c239918500ae11cc04a405780ae13a48c280958c7208842ba405780ae18e435580950c1243fc8b84095812a024e818803f012502560ec86390d5614cc87f80bd04421a1c029907b0d1e2a0417e80950749015e02b863908e6159c76482210c49015e31c80570ace13a47648ecb04421a1c76980d985860f0202bc0570c1240c202bc56728e618e4299822100a618346558d3901b23c22021c13100ae010a085c20d0bf903be232802b0f3a03bc95041018272040205dc5c1017504261c4829c820700fc1a840ff841a10c403940f79d3637ba06cc20d10ed035600c85ff090103462a081ae818f00fc0049271088603dc20b40bd807e001400486390b9609bc23c828304a217ba04ac1b9024d020e2aa832c80d342746e0404f8c163392025c01d036d011e017801d038901061388682805f00bc02580410c66011c11091dc808f00bc020863300961aac1108687151643fc01f829104a606ac14293ab08be011c2ba804f09a606d2027c02f0096010431982210d562a2c34390ff007e0a4412980470aea06ac13f82870836109433781a50eae18ba023c04b005e0104319822101290106017804b023e0e5c02080470d462a7c02787f109960884a7b82d50012001403481af035a0a8c11f81b105560bc4590817f01621fb419c80831f123ccc06392812395020e22381231d95013e0258047153e00bc35180410716020c05e804f007e0a5c83994f705aa01a40d682a30362199c0818f42817b020c0258047153e00bc3518041023e0e2c027803f052e41cc05e94f705aa01a40d682a30362199c0818ed0817b00bc02580470106013c1c5803f20e61a8c16a8069035e06b4151823f03621bd2041c041009e0a5c295404f8996011e020802f00960e5c08f80bd010603447798c2718463ef47c48f3307fa0464355805901aa0014085804719ae033ca3493a9009e147419180ff08be0f4492c40d59846309c04882ad0cca0b0c0a98cd6817b010406880bd052e19a205ec0d1005e047c27580d10096020c02080bd005e19a406a866501b2184c3c0911f1fa10366340911f19d5035602580bd01060104068866907fa0772068c04b005e047c1cb80d12646184c3ca40d18096020c02080bd13b615d205ec02f009602561cb815881075224017811f28ea00bc025839720be1b847324041809614448ee804b0a22012c020803f094e00bc1cb815702b101060258511005e012c1cb811f00821e1c06c8083012a4fdc355868105f604b4010825c812b00bc0258397023e010406c931d025a184c30587831fa1020e3b78f991dde3e848cc8cd28083012c288804b005e0e5c0208e931cb9012e017811f005e012c31986ab05ce020a025c04b0516012c05e8f61038e08244e58f67005e02543708f50812b025404140bd809647c204ac03f206200ba045c14d1472051c39e4083809603547b184cb0105012e0178095009600fc00686ab20d1012e04a803f001a012c6fe802f0d56022c76e86131dc22a7ca7b82d5206601a40d682a30362199c0818ede8117025401f800d009637f401786ab01162a7ca7b82d5206601a40d681af054606c411f82ab0cce05ec0818f768117012c371804b012a00fc0179031011502560258093899606da045c6131eae1b847ba404b84820354025802f001a00fc51480b880d30b540d781ad061a08bc17c84b0809703546fe802f0c3201a4025874c80d31aac1fa808b0412) (ReplayFast.packedGroup 6 0x74a0e4127843e283c00382928247185c308819b294233048298fd28233017408c411f848a523a08cc63909b1045602f90628177059c89980ba82230a94a6982a6821f185c67940ef8b7a4cca030c5cb00c100ce1c8803280ef005403b40e7a44e0da206cc1c30669034600e8300819b00742d040cb803a09da063d2270e6d031600e83f080fb172c03e40a38146031a05ed44f0d5102e63088f92815b00741b140ab8dde010204fc02f1c0d011e0238040812f137c056400182ee0002017c02f008102561058ab680df40346c340698c060d6202bd20310b2519a029c04128f9012e31b804a809b0274208866d00860df49b1404b8bfe006402d844f2216088c1da84750ce2165c19987628093090c11940418092010428880011bf9012602080490002173c3f840498002010417f852a80830004024402b86ae0e6c18c40018002173c05c80010b9e012a000c0010056377c30a802b000201046f2806f1b9e01346e0838b00d21a9c16a81f1099606bc223823f29760b7c6ee93251bbe48e46d2828714e60d94183929322562cc2020c02b00022704355800100de00ac6e7804d012636944ed83fd1bba015c681402b80a60104000806f25ca1194015902d0ab246f2029c09500820004037804d012e02ac015946f108201ac30a809f1f723bd42c880528157010418b863b14164c0411f87ed0bf21d240fc4097876e099c3558f8f1f160b54235828102a24cb446586f91dc9025630c8041800201bc02080951ea23da42878f6280d300040348fb4812b0104034800100de013401380ab012a1a9c16a94f7035e06b413181b114e6031204ac027012a025c77c40ab809a01bc00080690082009c04a80e71f86143c7e540959f1e3e2c11084cb088e05047c486371dc90106000806f009a02547a880411ec62c0c76b4095809a000403480ab00de025458180bd1f86164426540ab81263be409b84cb0c66111c7794095804e3e3c7c582d5099602540d681a10362412a04bc18b16063f12034c00102610106049804100d20024823900a80831aac388804100b63d8c6a4946f10820f7204ac0931dca41042b28f8881270e2c06680090081015e8208633019643fa000c04d052e132c00086268083132c35589d1062e18ec1d492e923d21b2402b4001809a0004077804d05fe00041db806f008100060268093012a000404b8297004e043c0558f850e463dfa055d47b16063f9a04bc04d0126025400086ab052e009c94a809700a70b540294097812e2c0c7bf4097a8de20b442c8d9f1606049a04ac093009a01bc0008095012e1a9c0138095052e034404bc6771f5902563558297004e51bc94a8859105a221404b80ab0129025e14b929509a24a0c87e8097073a12ec65d84fb09ee12542bc8c03103a097429440ab899604547ad409589963eaa049c61901290006026829700de025405584cb012600047704093809a01bc14b84cb004e024c7bf8f5b08d24b3a049c027052e132c1c8838b025e1c54049947b233635fa049c02701263eb2055c09500de01340558001193a3b5416b8edc8003009c14b838b09963bbca3d879700023c4c04790171046108c6cf8f090cfa3c42055c095009a0a5c03780ab01b204447bf8f5b0e463e12088c6a705aa0aa417e887f1131036638d8f7f198a0b5c7ad40ab809a0a5c265806f07221154055829709960362055c38b0d56413402b89d1062e4eb419392e8812b01bc04a86db036d025636d809480df01bc0558ddf022218546e04111815601bc02681331bc608842658635088e3772055c06f01561864088811f004e18547e29201060e046410381471131047e01386ab0c7218547e182d507ea014e83c805325c5044630c81110c2a3f0c0918ef482231aac31c83f5091a132c77c40ab804e01bc026811f026204440558f630efa3da2055c0270156111c0a08fc31f7218d411041418f32200ca4282fd02821a9c16a81ad054606c49cc4141a4e63f2a088c027071a044401f81411ece3b5c31e9032828300fc1c68447029e3be47de814d06a201b40a082751ac9053e353822106a218d4779414d9df23ef40368fc6822305347b38ed70d4e0b54a8485b700c60ee417a8110829b132c3af8ef8828f28246b0411f804e01bc31c81330ace40c409b803f023e0b5411090791ec60bf4a42411f804e3f0c08f8f66826f3be41108ed6826701bc098c6db23b9047e34382490b69043e35380d185aa0342037c10f009a0a5c03784cb13d501be0268297099601bc087804d02624b5c08f92b482631854087411f8aae05e2037c04d052e132c087804d13d6047c01586ab052e51bc94a88590c1e4e740379030823f0a5c2468b2a821f013414b84cb021d0446a5b863d023d043e313804d021e04446888f85004e134c27841118a02009c26991a2821f013431c86ab052e009c0879295022206dc01387911a0a1a1c16192c10492049e7ef90411fc5044614b85010b4a41e42d392e2821f0a5c246907d021d03460889508809b01340688e3a82470b543538063296e18f41fa85b72a120aa417a811f873605cc54e4119805616247dc92251f89034602680d1136202e435382d529ee06bc0d6826303620d5c98082a30fda495a088c2a900a70aac17e805281a3034405c804c81a30b541c486f90311013602689ad009a15f402685110c4d)))) (q (q (ReplayFast.packedGroup 6 0x118c2c7410d81920d6c0df8a9c81e30c4c18681be804b0124012805281cb070c6df40db83820bc40c940cfa44e033c2e4814c819f17242cf92f9031d026e1ab809a817f00740ba802e8153018c1b6852d08dd00ee01d890b158102762e48063070a489c1d94047808236740234031809200c204ccea9052e3a02044c1df061e18c2042d1d9279202fc88e406f8c020dc2015c2d50a9206bc198802a80d3006c15e81cd00f245cc15f81be80b3009c037404d809a3a443078eb2809b449c30a8e8c8047172c0268651040a0272008c17100220434012819b112619dc3bb4011821a5074008847b26660f2c27a83d100b20224422817080230044a0e810d0152008c012819b29423a8c3bb4011a83a184430b801108f64ccc1e584f507a202a44228ce306ce3cea008c617021a0094a0e838b002201a414b805927da134c67987eb199d01a63088617004a076402c808500d23cea042c611004a332c0b98ce880b3184430b819f1ad50046a0e8617021a009400e81d9010a01640088cd880b3007402c80691e69021630b819f01e1016600e8cd880a33f0404c8cd88023009400e80110922039402c8fc51f7e42c4100871f00a10166067801100b21564183808480d301240cd806923ae0d642f9803f046a411487b886f01b61b4a086c04902190406269921881cb00947c5876d1f2102160428139026a112c3f08201107a0522069c4d10729025e9dc85a91fe902260cd8533016d020681084dd012e110c04085770d7e034c04440e38bea00fc8fb409b84f20992046c6ab03690126a278049011a03f4a0e408d8092026c2b3808c814f18e41c688a2811b012404d8639071a228ca27931b0c2e038c053808d0136012431c8177283a44f45358cc3045600b4331879d0f2624b480e8ff10db20e1c9568d7681c704bc024809b014e13bc30b86390d56066c7d88fc11e6a136c0718cc31072047c13085bb1bbd038e0168f630f3a057a053c08d01360124097811901c65072046c6170136012431c80e502020474a0e86631986134c0cd81630c223304449939b011a029a08ec09b20620122080c12f0c2e3ec47e08f350f5e3362072c09b0092181c818409b80921aac04d863b062e03140808605057652fc2a485f9001200141ae814705c22e6a062c2b70436508204dd31b009204040cd86170c2205c4a50941d1982513c48387b9240604a467181cb1ad5015e2aa8b488093012402b86a10c0a0d4402b82bb0c0a1a8402483450c22185c02b86a100920aec30286e9025e066c07280c51eb2052ca50941d0eee026c6b5410f857652fc8ff86050d42144c18287650bc61712072c2bb0d421c04302801307de04fc0cc821b061202c40c4831105a61c2a062c605003645cc0bd939080af01240628101025e039402b40c5809218f41c6812f289e1a9c819803f018a0ee417e86110c2e1ddc0538f590bd61932080c101025e043c0918f58821f066ca0e86b5016d040609780579eb2184430b819b29423f4c02b8ce281cb180431b821f00260fbc09b8198818b02cc01f85f10026087402d86dd271a05042ef81fb0566036c28c40bf8bd20492059c017043a016c1c280b30be200fc30e81fb028212f40b340b380b60e1410e80170dd24d3493785df050a02c418894c704b22cbc07285e521490126024931a8087006c0214049833605c40248017016600dc14b941d018a02da059c17902e20124059819b017e03be14b80b6811b134c02e80170f3a0c948e7859d0402106c0a98199011a33bc1558100817f05e41f58048816714cc02e8443002e04bc303902107e614eca60808d040204740c885772212426c2f280b3099e122406782d90c2e3e047f28cf3044e3fb2024c77702e205e40778049021e004c0a5812b004602fa095c4d303464e6ca27824f1981043e15d8605006e066414b8a8f0402050a077c04903360314a0e404982f205c4024941d01de04bc071824b033903be09780e3002633f414b814a8087181c2208043076a4e2c16d404982620124011810e809305e4a0e8171026201243ce812b0d4e185c0da8d7b1e9606dc7f0404980360134077814f0c2e35ec7f080491bf504ae30d8617025640747f141318262513a077ccfd00c3018407783ae826305c4a0e8131005a06720dbc4d3273506d61c68635220d067630b86111fa6066c68280b6826350740b881790336006c026815702c6068415586170f3a2214308819d1aee3f740988232833b13540ce41a1a2e64e4413f922306f607520cec6bb0e863f320c8c409212e0ec484d83b4831711b458641898bc614f43b2858081c7004c30385cb07ca0d9c8ca848b07da14fca6180e282ff00a42784153a8aa407209fc2b3269d031600d8b9b057645cc13f86a1006e181c06290e706120dbc09f910102a505ee18482f90b45054e15d801b0c0e054c2d140578aaa015a0bcd17f283a05c430b86111fae05ce0168ea2818b0be490780c529f9054e1ba865702a615220b8c12f1eb1059e15980b082a70c641bd8319056e054a0afc82d07a5055e23d807d19f9055622684e70769054e1be833126a5023e0478f86829f00a40118c70829b0c4418d4147842a065413c81f682831ba410e805b0dba17c42f98191258e07ec15282eb0c864efa09bd2ff0d2e4bdc2f294db26bd04ce014802318dd04c612190cc825f) (q (ReplayFast.packedGroup 6 0x1401b40ef800a5372076c0051fe503a6002908681cf001467e40dd800a0492069c00522a102ee00290f4801f0014007409d800a0a9a023c0bb008e027469040cb863e116c031863d03f607440fe409d825e011e31e809d008d02ee05d84b3013a00ba05dc00500c6116476180bb05fa04d4a4580c9a092224a05dc00507721a9c05e40b9800a0faa051c005084d002610a8008814300943bb409b86ea0522040c081086502661c7811e812f0014150408b800a051402080f105aa039a044c6a108a1021e0029062810700140844071816e01c4a3e8083000a0e2c8fb805f01ea134c206841b00664d7c256874105fa40e422c8d308107522ca50407180a601c410f821b043a00741c58083010e528401980891d564562044c00507160aec519828f021d021e002838b00c60ae4246814f02c640cc083810f08a1020e00285f703de07b40c6800e80e3014c449808300e2021ca50801f0dc9021e4498071003e18f4031949924ee026ca40810708a101c603894a1000a0ae43a84071800a01c4262845101a6107a038c07118a9020e00280530716016c86c407d820a0372030c3d12175012e0c181ad06fe06aa022c5c90c76022201fc5c90a61002610d8530800b0024002815e801b40cc69a400981d23d64002c00d008a00fc00294a10096002405081130ea1012e00680450099003603e8008800b00143508103001900160028009852e011405b4005808a00fc002806100fa11440048eb10096382404194a10c5222040108e8d0d6a3242041c045001a11440048eb10096382426a863d014605940b585671a4e106c10080971d71012e26a8045001a0ac42b694a10c7a028c6938b3d07850026022800d08a203a400280090426049c02594a11c12020c693407d805a00fc002862900fa0114a50404b917e012a03ec00d0c7a011401f807d289d01860308087008a02e2043c03f008a003430880870c7a5284893860b015a20bc64a4087807e011403ec143026901862f08045801a03a4004802f0b92489c14d838501620c4416882550b9a0a8c0c181f6801b03a4006802f008a018427e81b1017e0f4485d803f06e20034074802f019204b2030c00d01d200bc06481c4808b0034074802f0192059c14b8574801b00340a3804c801b059c14b814701d2018404c850b00c2051c0b38297010e3a1c0228d1f1cda00fc006807d2065021e0b38297028e01840228d1f027639b4074803f000a155c18381d30c9a380c73d82bb2236112a03ec633227a39fc03e94a080c3059c0a380e900c2084ca508555008a001401f80090116021c056913301760344348815508be170c2284087807e051c0b380e900c2084ca508005022618a40108dcd010d022e0b3814701d2084ca50855511262c5c68e81311a5501f62aa8129085648aa030c04502ce051c03e8e711ce6347409d80611126009c0a88b250c56155ca508e790b9618e435588390d2639d4045859480c3051c03e80451a3a39cc0b3803f0196321c010862b00c2528203ec04502ce051c01f807d01da02b48ca80cb1d82133c01381fe81db34ac75d8eb3192a466407d89630556068203ec045007e01f407680cb815a032a076c07d008a059c0a38005001202f40ab913301a25284348813708be00844308c9318aa20dc3d8812880fb224c581932d2942117c03e80bc808b0024022872f01de059a022c167052e02dc0a380ed2942059c0228750826f00fc0028628808b008401f80050012045c3c888090f56106c1d883b507a2133c022832b026d032e1b391010196481c8ca4167828e057e0af80e91a41057e074802f23ba032607882d50191053e0a78153809201320a7c0490c0e1304024803f0572522c031860508a20074449863d029e3a94648801f020d053e024803f0572522c449801d0c0a11440a7801f2141053e031863d020e342a07ec0fd0179053649e86b3127505261b9835f0591051e008931a82870e2c8194007800e06520a0c0e9003a085c0974139a9421094091816f1a4904de08b8e8f235d0466a508559083604dc74593fd11261214754931f023104de091910b05fa106ca508137143a224a09bc16f013e46fc2428ead191e0d2c3958450826b5074026412f803a04bc02641319126009c14640818bfe006404084ec82574dcc104842e824b04949f6412382463a5a092c125071e047c1c5804c824b0e2ca0e412388463a9a08fc5f506e200ba08ecc8f0cca3492086c38b009243546474027804e224a078d2270d4e0b54a8481ad0546001401f85050331039e15b82bb0d4e102c08682a881930aec20580c9035d01be9138379035501560e1922701ca06b48be805505a207aa015c9b9008201bc0158626819b4e1c91780cc81274b643c583cc8057489c26581f101ce0014015406f80d2047c049838b00820aec451908100de0b5449a406f8c0a0aec840829f0d5601bc0028b9b033203c47ff85130a9101be15d86050d5652fc38491fe80d326e409189c900d204ac037411b845a4e9424385db0d9e4e1a034c04100d229cc168854880df049409189c9208201bc020811b006e0a5c08e412b824627241278626824b010409189c901b3001426591ff01b20b442d7402b857600ac0cc406f80de010208fc11f0081048e4dc80410d5e047e0738626823b00746d98dbd18ce36c42a987288233) (ReplayFast.packedGroup 6 0x10c48f9826b093a18849e1887510f62034409824d0cea00c41ef882b0a4e0e72012c0650c82182c21880070256010401b804500de528404a87b7105603fc1cc8025073a0f4424d8527198e0f7c44988350492463c06187f9039e1fec0dd87e705ba0602037c041006e10c497d91cd10e22ad455540678862042c31190dc80c7323c06e800080c33fe406982b1011100dea0e8141006e00bca48405580aa476415b806f256100de01b815280b7001c7384059998e509c999404f8282013c017405182821d1a027c4fd017e06c4030404b81725282023c6450ea10116003948680830edc01fc135006f04140e2403190061fb4a0f872501f22aac16e831d068e09a2014c021233500961cc916707a2331c449402385560bf404e400b8282002a00ec2f70049003e06c803680030004449400d800a001c00e800d1f523f142aa802d0d95003600380050336528400e886b00173d640034005801e001c0cd8135000e066c14a800b00c618f40188049003a008c006949924ee0c44132838104fa010406582c1083610ec22292fd0cd617cc002802902c63d6449680b6805329ac386807c801b002c003819b052a00340548029059a02f2014c00703360a54005800d015200c401482f5020e513a014c0fb008900360058219000e01240cd81e704ca4dc407780968017001c024800d2916014c020800b001a522c00e8007007e011c051804b0052019c68489c91be215fc6dc404b8f3a2164416804b14ca3f047dc94111ac1012e7a38f4128223502023c00d003a002ca458007008e377c02885d319b1011e003800b001a522c099803f0062011c00381b30f321e743f68859105a49945328f46808f31bc67985e702fd00fe006801d0016522c00380310eee00fc09987990c221e743f6885900a217ac9dc4041801a522c0204045a89e001a020c00d003a1a8407a82fd0016001c018819b008203243bb40419eaa001a01fc01501d1003e31e8cc3001b5074003400b8c2e001a004c01d0109001e020809f006e01040068009019e001a004c1130019001e003807b001a022c8ee40078082003c05980c50016011c0038008801f003404c808280131f0c0048cf31af612d47f0400985ae182c6744007808e00240578041000e016400693470166155c00480c5008a4ffc027400780b20104006800701ca1ba401f4007813e016400680410b92001c007804b016206fc055404b8082003416881f4807f0104006803f001203140238159018e0112004c0c5001601ec04f8041001a01642e4804705be012c37480e50332065c06f821b0ec206fc04d8047013e01040068059033200240cb821b037e056412a81c10e0e155c4928557029a44a42e1404b818a03dc04f8007001e016c155855709aa170c54b8469169235c2003c09f00b20104006804b000d03de006804701160562062c00b001a01042e4809f0d2a01ec02c80471392189c01f800906e2066405982ab0676031487780f70aa604245a48d068213135454b40c585be377c6ee8de50d1252ec3a18b4480170164005928f0189031e0ac812d08d2007c3ce8841014a182c30988971fa101167ee8cef096a35da005c09f00b20104006800b008a07041788196818b18ec00680410b92043c37d4083813e003c02d800d0176016402081c3010611f2055d35105d207a40d4407b808201ec006409f8006003402085c9244e0e140588255062217340c281f6810b046c2f480cc810702ac042407b818e0b44188836a80b3003403d82550be617c400680410b92489c02c407b808200342f985f10b924bc40d581af030e07e41aa8059818a02c2020c00d02260102026c01b006d003602394a1009a003402c89d3016d01c616b874e80b3020c026805900db18dc02fc5ff028602f202cc41f001a016402394a10aaa518c476405980e2258a006c04d071604bc02394a100b2017c0418d2508563a9c31b85ff0019017e02c8047294201c4026812f013e017c17b811f11260aac7528483191e0f94036901480bf3b0c02394a100be224c724806da8de210202fcec3025e016402f8109191e011ca5080211435016602394a100e20134097809f071602dc03d805905ee3b0c47b8e49142a1ffc8f5811d1cf6518c0368ea680b3011ca5080b7025e01ec44980591d5101ee09780472942048c212807b1a4a0c5c11181191d8501ee09780472942048c212910b1a4901de0978d2080e301340bb807b00e2020c0bb807b00e2006c08a8893021a011c0bb807b00e2006c08a8077112652840888059192901de303919500ee04fc906412798aa02b424c411182ee01ec0388607008e528420d82892202324c2158c54821b011ca50801f1012106c144810d08560b5c695410d85ae3aea03dc047025e04446928129026202dc09c8ea900f6224c02f8021021901eea50801f07ba323c41b8823024e01ea098c01b022a009a094c12f0222349402394a11d5204a400d811511261e7423488411b0e225c20d82891d4d04a609781111a4a011ca50919b016d04461c5805b002e003a002c00502210436002810c824f0014262411d800a0472092c0050d31047e002828e822b001408a4113800a0512087c005052101de00280768213001421c4107800a16da082c0050995040e00284a881f70014a8440f5800a0ee203ac00500e903c600294be806f))) (q (ReplayFast.packedGroup 6 0x1c00294a1003605b2007c0030012003402480110c0e010401b80ad0ea200340018009000e006c020803701da224c30380052942007c3144007801a0124001800900ed0016001800d009a00140018011001a181c01f80ad227a009c00480490036039c449800f000e0924476841f02c608ca007c003007e003400d805d010d001e0038005001a01240018009003600fc07388930022181c0568c9508a244f476180271d761d0c75985cb0d2606840078d2b0556062c10580c1007a250430f893e8023000c00480bc801f504ca718078801300fc0828141005e181c1b8804f0259000e01f8141001a004400a8003001e005c0099227020a024c06693b5042200240a08c591aba040481b400f8282006400b801300a2003c6ee80c1003a3eba007c1410026005c02880690182019400786af09b613bc0a0810500fe03342f480e1022e238a007c1410026005c02880690182003c7d9801d87b605a200cc141000a005c009801900420074105843122721d1a010c14118d20f6c6ed401d8026005c00c8009028231641ed8d5c8033050400b80130032008400e80b902b500860a08013002e00640158423242e002462c401d802e004c0a080091aa9006600281410a4600641058431073219e441387b30ae201ca00bc0170055006632e8004801302e400440178026444c00c4009820a0022001c011001a005401f801d002e000c0d681b1187d00760098019820a04b200bc017020a0294082801d09a600641ca80d6803b04140104003800600a416882b70ac1000e00e80170026008c1af8025032606640d3800302c24fa42ee94e2804b004c00b80248047007400b8013004600962f88105004a0712011c1930332069c00180b4803b005c0148013003a073454f8022804305048ee401d805a0cc419e8041006e00740a08029002604841008017006206140738033006a008466d858519ad00860a0803908620084466808e807305047c484931f5d00d60a0845709de134c01c8035206e00846828fce806b4e6c6808431104e26843d9803500e500e6269814108ae13bc01c8ccd0dbe456201cc431160e26840758a1e8067050408080330072315c4418c5a807340dc0108d051ad900ce0a08c59206e3572018c005028206ac11f803303c2200c018914b18b100c60028141035608fc0f08803105613bc01883d1198e0f2c22f844900720e4c8cb815c8067050400281ab047e13bc0f0880310561954019803107a2331c1e5844909a600e61ce8d0100761b7a019c141020231741948d6c806300140a081e10a46200c21e9298805b001c00b916b0471005e00b80ed007d00a60e08029002e038c2c540298382486c0148013004707143c480228053001c1c0837b0472004c01f80db0be20096661802382b204b401480a4802b00540084013a44e004c0e18054802b04142ba4011816e003402480151d860044a508023028201240538eab000a012405c88ed0ac6107a011c0491d860234a504011801a0054011801100920094228812509a600cc1d04025808226d401b402380923b0c02080fd006d005600680150021007615d80f0802b00342698015000a0124107841e8033010402c8036802b012c00890a910d600da008c04900ed00360058141005e258a005c0110009001e0ec8005800a0034012814b000d001601f8025000e066c036803f004a002c00a803f004a002c003800503365284003801d0eee045400c80070c2e18446608d6b005a06f200ac007014201240298015000a066c0b180231d46527a00ac005071600541f280bb23ae0f2c068918a8017002c012400d804a001c0208037003a185c0064025a936066c012860d03360414018402581e60092018d07d0049009e1c486350d36010a012c05b020a3c0a011c14102ee00bc3088001807e008c0008025004e34a40d2863502860ef2013c02300ee009447680a317a602044d980b70a8e058c36540238046009c228807709aa00c2013c04700ee52840138039000201dc3cb9017083e467c06a40398042180c000812700ee10dc06a801901da0f942b584cf11263b0c9ae86ff08d247d2018c02511da01dca508031086e006407683e511261c5c03891f48063000420f402380625282000c04500ee00040138207000252840118076804f1554a504001807218d40138cc30001009e1038091004e018201cc207004a3aec01c94ad112500e601c80251cfe453403b40398072011e01288ec807318d402f40318282348405b89d3007d00960128031016d008e202915b08a21a840114031806200e4a5080770ada114201cc1411a4200c422880390082011c01b40398062114401c8893008a082400f8060807301d43a8864700ed00c63018041006e02f4056804504121a84011914b0ea10096003948700623b0c012820909a60b62018c02504121aac020803709a637640114025804a1a843558451027a3b0a012c141004a349410480312942028c647914b004500c60a080251a4a082421180231056401497d803700d64ce403140238fda200c0c0802303c500962188177000e16340128041008a00c43f48827030200e443887b728664faa01cc7e9030205f416e8431104e0e64325827300721e4a018c4310f663fc443291f3282e4fac0f080f90c9640ec24e826b06420d1c01880670682437416e903e8063) (q (ReplayFast.packedGroup 1 0x5dc001c003001a006c02080370092002402684510c0e004408182ab0026182c0078007000a528402b8d2a8027003402480110006181c05680091922) (ReplayFast.packedGroup 0 0x1600140008002800b00140a0802e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36470 : (runProg 6 (evenMask 217) (s36470,get4 s36470 0) p36470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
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
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h11 h13 h50 h51 h57 h67 h74 h77 h89 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36470 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3522,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1095,Z5127,Z1095,Z1095⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6566,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2555 113),Z7489,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3847,Z292,Z292⟩,⟨(R u96 Z1241 96),Z5261,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2024 u119 119),(R Z6802 u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u51 Z2805 51),(R Z7593 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R u11 Z520 11),Z4773,(R u11 Z520 11),(R u11 Z520 11)⟩,⟨(R u13 Z1476 13),Z5591,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u11 Z2205 11),Z6893,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3078,(R Z7675 u116 116),Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4973,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z6070,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2360 48),Z7082,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7793 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3620,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨Z1129,Z5160,Z1129,Z1129⟩,⟨Z1929,(R Z6630 u116 116),Z1929,Z1929⟩,⟨(R u51 Z2634 51),Z7522,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z320,Z3874,Z320,Z320⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5293,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u112 Z2061 112),Z6822,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7610,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4828,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1522 32),Z5694,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z6962,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3134,Z7740,Z3134,Z3134⟩⟩,⟨⟨(R u51 Z946 51),Z5022,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1750,Z6142,Z1750,Z1750⟩,⟨(R u48 Z2403 48),Z7104,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,Z7810,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z161,Z3670,Z161,Z161⟩,⟨Z1152,Z5203,Z1152,Z1152⟩,⟨Z1956,(R Z6662 u116 116),Z1956,Z1956⟩,⟨Z2734,(R Z7542 u119 119),Z2734,Z2734⟩⟩,⟨⟨Z354,Z4148,Z354,Z354⟩,⟨(R Z1359 u74 74),Z5375,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2113,Z6851,Z2113,Z2113⟩,⟨Z2984,(R Z7628 u119 119),Z2984,Z2984⟩⟩,⟨⟨(R u13 Z680 13),Z4901,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1561 96),Z5847,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),(R Z6997 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,(R Z7759 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z1017,Z5067,Z1017,Z1017⟩,⟨(R u51 Z1782 51),Z6390,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2436 112),Z7138,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3392,(R Z7827 u119 119),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1197 u119 119),Z5237,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1988,Z6734,Z1988,Z1988⟩,⟨Z2777,Z7560,Z2777,Z2777⟩⟩,⟨⟨Z401,Z4742,Z401,Z401⟩,⟨(R u32 Z1426 32),Z5437,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2168,(R Z6869 u116 116),Z2168,Z2168⟩,⟨(R u51 Z3007 51),Z7658,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4931,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1605 96),Z5990,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2332,(R Z7018 u119 119),Z2332,Z2332⟩,⟨Z3206,Z7777,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5095,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1845,Z6458,Z1845,Z1845⟩,⟨(R u112 Z2476 112),Z7155,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3446,(R Z7845 u119 119),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,Z5133,Z1102,Z1102⟩,⟨Z1905,(R Z6578 u116 116),Z1905,Z1905⟩,⟨(R Z2574 u116 116),(R Z7495 u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z296,Z3858,Z296,Z296⟩,⟨(R u96 Z1247 96),Z5265,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2028 u119 119),Z6808,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2841,Z7597,Z2841,Z2841⟩⟩,⟨⟨(R u11 Z530 11),Z4789,(R u11 Z530 11),(R u11 Z530 11)⟩,⟨(R Z1488 u25 25),Z5634,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2217,(R Z6897 u119 119),Z2217,Z2217⟩,⟨Z3101,Z7680,Z3101,Z3101⟩⟩,⟨⟨Z923,Z4989,Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6082,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2364 48),Z7087,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7798,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1137,Z5174,Z1137,Z1137⟩,⟨Z1933,(R Z6637 u119 119),Z1933,Z1933⟩,⟨(R u51 Z2638 51),(R Z7527 u119 119),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z329,Z3879,Z329,Z329⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5299,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u112 Z2070 112),Z6826,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),(R Z7614 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u13 Z621 13),Z4849,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1533 32),Z5720,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),Z6966,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3140,(R Z7744 u119 119),Z3140,Z3140⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5046,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1757,Z6158,Z1757,Z1757⟩,⟨(R u48 Z2407 48),Z7113,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3351,(R Z7814 u119 119),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z179,Z3679,Z179,Z179⟩,⟨Z1164,Z5213,Z1164,Z1164⟩,⟨Z1960,Z6678,Z1960,Z1960⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7546 u116 116),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z377,Z4212,Z377,Z377⟩,⟨(R u11 Z1380 11),Z5380,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2133,Z6856,Z2133,Z2133⟩,⟨Z2990,Z7643,Z2990,Z2990⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4909,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1575 32),Z5879,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u13 Z2304 13),Z7002,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3180,(R Z7764 u119 119),Z3180,Z3180⟩⟩,⟨⟨Z1027,Z5071,Z1027,Z1027⟩,⟨(R Z1812 u115 115),Z6410,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2458 48),Z7142,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3397,Z7831,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z262,Z3763,Z262,Z262⟩,⟨(R u32 Z1206 32),Z5245,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1993,Z6741,Z1993,Z1993⟩,⟨Z2781,Z7564,Z2781,Z2781⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4751,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1440 96),Z5442,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2183,(R Z6873 u116 116),Z2183,Z2183⟩,⟨Z3032,Z7662,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4939,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1627 32),(R Z6006 u116 116),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2342,(R Z7022 u116 116),Z2342,Z2342⟩,⟨Z3211,Z7781,Z3211,Z3211⟩⟩,⟨⟨Z1071,Z5101,Z1071,Z1071⟩,⟨Z1853,Z6474,Z1853,Z1853⟩,⟨(R u112 Z2481 112),(R (R Z7159 u116 116) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,Z5143,Z1119,Z1119⟩,⟨Z1918,Z6598,Z1918,Z1918⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7499,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨(R u89 Z1284 89),Z5270,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2035 48),(R Z6812 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2866,(R Z7601 u119 119),Z2866,Z2866⟩⟩,⟨⟨(R u11 (R Z536 u9 9) 11),Z4803,(R u11 (R Z536 u9 9) 11),(R u11 (R Z536 u9 9) 11)⟩,⟨(R u89 Z1503 89),Z5640,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2232,Z6947,Z2232,Z2232⟩,⟨Z3108,Z7685,Z3108,Z3108⟩⟩,⟨⟨(R Z930 u81 81),Z4998,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1712,Z6098,Z1712,Z1712⟩,⟨(R u112 Z2378 112),(R Z7091 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3319,Z7802,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1141,Z5185,Z1141,Z1141⟩,⟨Z1943,Z6646,Z1943,Z1943⟩,⟨Z2648,Z7531,Z2648,Z2648⟩⟩,⟨⟨Z342,Z3884,Z342,Z342⟩,⟨(R u10 Z1327 10),Z5305,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2076 112),Z6841,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,(R Z7618 u116 116),Z2958,Z2958⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4861,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u96 Z1547 96),Z5743,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),Z6970,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,(R Z7748 u116 116),Z3147,Z3147⟩⟩,⟨⟨Z989,Z5059,Z989,Z989⟩,⟨Z1761,Z6354,Z1761,Z1761⟩,⟨(R u112 Z2428 112),Z7129,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3372,(R (R Z7819 u116 116) u119 119),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3699,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1177,Z5224,Z1177,Z1177⟩,⟨Z1970,(R Z6696 u119 119),Z1970,Z1970⟩,⟨Z2768,Z7550,Z2768,Z2768⟩⟩,⟨⟨Z382,Z4320,Z382,Z382⟩,⟨(R u89 Z1397 89),Z5418,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2144,Z6860,Z2144,Z2144⟩,⟨Z2994,Z7649,Z2994,Z2994⟩⟩,⟨⟨(R u13 (R u11 Z735 11) 13),Z4914,(R u13 (R u11 Z735 11) 13),(R u13 (R u11 Z735 11) 13)⟩,⟨(R u32 Z1581 32),Z5923,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u13 Z2311 13),Z7007,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3189,Z7769,Z3189,Z3189⟩⟩,⟨⟨(R Z1038 u116 116),Z5078,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1818,(R Z6426 u116 116),Z1818,Z1818⟩,⟨(R u48 Z2466 48),(R Z7146 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3415,(R Z7835 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3816,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z5251,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2002,Z6747,Z2002,Z2002⟩,⟨Z2785,(R Z7572 u116 116),Z2785,Z2785⟩⟩,⟨⟨(R u10 Z478 10),Z4760,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1450 96),Z5480,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2187 u74 74),(R Z6879 u119 119),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3046 u115 115),(R Z7667 u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4946,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z6022,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2346 u77 77),(R Z7027 u119 119),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3235,(R Z7785 u116 116),Z3235,Z3235⟩⟩,⟨⟨Z1082,Z5107,Z1082,Z1082⟩,⟨Z1866,Z6534,Z1866,Z1866⟩,⟨(R u113 Z2507 113),(R Z7163 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,Z5147,Z1125,Z1125⟩,⟨Z1923,(R Z6614 u119 119),Z1923,Z1923⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7504,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z309,Z3869,Z309,Z309⟩,⟨(R u89 Z1292 89),Z5277,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u48 Z2047 48),Z6816,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2892 u116 116),(R Z7606 u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R u11 (R u10 Z568 10) 11),Z4816,(R u11 (R u10 Z568 10) 11),(R u11 (R u10 Z568 10) 11)⟩,⟨(R Z1516 u77 77),Z5666,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R Z2240 u75 75),Z6957,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7735 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z934 u81 81),Z5007,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6130,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2388 112),Z7100,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R Z7806 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z151,Z3663,Z151,Z151⟩,⟨Z1145,Z5197,Z1145,Z1145⟩,⟨Z1951,(R Z6654 u116 116),Z1951,Z1951⟩,⟨(R u113 Z2724 113),(R Z7535 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4084,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1340 89),Z5345,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6846,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7622 u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z4878,Z671,Z671⟩,⟨(R u96 Z1557 96),Z5764,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),Z6980,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3154,(R Z7754 u116 116),Z3154,Z3154⟩⟩,⟨⟨Z1005,Z5063,Z1005,Z1005⟩,⟨Z1770,Z6374,Z1770,Z1770⟩,⟨(R u112 Z2432 112),(R Z7133 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3380,(R Z7823 u119 119),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3706,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1188,Z5229,Z1188,Z1188⟩,⟨Z1974,Z6724,Z1974,Z1974⟩,⟨Z2773,(R Z7554 u116 116),Z2773,Z2773⟩⟩,⟨⟨Z389,Z4652,Z389,Z389⟩,⟨(R Z1411 u75 75),Z5433,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u10 Z2154 10),(R Z6865 u119 119),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z2998,(R Z7654 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u13 Z739 13),Z4923,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1601 96),Z5958,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u13 Z2315 13),(R Z7012 u119 119),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3193,Z7773,Z3193,Z3193⟩⟩,⟨⟨Z1042,Z5089,Z1042,Z1042⟩,⟨Z1833,(R Z6436 u119 119),Z1833,Z1833⟩,⟨(R u112 Z2472 112),Z7150,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3424,(R Z7840 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z283,Z3830,Z283,Z283⟩,⟨(R u96 Z1232 96),Z5257,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z6797,Z2014,Z2014⟩,⟨(R u51 Z2794 51),Z7577,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4765,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1457 96),Z5526,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u11 Z2199 11),Z6883,(R u11 Z2199 11),(R u11 Z2199 11)⟩,⟨Z3054,Z7671,Z3054,Z3054⟩⟩,⟨⟨Z894,Z4959,Z894,Z894⟩,⟨(R u96 Z1646 96),Z6050,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2350 48),(R Z7032 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3260,Z7789,Z3260,Z3260⟩⟩,⟨⟨(R Z1090 u81 81),Z5120,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1870 u116 116),Z6550,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2516 113),(R Z7168 u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1096,Z5128,Z1096,Z1096⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6569,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2556 113),Z7491,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z3848,Z293,Z293⟩,⟨(R u96 Z1242 96),Z5262,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,Z6804,Z2025,Z2025⟩,⟨(R u51 Z2806 51),Z7594,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R u11 Z521 11),Z4774,(R u11 Z521 11),(R u11 Z521 11)⟩,⟨(R u13 Z1480 13),Z5603,(R u13 Z1480 13),(R u13 Z1480 13)⟩,⟨(R u11 Z2208 11),Z6894,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3081,(R Z7676 u116 116),Z3081,Z3081⟩⟩,⟨⟨Z920,Z4981,Z920,Z920⟩,⟨(R u96 Z1653 96),Z6074,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2361 48),Z7083,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7795,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1131,Z5167,Z1131,Z1131⟩,⟨Z1930,Z6633,Z1930,Z1930⟩,⟨(R u51 Z2635 51),Z7523,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨(R Z322 u5 5),Z3875,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5294,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2064 112),(R Z6823 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),Z7611,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4831,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1523 32),Z5695,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z6963,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3135,Z7741,Z3135,Z3135⟩⟩,⟨⟨(R u51 Z955 51),Z5024,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1752,(R Z6146 u116 116),Z1752,Z1752⟩,⟨(R u48 Z2404 48),Z7106,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,Z7811,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3672,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1160,Z5208,Z1160,Z1160⟩,⟨Z1957,(R Z6666 u116 116),Z1957,Z1957⟩,⟨Z2748,Z7543,Z2748,Z2748⟩⟩,⟨⟨Z356,Z4156,Z356,Z356⟩,⟨Z1360,Z5377,Z1360,Z1360⟩,⟨Z2125,(R Z6852 u119 119),Z2125,Z2125⟩,⟨Z2985,(R Z7629 u119 119),Z2985,Z2985⟩⟩,⟨⟨Z717,Z4904,Z717,Z717⟩,⟨Z1572,Z5856,Z1572,Z1572⟩,⟨(R u112 Z2286 112),Z6998,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3163,Z7760,Z3163,Z3163⟩⟩,⟨⟨Z1018,Z5068,Z1018,Z1018⟩,⟨(R u51 Z1785 51),Z6394,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2437 112),(R Z7139 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,(R Z7828 u119 119),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1198 u119 119),Z5240,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1989,Z6735,Z1989,Z1989⟩,⟨Z2778,(R Z7561 u119 119),Z2778,Z2778⟩⟩,⟨⟨Z403,Z4744,Z403,Z403⟩,⟨(R u32 Z1430 32),Z5438,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,(R (R Z6870 u116 116) u119 119),Z2170,Z2170⟩,⟨(R u51 Z3017 51),Z7659,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z774 u77 77),Z4932,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1606 96),Z5994,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2333,Z7019,Z2333,Z2333⟩,⟨Z3207,(R Z7778 u119 119),Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5097,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1846,Z6462,Z1846,Z1846⟩,⟨(R u112 Z2477 112),Z7156,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3447,(R Z7849 u119 119),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3534,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5138,Z1105,Z1105⟩,⟨Z1906,(R Z6586 u119 119),Z1906,Z1906⟩,⟨(R u51 (R u49 Z2576 49) 51),Z7496,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨Z297,Z3859,Z297,Z297⟩,⟨Z1250,Z5266,Z1250,Z1250⟩,⟨(R Z2029 u119 119),Z6809,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2861,Z7598,Z2861,Z2861⟩⟩,⟨⟨(R u11 Z531 11),Z4792,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u89 Z1497 89),Z5635,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2223,Z6898,Z2223,Z2223⟩,⟨(R Z3103 u116 116),(R Z7682 u119 119),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z924,Z4992,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6086 u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2375 112),Z7088,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7799 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,Z5178,Z1138,Z1138⟩,⟨Z1934,(R Z6638 u119 119),Z1934,Z1934⟩,⟨Z2645,Z7528,Z2645,Z2645⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨Z1307,Z5302,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6827,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7615,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u13 Z622 13),Z4854,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1534 32),Z5732,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),(R Z6967 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,Z7745,Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5050,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1758,Z6162,Z1758,Z1758⟩,⟨(R u48 Z2409 48),(R Z7114 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,Z7815,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z180,Z3680,Z180,Z180⟩,⟨Z1167,Z5214,Z1167,Z1167⟩,⟨Z1966,Z6686,Z1966,Z1966⟩,⟨(R (R Z2757 u50 50) u53 53),Z7547,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z378,Z4224,Z378,Z378⟩,⟨(R u89 Z1388 89),Z5409,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2134,(R Z6857 u116 116),Z2134,Z2134⟩,⟨Z2991,Z7645,Z2991,Z2991⟩⟩,⟨⟨(R Z721 u77 77),Z4910,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1576 32),Z5883,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u13 Z2305 13),(R Z7003 u116 116),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3181,(R Z7765 u119 119),Z3181,Z3181⟩⟩,⟨⟨Z1029,Z5072,Z1029,Z1029⟩,⟨(R (R Z1814 u67 67) u115 115),Z6414,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),Z7143,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3399,Z7832,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z263,Z3764,Z263,Z263⟩,⟨(R u32 Z1209 32),Z5247,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1996,(R Z6742 u116 116),Z1996,Z1996⟩,⟨Z2782,Z7566,Z2782,Z2782⟩⟩,⟨⟨(R u10 Z471 10),Z4754,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1444 96),Z5455,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2184 u74 74),(R Z6874 u119 119),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3035,(R Z7663 u119 119),Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4940,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1628 32),Z6010,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2343 u77 77),(R (R Z7023 u116 116) u119 119),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3222,(R Z7782 u116 116),Z3222,Z3222⟩⟩,⟨⟨Z1076,Z5104,Z1076,Z1076⟩,⟨Z1857,(R Z6478 u119 119),Z1857,Z1857⟩,⟨(R u112 Z2483 112),(R Z7160 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,Z5144,Z1121,Z1121⟩,⟨Z1919,Z6602,Z1919,Z1919⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7500,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z305,Z3864,Z305,Z305⟩,⟨(R u89 Z1286 89),Z5271,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u48 Z2039 48),Z6813,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2887 u116 116) u119 119),Z7602,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨(R u11 (R Z538 u9 9) 11),Z4805,(R u11 (R Z538 u9 9) 11),(R u11 (R Z538 u9 9) 11)⟩,⟨(R u89 Z1505 89),Z5645,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2237 u75 75),Z6950,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3109,Z7687,Z3109,Z3109⟩⟩,⟨⟨(R Z931 u81 81),Z4999,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1723,Z6114,Z1723,Z1723⟩,⟨(R u112 Z2385 112),Z7093,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3321,(R Z7803 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3658,Z141,Z141⟩,⟨Z1142,Z5186,Z1142,Z1142⟩,⟨Z1946,Z6649,Z1946,Z1946⟩,⟨(R u113 Z2712 113),Z7532,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z346,Z3885,Z346,Z346⟩,⟨(R u89 Z1335 89),Z5306,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2083,(R Z6842 u116 116),Z2083,Z2083⟩,⟨Z2959,(R (R Z7619 u116 116) u119 119),Z2959,Z2959⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4862,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u96 Z1548 96),Z5744,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),Z6973,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3151,Z7749,Z3151,Z3151⟩⟩,⟨⟨Z992,Z5060,Z992,Z992⟩,⟨Z1762,Z6362,Z1762,Z1762⟩,⟨(R u112 Z2429 112),Z7130,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3375,(R Z7820 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3701,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1180,Z5225,Z1180,Z1180⟩,⟨Z1971,(R Z6698 u119 119),Z1971,Z1971⟩,⟨Z2769,Z7551,Z2769,Z2769⟩⟩,⟨⟨Z383,Z4400,Z383,Z383⟩,⟨(R u89 Z1399 89),Z5422,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u10 Z2145 10),Z6861,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z2995,Z7650,Z2995,Z2995⟩⟩,⟨⟨(R u13 (R u11 Z736 11) 13),Z4915,(R u13 (R u11 Z736 11) 13),(R u13 (R u11 Z736 11) 13)⟩,⟨(R u32 Z1582 32),Z5951,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2312,Z7008,Z2312,Z2312⟩,⟨Z3190,(R Z7770 u116 116),Z3190,Z3190⟩⟩,⟨⟨(R Z1039 u116 116),Z5083,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1821,(R Z6428 u116 116),Z1821,Z1821⟩,⟨(R u48 Z2467 48),Z7147,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3417,(R (R Z7837 u116 116) u119 119),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3823,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z5253,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,Z6793,Z2004,Z2004⟩,⟨Z2786,Z7573,Z2786,Z2786⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4761,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1451 96),Z5501,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2188 u74 74),(R Z6880 u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3047 u115 115),Z7668,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4948,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z6030,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2347 u77 77),Z7028,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3236,(R Z7786 u116 116),Z3236,Z3236⟩⟩,⟨⟨Z1083,Z5108,Z1083,Z1083⟩,⟨(R Z1867 u116 116),Z6538,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2508 113),Z7164,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3617,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,Z5148,Z1126,Z1126⟩,⟨Z1924,Z6618,Z1924,Z1924⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7505,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z310,Z3871,Z310,Z310⟩,⟨(R u89 Z1293 89),Z5280,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2048 48),Z6819,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),Z7607,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u11 (R u10 Z569 10) 11),Z4817,(R u11 (R u10 Z569 10) 11),(R u11 (R u10 Z569 10) 11)⟩,⟨Z1519,Z5675,Z1519,Z1519⟩,⟨(R Z2241 u75 75),Z6958,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7736,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z936,Z5014,Z936,Z936⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6132,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R Z7101 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,(R Z7807 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z158,Z3665,Z158,Z158⟩,⟨Z1146,Z5198,Z1146,Z1146⟩,⟨Z1953,(R (R Z6658 u116 116) u119 119),Z1953,Z1953⟩,⟨(R u113 Z2725 113),Z7536,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4100,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1342 89),Z5357,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6848,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7623 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u13 (R u10 Z676 10) 13),Z4895,(R u13 (R u10 Z676 10) 13),(R u13 (R u10 Z676 10) 13)⟩,⟨(R u96 Z1558 96),Z5798,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),Z6994,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3155,(R (R Z7755 u116 116) u119 119),Z3155,Z3155⟩⟩,⟨⟨Z1014,Z5064,Z1014,Z1014⟩,⟨Z1772,(R Z6378 u116 116),Z1772,Z1772⟩,⟨(R u112 Z2433 112),Z7135,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3384,Z7824,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3716,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1191,Z5230,Z1191,Z1191⟩,⟨Z1975,Z6726,Z1975,Z1975⟩,⟨Z2774,(R Z7555 u116 116),Z2774,Z2774⟩⟩,⟨⟨Z391,Z4733,Z391,Z391⟩,⟨(R u32 Z1419 32),Z5434,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u10 Z2156 10),Z6866,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z2999,Z7655,Z2999,Z2999⟩⟩,⟨⟨(R u13 Z740 13),Z4926,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1602 96),Z5974,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2326,Z7014,Z2326,Z2326⟩,⟨Z3194,Z7774,Z3194,Z3194⟩⟩,⟨⟨Z1044,Z5091,Z1044,Z1044⟩,⟨Z1834,Z6438,Z1834,Z1834⟩,⟨(R u112 Z2473 112),(R Z7152 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3427,(R Z7842 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z286,Z3831,Z286,Z286⟩,⟨(R u96 Z1235 96),Z5258,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2016,Z6798,Z2016,Z2016⟩,⟨Z2795,Z7590,Z2795,Z2795⟩⟩,⟨⟨(R u11 Z517 11),Z4767,(R u11 Z517 11),(R u11 Z517 11)⟩,⟨(R u96 Z1458 96),Z5531,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u11 Z2202 11),Z6887,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3073,Z7672,Z3073,Z3073⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4961,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z6054,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2351 48),(R Z7033 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3261 u119 119),Z7790,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z1091 u81 81),Z5122,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1871,(R Z6554 u119 119),Z1871,Z1871⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7169 u119 119),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,Z5131,Z1098,Z1098⟩,⟨Z1899,Z6570,Z1899,Z1899⟩,⟨(R u113 Z2557 113),Z7493,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,Z3849,Z294,Z294⟩,⟨(R u96 Z1244 96),Z5263,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2026 u119 119),Z6805,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2807,Z7595,Z2807,Z2807⟩⟩,⟨⟨(R u11 Z522 11),Z4775,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u13 Z1482 13),Z5610,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u11 Z2209 11),(R Z6895 u116 116),(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3082,(R Z7678 u119 119),Z3082,Z3082⟩⟩,⟨⟨Z921,Z4984,Z921,Z921⟩,⟨(R u96 Z1655 96),Z6076,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2362 48),Z7085,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7796,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,Z5172,Z1133,Z1133⟩,⟨Z1931,Z6634,Z1931,Z1931⟩,⟨(R u51 Z2636 51),Z7524,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨(R Z323 u5 5),Z3877,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5295,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u112 Z2065 112),Z6824,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),(R Z7612 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4833,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1531 32),Z5697,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2249 48),Z6964,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3138,(R Z7742 u116 116),Z3138,Z3138⟩⟩,⟨⟨(R Z957 u17 17),Z5030,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1754,Z6150,Z1754,Z1754⟩,⟨(R u48 Z2405 48),Z7111,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R Z7812 u119 119),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3675,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1161,Z5209,Z1161,Z1161⟩,⟨Z1958,(R Z6668 u116 116),Z1958,Z1958⟩,⟨Z2749,Z7544,Z2749,Z2749⟩⟩,⟨⟨Z374,Z4168,Z374,Z374⟩,⟨(R u11 Z1370 11),Z5378,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨Z2130,Z6854,Z2130,Z2130⟩,⟨Z2988,Z7630,Z2988,Z2988⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4906,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1573 32),Z5864,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z6999,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3175,Z7761,Z3175,Z3175⟩⟩,⟨⟨Z1021,Z5069,Z1021,Z1021⟩,⟨(R Z1787 u33 33),Z6402,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2456 48),Z7140,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3394,(R Z7829 u119 119),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z247,Z3761,Z247,Z247⟩,⟨(R Z1199 u119 119),Z5242,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1990,Z6736,Z1990,Z1990⟩,⟨Z2779,(R Z7562 u119 119),Z2779,Z2779⟩⟩,⟨⟨Z404,Z4745,Z404,Z404⟩,⟨(R u32 Z1431 32),Z5439,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2176,(R Z6871 u116 116),Z2176,Z2176⟩,⟨Z3029,Z7660,Z3029,Z3029⟩⟩,⟨⟨Z777,Z4933,Z777,Z777⟩,⟨(R u96 Z1607 96),Z5998,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2335,Z7020,Z2335,Z2335⟩,⟨Z3208,Z7779,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5098,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1848,Z6466,Z1848,Z1848⟩,⟨(R u112 Z2478 112),Z7157,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3449,(R Z7850 u119 119),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5139,Z1114,Z1114⟩,⟨Z1911,Z6590,Z1911,Z1911⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7497 u119 119),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z298,Z3860,Z298,Z298⟩,⟨(R u89 Z1281 89),Z5267,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2030,Z6810,Z2030,Z2030⟩,⟨Z2864,(R Z7599 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u11 (R Z533 u9 9) 11),Z4799,(R u11 (R Z533 u9 9) 11),(R u11 (R Z533 u9 9) 11)⟩,⟨(R u89 Z1499 89),Z5636,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2226,Z6899,Z2226,Z2226⟩,⟨(R Z3104 u116 116),(R Z7683 u119 119),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z926,Z4993,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6090,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2376 112),(R Z7089 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7800,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3641,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,⟨Z1139,Z5183,Z1139,Z1139⟩,⟨Z1937,(R Z6639 u119 119),Z1937,Z1937⟩,⟨Z2646,Z7529,Z2646,Z2646⟩⟩,⟨⟨Z335,Z3881,Z335,Z335⟩,⟨(R u10 Z1321 10),Z5303,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u112 Z2073 112),Z6839,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7616,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u13 Z628 13),Z4859,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1535 32),Z5733,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),Z6968,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3145,Z7746,Z3145,Z3145⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5057,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1759,Z6166,Z1759,Z1759⟩,⟨(R u48 Z2410 48),Z7116,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3357,Z7817,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z186,Z3684,Z186,Z186⟩,⟨Z1173,Z5217,Z1173,Z1173⟩,⟨Z1967,(R Z6690 u119 119),Z1967,Z1967⟩,⟨Z2763,(R Z7548 u119 119),Z2763,Z2763⟩⟩,⟨⟨Z379,Z4236,Z379,Z379⟩,⟨(R u89 Z1390 89),Z5412,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2135,Z6858,Z2135,Z2135⟩,⟨Z2992,(R Z7646 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R Z723 u74 74),Z4911,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1578 32),Z5907,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u13 Z2308 13),Z7004,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3182,Z7766,Z3182,Z3182⟩⟩,⟨⟨Z1036,Z5075,Z1036,Z1036⟩,⟨(R (R Z1815 u67 67) u115 115),Z6418,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2462 48),Z7144,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3412,(R (R Z7833 u116 116) u119 119),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z267,Z3810,Z267,Z267⟩,⟨(R u32 Z1210 32),Z5248,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1997,Z6743,Z1997,Z1997⟩,⟨Z2783,Z7568,Z2783,Z2783⟩⟩,⟨⟨(R u10 Z472 10),Z4757,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1445 96),Z5459,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2185 u74 74),Z6876,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3037,Z7664,Z3037,Z3037⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4942,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1629 32),(R Z6014 u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2344 u77 77),(R Z7024 u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3233,(R (R Z7783 u116 116) u119 119),Z3233,Z3233⟩⟩,⟨⟨Z1077,Z5105,Z1077,Z1077⟩,⟨Z1859,Z6482,Z1859,Z1859⟩,⟨(R u112 Z2485 112),(R Z7161 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,Z5145,Z1122,Z1122⟩,⟨Z1920,(R Z6606 u116 116),Z1920,Z1920⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7502,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z306,Z3866,Z306,Z306⟩,⟨(R u89 Z1287 89),Z5272,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2041 48),(R Z6814 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2888 u116 116) u119 119),Z7603,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z565,Z4808,Z565,Z565⟩,⟨Z1507,Z5648,Z1507,Z1507⟩,⟨(R Z2238 u75 75),Z6952,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3115,Z7733,Z3115,Z3115⟩⟩,⟨⟨(R Z932 u81 81),Z5001,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6118,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2386 112),Z7094,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3322,(R (R Z7804 u116 116) u119 119),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z146,Z3660,Z146,Z146⟩,⟨Z1143,Z5194,Z1143,Z1143⟩,⟨Z1948,Z6650,Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R Z7533 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3886,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1337 89),Z5330,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2084,Z6843,Z2084,Z2084⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7620 u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4863,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1549 96),Z5745,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),Z6975,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3152,(R Z7750 u119 119),Z3152,Z3152⟩⟩,⟨⟨Z993,Z5061,Z993,Z993⟩,⟨Z1763,Z6366,Z1763,Z1763⟩,⟨(R u112 Z2430 112),(R Z7131 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3376,(R Z7821 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3703,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1185,Z5227,Z1185,Z1185⟩,⟨Z1972,Z6718,Z1972,Z1972⟩,⟨Z2770,(R Z7552 u116 116),Z2770,Z2770⟩⟩,⟨⟨Z385,Z4492,Z385,Z385⟩,⟨(R u89 Z1401 89),Z5423,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u10 Z2146 10),(R Z6863 u116 116),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z2996,Z7652,Z2996,Z2996⟩⟩,⟨⟨(R u13 (R u11 Z737 11) 13),Z4916,(R u13 (R u11 Z737 11) 13),(R u13 (R u11 Z737 11) 13)⟩,⟨(R u96 Z1599 96),Z5954,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u13 Z2313 13),Z7009,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3191,Z7771,Z3191,Z3191⟩⟩,⟨⟨(R Z1040 u116 116),Z5084,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1822,Z6430,Z1822,Z1822⟩,⟨(R u48 Z2468 48),(R Z7148 u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3418,(R (R Z7838 u116 116) u119 119),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3826,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),Z5254,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z6794,Z2007,Z2007⟩,⟨(R u51 Z2792 51),(R Z7574 u119 119),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4762,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1452 96),Z5516,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z6881,Z2189,Z2189⟩,⟨(R Z3049 u115 115),(R Z7669 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4953,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z6046,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2348,Z7029,Z2348,Z2348⟩,⟨(R Z3258 u119 119),(R Z7787 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z1088,Z5116,Z1088,Z1088⟩,⟨(R Z1868 u116 116),Z6542,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2509 113),Z7166,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3618,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1127,Z5152,Z1127,Z1127⟩,⟨Z1925,Z6622,Z1925,Z1925⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7508 u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z318,Z3872,Z318,Z318⟩,⟨(R u89 Z1296 89),Z5287,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u48 Z2050 48),Z6820,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),(R Z7608 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u11 Z573 11),Z4821,(R u11 Z573 11),(R u11 Z573 11)⟩,⟨(R u32 Z1520 32),Z5676,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,Z6959,Z2242,Z2242⟩,⟨Z3132,(R Z7737 u119 119),Z3132,Z3132⟩⟩,⟨⟨Z941,Z5015,Z941,Z941⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6134,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2390 112),Z7102,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,(R Z7808 u119 119),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z159,Z3666,Z159,Z159⟩,⟨Z1147,Z5201,Z1147,Z1147⟩,⟨Z1954,(R (R Z6659 u116 116) u119 119),Z1954,Z1954⟩,⟨(R u113 Z2726 113),Z7539,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4104,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1348,Z5368,Z1348,Z1348⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6849,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2978,Z7625,Z2978,Z2978⟩⟩,⟨⟨(R u13 (R u10 Z677 10) 13),Z4896,(R u13 (R u10 Z677 10) 13),(R u13 (R u10 Z677 10) 13)⟩,⟨(R u96 Z1559 96),Z5838,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),(R Z6995 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3156,(R Z7756 u116 116),Z3156,Z3156⟩⟩,⟨⟨Z1015,Z5065,Z1015,Z1015⟩,⟨(R u51 Z1773 51),Z6382,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2434 112),Z7136,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3385,Z7825,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1195,Z5231,Z1195,Z1195⟩,⟨Z1976,Z6728,Z1976,Z1976⟩,⟨Z2775,(R Z7557 u119 119),Z2775,Z2775⟩⟩,⟨⟨Z392,Z4736,Z392,Z392⟩,⟨(R u32 Z1424 32),Z5435,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2164,Z6867,Z2164,Z2164⟩,⟨(R u51 Z3004 51),(R Z7656 u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4927,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1603 96),Z5978,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2327,(R Z7016 u116 116),Z2327,Z2327⟩,⟨Z3202,Z7775,Z3202,Z3202⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5092,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1840,Z6446,Z1840,Z1840⟩,⟨(R u112 Z2474 112),Z7153,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3443,(R Z7843 u119 119),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z288,Z3832,Z288,Z288⟩,⟨(R u96 Z1236 96),Z5259,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2018,Z6799,Z2018,Z2018⟩,⟨Z2796,(R Z7591 u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u11 Z518 11),Z4768,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨Z1466,Z5543,Z1466,Z1466⟩,⟨Z2203,Z6888,Z2203,Z2203⟩,⟨Z3075,(R Z7673 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4969,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z6062,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),Z7034,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3262 u119 119),(R Z7791 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z1093 u81 81),Z5124,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1873,Z6558,Z1873,Z1873⟩,⟨(R u113 Z2553 113),Z7170,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,Z5132,Z1101,Z1101⟩,⟨Z1901,Z6574,Z1901,Z1901⟩,⟨(R u113 Z2558 113),Z7494,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z295,Z3854,Z295,Z295⟩,⟨(R u96 Z1245 96),Z5264,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2027 u119 119),Z6806,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2840,Z7596,Z2840,Z2840⟩⟩,⟨⟨(R u11 Z529 11),Z4779,(R u11 Z529 11),(R u11 Z529 11)⟩,⟨(R u13 Z1486 13),Z5618,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨Z2210,Z6896,Z2210,Z2210⟩,⟨(R Z3100 u116 116),Z7679,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z922,Z4988,Z922,Z922⟩,⟨(R u96 Z1658 96),(R Z6078 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),Z7086,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7797 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3635,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨Z1134,Z5173,Z1134,Z1134⟩,⟨Z1932,Z6635,Z1932,Z1932⟩,⟨(R u51 Z2637 51),(R Z7525 u116 116),(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨(R Z326 u5 5),Z3878,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5298,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u112 Z2067 112),(R Z6825 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7613,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z617 u74 74),Z4839,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1532 32),Z5712,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2253 48),(R Z6965 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3139,Z7743,Z3139,Z3139⟩⟩,⟨⟨Z967,Z5043,Z967,Z967⟩,⟨Z1755,(R Z6154 u119 119),Z1755,Z1755⟩,⟨(R u48 Z2406 48),(R Z7112 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,(R Z7813 u119 119),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3677,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1163,Z5211,Z1163,Z1163⟩,⟨Z1959,(R Z6670 u116 116),Z1959,Z1959⟩,⟨Z2754,Z7545,Z2754,Z2754⟩⟩,⟨⟨Z375,Z4172,Z375,Z375⟩,⟨(R u11 Z1379 11),Z5379,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2131,Z6855,Z2131,Z2131⟩,⟨Z2989,Z7632,Z2989,Z2989⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4908,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1574 32),Z5865,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z7001,Z2295,Z2295⟩,⟨Z3179,(R Z7763 u119 119),Z3179,Z3179⟩⟩,⟨⟨Z1023,Z5070,Z1023,Z1023⟩,⟨Z1796,Z6404,Z1796,Z1796⟩,⟨(R u48 Z2457 48),(R Z7141 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3395,Z7830,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z261,Z3762,Z261,Z261⟩,⟨(R Z1200 u119 119),Z5243,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1992,Z6738,Z1992,Z1992⟩,⟨Z2780,(R Z7563 u119 119),Z2780,Z2780⟩⟩,⟨⟨Z405,Z4746,Z405,Z405⟩,⟨(R u32 Z1432 32),Z5440,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2179,(R Z6872 u116 116),Z2179,Z2179⟩,⟨Z3031,(R Z7661 u116 116),Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4936,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z6002,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2338,Z7021,Z2338,Z2338⟩,⟨Z3210,Z7780,Z3210,Z3210⟩⟩,⟨⟨Z1070,Z5100,Z1070,Z1070⟩,⟨Z1851,(R Z6470 u116 116),Z1851,Z1851⟩,⟨(R u112 Z2480 112),(R Z7158 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3488,(R Z7851 u119 119),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3538,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1115,Z5141,Z1115,Z1115⟩,⟨Z1912,Z6594,Z1912,Z1912⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7498,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z299,Z3861,Z299,Z299⟩,⟨(R u89 Z1283 89),Z5269,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2032 48),Z6811,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2865,Z7600,Z2865,Z2865⟩⟩,⟨⟨(R u11 (R Z534 u9 9) 11),Z4800,(R u11 (R Z534 u9 9) 11),(R u11 (R Z534 u9 9) 11)⟩,⟨Z1501,Z5637,Z1501,Z1501⟩,⟨Z2229,Z6946,Z2229,Z2229⟩,⟨Z3105,(R Z7684 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z927,Z4996,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6094,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2377 112),Z7090,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3317,Z7801,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3642,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨Z1140,Z5184,Z1140,Z1140⟩,⟨Z1942,Z6642,Z1942,Z1942⟩,⟨Z2647,Z7530,Z2647,Z2647⟩⟩,⟨⟨Z336,Z3882,Z336,Z336⟩,⟨(R u10 Z1324 10),Z5304,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u112 Z2074 112),Z6840,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,Z7617,Z2946,Z2946⟩⟩,⟨⟨(R u13 Z634 13),Z4860,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1546 96),Z5738,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),Z6969,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3146,Z7747,Z3146,Z3146⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5058,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1760,Z6350,Z1760,Z1760⟩,⟨(R u48 Z2411 48),Z7128,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3359,(R Z7818 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3697,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1175,Z5223,Z1175,Z1175⟩,⟨Z1969,(R Z6694 u119 119),Z1969,Z1969⟩,⟨Z2764,Z7549,Z2764,Z2764⟩⟩,⟨⟨Z380,Z4292,Z380,Z380⟩,⟨Z1395,Z5413,Z1395,Z1395⟩,⟨Z2136,(R Z6859 u119 119),Z2136,Z2136⟩,⟨Z2993,(R Z7648 u119 119),Z2993,Z2993⟩⟩,⟨⟨Z724,Z4912,Z724,Z724⟩,⟨(R u32 Z1580 32),Z5915,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u13 Z2310 13),(R Z7005 u119 119),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3184,Z7768,Z3184,Z3184⟩⟩,⟨⟨(R Z1037 u116 116),Z5077,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6422,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2463 48),Z7145,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3413,(R Z7834 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3813,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z5249,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1999,(R Z6744 u119 119),Z1999,Z1999⟩,⟨Z2784,Z7571,Z2784,Z2784⟩⟩,⟨⟨(R u10 Z475 10),Z4758,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1446 96),Z5464,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2186 u74 74),(R Z6878 u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3044,Z7665,Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4945,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1633 32),Z6018,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2345 u77 77),(R Z7025 u116 116),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3234,(R Z7784 u116 116),Z3234,Z3234⟩⟩,⟨⟨Z1078,Z5106,Z1078,Z1078⟩,⟨(R Z1865 u116 116),Z6486,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2487 112),(R Z7162 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,Z5146,Z1124,Z1124⟩,⟨Z1922,Z6610,Z1922,Z1922⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7503,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,⟨(R u89 Z1290 89),Z5275,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u48 Z2045 48),Z6815,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2891 u116 116) u119 119),Z7605,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨(R u11 (R u10 Z567 10) 11),Z4812,(R u11 (R u10 Z567 10) 11),(R u11 (R u10 Z567 10) 11)⟩,⟨(R u89 Z1510 89),Z5658,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R Z2239 u75 75),(R Z6955 u119 119),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3121,Z7734,Z3121,Z3121⟩⟩,⟨⟨(R Z933 u81 81),Z5002,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6122,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2387 112),Z7095,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3323,(R Z7805 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z148,Z3661,Z148,Z148⟩,⟨Z1144,Z5196,Z1144,Z1144⟩,⟨Z1950,Z6651,Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z7534,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4056,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1338 89),Z5332,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6844 u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7621 u116 116),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4868,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1556 96),Z5746,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),(R Z6976 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3153,Z7753,Z3153,Z3153⟩⟩,⟨⟨Z999,Z5062,Z999,Z999⟩,⟨Z1765,Z6370,Z1765,Z1765⟩,⟨(R u112 Z2431 112),Z7132,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3378,(R Z7822 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3704,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1186,Z5228,Z1186,Z1186⟩,⟨Z1973,Z6723,Z1973,Z1973⟩,⟨Z2771,(R (R Z7553 u116 116) u119 119),Z2771,Z2771⟩⟩,⟨⟨Z386,Z4536,Z386,Z386⟩,⟨Z1404,Z5432,Z1404,Z1404⟩,⟨(R u10 Z2151 10),Z6864,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z2997,Z7653,Z2997,Z2997⟩⟩,⟨⟨(R u13 Z738 13),Z4921,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1600 96),Z5955,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u13 Z2314 13),(R Z7010 u116 116),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3192,(R Z7772 u119 119),Z3192,Z3192⟩⟩,⟨⟨(R Z1041 u116 116),Z5086,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1828,(R Z6434 u119 119),Z1828,Z1828⟩,⟨(R u48 Z2471 48),Z7149,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3420,(R (R Z7839 u116 116) u119 119),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z277,Z3829,Z277,Z277⟩,⟨(R u96 Z1229 96),Z5255,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,Z6796,Z2010,Z2010⟩,⟨(R u51 Z2793 51),Z7576,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4763,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1456 96),Z5524,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u11 Z2193 11),Z6882,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R Z3051 u115 115),Z7670,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z883,Z4957,Z883,Z883⟩,⟨(R u96 Z1645 96),Z6048,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2349 48),(R Z7031 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3259 u119 119),Z7788,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z1089 u81 81),Z5117,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1869 u116 116),(R Z6546 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2515 113),(R Z7167 u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z5158,Z1128,Z1128⟩,⟨Z1928,Z6626,Z1928,Z1928⟩,⟨(R u51 Z2633 51),Z7510,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z319,Z3873,Z319,Z319⟩,⟨(R u89 Z1299 89),Z5292,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u112 Z2058 112),Z6821,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2927 113),Z7609,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u11 Z574 11),Z4822,(R u11 Z574 11),(R u11 Z574 11)⟩,⟨(R u32 Z1521 32),Z5687,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z6961,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3133,Z7739,Z3133,Z3133⟩⟩,⟨⟨(R u51 Z943 51),Z5016,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1749,Z6138,Z1749,Z1749⟩,⟨(R u48 Z2402 48),(R Z7103 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3328,Z7809,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z160,Z3668,Z160,Z160⟩,⟨Z1148,Z5202,Z1148,Z1148⟩,⟨Z1955,(R (R Z6660 u116 116) u119 119),Z1955,Z1955⟩,⟨(R Z2731 u119 119),(R Z7540 u116 116),(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,⟨Z1351,Z5374,Z1351,Z1351⟩,⟨Z2110,(R Z6850 u116 116),Z2110,Z2110⟩,⟨Z2982,(R Z7627 u119 119),Z2982,Z2982⟩⟩,⟨⟨(R u13 (R u10 Z678 10) 13),Z4899,(R u13 (R u10 Z678 10) 13),(R u13 (R u10 Z678 10) 13)⟩,⟨(R u96 Z1560 96),Z5842,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),Z6996,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3157,(R Z7757 u116 116),Z3157,Z3157⟩⟩,⟨⟨Z1016,Z5066,Z1016,Z1016⟩,⟨(R u51 Z1775 51),(R Z6386 u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2435 112),Z7137,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3388,Z7826,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3758,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u119 119),Z5236,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1977,Z6729,Z1977,Z1977⟩,⟨Z2776,Z7559,Z2776,Z2776⟩⟩,⟨⟨Z400,Z4741,Z400,Z400⟩,⟨(R u32 Z1425 32),Z5436,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,Z6868,Z2167,Z2167⟩,⟨Z3005,Z7657,Z3005,Z3005⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4928,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1604 96),Z5982,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2329,Z7017,Z2329,Z2329⟩,⟨Z3205,(R Z7776 u116 116),Z3205,Z3205⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5093,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1843,Z6454,Z1843,Z1843⟩,⟨(R u112 Z2475 112),(R Z7154 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3445,(R Z7844 u119 119),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z289,Z3842,Z289,Z289⟩,⟨(R u96 Z1238 96),Z5260,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2021,(R Z6800 u116 116),Z2021,Z2021⟩,⟨Z2797,Z7592,Z2797,Z2797⟩⟩,⟨⟨(R u11 Z519 11),Z4769,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u13 Z1474 13),Z5561,(R u13 Z1474 13),(R u13 Z1474 13)⟩,⟨(R u11 Z2204 11),Z6889,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3077,(R (R Z7674 u116 116) u119 119),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4971,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z6066,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2359 48),Z7036,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7792 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1094 u81 81),Z5125,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6562,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2554 113),Z7171,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36470 ok36470)
